/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Pairing/Approximation.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Pairing.Closure
public import Azurite.Theory.Schanuel.Schanuel.Pairing.Layout
public import Azurite.Theory.Schanuel.Schanuel.Pairing.Evaluation
public import Azurite.Theory.Schanuel.Schanuel.Presentation.CellGenerator
public import Azurite.Theory.Schanuel.Schanuel.Pairing.Disk
public import Azurite.Theory.Schanuel.Schanuel.Presentation.CellProduct
public import Azurite.Theory.Schanuel.Schanuel.Pairing.Transfer
public import Azurite.Theory.Schanuel.Schanuel.Pairing.DiskCriterion
public import Azurite.Theory.Schanuel.Schanuel.Pairing.Index
public import Azurite.Theory.Schanuel.Schanuel.Pairing.Extension

set_option linter.all false -- as in the upstream build

section

/-!
# Window widths for pairing

Apply the analytic nil-window test with two sampled radii, relative
log-gap `S/5`; points are stable well inside log-radius `C*K`.

The width of a window is narrow on the inner scale for damping.
But many windows cover the available mode bandwidth with gain, since
`K/S` is smaller than slack `h` by a power factor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing
open Filter Presentation Calibration
open scoped Topology Matrix.Norms.L2Operator

variable {p : Plan}

namespace Width

def blocks (p : Plan) (n : ℕ) : ℕ := ⌈p.h n ^ 2⌉₊

instance (n) : NeZero (blocks p n) := ⟨(Nat.ceil_pos.mpr (pow_pos (p.h_pos n) _)).ne'⟩

lemma blocks_le (n : ℕ) : (blocks p n : ℝ) ≤ 2 * p.h n ^ 3 := by
  refine (Nat.ceil_lt_add_one (sq_nonneg _)).le.trans ?_
  have h := (p.one_lt_h n).le
  linarith [one_le_pow₀ (n:=2) h, pow_le_pow_right₀ h (by decide : 2 ≤ 3)]

variable (w : Waist p)

def rate (n : ℕ) : ℝ := (w.S n * p.h n)⁻¹

def span (n b : ℕ) : ℕ := ⌈rate w n / p.t n b⌉₊

lemma rate_pos (n : ℕ) : 0 < rate w n :=
  inv_pos.mpr (mul_pos (w.S_pos n) (p.h_pos n))

instance (n b : ℕ) : NeZero (span w n b) :=
  ⟨(Nat.ceil_pos.mpr (div_pos (rate_pos w n) (p.t_pos n b))).ne'⟩

lemma le_span (n b : ℕ) :
    rate w n ≤ p.t n b * span w n b :=
  (div_le_iff₀' (p.t_pos ..)).mp (Nat.le_ceil _)

lemma span_limit (n : ℕ) :
    Tendsto (fun b => p.t n b * span w n b) cloud (𝓝 (rate w n)) := by
  have up : Tendsto (fun b => rate w n + p.t n b) cloud (𝓝 (rate w n)) := by
    simpa using (tendsto_const_nhds (x := rate w n)).add (p.t_small n)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up (le_span w n) (fun b => ?_)
  calc
    _ ≤ _ * (_ + 1) := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one
      (div_pos (rate_pos w n) (p.t_pos n b)).le).le (p.t_pos ..).le
    _ = rate w n + p.t n b := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ (p.t_pos ..).ne']

lemma span_fits : p.Fits (fun n b => span w n b) := by
  refine ⟨1, .of_forall fun n => ?_⟩
  have lim : Tendsto (fun b => p.t n b ^ 2 * p.K n ^ 2 * (span w n b : ℝ)) cloud (𝓝 0) := by
    have h := ((p.t_small n).mul_const (p.K n ^ 2)).mul (span_limit w n)
    rw [zero_mul, zero_mul] at h
    exact h.congr (fun _ => by ring)
  refine (lim.eventually (ge_mem_nhds zero_lt_one)).mono fun b hb => le_trans ?_ hb
  exact mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg _))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))

lemma rate_tiny :
    Tendsto (fun n => rate w n * p.K n) p.U (𝓝 0) := by
  have slack : 0 < w.β + p.a - 1 := by linarith [w.lower]
  have lim : Tendsto (fun n => p.K n ^ (w.β + p.a - 1)) p.U atTop :=
    (tendsto_rpow_atTop slack).comp p.K_grows
  refine lim.inv_tendsto_atTop.congr fun n => ?_
  simp only [Real.rpow_sub (p.K_pos _), Real.rpow_add (p.K_pos _), Real.rpow_one,
    Pi.inv_apply, inv_div, rate, Waist.S, Plan.h]
  rw [div_eq_mul_inv, mul_comm]

lemma narrow {δ} (hd : 0 < δ) (c : ℝ) :
    ∀ᶠ n in p.U, ∀ᶠ b in cloud,
      p.t n b * span w n b * (c * p.K n) ≤ δ := by
  have ht := (rate_tiny w).mul_const c
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hd)] with n hn
  rw [mul_right_comm, mul_assoc] at hn
  exact ((span_limit w n).mul_const _).eventually (ge_mem_nhds hn)

abbrev total (n b : ℕ) : ℕ := blocks p n * span w n b

lemma gain (n b : ℕ) :
    p.h n ≤ p.t n b * total w n b * w.S n := by
  calc
    p.h n = p.h n ^ 2 * rate w n * w.S n := by
      rw [rate]; field_simp [(w.S_pos n).ne', (p.h_pos n).ne']
    _ ≤ blocks p n * (p.t n b * span w n b) * w.S n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (Nat.le_ceil _) (le_span w n b) (rate_pos w n).le (Nat.cast_nonneg _))
        (w.S_pos n).le
    _ = _ := by rw [total, Nat.cast_mul, mul_left_comm]

lemma long_enough (c : ℝ) :
    ∀ᶠ n in p.U, ∀ b,
      c ≤ p.t n b * total w n b * (w.S n / 5) := by
  filter_upwards [p.h_grows.eventually (eventually_ge_atTop (c*5))] with n hn b
  rw [← mul_div_assoc]
  exact (le_div_iff₀ (by norm_num)).mpr (hn.trans (gain w n b))

lemma lanes_small {R α} (hR : 0 ≤ R) (ha : 0 < α) :
    ∀ᶠ n in p.U, ∀ b,
      (lanes w R n b : ℝ) ≤ α * total w n b := by
  filter_upwards [p.h_grows.eventually (eventually_ge_atTop (R / α))] with n hn b
  apply (mul_le_mul_iff_right₀ (mul_pos (p.t_pos n b) (w.S_pos n))).mp
  refine (lanes_le w hR n b).trans ?_
  nlinarith only [(div_le_iff₀ ha).mp (hn.trans (gain w n b))]

end Width

/-! ## Width and analytic bounds on program gates -/

variable {w : Waist p} {f : SelectedScales p} {X : Rack}

abbrev via (f : SelectedScales p) (X : Rack) (g : Program X) (i : f.I) (s : p.P) (b : ℕ) :
    PolyGate (X (f.n i) b) :=
  PolyGate.conj (f.σ i s b) (g (f.n i) b)

/-- Bounds on a polynomial gate on the closed disk. -/
structure Bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (t d : ℝ) (g : PolyGate ι) : Prop where
  degree : ∀ i j, ((g.val i j).natDegree : ℝ) ≤ d
  norm (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖(eval z g).val‖ ≤ Real.exp (1 / t)

def Scene (f : SelectedScales p) (w : Waist p) (X : Rack) (g : Program X)
    (α : ℝ) (i : f.I) (s : p.P) : Prop :=
  ∀ᶠ b in cloud,
    Bound (p.t (f.n i) b) (α * Width.total w (f.n i) b) (via f X g i s b) ∧
    Bound (p.t (f.n i) b) (α * Width.total w (f.n i) b) (via f X g i s b)⁻¹

private lemma Usable.bound {g : Program X} (hg : Usable w X g) (hf : f.Focus)
    {α : ℝ} (ha : 0 < α) :
    ∀ᶠ i in f.V, ∀ s, ∀ᶠ b in cloud,
      Bound (p.t (f.n i) b) (α * Width.total w (f.n i) b) (via f X g i s b) := by
  obtain ⟨R, hR, hpay⟩ := ((eventually_ge_atTop 0).and hg.fare).exists
  have he := hf.choose
    (fun n b v c => MatrixHeight.LocalPolyBound v (lanes w R n b) c (g n b).val)
    (tariff_cheap p R) (hpay.mono fun _ hn => hn.mono fun _ hb => hb.1)
  filter_upwards [he, f.eventually (Width.lanes_small w hR ha)] with i hi hl s
  filter_upwards [hi s] with b hb
  obtain ⟨x, _, hc, hx⟩ := hb
  constructor
  · intro j k
    exact le_trans (Nat.cast_le.mpr
      ((PolyGate.natDegree_conj_le ..).trans (hx.degree j k))) (hl b)
  · intro z hz
    rw [via, PolyGate.eval_conj]
    apply (hx.arch z hz).trans
    rw [Real.exp_le_exp, le_div_iff₀' (p.t_pos ..)]
    exact hc.trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (one_le_pow₀ (p.one_lt_h _).le) |>.trans_eq (by norm_num))

lemma Usable.scene {g : Program X} (hg : Usable w X g) (hf : f.Focus)
    {α : ℝ} (ha : 0 < α) :
    ∀ᶠ i in f.V, ∀ s, Scene f w X g α i s := by
  filter_upwards [hg.bound hf ha, hg.inv.bound hf ha] with i hi hj s
  exact (hi s).and (hj s)

abbrev evalAt (f : SelectedScales p) (w : Waist p) (X : Rack) (g : Program X)
    (i : f.I) (s : p.P) (θ : Phases) (b : ℕ) :=
  eval (Phase.z (w.S (f.n i)) (θ b)) (via f X g i s b)

def Matches (f : SelectedScales p) (w : Waist p) (X : Rack) (g : Program X) (d : Act f X X)
    (i : f.I) (s : p.P) : Prop :=
  ∀ θ, ∀ᶠ b in cloud, (d i s θ).mat b = (evalAt f w X g i s θ b).val

lemma Binds.agreement {g : Program X} {d : Act f X X} (h : Binds f w X g d) :
    ∀ᶠ i in f.V, ∀ s, Matches f w X g d i s :=
  h.2.mono fun _ hi s θ => (hi s θ).mono fun _ hb => hb.trans (PolyGate.eval_conj ..).symm

lemma Drives.norm {d : Act f X X} (h : Drives f w X d) (hf : f.Focus) :
    ∀ᶠ i in f.V, ∀ s θ, ∀ᶠ b in cloud,
      ‖(d i s θ).mat b‖ ≤ Real.exp (1 / p.t (f.n i) b) ∧
      ‖(d i s θ).back b‖ ≤ Real.exp (1 / p.t (f.n i) b) := by
  obtain ⟨g, hg⟩ := h
  filter_upwards [hg.agreement, hg.1.scene hf zero_lt_one] with i hi hj s θ
  filter_upwards [hi s θ, hj s] with b hb hc
  have he : (d i s θ).back b = (evalAt f w X g i s θ b)⁻¹.val :=
    left_inv_eq_right_inv ((d i s θ).backward b) (by rw [hb]; exact Units.mul_inv _)
  rw [he, hb]
  have hz := Phase.norm_z_le_one (w.S_pos (f.n i)).le (θ b)
  exact ⟨hc.1.norm _ hz, hc.2.norm _ hz⟩
end OAI.NumberTheory.Transcendence.Schanuel.Pairing
end
end

end

/-!
# Pairing by arithmetic approximation

Arithmetic expressions. Approximation in stable cells.
Detection assuming a reading property for pairs of expressions.
-/

@[expose] public section
noncomputable section

open scoped OAI.Analysis.Harmonic

/-!
## Arithmetic atoms

Leaves of term expressions. Layout and program are prescribed.
The layout input is realized in the cell with no phase dependence;
the program acts, realized at actual phases in the cloud. The
eventuality conditions are for realizing a term at sufficiently
good indices; we work with total families for convenience.
-/

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing

open Filter Presentation ShiftedLattice Circuit Calibration

variable {p : Plan} [Sound] [HasCellAction]

abbrev Plays (f : SelectedScales p) (X : Rack) (ℓ : LayoutFamily X) (i : f.I) (s : p.P)
    (x : Cell (f.env i s) (X.post p (f.n i))) :=
  x.Play (fun b => .pulse (ℓ (f.n i) b))

structure Atom (f : SelectedScales p) (w : Waist p) (X : Rack) where
  lay : LayoutFamily X
  snug : BoundedLayout p X lay
  input (i : f.I) (s : p.P) : Cell (f.env i s) (X.post p (f.n i))
  plays : ∀ᶠ i in f.V, ∀ s, Plays f X lay i s (input i s)
  bound : ∃ B, ∀ᶠ i in f.V, ∀ s, dist (input i s) (basePt _) ≤ B
  gate : Program X
  act : Act f X X
  binds : Binds f w X gate act

variable {f : SelectedScales p} {w : Waist p} {X Y : Rack}

namespace Atom

def val (a : Atom f w X) (i : f.I) (s : p.P) (θ : Phases) : Cell (f.env i s) (X.post p (f.n i)) :=
  run (a.act i s θ) (a.input i s)

def wire (ℓ : LayoutFamily X) (h : BoundedLayout p X ℓ) (x : ∀ i s, Cell (f.env i s) (X.post p (f.n i)))
    (plays : ∀ᶠ i in f.V, ∀ s, Plays f X ℓ i s (x i s))
    (bound : ∃ B, ∀ᶠ i in f.V, ∀ s, dist (x i s) (basePt _) ≤ B) :
    Atom f w X :=
  ⟨ℓ, h, x, plays, bound, _, _, Binds.id⟩

def base (f : SelectedScales p) (w : Waist p) (X : Rack) : Atom f w X :=
  wire (fun _ _ => .atom 0 _)
    (.atom (fun _ _ => 0) (by simpa using Plan.Budget.zero))
    (fun _ _ => basePt _)
    (.of_forall fun i s => by
      unfold Plays; simp_rw [←Gen.wire_pulse]
      exact Cell.play_cellO (f.env i s) (X.post p (f.n i)))
    ⟨0, .of_forall fun _ _ => (dist_self _).le⟩

lemma val_base (i s θ) : (base f w X).val i s θ = basePt _ :=
  run_id (basePt _ : Cell (f.env i s) (X.post p (f.n i)))

lemma val_wire (ℓ : LayoutFamily X) (h : BoundedLayout p X ℓ) (x : ∀ i s, Cell (f.env i s) (X.post p (f.n i)))
    (plays) (bound) (i s θ) :
    (wire (w := w) ℓ h x plays bound).val i s θ = x i s :=
  run_id (x i s)

abbrev door (e : Perm X Y) (i : f.I) :
    X.post p (f.n i) ⇝ Y.post p (f.n i) :=
  MatrixIso.perm (e (f.n i))

def perm (e : Perm X Y) (a : Atom f w X) : Atom f w Y where
  lay := fun n b => (a.lay n b).comap (e n b).symm
  snug := a.snug.comap e.symm
  input i s := run (door e i) (a.input i s)
  plays := a.plays.mono fun i hi s =>
    Cell.Play.perm_pulse (hi s) (e (f.n i))
      (fun b => (a.lay _ _).local_comap_symm (e _ b).symm)
      (r := Pace.fits_of_eq (door e i).bulk_eq) (hs := (door e i).surj)
      (by simpa only [MatrixIso.act] using (Cell.run_val (door e i) (a.input i s)).symm)
  bound := a.bound.imp fun _ h => h.mono fun i hi s => by
    rw [←MatrixIso.run_perm_base _ (A := X.post p (f.n i)) (e (f.n i))]
    exact (dist_run (door e i) _ _).trans_le (hi s)
  gate := _
  act := _
  binds := a.binds.reindex e

lemma val_perm (e : Perm X Y) (a : Atom f w X) (i s θ) :
    (a.perm e).val i s θ = run (e.act f i s θ) (a.val i s θ) := by
  change run (invG (door e i) ⨟ a.act i s θ ⨟ door e i)
      (run (door e i) (a.input i s)) = _
  rw [run_seq, run_seq, run_inv]
  rfl

def push {g : Program X} {d : Act f X X} (h : Binds f w X g d) (a : Atom f w X) :
    Atom f w X :=
  ⟨_, a.snug, _, a.plays, a.bound, _, _, a.binds.seq h⟩

lemma val_push {g : Program X} {d : Act f X X} (h : Binds f w X g d)
    (a : Atom f w X) (i s θ) :
    (a.push h).val i s θ = run (d i s θ) (a.val i s θ) :=
  run_seq (a.act i s θ) (d i s θ) (a.input i s)

end Atom

/-- Arithmetic expression ending in a clip at base. -/
structure Expr (f : SelectedScales p) (w : Waist p) (X : Rack) where
  term : Term (Atom f w X)
  width : ℝ
  sealed : term.Sealed (.base f w X) width

namespace Expr

def use (a : Atom f w X) (M : ℝ) (h : 0 ≤ M) : Expr f w X :=
  ⟨(Term.leaf a 0).guard _ M, M, Term.sealed_guard h⟩

def sample (u : Expr f w X) (i : f.I) (s : p.P) (θ : Phases) :
    Cell (f.env i s) (X.post p (f.n i)) :=
  u.term.read (fun a => a.val i s θ)

lemma strip_sample (u : Expr f w X) (i s θ) :
    Strip (u.sample i s θ) (basePt _) u.width := by
  simpa only [sample, Atom.val_base] using u.sealed.strip (fun a => a.val i s θ)

lemma sample_use (a : Atom f w X) (M : ℝ) (h : 0 ≤ M) (i s θ) :
    (use a M h).sample i s θ = clip (a.val i s θ) (basePt _) M := by
  change clip (shift (a.val i s θ) 0) ((Atom.base f w X).val i s θ) M = _
  rw [Atom.val_base, shift_zero]

def base (f : SelectedScales p) (w : Waist p) (X : Rack) : Expr f w X :=
  use (.base f w X) 0 le_rfl

lemma sample_base (i s θ) : (base f w X).sample i s θ = basePt _ := by
  rw [base, sample_use, Atom.val_base]
  exact (Strip.refl _ le_rfl).clip_eq

def blend (u v : Expr f w X) (t : unitInterval) (δ : ℝ) (hd : 0 < δ) :
    Expr f w X :=
  ⟨_, _, u.sealed.blend v.sealed hd t⟩

lemma sample_blend (u v : Expr f w X) (t : unitInterval) (δ : ℝ) (hd : 0 < δ) (i s θ) :
    dist ((u.blend v t δ hd).sample i s θ) (CAT.chord (u.sample i s θ) (v.sample i s θ) t) ≤ δ :=
  Term.dist_read_blend u.sealed v.sealed hd t (fun a => a.val i s θ)

-- Avoid expensive unfolding of cells inside a term.
attribute [local irreducible] Term.interp

private lemma viaAct (d : Act f X Y) (g : Atom f w X → Atom f w Y)
    (hg : ∀ a i s θ, (g a).val i s θ = run (d i s θ) (a.val i s θ))
    (hs : ∀ᶠ i in f.V, ∀ s θ, Strip
      (run (d i s θ) (basePt _) : Cell (f.env i s) (Y.post p (f.n i))) (basePt _) 1)
    (u : Expr f w X) :
    ∃ v : Expr f w Y, ∀ᶠ i in f.V, ∀ s θ, v.sample i s θ = run (d i s θ) (u.sample i s θ) := by
  refine ⟨⟨(u.term.map g).guard _ (u.width + 1), _,
    Term.sealed_guard (add_nonneg u.sealed.1 zero_le_one)⟩,
    hs.mono fun i hi s θ => ?_⟩
  refine Term.read_guard_map_run u.sealed (d i s θ)
    (fun a => a.val i s θ) (fun a => a.val i s θ) ?_ g (fun a => (hg a i s θ).symm)
  simpa only [Atom.val_base] using hi s θ

lemma exists_perm (e : Perm X Y) (u : Expr f w X) :
    ∃ v : Expr f w Y, ∀ᶠ i in f.V, ∀ s θ, v.sample i s θ =
      run (e.act f i s θ) (u.sample i s θ) := by
  refine viaAct _ _ (Atom.val_perm e) (.of_forall fun i s θ => ?_) u
  rw [Perm.act, MatrixIso.run_perm_base]
  exact .refl _ zero_le_one

lemma exists_driven (d : Act f X X) (hd : Drives f w X d) (hf : f.Focus)
    (u : Expr f w X) :
    ∃ v : Expr f w X, ∀ᶠ i in f.V, ∀ s θ, v.sample i s θ =
      run (d i s θ) (u.sample i s θ) := by
  have h := hd.norm hf
  obtain ⟨g, bind⟩ := hd
  refine viaAct _ _ (Atom.val_push bind) (h.mono fun i hi s θ => ?_) u
  apply MatrixIso.strip_base
  · exact fun _ he => (hi s θ).mono fun b hb => hb.1.trans <|
      Real.exp_le_exp.mpr <| div_le_div_of_nonneg_right
        (le_add_of_nonneg_right he.le) (p.t_pos (f.n i) b).le
  · exact fun _ he => (hi s θ).mono fun b hb => hb.2.trans <|
      Real.exp_le_exp.mpr <| div_le_div_of_nonneg_right
        (le_add_of_nonneg_right he.le) (p.t_pos (f.n i) b).le

end Expr

variable [HasInterchange]

def Atom.pack (a : Atom f w X) (b : Atom f w Y) : Atom f w (X.prod Y) where
  lay := fun n j => (a.lay n j).prod (b.lay n j)
  snug := a.snug.prod b.snug
  input i s := a.input i s ⊠ b.input i s
  plays := (a.plays.and b.plays).mono fun i hi s => by
    rw [Cell.pack_eq_tensor (a.input i s) (b.input i s)]
    exact Cell.Play.prod_pulse (hi.1 s) (hi.2 s)
  bound := by
    obtain ⟨A, hA⟩ := a.bound
    obtain ⟨B, hB⟩ := b.bound
    refine ⟨A + B, (hA.and hB).mono fun i hi s => ?_⟩
    rw [Anchor.base_pair (X.post p (f.n i)) (Y.post p (f.n i))]
    exact (dist_pack_le ..).trans (add_le_add (hi.1 s) (hi.2 s))
  gate := _
  act := _
  binds := a.binds.par b.binds

lemma Atom.val_pack (a : Atom f w X) (b : Atom f w Y) (i s θ) :
    (a.pack b).val i s θ = a.val i s θ ⊠ b.val i s θ :=
  run_par (a.act i s θ) (b.act i s θ) (a.input i s) (b.input i s)

def Expr.pack (u : Expr f w X) (v : Expr f w Y) : Expr f w (X.prod Y) :=
  ⟨(u.term.bi Atom.pack v.term).guard _ (u.width + v.width), _,
    Term.sealed_guard (add_nonneg u.sealed.1 v.sealed.1)⟩

attribute [local irreducible] Term.interp

lemma Expr.sample_pack (u : Expr f w X) (v : Expr f w Y) (i s θ) :
    (u.pack v).sample i s θ = u.sample i s θ ⊠ v.sample i s θ := by
  refine Term.read_guard_bi_pack u.sealed v.sealed
    (fun a => a.val i s θ) (fun a => a.val i s θ) (fun a => a.val i s θ) ?_
    Atom.pack (fun a b => (a.val_pack b i s θ).symm)
  rw [Atom.val_base, Atom.val_base, Atom.val_base]
  exact (Anchor.base_pair ..).symm

end OAI.NumberTheory.Transcendence.Schanuel.Pairing

/-!
## ExprApprox families

A `Seat` embeds a thermal system into stabilized cells by a monoidal
W-isometry. The condition `ExprApprox` requires approximation of the
limit states by arithmetic expressions in the cells to any precision.
-/

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing

open Presentation Circuit CAT ShiftedLattice Calibration Filter

variable [Sound] [HasCellAction] [Stabilize.{1, 1}] [Disk.HasSystem]
variable {ι : Type}

structure Seat (W : Env ι) [Disk.AtHeat W] (E : ThermalSystem W.thermalScale) where
  sit {A} : E A → Stable (Cell W) A
  isometry {A} : Isometry (sit (A := A))
  wMap {A} : WMap (sit (A := A))
  pack {A B} (x : E A) (y : E B) : sit (x ⊠ y) = sit x ⊠ sit y
  gate {A B} (g : A ⇝ B) (x : E A) : sit (run g x) = run g (sit x)
  cold (A) : sit (E.cold A) = basePt _

namespace Seat

variable {W : Env ι} [Disk.AtHeat W] {E : ThermalSystem W.thermalScale}
variable (e : Seat W E) {A B : ThermalReg W.thermalScale}

abbrev On (δ : ℝ) (x : StateLimit E A) (y : Stable (Cell W) A) :=
  Near (StateLimit.pure E) e.sit δ x y

lemma on_cold (A) : e.On 0 (StateLimit.cold E A) (basePt _) := by
  rw [← e.cold]
  exact Near.zero _ _ (E.cold A)

variable {e} {x : StateLimit E A} {y : Stable (Cell W) A} {δ ε : ℝ}

lemma On.pack (h : e.On δ x y) {x' : StateLimit E B} {y' : Stable (Cell W) B}
    (h' : e.On ε x' y') :
    e.On (δ + ε) (x ⊠ x') (y ⊠ y') := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  refine ⟨a ⊠ b, ?_⟩
  rw [StateLimit.pure_pack, e.pack]
  apply (add_le_add (dist_pack_le ..) (dist_pack_le ..)).trans
  exact (add_add_add_comm ..).trans_le (add_le_add ha hb)

lemma On.run (h : e.On δ x y) (g : A ⇝ B) :
    e.On δ (run g x) (run g y) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨Circuit.Wiring.run g a, ?_⟩
  rw [StateLimit.pure_run, e.gate, dist_run, dist_run]
  exact ha

lemma On.compare (h : e.On δ x y) {x' y'} (h' : e.On ε x' y') :
    dist (dist x x') (dist y y') ≤ δ + ε :=
  Near.compare h h' (StateLimit.isometry_pure E) e.isometry

lemma On.left_le (h : e.On δ x y) {x' y'} (h' : e.On ε x' y') :
    dist x x' ≤ δ + ε + dist y y' :=
  Near.left_le h h' (StateLimit.isometry_pure E) e.isometry

lemma On.right_le (h : e.On δ x y) {x' y'} (h' : e.On ε x' y') :
    dist y y' ≤ δ + ε + dist x x' :=
  Near.right_le h h' (StateLimit.isometry_pure E) e.isometry

lemma On.chord (h : e.On δ x y) {x' y'} (h' : e.On δ x' y') (t) :
    e.On δ (chord x x' t) (chord y y' t) :=
  Near.chord h h' (StateLimit.isometry_pure E) e.isometry t

end Seat

variable {p : Plan} {f : SelectedScales p} {w : Waist p} {E : StateFamily f}
variable {X Y : Rack}

abbrev Seats (f : SelectedScales p) (E : StateFamily f) :=
  ∀ i s, Seat (f.env i s) (E i s)

def Shadow (e : Seats f E) (u : Expr f w X) (δ : ℝ) (x : Family f E X) : Prop :=
  ∀ᶠ i in f.V, ∀ s θ, (e i s).On δ (x i s θ) (Stable.pure (u.sample i s θ))

structure ExprApprox (e : Seats f E) (w : Waist p) (X : Rack) (x : Family f E X) : Prop where
  sized : p.Sized X
  approx (δ : ℝ) (hd : 0 < δ) : ∃ u : Expr f w X, Shadow e u δ x

variable {e : Seats f E} {x : Family f E X}

namespace Shadow

variable {u : Expr f w X} {δ ε : ℝ}

lemma weaken (h : Shadow e u δ x) (hle : δ ≤ ε) :
    Shadow e u ε x :=
  h.mono fun _ hi s θ => (hi s θ).weaken hle

lemma left (h : Shadow e u δ x) {x'} (k : Close ε x' x) :
    Shadow e u (ε + δ) x' :=
  (h.and k).mono fun _ hi s θ => (hi.1 s θ).left (hi.2 s θ)

lemma bounded (h : Shadow e u δ x) : Close (δ + u.width) x (.cold f E X) :=
  h.mono fun i hi s θ => by
    apply ((hi s θ).left_le ((e i s).on_cold _)).trans
    rw [add_zero, ←Stable.pure_basePt, Stable.dist_pure]
    exact add_le_add le_rfl (u.strip_sample i s θ).dist_le

lemma run (h : Shadow e u δ x) (d : Act f X Y) {v : Expr f w Y}
    (hv : ∀ᶠ i in f.V, ∀ s θ, v.sample i s θ = run (d i s θ) (u.sample i s θ)) :
    Shadow e v δ (x.run d) :=
  (h.and hv).mono fun i hi s θ => by
    rw [hi.2, Stable.pure_run]
    exact (hi.1 s θ).run (d i s θ)

lemma pack [HasInterchange] (h : Shadow e u δ x) {v : Expr f w Y} {y : Family f E Y}
    (k : Shadow e v ε y) :
    Shadow e (u.pack v) (δ + ε) (x.pack y) :=
  (h.and k).mono fun i hi s θ => by
    rw [Expr.sample_pack, Stable.pure_pack]
    exact (hi.1 s θ).pack (hi.2 s θ)

lemma chord (h : Shadow e u δ x) {v : Expr f w X} {y : Family f E X}
    (k : Shadow e v δ y) (t) (hε : 0 < ε) :
    Shadow e (u.blend v t ε hε) (δ + ε) (x.chord y t) :=
  (h.and k).mono fun i hi s θ => by
    refine ((hi.1 s θ).chord (hi.2 s θ) t).right ?_
    rw [←Stable.pure_chord, Stable.dist_pure, dist_comm]
    exact u.sample_blend v t ε hε i s θ

end Shadow

/-- First stage of pairing. -/
def exprPairs [HasInterchange] (e : Seats f E) (w : Waist p) (hf : f.Focus) :
    PairClass f w E where
  admissiblePair := ExprApprox e w
  sized := ExprApprox.sized
  bounded h := (h.approx 1 zero_lt_one).elim fun _ k => ⟨_, k.bounded⟩
  cold hx := ⟨hx, fun δ hd => ⟨.base f w _, .of_forall fun i s θ => by
    rw [Expr.sample_base, Stable.pure_basePt]
    exact ((e i s).on_cold _).weaken hd.le⟩⟩
  pack hx hy := ⟨hx.sized.prod hy.sized, fun _ hd =>
    let ⟨_, hu⟩ := hx.approx _ (half_pos hd)
    let ⟨_, hv⟩ := hy.approx _ (half_pos hd)
    ⟨_, (hu.pack hv).weaken (add_halves _).le⟩⟩
  perm g _ hx := ⟨g.sized hx.sized, fun _ hd =>
    let ⟨u, hu⟩ := hx.approx _ hd
    let ⟨_, hv⟩ := u.exists_perm g
    ⟨_, hu.run _ hv⟩⟩
  run h hx := ⟨hx.sized, fun _ hd =>
    let ⟨u, hu⟩ := hx.approx _ hd
    let ⟨_, hv⟩ := u.exists_driven _ h hf
    ⟨_, hu.run _ hv⟩⟩
  chord hx hy t := ⟨hx.sized, fun _ hd =>
    let ⟨_, hu⟩ := hx.approx _ (half_pos hd)
    let ⟨_, hv⟩ := hy.approx _ (half_pos hd)
    ⟨_, (hu.chord hv t (half_pos hd)).weaken (add_halves _).le⟩⟩

section
variable [HasInterchange] {hf : f.Focus}

lemma PairClass.Thick.shadow {δ} (hd : 0 < δ)
    (h : (exprPairs e w hf).Thick (δ/2) x) :
    ∃ u : Expr f w X, Shadow e u δ x := by
  obtain ⟨y, hy, near⟩ := h
  obtain ⟨u, k⟩ := (show ExprApprox e w X y from hy).approx _ (half_pos hd)
  exact ⟨u, (k.left near).weaken (add_halves _).le⟩

lemma PairClass.Pairs.shadow {y : Family f E X}
    (hx : (exprPairs e w hf).Pairs X x) (hy : (exprPairs e w hf).Pairs X y)
    {δ} (hd : 0 < δ) :
    ∃ Z : Rack, p.Sized (X.prod Z) ∧ ∃ u v : Expr f w (X.prod Z),
      Shadow e u δ (x.pack (.cold f E Z)) ∧ Shadow e v δ (y.pack (.cold f E Z)) := by
  obtain ⟨Z, hx, hy⟩ := hx.both hy (half_pos hd)
  obtain ⟨u, hu⟩ := hx.shadow hd
  obtain ⟨v, hv⟩ := hy.shadow hd
  exact ⟨Z, hx.sized, u, v, hu, hv⟩
end

/-- Single-layout source of `exprPairs` families, with a uniform tail condition. -/
lemma ExprApprox.of_layout
    (sz : p.Sized X)
    (y : ∀ i s, (E i s) (X.post p (f.n i)))
    (c : ∀ i s, Cell (f.env i s) (X.post p (f.n i)))
    (eq : ∀ᶠ i in f.V, ∀ s, (e i s).sit (y i s) = Stable.pure (c i s))
    {ℓ : LayoutFamily X} (snug : BoundedLayout p X ℓ)
    (plays : ∀ᶠ i in f.V, ∀ s, Plays f X ℓ i s (c i s))
    (tail : ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ i in f.V, ∀ s, dist (c i s) (clip (c i s) (basePt _) M) ≤ δ) :
    ExprApprox e w X (fun i s _ => StateLimit.pure _ (y i s)) := by
  refine ⟨sz, fun δ hd => ?_⟩
  obtain ⟨M, hm, t⟩ := tail δ hd
  have b : ∃ B, ∀ᶠ i in f.V, ∀ s, dist (c i s) (basePt _) ≤ B :=
    ⟨_, t.mono fun _ hi s =>
      (dist_triangle _ _ _).trans (add_le_add (hi s) (clip_strip _ _ hm).dist_le)⟩
  refine ⟨.use (.wire ℓ snug c plays b) M hm,
    (eq.and t).mono fun i hi s θ => ⟨y i s, ?_⟩⟩
  rw [hi.1, Expr.sample_use, Atom.val_wire, dist_self, zero_add, Stable.dist_pure]
  exact hi.2 s

end OAI.NumberTheory.Transcendence.Schanuel.Pairing

/-!
## From arithmetic disk readers to detection

Goal for the window construction: a numerical reading on each
pair of expressions, comparing across packets and approximating
central distances on any pair of disks fitted to these expressions.
This reduction uses disks in the stabilized cell space, bounded
in strips by the width of the expression. It asks to fit at actual
cloud phases through the family/shadow convention.
-/

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing

open Metric Presentation Circuit CAT ShiftedLattice Calibration Filter

variable [Sound] [HasCellAction] [Stabilize.{1, 1}] [Disk.HasSystem]
variable {p : Plan} {f : SelectedScales p} {w : Waist p} {E : StateFamily f}
variable {X Y : Rack}

/-- A disk fitted to the expression, stable within radius `exp(-v)`. -/
structure Fit (u : Expr f w X) (ε v : ℝ) (i : f.I) (s : p.P)
    (G : ℂ → Stable (Cell (f.env i s)) (X.post p (f.n i))) : Prop where
  hol : WHolo G (closedBall 0 1)
  strip z : Strip (G z) (basePt _) u.width
  sample (θ : Phases) :
    dist (G (Phase.shrink (w.S (f.n i)) θ.tip)) (Stable.pure (u.sample i s θ)) ≤ ε
  calm z : ‖z‖ ≤ Real.exp (-v) → dist (G z) (G 0) ≤ ε

/-- Packet comparison to o(1). -/
def Sync (f : SelectedScales p) (r : f.I → p.P → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in f.V, ∀ s t, dist (r i s) (r i t) ≤ ε

/-- Reading the centers, to tolerance with an absolute constant. -/
def Reads (u v : Expr f w X) (r : f.I → p.P → ℝ) :=
  ∀ (ε c : ℝ), 0 < ε → ε ≤ 1 → 1 ≤ c →
    ∀ᶠ i in f.V, ∀ s G H, Fit u ε (c * p.K (f.n i)) i s G → Fit v ε (c * p.K (f.n i)) i s H →
      dist (dist (G 0) (H 0)) (r i s) ≤ 2000 * ε

def Readers (f : SelectedScales p) (w : Waist p) :=
  ∀ (X : Rack), p.Sized X → ∀ u v : Expr f w X, ∃ r, Sync f r ∧ Reads u v r

variable {δ : ℝ}

/-- From an afterglow disk approximated at phases, obtain a fit. -/
lemma Seat.exists_fit {i : f.I} {s : p.P} (e : Seat (f.env i s) (E i s))
    {u : Expr f w X} (hd : 0 ≤ δ) {v : ℝ} (hv : 0 ≤ v)
    {D : ℂ → StateLimit (E i s) (X.post p (f.n i))}
    (hol : WHolo D (closedBall 0 1))
    (near : ∀ θ : Phases, e.On δ (D (Phase.shrink (w.S (f.n i)) θ.tip))
      (Stable.pure (u.sample i s θ)))
    (calm : ∀ z, ‖z‖ ≤ Real.exp (-v) → dist (D z) (D 0) ≤ δ) :
    ∃ G, Fit u (7*δ) v i s G ∧ e.On (3*δ) (D 0) (G 0) := by
  have h (z : Circle) : ∃ y, Strip y (basePt _) u.width ∧ e.On δ (D z) y := by
    have hn := near (fun _ => (false, z))
    rw [Phases.tip_const, Phase.shrink_false] at hn
    exact ⟨_, (Stable.strip_pure ..).mpr (u.strip_sample ..), hn⟩
  obtain ⟨G, g, b, r⟩ := relay (StateLimit.isometry_pure (E i s)) (StateLimit.wMap_pure _)
    e.isometry e.wMap hd u.sealed.1 hol h
  replace r : ∀ z ∈ closedBall 0 1, e.On (3*δ) (D z) (G z) := r
  have r0 := r 0 (mem_closedBall_self zero_le_one)
  refine ⟨G, ⟨g, b, fun θ => ?_, fun z hz => ?_⟩, r0⟩
  · have hn := Phase.norm_shrink_le_one (w.S_pos (f.n i)).le θ.tip
    apply ((r _ (mem_closedBall_zero_iff.mpr hn)).right_le (near θ)).trans
    rw [dist_self]
    linarith only [hd]
  · have h1 := hz.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv))
    exact ((r _ (mem_closedBall_zero_iff.mpr h1)).right_le r0).trans
      ((add_le_add le_rfl (calm z hz)).trans_eq (by ring))

open ClosedPairs

variable {e : Seats f E} {H : ClosedPairs f w E}
variable {d d' : DiskFamily f E X} {u v : Expr f w (X.prod Y)}

private lemma findsFit (hd : 0 < δ) (nd : H.NiceDisk d)
    (h : Shadow e u δ ((stills w d).pack (.cold f E Y))) :
    ∀ᶠ c in atTop, ∀ᶠ i in f.V, ∀ s, ∃ G,
      Fit u (7*δ) (c * p.K (f.n i)) i s G ∧
      (e i s).On (3*δ) (d i s 0 ⊠ StateLimit.cold (E i s) (Y.post p (f.n i))) (G 0) := by
  obtain ⟨C, hC, still⟩ := nd.stable δ hd
  filter_upwards [eventually_ge_atTop C] with c hc
  filter_upwards [still, h] with i hi ki
  intro s
  have pos := p.K_pos (f.n i)
  refine (e i s).exists_fit hd.le (mul_nonneg (hC.le.trans hc) pos.le)
    ((nd.hol i s).map₂ (.const _ _) PreservesInterpolation.wMap_pack) (ki s) ?_
  intro z hz
  rw [dist_pack_right]
  refine hi s z (hz.trans (Real.exp_le_exp.mpr ?_))
  rw [neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_right hc pos.le)

private lemma tracks {r : f.I → p.P → ℝ} (reader : Reads u v r) (hd : 0 < δ) (h1 : 7*δ ≤ 1)
    (nd : H.NiceDisk d) (nd' : H.NiceDisk d')
    (h : Shadow e u δ ((stills w d).pack (.cold f E Y)))
    (h' : Shadow e v δ ((stills w d').pack (.cold f E Y))) :
    ∀ᶠ i in f.V, ∀ s,
      dist (dist (d i s 0) (d' i s 0)) (r i s) ≤ 14006 * δ := by
  obtain ⟨c, hc, k, l⟩ := ((eventually_ge_atTop 1).and
    ((findsFit hd nd h).and (findsFit hd nd' h'))).exists
  filter_upwards [k, l, reader _ _ (by positivity) h1 hc] with i ki li read s
  obtain ⟨G, g, near⟩ := ki s
  obtain ⟨F, n, near'⟩ := li s
  have cmp := near.compare near'
  rw [dist_pack_right] at cmp
  exact (dist_triangle _ _ _).trans ((add_le_add cmp (read s G F g n)).trans_eq (by ring))

theorem Readers.detect [HasInterchange] (reader : Readers f w)
    {hf : f.Focus} (b : (exprPairs e w hf).PairsDyadic) :
    ((exprPairs e w hf).closePairs b).Detect := by
  intro X d d' nd nd' ε hε
  let δ := min (ε/28013) (1/7)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have small : 7 * δ ≤ 1 := (le_div_iff₀' (by norm_num)).mp (min_le_right ..)
  obtain ⟨Y, size, u, v, h, h'⟩ :=
    PairClass.Pairs.shadow (e:=e) (w:=w) (hf:=hf) nd.admissiblePair nd'.admissiblePair hd
  obtain ⟨_, sync, read⟩ := reader _ size u v
  filter_upwards [tracks read hd small nd nd' h h', sync δ hd] with i est agree s t
  rw [←Real.dist_eq]
  exact (dist_triangle4 ..).trans <| (add_le_add (add_le_add (est s) (agree s t))
    ((dist_comm ..).trans_le (est t))).trans <| (show _ = 28013 * δ by ring).trans_le
      ((le_div_iff₀' (by norm_num)).mp (min_le_left ..))

end OAI.NumberTheory.Transcendence.Schanuel.Pairing
