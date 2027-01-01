/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Leakage/Interpolation.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.ShiftedLattice.Metric
public import Azurite.Theory.Schanuel.Schanuel.Circuit.Lattice
public import Azurite.Theory.Schanuel.Schanuel.Presentation.Phase
public import Azurite.Theory.Schanuel.Schanuel.Circuit.Center
public import Azurite.Theory.Schanuel.Schanuel.Presentation.ActionLaws
public import Azurite.Theory.Schanuel.Schanuel.Leakage.Averages

set_option linter.all false -- as in the upstream build

section

/-!
# Row scores painted diagonally

A panel turns scalar values (one per color) into row states. This
elementary case will power general state painting.

Each score list gives an admissible diagonal *up to overall
translation*. We bundle a door with a translation; its matrix includes
the temperature-exponential of the translation. This notation pays
off when matching matrices, including across tensor products.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage.ProjectionLaws

open Circuit Presentation ShiftedLattice Filter
open scoped Topology BigOperators Kronecker

universe u

variable {ι : Type} {w : ThermalScale ι}
variable {A B M N : ThermalReg w} {J K : Type}

open LatticeAction MatrixIso

/-- Temperature-exponential factor. -/
def fac (w : ThermalScale ι) (i : ι) (t : ℝ) : ℂ :=
  (Real.exp (t / w.temp i) : ℂ)

@[simp]
theorem fac_zero (i) : fac w i 0 = 1 := by simp [fac]

theorem fac_add (i) (s t : ℝ) : fac w i (s + t) = fac w i s * fac w i t := by
  rw [fac, add_div, Real.exp_add, Complex.ofReal_mul]
  rfl

theorem norm_fac (i) (s : ℝ) : ‖fac w i s‖ = Real.exp (s / w.temp i) := by
  simp [fac, -Complex.ofReal_exp]

/-- A shifted gate. -/
structure SG (A B : ThermalReg w) where
  d : A ⇝ B
  t : ℝ

namespace SG

variable {C : ThermalReg w}

def mat (g : SG A B) (i : ι) : Matrix (B i) (A i) ℂ :=
  fac w i g.t • g.d.mat i

def lift (d : A ⇝ B) : SG A B := ⟨d, 0⟩

def iden (A : ThermalReg w) : SG A A := lift idG

def add (g : SG A B) (t : ℝ) : SG A B := ⟨g.d, g.t + t⟩

def seq (g : SG A B) (h : SG B C) : SG A C :=
  ⟨g.d ⨟ h.d, g.t + h.t⟩

def par (g : SG M N) (h : SG A B) : SG (M ◇ A) (N ◇ B) :=
  ⟨g.d ⨷ h.d, g.t + h.t⟩

@[simp]
theorem mat_lift (d : A ⇝ B) (i) : (lift d).mat i = d.mat i := by simp [lift, mat]

@[simp]
theorem mat_iden (i) : (iden A).mat i = 1 := by simp [iden]

theorem mat_add (g : SG A B) (t : ℝ) (i) :
    (g.add t).mat i = fac w i t • g.mat i := by
  simp only [mat, add, smul_smul]
  rw [add_comm, fac_add]

theorem mat_seq (g : SG A B) (h : SG B C) (i) :
    (g.seq h).mat i = h.mat i * g.mat i := by
  simp only [mat, seq, MatrixIso.mat_seq, fac_add]
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]

theorem mat_par (g : SG M N) (h : SG A B) (i) :
    (g.par h).mat i = g.mat i ⊗ₖ h.mat i := by
  simp only [mat, par, MatrixIso.mat_par, fac_add]
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]

variable {X : ThermalReg w → Type u} [Wires X] [∀ A, Lattice (X A)] [∀ A, Book (X A)]

def act (g : SG A B) (x : X A) : X B :=
  shift (run g.d x) g.t

@[simp]
theorem act_lift (d : A ⇝ B) (x : X A) : (lift d).act x = run d x :=
  shift_zero _

@[simp]
theorem act_iden (x : X A) : (iden A).act x = x :=
  (act_lift _ _).trans (run_id _)

theorem act_add (g : SG A B) (t : ℝ) (x : X A) :
    (g.add t).act x = shift (g.act x) t :=
  (shift_shift _ _ _).symm

section
variable [LatticeAction X]

theorem act_seq (g : SG A B) (h : SG B C) (x : X A) :
    (g.seq h).act x = h.act (g.act x) := by
  simp only [act, seq, run_shift, shift_shift]
  rw [run_seq]

theorem act_par (g : SG M N) (h : SG A B) (x : X M) (y : X A) :
    (g.par h).act (x ⊠ y) = g.act x ⊠ h.act y := by
  simp only [act, par]
  rw [run_par, pack_shift, shift_pack, shift_shift]

end

variable [∀ A, MetricSpace (X A)] [Anchor X] [Gallery X]

/-- Tropical triangle-type inequality from a matrix difference identity. -/
theorem exchange (g h j k : SG A B)
    (he : ∀ᶠ i in w.U, g.mat i - h.mat i = j.mat i - k.mat i)
    (x : X A) :
    g.act x ≤ h.act x ⊔ j.act x ⊔ k.act x := by
  refine (shift_mono_left g.t (Gallery.span g.d h.d j.d k.d
    (h.t - g.t) (j.t - g.t) (k.t - g.t) ?_ x)).trans_eq ?_
  · filter_upwards [he] with i hi
    refine ⟨fac w i (h.t - g.t), fac w i (j.t - g.t), -fac w i (k.t - g.t),
      (norm_fac ..).le, (norm_fac ..).le, by rw [norm_neg, norm_fac], ?_⟩
    have pack (a : SG A B) :
        fac w i (a.t - g.t) • a.d.mat i = fac w i (-g.t) • a.mat i := by
      rw [mat, smul_smul, ← fac_add, add_comm, ← sub_eq_add_neg]
    rw [neg_smul, pack, pack, pack, ← smul_add, ← smul_neg, ← smul_add]
    have hh : h.mat i + j.mat i + -k.mat i = g.mat i := by
      rw [add_assoc, ← sub_eq_add_neg, ← hi]; abel
    rw [hh, ← pack, sub_self, fac_zero, one_smul]
  · simp only [shift_sup, shift_shift, sub_add_cancel, act]

private theorem act_le (g h : SG A B)
    (he : ∀ᶠ i in w.U, g.mat i = h.mat i) (x : X A) :
    g.act x ≤ h.act x :=
  (g.exchange h h h (he.mono fun i hi => by rw [hi]) x).trans (by simp)

theorem act_eq (g h : SG A B)
    (he : ∀ᶠ i in w.U, g.mat i = h.mat i) (x : X A) :
    g.act x = h.act x :=
  le_antisymm (g.act_le h he x) (h.act_le g (he.mono fun _ hi => hi.symm) x)

variable [Light (X B)]

private theorem below_of (g h : ℝ → SG A B) (a b : SG A B)
    (he : ∀ r, ∀ᶠ i in w.U, (g r).mat i - (h r).mat i =
      (a.add (-r)).mat i - (b.add (-r)).mat i)
    (x : X A) (y : X B)
    (hh : Below (fun r => (h r).act x) (fun _ => y)) :
    Below (fun r => (g r).act x) (fun _ => y) :=
  (Below.of_eventually (.of_forall fun r => by
    simpa only [act_add] using exchange _ _ _ _ (he r) x)).trans
    ((hh.join (.negligible (a.act x) y)).join (.negligible (b.act x) y))

/-- Exchange gates under a decaying matrix difference, preserving
an asymptotic comparison with a fixed state. -/
theorem below_iff (g h : ℝ → SG A B) (a b : SG A B)
    (he : ∀ r, ∀ᶠ i in w.U, (g r).mat i - (h r).mat i =
      (a.add (-r)).mat i - (b.add (-r)).mat i)
    (x : X A) (y : X B) :
    Below (fun r => (g r).act x) (fun _ => y) ↔
      Below (fun r => (h r).act x) (fun _ => y) :=
  ⟨below_of h g b a (fun r => (he r).mono fun _ hi => by rw [← neg_sub, hi, neg_sub]) x y,
   below_of g h a b he x y⟩

end SG

namespace Panel

variable [Finite J] [Finite K]
variable (p : Panel M J) (q : Panel N K)

/-- Shifted diagonal gate with given scores. -/
def keys (s : J → ℝ) : SG M M :=
  ⟨MatrixIso.dial M (p.admissible s), p.avg s⟩

theorem mat_keys (s : J → ℝ) (i) :
    (p.keys s).mat i =
      Matrix.diagonal (fun k => fac w i (s (p.color i k))) := by
  simp only [SG.mat, keys, MatrixIso.mat_dial, MatrixIso.expDiag]
  rw [← Matrix.diagonal_smul]
  refine congrArg Matrix.diagonal (funext fun k => ?_)
  change fac w i _ * fac w i _ = _
  rw [← fac_add, add_sub_cancel]

variable (X : ThermalReg w → Type u)
  [Wires X] [∀ A, Lattice (X A)] [∀ A, Book (X A)]
  [∀ A, MetricSpace (X A)] [Anchor X]

/-- Row state from one real value per color. -/
def row (s : J → ℝ) : X M :=
  (p.keys s).act (basePt M)

theorem vol_row [LatticeAction X] (s : J → ℝ) :
    vol (p.row X s) = vol (basePt M : X M) + p.avg s := by
  rw [row, SG.act, vol_shift, vol_run]
  rfl

variable [Gallery X]

theorem row_shift (s : J → ℝ) (r : ℝ) :
    p.row X (fun j => s j + r) = shift (p.row X s) r := by
  rw [row, row, ← SG.act_add]
  apply SG.act_eq
  refine .of_forall fun i => ?_
  rw [SG.mat_add, mat_keys, mat_keys, ← Matrix.diagonal_smul]
  exact congrArg Matrix.diagonal (funext fun k => by rw [add_comm, fac_add]; rfl)

theorem row_zero :
    p.row X (fun _ => 0) = basePt M := by
  rw [row]
  refine (SG.act_eq _ (SG.iden M) (.of_forall fun i => ?_) _).trans (SG.act_iden _)
  simp [mat_keys]

theorem row_const (r : ℝ) :
    p.row X (fun _ => r) = shift (basePt M) r := by
  simpa only [zero_add, row_zero] using p.row_shift X (fun _ => 0) r

variable [LatticeAction X]

theorem row_le (p' : Panel M K) {s : J → ℝ} {t : K → ℝ}
    (h : ∀ i k, s (p.color i k) ≤ t (p'.color i k)) :
    p.row X s ≤ p'.row X t :=
  ((phaseInvariant_base X M).matching Gallery.span).mono
    (p.admissible s) (p'.admissible t) (p.avg s) (p'.avg t)
    (fun i k => by simpa using h i k)

theorem row_mono {s t : J → ℝ} (h : ∀ j, s j ≤ t j) :
    p.row X s ≤ p.row X t :=
  p.row_le X p (fun _ _ => h _)

theorem row_sup (s t : J → ℝ) :
    p.row X (s ⊔ t) = p.row X s ⊔ p.row X t :=
  ((phaseInvariant_base X M).matching Gallery.span).join
    (p.admissible (s ⊔ t)) (p.admissible s) (p.admissible t)
    (p.avg (s ⊔ t)) (p.avg s) (p.avg t) (by simp)

theorem row_pack (s : J → ℝ) (t : K → ℝ) :
    p.row X s ⊠ q.row X t =
      (p.prod q).row X (fun j => s j.1 + t j.2) := by
  rw [row, row, ← SG.act_par, row, Anchor.base_pair]
  apply SG.act_eq
  refine .of_forall fun i => ?_
  rw [SG.mat_par, mat_keys, mat_keys, Matrix.diagonal_kronecker_diagonal, mat_keys]
  exact congrArg Matrix.diagonal (funext fun k => (fac_add ..).symm)

theorem run_perm_row (s : J → ℝ) (e : ∀ i, M i ≃ N i) :
    run (MatrixIso.perm e) (p.row X s) = (p.reindex e).row X s := by
  rw [← SG.act_lift, row, ← SG.act_seq, row,
      ← run_perm_base (A := M) X e, ← SG.act_lift, ← SG.act_seq]
  apply SG.act_eq
  refine .of_forall fun i => ?_
  rw [SG.mat_seq, SG.mat_seq, SG.mat_lift, mat_perm, mat_keys, mat_keys]
  ext k l
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Equiv.pmat_apply]
  split_ifs with h
  · rw [one_mul, mul_one, ← h]; rfl
  · rw [zero_mul, mul_zero]

/-- Shifted copies of the base point on the individual colors correspond
to the row state on the whole register. -/
private def RowRelation (x : J → X M) (y : X M) : Prop :=
  ∃ s : J → ℝ, x = (fun j => shift (basePt M) (s j)) ∧ y = p.row X s

private theorem meterRow : p.Meter 0 (p.RowRelation X) where
  sup := by
    rintro _ _ _ _ ⟨s, rfl, rfl⟩ ⟨t, rfl, rfl⟩
    refine ⟨s ⊔ t, funext fun j => ?_, (p.row_sup X s t).symm⟩
    exact ((shift_mono_right _).map_sup (s j) (t j)).symm
  slide := by
    rintro _ _ ⟨s, rfl, rfl⟩ t
    exact ⟨_, funext fun _ => shift_shift .., (p.row_shift X s t).symm⟩
  cost := by
    rintro _ _ ⟨s, rfl, rfl⟩
    simp only [vol_row, vol_shift, avg_add, avg_const, zero_add]

variable [∀ A, Priced (X A)]

theorem row_dist_sq (s t : J → ℝ) :
    dist (p.row X s) (p.row X t) ^ 2 = p.avg (fun j => (s j - t j) ^ 2) := by
  simpa only [dist_shift_left, Real.dist_eq, sq_abs] using
    (p.meterRow X).dist_sq ⟨s, rfl, rfl⟩ ⟨t, rfl, rfl⟩

variable [∀ A, CAT.Space (X A)] [IsometricGates X]

private theorem dss {Y : Type*} [Lattice Y] [Book Y] [MetricSpace Y] [Priced Y]
    (x y : Y) (a b : ℝ) :
    dist (shift x a) (shift y b) ^ 2 =
      dist x y ^ 2 + (a - b)^2 + 2 * (vol x - vol y) * (a - b) := by
  rw [← dist_shift _ _ (-b), shift_neg_cancel, shift_shift,
    dist_shift_sq, ← sub_eq_add_neg]
  ring

/-- Packing row-states with another wire. Centered rows are
balanced, so the only interference is via volume. -/
theorem row_pack_dist_sq (s t : J → ℝ) (x y : X A) :
    dist (p.row X s ⊠ x) (p.row X t ⊠ y) ^ 2 =
      p.avg (fun j => dist (shift x (s j)) (shift y (t j)) ^ 2) := by
  let z (r) : X M := run (p.keys r).d (basePt M)
  have row (r) : p.row X r = shift (z r) (p.avg r) := rfl
  have bal (r) : Balanced (basePt M) (z r) := Anchor.run_balanced _
  simp only [dss, p.avg_add, p.avg_mul, p.avg_sub, p.avg_const]
  have hv : vol (z s) = vol (z t) := by simp only [z, vol_run]
  rw [← p.row_dist_sq X s t, row, row, dss, hv, sub_self, mul_zero, zero_mul, add_zero]
  rw [shift_pack, ← pack_shift, shift_pack, ← pack_shift,
      ((bal s).symm.trans (bal t)).sq_pack_left, dss]
  ring

end Panel
end OAI.NumberTheory.Transcendence.Schanuel.Leakage.ProjectionLaws
end

end

/-!
# Painting by order sandwiches

A finite index type `J` labels colors, assigned to rows of mode `M`
by a panel. A tuple `x` of states on `A`, one per color, combines
into one state on the composite register.

This works by abstract laws on gallery/market systems; we start
with the palette of *scalar* scorings (`Panel.row`). Use tones,
states on `M` washed with a discouraging (or encouraging) score
everywhere *except* one color. For each color `j`, the painting
must lie between the `j`-tones of either sign packed with `x j`,
in asymptotic order as the washing grows extreme.

For the construction here:

* If all `x j` are pairwise in a bounded strip, it's easy to
  sandwich: between finitely many lower and upper bounds satisfying
  all pairwise inequalities just use sup.
* We compute the volume of any asymptotic solution. For this,
  `row_pack_dist_sq` gives a family of tests on the bounds via
  squared-distance differences. Moving up by one on color `j`
  measures the volume contribution there precisely (thanks to
  the ShiftedLattice metric/order compatibility). Sum up.
* Thus the relation meters correctly; it prices squared distance.
  This lets us complete by metric density.

See `Panel.RowInterpolation`, `RowInterpolation.cost`, `Panel.blend`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage.ProjectionLaws

open Circuit Presentation ShiftedLattice Filter
open scoped Topology BigOperators Kronecker

universe u

variable {ι : Type} {w : ThermalScale ι}
variable {A B M N : ThermalReg w} {J K : Type}

namespace Panel

open LatticeAction MatrixIso

open Classical in
/-- Score zero on one color, and a common score elsewhere. -/
def off (j : J) (r : ℝ) : J → ℝ :=
  fun k => if k = j then 0 else r

variable [Finite J] [Finite K]
variable (p : Panel M J) (q : Panel N K)
variable (X : ThermalReg w → Type u)
  [Wires X] [∀ A, Lattice (X A)] [∀ A, Book (X A)]
  [∀ A, MetricSpace (X A)] [Anchor X]

def tone (j : J) (r : ℝ) : X M :=
  p.row X (off j r)

variable {X}

/-- The painting relation. -/
structure RowInterpolation (x : J → X A) (z : X (M ◇ A)) : Prop where
  low (j : J) : Below (fun r => p.tone X j (-r) ⊠ x j) (fun _ => z)
  high (j : J) : Below (fun _ => z) (fun r => p.tone X j r ⊠ x j)

variable {x x' : J → X A} {z z' : X (M ◇ A)}

section
variable {p} [LatticeAction X]

theorem RowInterpolation.sup (hx : p.RowInterpolation x z) (hx' : p.RowInterpolation x' z') :
    p.RowInterpolation (x ⊔ x') (z ⊔ z') where
  low j := by
    simpa only [Pi.sup_apply, pack_sup] using (hx.low j).sup (hx'.low j)
  high j := by
    simpa only [Pi.sup_apply, pack_sup] using (hx.high j).sup (hx'.high j)

theorem RowInterpolation.slide (hx : p.RowInterpolation x z) (t : ℝ) :
    p.RowInterpolation (fun j => shift (x j) t) (shift z t) where
  low j := by simpa only [pack_shift] using (hx.low j).slide t
  high j := by simpa only [pack_shift] using (hx.high j).slide t

end

section

variable (X)
variable [Gallery X] [LatticeAction X]

theorem tone_mono (j : J) : Monotone (p.tone X j) :=
  fun _ _ h => p.row_mono X fun _ => by unfold off; split <;> simp [h]

omit [LatticeAction X] in
theorem tone_zero (j : J) : p.tone X j 0 = basePt M := by
  rw [tone, show off j 0 = fun _ => 0 from funext fun _ => by simp [off], row_zero]

variable {X}

theorem paint_sandwich {t : ℝ}
    (lo : ∀ j, p.tone X j (-t) ⊠ x j ≤ z)
    (hi : ∀ j, z ≤ p.tone X j t ⊠ x j) :
    p.RowInterpolation x z where
  low j := .of_eventually ((eventually_ge_atTop t).mono fun _ h =>
    (le_pack (p.tone_mono X j (neg_le_neg h)) le_rfl).trans (lo j))
  high j := .of_eventually ((eventually_ge_atTop t).mono fun _ h =>
    (hi j).trans (le_pack (p.tone_mono X j h) le_rfl))

theorem paint_const (a : X A) :
    p.RowInterpolation (fun _ => a) (basePt M ⊠ a) := by
  apply p.paint_sandwich (t := 0) <;> simp [tone_zero]

/-- Exact bounded-strip construction: take the join using the
lower tones. -/
theorem paint_of_join {t : ℝ} (ht : 0 ≤ t) (hs : ∀ j k, Strip (x j) (x k) t)
    (lo : ∀ j, p.tone X j (-t) ⊠ x j ≤ z)
    (least : ∀ y, (∀ j, p.tone X j (-t) ⊠ x j ≤ y) → z ≤ y) :
    p.RowInterpolation x z := by
  refine p.paint_sandwich lo (fun k => least _ fun j => ?_)
  by_cases hj : j = k
  · subst j
    exact le_pack (p.tone_mono X k (by linarith)) le_rfl
  · calc
      _ ≤ p.tone X j (-t) ⊠ shift (x k) t :=
        le_pack le_rfl (hs j k).1
      _ = shift (p.tone X j (-t)) t ⊠ x k := by rw [pack_shift, shift_pack]
      _ ≤ _ := le_pack (by
        unfold tone
        rw [← p.row_shift]
        apply p.row_mono
        intro i
        by_cases h : i = j
        · simp [off, h, hj]
        · simp only [off, ite_eq_right h, neg_add_cancel]
          split
          · exact le_rfl
          · exact ht) le_rfl

private theorem reach (t : ℝ) (ht : 0 ≤ t) (hs : ∀ j k, Strip (x j) (x k) t) :
    ∃ z, p.RowInterpolation x z := by
  let := p.nonempty
  let := Fintype.ofFinite J
  exact ⟨Finset.univ.sup' Finset.univ_nonempty (fun j => p.tone X j (-t) ⊠ x j),
    p.paint_of_join ht hs
      (fun j => Finset.le_sup' (fun j => p.tone X j (-t) ⊠ x j) (Finset.mem_univ j))
      (fun _ h => Finset.sup'_le _ _ (fun j _ => h j))⟩

end

private theorem close [∀ A, Priced (X A)] [IsometricGates X]
    {y : ℕ → J → X A} {u : ℕ → X (M ◇ A)}
    (hy : ∀ j, Tendsto (y · j) atTop (𝓝 (x j)))
    (hu : Tendsto u atTop (𝓝 z)) (h : ∀ n, p.RowInterpolation (y n) (u n)) :
    p.RowInterpolation x z := by
  have ay (j) : Tendsto (fun n => dist (x j) (y n j)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.dist (hy j) (a := x j)
  have bu : Tendsto (fun n => dist z (u n)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.dist hu (a := z)
  exact ⟨fun j => .close (fun n => (h n).low j) (ay j) bu
    (fun _ _ => dist_pack_left ..) (fun _ _ => rfl),
    fun j => .close (fun n => (h n).high j) bu (ay j)
    (fun _ _ => rfl) (fun _ _ => dist_pack_left ..)⟩

section

variable {p}
variable [Gallery X] [LatticeAction X]
variable [∀ A, Priced (X A)] [∀ A, CAT.Space (X A)] [IsometricGates X]

/-- Compare an actual single-color increment against the
reference increment in an average. -/
private theorem RowInterpolation.step (h : p.RowInterpolation x z) (b : X A)
    {s t : J → ℝ} (hl : ∀ k, s k ≤ t k) (hu : ∀ k, t k ≤ s k + 1)
    (j : J) (hlocal : ∀ k, k ≠ j → s k = t k) :
    dist (p.row X s ⊠ b) z ^ 2 - dist (p.row X t ⊠ b) z ^ 2 =
      p.avg (fun k => dist (shift b (s k)) (x k) ^ 2) -
        p.avg (fun k => dist (shift b (t k)) (x k) ^ 2) := by
  apply Below.test_eq (p := fun r => p.tone X j r ⊠ x j) _ _ _ (h.low j) (h.high j)
  · exact le_pack (p.row_mono X hl) le_rfl
  · rw [← shift_pack, ← p.row_shift]
    exact le_pack (p.row_mono X hu) le_rfl
  · intro r
    rw [tone, p.row_pack_dist_sq, p.row_pack_dist_sq, ← p.avg_sub, ← p.avg_sub]
    apply congrArg p.avg
    funext k
    by_cases hk : k = j
    · subst k
      simp [off]
    · rw [hlocal k hk, sub_self, sub_self]

private theorem telescope (D : (J → ℝ) → ℝ)
    (step : ∀ s t, (∀ k, s k ≤ t k) → (∀ k, t k ≤ s k + 1) →
      ∀ j, (∀ k, k ≠ j → s k = t k) → D s = D t) :
    D (fun _ => 0) = D (fun _ => 1) := by
  classical
  let mark (S : Finset J) (k : J) : ℝ := if k ∈ S then 1 else 0
  have same (S : Finset J) : D (mark ∅) = D (mark S) := by
    induction S using Finset.induction_on with
    | empty => rfl
    | @insert j S _ ih =>
      refine ih.trans (step _ _ (fun k => ?_) (fun k => ?_) j fun k hk => ?_)
      · by_cases h : k ∈ S
        · simp [mark, h]
        · simp [mark, h]; split <;> norm_num
      · unfold mark
        split_ifs <;> norm_num
      · simp [mark, hk]
  let := Fintype.ofFinite J
  simpa [mark] using same Finset.univ

theorem RowInterpolation.cost (h : p.RowInterpolation x z) :
    vol z = vol (basePt M : X M) + p.avg (fun j => vol (x j)) := by
  let b : X A := basePt A
  have move := telescope
    (fun s => dist (p.row X s ⊠ b) z ^ 2 -
      p.avg (fun j => dist (shift b (s j)) (x j) ^ 2))
    (fun _ _ hl hu j hlocal =>
      sub_eq_sub_iff_sub_eq_sub.mp (h.step b hl hu j hlocal))
  rw [row_zero, row_const, shift_pack, dist_shift_sq, vol_pack] at move
  simp only [shift_zero, dist_shift_sq, avg_add, avg_mul, avg_sub, avg_const] at move
  linarith only [move]

variable (p X)

theorem measuredTree :
    p.Meter (vol (basePt M : X M)) (p.RowInterpolation (X := X) (A := A)) :=
  ⟨RowInterpolation.sup, RowInterpolation.slide, RowInterpolation.cost⟩

variable {p X}

/-- Upper-bound characterization. -/
theorem RowInterpolation.le_iff (h : p.RowInterpolation x z) :
    z ≤ z' ↔ ∀ j, Below (fun r => p.tone X j (-r) ⊠ x j) (fun _ => z') := by
  refine ⟨fun hz j => (h.low j).trans (.of_eventually (.of_forall fun _ => hz)), fun hz => ?_⟩
  have hd : p.RowInterpolation x (z ⊓ z') := {
    low j := (h.low j).meet (hz j)
    high j := (Below.of_eventually (.of_forall fun _ => inf_le_left)).trans (h.high j)
  }
  exact ((p.measuredTree X).unique h hd).trans_le inf_le_right

variable (p)
variable [∀ A, CompleteSpace (X A)]

theorem exists_paint (x : J → X A) : ∃ z, p.RowInterpolation x z :=
  (p.measuredTree X).fill (fun _ => p.reach) (p.close)

/-- Blend a tuple using the panel. -/
def blend (x : J → X A) : X (M ◇ A) :=
  (p.exists_paint x).choose

theorem paint_blend (x : J → X A) : p.RowInterpolation x (p.blend x) :=
  (p.exists_paint x).choose_spec

theorem RowInterpolation.eq {p : Panel M J} (h : p.RowInterpolation x z) : z = p.blend x :=
  (p.measuredTree X).unique h (p.paint_blend x)

theorem blend_dist_sq (x y : J → X A) :
    dist (p.blend x) (p.blend y) ^ 2 = p.avg (fun j => dist (x j) (y j) ^ 2) :=
  (p.measuredTree X).dist_sq (p.paint_blend x) (p.paint_blend y)

theorem blend_const (a : X A) :
    p.blend (fun _ => a) = basePt M ⊠ a :=
  (p.paint_const a).eq.symm

end

/-! ## Packing, permutations and color refinement -/

variable [Gallery X] [LatticeAction X]

section

variable {p}

omit [Gallery X] in
private theorem RowInterpolation.pack (h : p.RowInterpolation x z) (b : X B) :
    p.RowInterpolation (fun j => x j ⊠ b) (run assocG (z ⊠ b)) where
  low j := by
    simpa only [run_assoc (X := X)] using ((h.low j).pack_right (fun _ => b)).run_gate assocG
  high j := by
    simpa only [run_assoc (X := X)] using ((h.high j).pack_right (fun _ => b)).run_gate assocG

private theorem RowInterpolation.perm (h : p.RowInterpolation x z) (e : ∀ i, M i ≃ N i) :
    (p.reindex e).RowInterpolation x (run (MatrixIso.perm e ⨷ idG) z) where
  low j := by
    simpa only [run_par (X := X), tone, run_perm_row, run_id (X := X)] using
      (h.low j).run_gate ((MatrixIso.perm e : M ⇝ N) ⨷ idG)
  high j := by
    simpa only [run_par (X := X), tone, run_perm_row, run_id (X := X)] using
      (h.high j).run_gate ((MatrixIso.perm e : M ⇝ N) ⨷ idG)

private theorem RowInterpolation.comp {f : J → K} {y : K → X A}
    (h : (p.comp f).RowInterpolation y z) :
    p.RowInterpolation (fun j => y (f j)) z where
  low j := by
    refine (Below.of_eventually ?_).trans (h.low (f j))
    filter_upwards [eventually_ge_atTop 0] with r hr
    refine le_pack (p.row_le X _ (fun i k => ?_)) le_rfl
    by_cases e : p.color i k = j
    · simp [off, Panel.comp, e]
    · simp only [off, ite_eq_right e]
      split <;> linarith
  high j := by
    refine (h.high (f j)).trans (.of_eventually ?_)
    filter_upwards [eventually_ge_atTop 0] with r hr
    refine le_pack (row_le _ X p (fun i k => ?_)) le_rfl
    by_cases e : p.color i k = j
    · simp [off, Panel.comp, e]
    · simp only [off, ite_eq_right e]
      split <;> linarith

variable (p X)

omit [Finite J] [Finite K] in
/-- Product-washing comparison on scores. -/
private theorem off_prod (j : J × K) {r : ℝ} (hr : 0 ≤ r) (k : J × K) :
    off j (-r) k ≤ off j.1 (-(r/2)) k.1 + off j.2 (-(r/2)) k.2 ∧
      off j.1 (r/2) k.1 + off j.2 (r/2) k.2 ≤ off j r k := by
  by_cases e : k = j
  · simp [off, e]
  · simp only [off, ite_eq_right e]
    split_ifs <;> constructor <;> linarith

private theorem cheap_prod (j : J × K) {r : ℝ} (hr : 0 ≤ r) :
    (p.prod q).tone X j (-r) ≤ p.tone X j.1 (-(r/2)) ⊠ q.tone X j.2 (-(r/2)) := by
  unfold tone
  rw [row_pack]
  exact row_mono _ _ (fun k => (off_prod j hr k).1)

private theorem pricey_prod (j : J × K) {r : ℝ} (hr : 0 ≤ r) :
    p.tone X j.1 (r/2) ⊠ q.tone X j.2 (r/2) ≤ (p.prod q).tone X j r := by
  unfold tone
  rw [row_pack]
  exact row_mono _ _ (fun k => (off_prod j hr k).2)

private theorem half : Tendsto (fun r : ℝ => r / 2) atTop atTop :=
  tendsto_id.atTop_div_const (by norm_num)

variable {p q X}

private theorem RowInterpolation.prod {u : J → K → X A} {v : J → X (N ◇ A)}
    {y : X ((M ◇ N) ◇ A)}
    (hp : p.RowInterpolation v (run assocG y)) (hq : ∀ j, q.RowInterpolation (u j) (v j)) :
    (p.prod q).RowInterpolation (fun j => u j.1 j.2) y where
  low j := by
    rw [← below_run assocG]
    refine Below.trans ?_ ((hp.low j.1).comp half)
    refine (Below.of_eventually ?_).trans
      ((((hq j.1).low j.2).comp half).pack_left (fun r => p.tone X j.1 (-(r/2))))
    filter_upwards [eventually_ge_atTop 0] with r hr
    rw [← run_assoc, le_run]
    exact le_pack (p.cheap_prod q X j hr) le_rfl
  high j := by
    rw [← below_run assocG]
    refine ((hp.high j.1).comp half).trans ?_
    refine ((((hq j.1).high j.2).comp half).pack_left (fun r => p.tone X j.1 (r/2))).trans
      (.of_eventually ?_)
    filter_upwards [eventually_ge_atTop 0] with r hr
    rw [← run_assoc, le_run]
    exact le_pack (p.pricey_prod q X j hr) le_rfl

end

variable [∀ A, Priced (X A)] [∀ A, CAT.Space (X A)] [IsometricGates X]
variable [∀ A, CompleteSpace (X A)]

theorem blend_pack (x : J → X A) (b : X B) :
    p.blend (fun j => x j ⊠ b) = run assocG (p.blend x ⊠ b) :=
  ((p.paint_blend x).pack b).eq.symm

theorem run_perm_blend (x : J → X A) (e : ∀ i, M i ≃ N i) :
    run (MatrixIso.perm e ⨷ idG) (p.blend x) = (p.reindex e).blend x :=
  ((p.paint_blend x).perm e).eq

theorem blend_comp (f : J → K) (y : K → X A) :
    p.blend (fun j => y (f j)) = (p.comp f).blend y :=
  ((p.comp f).paint_blend y).comp.eq.symm

theorem blend_blend (x : J → K → X A) :
    p.blend (fun j => q.blend (x j)) =
      run assocG ((p.prod q).blend (fun j => x j.1 j.2)) := by
  apply run_injective (invG assocG)
  rw [run_inv]
  exact (RowInterpolation.prod (by rw [run_inv']; exact p.paint_blend _) fun j => q.paint_blend (x j)).eq

/-! ## Controlled gates -/

/-- A gate assembled from one shifted gate per color acts on
blendings accordingly.

Use the upper-bound characterization, a conjunction over colors.
Test on the low tone for a given color. In the resulting asymptotic
comparison, changing matrix columns off that color is harmless:
the tone attenuates the difference. -/
theorem run_blend (x : J → X A)
    (g : (M ◇ A) ⇝ (M ◇ B)) (f : J → SG A B)
    (he : ∀ᶠ i in w.U, ∀ u v, g.mat i u v =
      ((1 : Matrix (M i) (M i) ℂ) ⊗ₖ (f (p.color i v.1)).mat i) u v) :
    run g (p.blend x) = p.blend (fun j => (f j).act (x j)) := by
  apply eq_of_forall_ge_iff
  intro y
  have left :
      run g (p.blend x) ≤ y ↔
        ∀ j, Below (fun r => run g (p.tone X j (-r) ⊠ x j)) (fun _ => y) := by
    rw [← le_run (invG g), run_inv, (p.paint_blend x).le_iff]
    apply forall_congr'
    intro j
    rw [← below_run g]
    simp only [run_inv' (X := X)]
  rw [left, (p.paint_blend _).le_iff]
  apply forall_congr'
  intro j

  let L := SG.lift g
  let R := (SG.iden M).par (f j)
  let wash r := (p.keys (off j (-r))).par (SG.iden A)
  have diff (r) :
      ∀ᶠ i in w.U, ((wash r).seq L).mat i - ((wash r).seq R).mat i =
        (L.add (-r)).mat i - (R.add (-r)).mat i := by
    filter_upwards [he] with i hi
    have wash_mat : (wash r).mat i =
        Matrix.diagonal (fun k => fac w i (off j (-r) (p.color i k.1))) := by
      dsimp only [wash]
      rw [SG.mat_par, mat_keys, SG.mat_iden, ← Matrix.diagonal_one,
        Matrix.diagonal_kronecker_diagonal]
      simp
    rw [SG.mat_seq, SG.mat_seq, ← Matrix.sub_mul,
      SG.mat_add, SG.mat_add, ← smul_sub, wash_mat]
    ext u v
    rw [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    by_cases h : p.color i v.1 = j
    · rw [Matrix.sub_apply]
      dsimp only [L, R]
      rw [SG.mat_lift, hi u v, h, SG.mat_par, SG.mat_iden, sub_self, zero_mul, mul_zero]
    · rw [off, ite_eq_right h, mul_comm]
  simpa only [L, R, wash, SG.act_seq, SG.act_par, SG.act_lift, SG.act_iden, tone, row] using
    SG.below_iff _ _ _ _ diff (basePt M ⊠ x j) y

theorem dist_blend_dial (x : J → X A) (s : J → ℝ) (g : M ⇝ M)
    (he : ∀ᶠ i in w.U, g.mat i =
      Matrix.diagonal (fun k => fac w i (s (p.color i k)))) :
    dist (p.blend x) (run (g ⨷ idG) (p.blend x)) ^ 2 =
      p.avg (fun j => s j ^ 2) := by
  rw [dist_comm, p.run_blend x (g ⨷ (idG : A ⇝ A))
    (fun j => (SG.iden _).add (s j)), blend_dist_sq]
  · simp only [SG.act_add, SG.act_iden, dist_shift_self, sq_abs]
  apply he.mono
  intro i hi u v
  rw [mat_par, hi, mat_idG, SG.mat_add, SG.mat_iden,
    Matrix.kronecker_apply, Matrix.kronecker_apply,
    Matrix.diagonal_apply, Matrix.one_apply (n := M i)]
  split
  · rename_i h
    rw [one_mul, Matrix.smul_apply, smul_eq_mul, h]
  · rw [zero_mul, zero_mul]

end Panel

end OAI.NumberTheory.Transcendence.Schanuel.Leakage.ProjectionLaws
