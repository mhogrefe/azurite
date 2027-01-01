/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/EllipticTwist/Blocks.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.CAT.Interpolation
public import Mathlib.Topology.MetricSpace.Gluing
public import Azurite.Theory.Schanuel.Schanuel.EllipticTwist.Comparison
public import Azurite.Theory.Schanuel.Schanuel.EllipticTwist.Approximation
public import Azurite.Theory.Schanuel.Schanuel.ComplexGL.Fourier
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Azurite.Theory.Schanuel.Schanuel.MatrixAction.Spectrum
public import Azurite.Theory.Schanuel.Schanuel.MatrixAction.LocalBound
import Azurite.Theory.Schanuel.Schanuel.StateSpace.Reading
public import Azurite.Theory.Schanuel.Schanuel.CAT.Glue

set_option linter.all false -- as in the upstream build

section

/-! # Fourier comparison of phases and translations

Choose frequencies for the meromorphic gate given by symplectic
pairing with the dyadic screen (plus constant for nondegeneracy).
Up to cheap factors acting purely on the extra bit, and after Fourier
rotation, the knot phases for lattice exits are translations of the screen.
Mask identifies those translations exactly with classical reading
knots via a Link, also the resulting portraits.

Use classical StateSpace space and final quantum Room space (screen
plus one bit); glue along the mask Link (embedded via padding and
Fourier). Thus D is inter-space distance to the theta point;
it has W comparison by center coherence of this gluing. Its
cost to a portrait equals precisely the quantum-picture cost,
estimated by the quantum knot lemma (`Lens.quantum`).

Uses the reading law for second factor. Assumes availability of a
Lens for playing block gates in matrix actions. -/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist

open UpperHalfPlane Filter
open scoped Topology

namespace Reflection
open scoped Matrix MatrixGroups

/-! ## Knots after modular motion are characters -/

variable {n : ℕ}

def raw (q : Screen n) : Row := fun i => Bits.frac (q i)

/-- Tiny shift for nondegeneracy at half points. -/
def offset (n : ℕ) : Row := fun i => if i = 0 then 1 / (3 * 2^n) else 0

def freq (q : Screen n) : Row := raw q + offset n

lemma clearFreq (q : Screen n) :
    (3 * 2^n : ℕ) • (freq q + freq q) = inc ![6 * (q 0).val + 2, 6 * (q 1).val] := by
  ext i
  fin_cases i <;> simp [inc, freq, offset, raw, Bits.frac, nsmul_eq_mul] <;> field_simp <;> ring

lemma legal (q : Screen n) : Valid (freq q) := by
  intro m e
  have h := clearFreq q
  rw [e, ← inc_nsmul] at h
  have h' := congrFun h 0
  simp only [inc, Int.cast_inj, Matrix.cons_val_zero,
    Pi.smul_apply, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at h'
  rw [mul_assoc] at h'
  omega

def wedge (i : Screen n × Fin 2) (b : Screen n) : Bits n :=
  let w := i.1 0 * b 1 - i.1 1 * b 0
  if i.2 = 0 then -w else w

def χ (i : Screen n × Fin 2) (b : Screen n) : ℂ :=
  ZMod.stdAddChar (wedge i b)

lemma χ_zero (i : Screen n × Fin 2) : χ i 0 = 1 := by simp [χ,wedge]

lemma χ_add (i : Screen n × Fin 2) (a b : Screen n) :
    χ i (a + b) = χ i a * χ i b := by
  have w : wedge i (a+b) = wedge i a + wedge i b := by
    simp only [wedge,Pi.add_apply]
    split <;> ring
  rw [χ,w]
  exact ZMod.stdAddChar.map_add_eq_mul _ _

lemma χ_sep (u : Fin 2) (q r : Screen n)
    (h : ∀ b, χ (q,u) b = χ (r,u) b) : q = r := by
  have h' (b) := ZMod.injective_stdAddChar (h b)
  have c := h' ![0,1]
  have d := h' ![1,0]
  ext i
  by_cases e : u = 0 <;> simp [wedge,e] at c d <;> fin_cases i <;> assumption

lemma phase_move (γ : SL(2, ℤ)) (m) (v) :
    phase m (move γ v) = phase (shift γ⁻¹ m) v := by
  unfold phase
  congr 2
  simp [move, shift, Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.adjugate_fin_two]
  ring

lemma phased_move (γ : SL(2, ℤ)) (m) (v) :
    phased m (move γ v) = phased (shift γ⁻¹ m) v := by
  unfold phased
  rw [← move_neg, phase_move, phase_move]

lemma χ_phase (m) (q : Screen n) :
    phased m (raw q) =
      Matrix.diagonal (fun i => χ (q,i) (-(digit n m))) := by
  let z : ℤ := (q 0).val * m 1 - (q 1).val * m 0
  have w : wedge (q,0) (-(digit n m)) = z := by
    simp [wedge, digit, z]
    ring
  have w' : wedge (q,1) (-(digit n m)) = ((-z : ℤ) : Bits n) := by
    simp [wedge, digit, z]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phased,χ,w,w', -Int.cast_neg, ZMod.stdAddChar_coe]
  all_goals
    rw [phase]
    congr 1
    simp [raw,Bits.frac,z,-ZMod.natCast_val]
    ring

/-! ## Playing -/

open CAT Circuit ComplexGL Metric
variable {X Q : Type}

open scoped Classical in
def prism (a : Block) : ComplexGL (Fin 2) :=
  if h : a.det = 1 then Matrix.SpecialLinearGroup.toGL ⟨a,h⟩ else 1

lemma prism_val {a} (h : a.det = 1) : (prism a).val = a := by rw [prism,dite_eq_left h]; rfl

lemma prism_inv {a} (h : a.det = 1) : (prism a)⁻¹.val = a.adjugate := by
  rw [prism,dite_eq_left h]; rfl

def panel [Fintype Q] [DecidableEq Q] (a : Controls X Q) : X → ComplexGL (Q × Fin 2) :=
  fun i => block (fun q => prism (a i q))

variable {A : StateSpace} {k C₀ : ℝ} (T : MatrixAction A k C₀)

section
variable [Fintype Q] [DecidableEq Q]

lemma panel_one : panel (1 : Controls X Q) = 1 := by
  funext x
  have p : prism 1 = 1 := Units.ext (prism_val (Matrix.det_one))
  rw [panel, show (fun q => prism ((1 : Controls X Q) x q)) = 1 from funext (fun _ => p),
    map_one]
  rfl

variable [Alphabet X] [Alphabet Q]

def play (a : Controls X Q) : T.Room X (Q × Fin 2) :=
  T.turn (panel a) (T.screen _ (A.anchor X 0) 1)

lemma play_one : play T (1 : Controls X Q) = T.screen _ (A.anchor X 0) 1 := by
  rw [play,panel_one,T.turn_one]
end

/-! ## Fourier -/

def tones (n : ℕ) (γ : SL(2, ℤ)) (q : Screen n) : Row :=
  move γ (freq q) - move γ (offset n)

def code (n : ℕ) (γ : SL(2, ℤ)) (j : X → IntRow) : X → Screen n :=
  fun i => -digit n (shift γ⁻¹ (j i))

lemma χ_panel (n : ℕ) (γ : SL(2, ℤ)) (j : X → IntRow) (i : X) :
    (panel (knot (tones n γ) j) i).val =
      Matrix.diagonal (fun a => χ a (code n γ j i)) := by
  have e (q : Screen n) :
      phased (j i) (tones n γ q) =
        Matrix.diagonal (fun u => χ (q,u) (code n γ j i)) := by
    rw [tones, freq, move_add, add_sub_cancel_right, phased_move, χ_phase]
    rfl
  ext ⟨q,u⟩ ⟨r,v⟩
  rw [panel, block_apply, prism_val (knot_valid _ _ i _), knot, e]
  simp [Matrix.diagonal_apply,ite_and]

variable [Alphabet X]

def lift (U : ComplexGL (Screen n × Fin 2)) (a : T.Room X (Screen n)) :
    T.Room X (Screen n × Fin 2) :=
  T.turn (fun _ => U) (T.pad (Fin 2) a 1)

section Link
variable {R S H : Type*} [MetricSpace R] [MetricSpace S] [MetricSpace H]
  [Space R] [Space S] [Space H] [WSpace R] [WSpace S] [WSpace H]
  (L : MatrixAction.Link R S)

def forward {u : R → H} (hu : Isometry u) (wu : WMap u) : MatrixAction.Link H S where
  Rel h s := ∃ r, L.Rel r s ∧ u r = h
  dist_eq := by
    rintro _ _ _ _ ⟨_,l,rfl⟩ ⟨_,m,rfl⟩
    exact (hu.dist_eq ..).trans (L.dist_eq l m)
  chord := by
    rintro _ _ _ _ ⟨_,l,rfl⟩ ⟨_,m,rfl⟩ t
    exact ⟨_,L.chord l m t,hu.map_chord ..⟩
  center := by
    intro a b h
    choose r l hr using h
    have c : Continuous r := hu.isEmbedding.isInducing.continuous_iff.mpr
      ((show u ∘ r = a from funext hr).symm ▸ a.continuous)
    exact ⟨_,L.center (a := ⟨r,c⟩) l,wu.map _ _ hr⟩

structure Gap where
  d : R → S → ℝ
  cont : Continuous (Function.uncurry d)
  nonneg (a b) : 0 ≤ d a b
  upper (a b c) : d a b ≤ d a c + dist c b
  lower (a b c) : dist b c ≤ d a b + d a c
  tied (a : R) {r s} : L.Rel r s → d a s = dist a r
  convex (a b c) (t : unitInterval) :
    d a (chord b c t) ≤ (1 - (t : ℝ)) * d a b + t * d a c
  center (u : C(Circle,R)) (v : C(Circle,S)) :
    d (wCenter u) (wCenter v) ≤ ∫ z, d (u z) (v z) ∂circleMeasure

lemma gap_exists {r s} (hrs : L.Rel r s) : Nonempty (Gap L) := by
  let Z := {p : R × S // L.Rel p.1 p.2}
  have : Nonempty Z := ⟨⟨(r,s),hrs⟩⟩
  let f (p : Z) := p.val.1
  let g (p : Z) := p.val.2
  have hf : Isometry f := Isometry.of_dist_eq fun p q => by
    rw [Subtype.dist_eq, Prod.dist_eq, ← L.dist_eq p.property q.property, max_self]
  have hg : Isometry g := Isometry.of_dist_eq fun p q =>
    (L.dist_eq p.property q.property).symm.trans (hf.dist_eq p q)
  have : Space Z := Geoconvex.of_range (by
    rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ t
    exact ⟨⟨(_, _), L.chord p.property q.property t⟩,rfl⟩) hf
  exact ⟨{
    d := Glue.jump hf hg
    cont := Glue.continuous_jump hf hg
    nonneg := fun _ _ => dist_nonneg
    upper a b c := by
      rw [← (toGlueR_isometry hf hg).dist_eq c b]
      exact dist_triangle ..
    lower a b c := by
      rw [← (toGlueR_isometry hf hg).dist_eq b c]
      exact dist_triangle_left ..
    tied a _ _ p := Glue.jump_right hf hg a ⟨(_, _),p⟩
    convex a b c t := by simpa using Glue.jump_chord hf hg a a b c t
    center := Glue.jump_center hf hg (fun w =>
      ⟨⟨(_, _),L.center (fun z => (w z).property)⟩,rfl,rfl⟩)
  }⟩
end Link

lemma matchLink (n)
    (snd : A.read Prod.snd 1 = A.anchor X 0 ⊠ A.anchor (Screen n) 1) :
    ∃ L : MatrixAction.Link (T.Room X (Screen n × Fin 2)) (A (X × Screen n)),
      ∀ (γ : SL(2, ℤ)) (j : X → IntRow),
        L.Rel (play T (knot (tones n γ) j)) (reading A n γ j) := by
  obtain ⟨U,hu,W⟩ := ComplexGL.char_conj (χ (n := n)) χ_zero χ_add χ_sep
  obtain ⟨L,l⟩ := T.mask X (Screen n) zero_le_one
  have iso : Isometry (lift T (X := X) U) :=
    (T.isometry_turn (fun _ => U)).comp (T.isometry_pad X _ _ 1)
  have wm : WMap (lift T (X := X) U) :=
    (T.w_turn (fun _ => U)).comp (T.w_pad X _ _ 1)
  refine ⟨forward L iso wm, ?_⟩
  intro γ j
  let b := code n γ j
  have state :
      run (shear b).symm (A.anchor X 0 ⊠ A.anchor (Screen n) 1) = reading A n γ j := by
    rw [← snd, A.run_read _ _ zero_le_one, Equiv.symm_symm, reading]
    congr 2
    funext p
    simp [reticle, b, code]
  rw [← state]
  refine ⟨_,l _ _ (by rw [← A.anchor_prod, A.run_anchor]),?_⟩
  have pnl :
      panel (knot (tones n γ) j) =
        (fun _ => U) * (fun i => (perm (Equiv.addRight (b i))).kronecker 1) *
        (fun _ => U⁻¹) :=
    funext fun i => W _ _ (χ_panel n γ j i)
  rw [lift, T.pad_turn, T.pad_screen, play, pnl, T.turn_mul, T.turn_mul,
    T.turn_screen_const _ _ hu.inv]

omit [Alphabet X] in
lemma knot_zero (p : Q → Row) : knot p (0 : X → IntRow) = 1 := by
  funext i q
  simp [knot, phased, phase, Matrix.one_fin_two]

/-! ## Budgets in tall charts -/

def depth (n d : ℕ) := (4 : ℝ) + n + Real.log d

lemma depth_lower {d : ℕ} (hd : 0 < d) (n) :
    0 ≤ depth n d ∧
      2 * d ≤ Real.exp (depth n d) ∧
      2 * (3 * 2^n) ≤ Real.exp (depth n d) := by
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have n2 : 2^n ≤ Real.exp n := by
    simpa [← Real.exp_natCast_mul] using
      pow_le_pow_left₀ (by norm_num) (show 2 ≤ Real.exp 1 by
        linarith [Real.add_one_le_exp 1]) n
  have six : 6 ≤ Real.exp 4 := by
    rw [show (4 : ℝ) = 2 + 2 by norm_num,Real.exp_add]
    nlinarith [Real.add_one_le_exp 2]
  rw [depth, Real.exp_add, Real.exp_add, Real.exp_log (by positivity)]
  refine ⟨by linarith [Real.log_nonneg d1], ?_, ?_⟩
  · gcongr
    exact le_trans (by linarith) (le_mul_of_one_le_right (Real.exp_pos 4).le
      (Real.one_le_exp (by positivity)))
  · rw [show 2 * (3 * (2:ℝ)^n) = 6 * 2^n * 1 by ring]
    gcongr

omit [Alphabet X] in
lemma guarded (n : ℕ) {d : ℕ} {x : X → Row}
    (hd : 0 < d) (hx : ∀ i, Off (x i)) (lev : ∀ i, Level d (x i))
    (γ : SL(2, ℤ)) {τ : ℍ} (ht : 1/2 ≤ τ.im) :
    (∀ q : Screen n, Guard τ (depth n d)
      (arg τ (move γ (freq q) + move γ (freq q)))) ∧
    (∀ i : X, Guard τ (depth n d) (arg τ (move γ (x i)))) := by
  constructor
  · intro q
    rw [← move_add]
    have off : Off (freq q + freq q) := legal q
    have lvl : Level (3 * 2^n) (freq q + freq q) := ⟨_,clearFreq q⟩
    exact Off.guard ht (off.move' γ) (lvl.move' γ)
      (by positivity) (by push_cast; exact (depth_lower hd n).2.2)
  · exact fun i => Off.guard ht ((hx i).move' γ) ((lev i).move' γ)
      hd (depth_lower hd n).2.1

/-! ## Putting it together -/

theorem build (g : Gate) {C : ℝ} (n : ℕ)
    (l : Lens k C (play T (X := X) (Q := Screen n)))
    (snd : A.read Prod.snd 1 = A.anchor X 0 ⊠ A.anchor (Screen n) 1)
    {d} {x : X → Row} (hd : 0 < d)
    (hx : ∀ i, Off (x i)) (lev : ∀ i, Level d (x i)) :
    Nonempty (Proxy A k (toll g C) n d x) := by
  obtain ⟨L,kn⟩ := matchLink T n snd
  have tied := kn 1 0
  rw [reading_zero,knot_zero] at tied
  obtain ⟨M⟩ := gap_exists L tied
  let θ (τ : ℍ) := play T (chart g τ (@freq n) x)
  have mov (τ) (γ : SL(2, ℤ)) :
      θ τ = play T (chart g (γ • τ) (move γ ∘ freq) (move γ ∘ x)) := by
    rw [chart_modular g γ τ legal hx]
  refine ⟨{
    D := fun τ => M.d (θ τ)
    upper := fun _ => M.upper _
    lower := fun _ => M.lower _
    disk := ?_
    exacting := ?_
  }⟩
  · intro t tc td u
    obtain ⟨v,hv,w⟩ := l.baseDisk g legal hx t tc td
    dsimp only [θ]
    simp_rw [← hv, ← w]
    exact ⟨M.cont.comp (v.continuous.prodMk u.continuous), M.center v u⟩
  · intro τ γ ht R large B ε P
    obtain ⟨hp,hz⟩ := guarded n hd hx lev γ ht
    have rel :
        L.Rel (wCenter (P.loop (fun j => play T (knot (tones n γ) j)) (play T 1)))
          (portrait A n γ P) := by
      rw [portrait,reading_zero]
      apply L.center
      exact fun z => L.chord (kn γ (P.n z)) tied _
    rw [mov τ γ,M.tied _ rel]
    exact l.quantum g ht (depth_lower hd n).1 hp hz large P (move γ (offset n))
end Reflection
end OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist
end
end

end

/-! # Block matrix actions for the elliptic twist

Conclude classical proxy `EllipticTwist.HasComparison` from MatrixAction
rules and inputs. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist

open UpperHalfPlane Filter
open scoped Topology

namespace Reflection
open ComplexGL Metric CAT

variable {A : StateSpace} {k C₀ : ℝ} (T : MatrixAction A k C₀)
  {X Q : Type} [Fintype Q] [DecidableEq Q]

lemma prism_mul {a b : Block} (ha : a.det = 1) (hb : b.det = 1) :
    prism (a*b) = prism a * prism b := by
  apply Units.ext
  rw [prism_val (by rw [Matrix.det_mul,ha,hb,one_mul]), Units.val_mul, prism_val ha,prism_val hb]

lemma panel_mul {a b : Controls X Q} (ha : valid a) (hb : valid b) :
    panel (a*b) = panel a * panel b := by
  funext x
  rw [Pi.mul_apply,panel,panel,panel,← map_mul]
  exact congrArg ComplexGL.block (funext fun q => prism_mul (ha x q) (hb x q))

lemma block_val (g : Q → ComplexGL (Fin 2)) :
    (block g).val = Matrix.reindex (Equiv.prodComm ..) (Equiv.prodComm ..)
      (Matrix.blockDiagonal fun q => (g q).val) := rfl

lemma reel (f : ℂ → Controls X Q)
    (hf : ∀ z ∈ closedBall (0 : ℂ) 1, valid (f z))
    (hc : ∀ x q a b, ContinuousOn (fun z => f z x q a b) (closedBall 0 1))
    (hd : ∀ x q a b, DifferentiableOn ℂ (fun z => f z x q a b) (ball 0 1)) :
    HolomorphicDisk (fun z => panel (f z)) where
  continuousOn x i j := by
    simp only [panel,block_apply]
    by_cases e : i.1 = j.1
    · simp only [ite_eq_left e]
      exact (hc x i.1 i.2 j.2).congr (fun z hz => by rw [prism_val (hf z hz x i.1)])
    · simp [e]; exact continuousOn_const
  differentiableOn x i j := by
    simp only [panel,block_apply]
    by_cases e : i.1 = j.1
    · simp only [ite_eq_left e]
      exact (hd x i.1 i.2 j.2).congr
        (fun z hz => by rw [prism_val (hf z (ball_subset_closedBall hz) x i.1)])
    · simp [e]
  det z hz x := by
    rw [panel,block_val,Matrix.det_reindex_self,Matrix.det_blockDiagonal]
    exact Finset.prod_eq_one fun q _ =>
      (congrArg Matrix.det (prism_val (hf z hz x q))).trans (hf z hz x q)

open scoped Matrix.Norms.L2Operator in
def bounded (g : ComplexGL Q) (h : ℝ) : Prop :=
  ‖g.val‖ ≤ Real.exp h ∧ ‖g⁻¹.val‖ ≤ Real.exp h

open scoped Matrix.Norms.L2Operator in
lemma bounded_block (g : Q → ComplexGL (Fin 2)) {h : ℝ} (hg : ∀ q, bounded (g q) h) :
    bounded (block g) h := by
  unfold bounded
  rw [← map_inv, block_val, block_val, Matrix.l2_opNorm_reindex, Matrix.l2_opNorm_reindex,
    Matrix.l2_opNorm_blockDiagonal,Matrix.l2_opNorm_blockDiagonal]
  exact ⟨(pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr (fun q => (hg q).1),
    (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr (fun q => (hg q).2)⟩

open scoped Matrix.Norms.Elementwise

lemma bounded_prism {a : Block} {h : ℝ} (ha : a.det = 1) (hb : ‖a‖ ≤ Real.exp h) :
    bounded (prism a) (h+3) := by
  have four : (Fintype.card (Fin 2) : ℝ) * Fintype.card (Fin 2) * Real.exp h ≤
      Real.exp (h + 3) := by
    rw [add_comm,Real.exp_add]
    gcongr
    simp
    linarith [Real.add_one_le_exp 3]
  rw [bounded,prism_val ha,prism_inv ha]
  constructor <;> refine (Matrix.l2_opNorm_le_of_entry _ ?_).trans four <;>
    exact (Matrix.norm_le_iff (Real.exp_pos _).le).mp (by first | assumption |
      exact (adjugate_bound a).trans hb)

variable [Alphabet X] [Alphabet Q]

lemma rate (t : ℝ) (g : X → ComplexGL Q) {b : ℝ} (hb : ∀ x, bounded (g x) b) :
    T.bill (A.anchor X t) t g ≤ 2 * b / k :=
  T.bill_anchor_bound t g b (fun x => (hb x).1) (fun x => (hb x).2)

lemma display (a : Controls X Q) :
    dist (play T a) (play T 1) = T.bill (A.anchor X 0) 1 (panel a) := by
  rw [play_one,play,T.bill_eq]

lemma labelCost (h : ℝ) (f : X → Block) (hn : 0 ≤ h)
    (hf : ∀ x, (f x).det = 1) (hb : ∀ x, ‖f x‖ ≤ Real.exp h) :
    dist (play T (Q := Q) (fun x _ => f x)) (play T 1) ≤ 100 * (h/k + 1) := by
  rw [display]
  unfold panel
  simp only [block_const]
  rw [T.bill_right]
  apply (T.bill_ghost_dist _ 1 0 _).trans
  have dist : 2 * |(1 : ℝ) - 0| * √(2 * width (Fin 2)) ≤ 4 := by
    simp [width, -Real.sqrt_mul]
    have : √(2 * Real.log 2) ≤ 2 := by
      rw [Real.sqrt_le_iff]
      constructor
      · norm_num
      · linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  apply (add_le_add (rate T 0 _ (fun i => bounded_prism (hf i) (hb i))) dist).trans
  have kp : 0 < k := by linarith [T.one_le_k]
  field_simp
  linarith [T.one_le_k]

lemma ghostCost (h : ℝ) (f : Q → Block) (hn : 0 ≤ h)
    (hf : ∀ q, (f q).det = 1) (hb : ∀ q, ‖f q‖ ≤ Real.exp h) :
    dist (play T (X := X) (fun _ => f)) (play T 1) ≤ 100 * (h/k + 1) := by
  rw [display]
  unfold panel
  rw [T.bill_const _ (A.anchor X 1)]
  apply (rate T 1 _ (fun _ => bounded_block _
    (fun q => bounded_prism (hf q) (hb q)))).trans
  have kp : 0 < k := by linarith [T.one_le_k]
  field_simp
  linarith [T.one_le_k]

lemma globalCost (h : ℝ) (f : Controls X Q) (hn : 0 ≤ h)
    (hf : valid f) (hb : ∀ x q, ‖f x q‖ ≤ Real.exp h) :
    dist (play T f) (play T 1) ≤ 100 * ((h+1)/k + √(width X)) := by
  rw [display]
  apply (T.bill_dist _ (A.anchor X 1) _ _).trans
  rw [A.dist_anchor]
  rw [mul_add (100 : ℝ)]
  apply add_le_add
  · apply (rate T 1 _ (fun x => bounded_block _
      (fun q => bounded_prism (hf x q) (hb x q)))).trans
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith [T.one_le_k])
  · simp
    gcongr
    norm_num

open MatrixAction

private lemma anchor_switch :
    Switchable (A.anchor X 0) 0 id := by
  rw [← A.read_id X le_rfl]
  exact switchable_read _ le_rfl

lemma playback [LocalBound] : Lens k (max 1 (diskBound C₀)) (play T (X := X) (Q := Q)) where
  one_le := T.one_le_k
  budget := le_max_left ..
  left a b ha hb := by
    rw [play_one, play, panel_mul ha hb, T.turn_mul, play, play, (T.isometry_turn _).dist_eq]
  holo f hf hc hd := by
    obtain ⟨v,hv,hc⟩ := T.diskCenter 1 (reel f hf hc hd) (.const _ (A.anchor X 0))
      (fun _ => LocalBound.soft T (by norm_num) (by norm_num) anchor_switch)
    rw [wCenter_const] at hc
    exact ⟨v,hv,hc⟩
  global_bd := globalCost T
  label := labelCost T
  ghost := ghostCost T
  free f hf hu := by
    rw [play_one]
    apply T.turn_screen_const
    apply Uni.block
    intro q
    rw [Uni, prism_val (hf q)]
    exact hu q
  tiny r f hr _ hf hb hd := by
    let g (z : ℂ) (q : Q) := prism (f q z)
    have gv z (hz : z ∈ closedBall 0 1) q : (g z q).val = f q z :=
      prism_val (hf q z (mem_closedBall_zero_iff.mp hz))
    have gd q i j : DifferentiableOn ℂ (fun z => (g z q).val i j) (closedBall 0 1) := by
      apply DifferentiableOn.congr (f := fun z => f q z i j)
      · intro z hz
        exact (hd q z (mem_closedBall_zero_iff.mp hz) i j).differentiableWithinAt
      · intro z hz
        rw [gv z hz]
    have reel : HolomorphicDisk g := ⟨fun q i j => (gd q i j).continuousOn,
      fun q i j => (gd q i j).mono ball_subset_closedBall, fun z hz q => by
        rw [gv z hz, hf q z (mem_closedBall_zero_iff.mp hz)]⟩
    rw [display]
    apply le_trans _ (le_max_right ..)
    apply LocalBound.tiny_reel T (by norm_num) (by norm_num) anchor_switch reel _ hr
    intro z hz q i j
    rw [gv z hz]
    exact Matrix.norm_le_iff (by norm_num) |>.mp
      ((hb q z (mem_closedBall_zero_iff.mp hz)).trans (by norm_num)) i j

open Circuit in
private lemma snd {Y : Type} [Alphabet Y] :
    A.read Prod.snd 1 = A.anchor X 0 ⊠ A.anchor Y 1 := by
  change (A.readRay (fun p : X × Y => id p.2)) 1 = _
  rw [StateSpace.Proof.ray_right A (@id Y), Ray.pack_apply, StateSpace.Proof.ray_const,
    StateSpace.readRay_apply, A.read_id _ (by simp)]
  rfl

end Reflection

theorem HasComparison.of_estimates (g : HasTwist) [MatrixAction.LocalBound] : HasComparison := by
  obtain ⟨g⟩ := g
  intro C _
  refine ⟨toll g (max 1 (MatrixAction.diskBound C)), toll_ge _ (le_max_left ..), ?_⟩
  intro A k T n d X _ x hd hx lev
  exact Reflection.build T g n (Reflection.playback T) Reflection.snd hd hx lev

end OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist
