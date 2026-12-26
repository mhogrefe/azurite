/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Leakage/Return.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Leakage.RowMaps
import Mathlib.Topology.UrysohnsLemma
public import Azurite.Theory.Schanuel.Schanuel.Leakage.AnalyticData
public import Azurite.Theory.Schanuel.Schanuel.Leakage.Growth
public import Azurite.Theory.Schanuel.Schanuel.Leakage.CauchyBound
public import Azurite.Theory.Schanuel.Schanuel.Leakage.Radial
public import Azurite.Theory.Schanuel.Schanuel.Leakage.ExceptionalRows
public import Azurite.Theory.Schanuel.Schanuel.Leakage.PermutationBound

set_option linter.all false -- as in the upstream build

section

/-!
# Basic estimates for leakage

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open CAT Circuit Presentation Filter Matrix Metric Set
open scoped Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}

namespace CauchyEstimate

variable [ShearLaws] {E : ThermalSystem w} {V M : ThermalReg w}
variable (P : RowMaps E.cold)

theorem null_sums (x y : E V) {J : Type} (f : J → PostMat V)
    (hf : ∀ j, Bound w (f j) 0)
    (h : ∀ j, P.leak x y (f j) = 0) (s : Finset J) :
    P.leak x y (fun i => ∑ j ∈ s, f j i) = 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty, P.law.zero]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    apply le_antisymm _ (P.law.nonneg ..)
    refine (P.law.add x y (hf a).moderate (bound_sum s f (fun j _ => hf j)).moderate).trans ?_
    rw [ih, h a, add_zero]

theorem null_perm [TightFix E] (x : E V)
    (p : ∀ i, Equiv.Perm (V i)) (hp : run (MatrixIso.perm p) x = x)
    {f : PostMat M} (hf : Bound w f 0) :
    P.leak (E.cold M ⊠ x) (E.cold M ⊠ x) (fun i => f i ⊗ₖ (p i).pmat ℂ) = 0 := by
  let t : M ◇ V ⇝ M ◇ V := idG ⨷ MatrixIso.perm p
  have ht : Moderate w t.mat := ((bound_one w).kronecker (bound_pmat w p)).moderate
  let g : PostMat (M ◇ V) := fun i => f i ⊗ₖ (1 : Matrix (V i) (V i) ℂ)
  have hg : Moderate w g := (hf.kronecker (bound_one w)).moderate
  have e := P.law.pre t (E.cold M ⊠ x) (E.cold M ⊠ x) ht hg
  have ht' : run t (E.cold M ⊠ x) = E.cold M ⊠ x := by unfold t; rw [run_par, run_id, hp]
  rw [ht'] at e
  refine Eq.trans ?_ (e.trans (P.law.mode M x hf))
  apply P.law.congr
  refine .of_forall fun i => ?_
  dsimp [t,g]
  rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

section

variable {band : ∀ i, Band (V i)} {o : E V}
variable {fee : ∀ {A}, E A → E A → ℝ → ℝ}

/-- A fee applies with any number of parallel modes. -/
theorem mode_fee (tail : P.Tailed fee) (x y : E V) (M : ThermalReg w)
    {t : ℝ} (ht : 0 ≤ t) :
    P.leak (E.cold M ⊠ x) (E.cold M ⊠ y)
      (scale w (-t) (fun _ => 1)) ≤ 2 * fee x y t := by
  have e := P.law.par' (E.cold M) x y ((moderate_one w).scale (-t))
  refine le_trans (le_of_eq (Eq.trans ?_ e)) (P.law.fee tail x y ht)
  apply P.law.congr
  refine .of_forall fun i => ?_
  rw [scale, scale, kronecker_smul, one_kronecker_one]

/-- Endpoint transfer from the safe anchor at extra attenuation. -/
theorem transfer (tail : P.Tailed fee) (safe : P.BandInvariant band o)
    (x : E V) {t ζ : ℝ} (ht : 0 ≤ t) (hζ : 0 ≤ ζ)
    (h : max (fee x o t) (fee o x t) ≤ ζ)
    {A : PostMat (M ◇ V)} (hb : Bound w A 0)
    (hm : ∀ᶠ i in w.U, InBand (band i) (A i)) :
    P.leak (E.cold M ⊠ x) (E.cold M ⊠ x) (scale w (-(2*t)) A) ≤ 1000*ζ := by
  let X := E.cold M ⊠ x
  let O := E.cold M ⊠ o
  let B : PostMat (M ◇ V) := scale w (-t) (fun _ => 1)
  have hB : Moderate w B := (moderate_one w).scale (-t)
  have e : scale w (-(2*t)) A = (fun i => B i * A i * B i) := by
    rw [show -(2*t) = (-t) + (-t) by ring, ← scale_scale]
    funext i
    dsimp [B,scale]
    rw [smul_mul_assoc, Matrix.one_mul, mul_smul_comm, Matrix.mul_one]
  rw [e]
  have hX : P.leak X O B ≤ 2*ζ :=
    (mode_fee P tail x o M ht).trans (by gcongr; exact (max_le_iff.mp h).1)
  have hO : P.leak O X B ≤ 2*ζ :=
    (mode_fee P tail o x M ht).trans (by gcongr; exact (max_le_iff.mp h).2)
  refine (P.law.mul X O X (hB.mmul hb.moderate) hB).trans ?_
  have hz : P.leak O O A = 0 := safe M A hb hm
  linarith only [hz, hX, hO, hζ, P.law.mul O O X hB hb.moderate]

/-- Uniform diagonal resize allowance; all rows. -/
theorem diag_all [TightFix E] [HasHol E]
    (x y : E V) {A : PostMat (M ◇ V)} (ha : Moderate w A)
    {S : ℝ} (hS : 0 ≤ S)
    (d : ∀ i, M i → ℂ)
    (hd : ∀ᶠ i in w.U, ∀ j, ‖d i j‖ ≤ Real.exp (S / w.temp i)) :
    P.leak (E.cold M ⊠ x) (E.cold M ⊠ y)
      (fun i => (diagonal (d i) ⊗ₖ (1 : Matrix (V i) (V i) ℂ)) * A i)
      ≤ P.leak (E.cold M ⊠ x) (E.cold M ⊠ y) A + 4 * S := by
  have ht : Tendsto (Failure.frac (M := M) (fun _ => Finset.univ)) w.U (𝓝 1) := by
    refine tendsto_const_nhds.congr fun i => ?_
    unfold Failure.frac
    rw [Finset.card_univ, ← Frame.dim, div_self (M.dim_pos _).ne']
  simpa using P.law.diag (E.cold M ⊠ x) y ha S _ 1 hS ht d (by simpa using hd)

/-- Suppress discrepancy on a few rows by transferring to the safe anchor
at greater attenuation and restoring only the affected rows. -/
theorem few_rows [TightFix E] [HasHol E] (tail : P.Tailed fee)
    (safe : P.BandInvariant band o)
    (x : E V) {T ζ : ℝ} (hT : 0 ≤ T) (hζ : 0 ≤ ζ)
    (h : max (fee x o T) (fee o x T) ≤ ζ)
    {A : PostMat (M ◇ V)} (hb : Bound w A 0)
    (hm : ∀ᶠ i in w.U, InBand (band i) (A i))
    (bad : ∀ i, Finset (M i))
    (hz : ∀ᶠ i in w.U, ∀ k ∉ bad i, ∀ a b, A i (k,a) b = 0) :
    P.leak (E.cold M ⊠ x) (E.cold M ⊠ x) A ≤
      1000*ζ + 8*T*Real.sqrt (Failure.limit bad) := by
  let B := scale w (-(2*T)) A
  let d (i) (k : M i) : ℂ := Real.exp ((if k ∈ bad i then 2*T else 0)/w.temp i)
  have hB : Moderate w B := hb.moderate.scale _
  have ht := transfer P tail safe x hT hζ h hb hm
  change P.leak _ _ B ≤ _ at ht
  have hp := P.law.diag (E.cold M ⊠ x) x hB (2*T) bad _ (by positivity)
    (Failure.tendsto bad) d (.of_forall fun i k => by simp [d,-Complex.ofReal_exp])
  refine le_trans (le_of_eq ?_) (hp.trans (by linarith only [ht]))
  apply P.law.congr
  filter_upwards [hz] with i hi
  rw [← diagonal_one, diagonal_kronecker_diagonal]
  refine Matrix.ext fun ⟨k,a⟩ b => ?_
  rw [diagonal_mul]
  dsimp [B,d,scale]
  rw [mul_one]
  by_cases h : k ∈ bad i
  · rw [ite_eq_left h, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
      neg_div, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
  · rw [hi k h, mul_zero, mul_zero]

end

theorem safe_of_span [TightFix E] {band : ∀ i, Band (V i)}
    {G : Type} [Finite G] (p : G → ∀ i, Equiv.Perm (V i))
    (hb : ∀ᶠ i in w.U, band i ≤ Submodule.span ℂ (range fun g => (p g i).pmat ℂ))
    (o : E V) (fix : ∀ g, run (MatrixIso.perm (p g)) o = o) :
    P.BandInvariant band o := by
  let := Fintype.ofFinite G
  refine RowMaps.BandInvariant.mono ?_ hb
  intro M A ht ha
  obtain ⟨c,hc,e⟩ := perm_coefficients_cloud V M M p A ha ht
  refine (P.law.congr (E.cold M ⊠ o) (E.cold M ⊠ o) e).trans ?_
  exact null_sums P (E.cold M ⊠ o) (E.cold M ⊠ o) (fun g i => c g i ⊗ₖ (p g i).pmat ℂ) (fun g =>
      ((hc g).kronecker (bound_pmat w (p g))).mono (add_zero _).le)
    (fun g => null_perm (M := M) P o (p g) (fix g) (f := c g) (hc g)) Finset.univ

omit [ShearLaws] in
theorem select {A : ι → Type*} [∀ i, Nonempty (A i)]
    {p : ∀ i, A i → Prop} (h : ∀ᶠ i in w.U, ∃ a, p i a) :
    ∃ a : ∀ i, A i, ∀ᶠ i in w.U, p i (a i) := by
  obtain ⟨s,hs,h⟩ := eventually_iff_exists_mem.mp h
  choose! a ha using h
  exact ⟨a, mem_of_superset hs ha⟩

/-- Leakage price with cold modes and uniform attenuation. -/
def loss (M : ThermalReg w) (x y : E V) (s : ℝ) (A : PostMat (M ◇ V)) :=
  P.leak (E.cold M ⊠ x) (E.cold M ⊠ y) (scale w (-s) A)

theorem loss_add (x y : E V) (s : ℝ) {A B : PostMat (M ◇ V)}
    (ha : Bound w A 0) (hb : Bound w B 0) :
    loss P M x y s (fun i => A i + B i) ≤ loss P M x y s A + loss P M x y s B := by
  unfold loss
  refine le_trans (le_of_eq ?_) (P.law.add _ _ (ha.moderate.scale (-s)) (hb.moderate.scale (-s)))
  apply P.law.congr
  exact .of_forall fun i => smul_add _ (A i) (B i)

theorem loss_scalar [TightFix E] (x : E V) {s : ℝ} (hs : 0 ≤ s)
    {A : PostMat (M ◇ V)} (ha : Bound w A 0)
    (h : ∀ᶠ i in w.U, ∃ c : Matrix (M i) (M i) ℂ, A i = c ⊗ₖ (1 : Matrix (V i) (V i) ℂ)) :
    loss P M x x s A = 0 := by
  obtain ⟨c,hc⟩ := select h
  have hb : Bound w c 0 := by
    refine ha.of_norm_le ?_
    filter_upwards [hc] with i hi
    rw [hi, l2_opNorm_kronecker, norm_one, mul_one]
  refine Eq.trans ?_ (P.law.mode M x ((hb.scale (-s)).mono (by simpa)))
  apply P.law.congr
  filter_upwards [hc] with i hi
  rw [scale, scale, hi, smul_kronecker]

theorem loss_ribbon [TightFix E] (x : E V) {s : ℝ} (hs : 0 ≤ s)
    {A B : PostMat (M ◇ V)}
    (ha : Bound w A 0) (hb : Bound w B 0)
    (h : ∀ᶠ i in w.U, ∃ c : Matrix (M i) (M i) ℂ,
      B i = A i + c ⊗ₖ (1 : Matrix (V i) (V i) ℂ)) :
    loss P M x x s A = loss P M x x s B := by
  have h₁ : loss P M x x s (fun i => B i - A i) = 0 := by
    refine loss_scalar P x hs (hb.sub ha) ?_
    filter_upwards [h] with i hi
    obtain ⟨c,hc⟩ := hi
    exact ⟨c, by rw [hc, add_sub_cancel_left]⟩
  have h₂ : loss P M x x s (fun i => A i - B i) = 0 := by
    refine loss_scalar P x hs (ha.sub hb) ?_
    filter_upwards [h] with i hi
    obtain ⟨c,hc⟩ := hi
    refine ⟨-c, ?_⟩
    rw [hc, sub_add_cancel_left]
    exact Matrix.ext fun _ _ => (neg_mul _ _).symm
  apply le_antisymm
  · simpa only [sub_add_cancel, h₂, zero_add] using loss_add P x x s (ha.sub hb) hb
  simpa only [sub_add_cancel, h₁, zero_add] using loss_add P x x s (hb.sub ha) ha

theorem loss_unitary [TightFix E] (x y : E V) (s : ℝ)
    {A : PostMat (M ◇ V)} (ha : Bound w A 0) (B : PostMat (M ◇ V))
    (h : ∀ᶠ i in w.U, ∃ U ∈ unitaryGroup (M i) ℂ,
      B i = (U ⊗ₖ (1 : Matrix (V i) (V i) ℂ)) * A i) :
    loss P M x y s B = loss P M x y s A := by
  obtain ⟨U,hU⟩ := select h
  refine Eq.trans ?_ (P.law.unitary _ y U
    (hU.mono fun _ hi => hi.1.1) (ha.moderate.scale (-s)))
  apply P.law.congr
  filter_upwards [hU] with i hi
  rw [scale, scale, hi.2, Matrix.mul_smul]

theorem loss_diag [TightFix E] [HasHol E] (x y : E V) (s : ℝ)
    {A : PostMat (M ◇ V)} (ha : Bound w A 0) (B : PostMat (M ◇ V))
    {S : ℝ} (hs : 0 ≤ S)
    (h : ∀ᶠ i in w.U, ∃ d : M i → ℂ, (∀ k, ‖d k‖ ≤ Real.exp (S / w.temp i)) ∧
      B i = (diagonal d ⊗ₖ (1 : Matrix (V i) (V i) ℂ)) * A i) :
    loss P M x y s B ≤ loss P M x y s A + 4 * S := by
  obtain ⟨d,hd⟩ := select h
  refine le_trans (le_of_eq ?_)
    (diag_all P x y (ha.moderate.scale (-s)) hs d (hd.mono fun _ hi => hi.1))
  apply P.law.congr
  filter_upwards [hd] with i hi
  rw [scale, scale, hi.2, Matrix.mul_smul]

theorem loss_few [TightFix E] [HasHol E]
    {band : ∀ i, Band (V i)} {o : E V}
    {fee : ∀ {A}, E A → E A → ℝ → ℝ}
    (tail : P.Tailed fee) (safe : P.BandInvariant band o)
    (x : E V) {s : ℝ} (hs : 0 ≤ s)
    {T ζ : ℝ} (hT : 0 ≤ T) (hζ : 0 ≤ ζ)
    (h : max (fee x o T) (fee o x T) ≤ ζ)
    {A : PostMat (M ◇ V)} (hb : Bound w A 0)
    (hm : ∀ᶠ i in w.U, InBand (band i) (A i))
    (bad : ∀ i, Finset (M i))
    (hz : ∀ᶠ i in w.U, ∀ k ∉ bad i, ∀ a b, A i (k,a) b = 0) :
    loss P M x x s A ≤ 1000*ζ + 8*T*Real.sqrt (Failure.limit bad) := by
  refine few_rows P tail safe x hT hζ h ((hb.scale (-s)).mono (by simpa))
    (hm.mono fun _ hi => hi.smul _) bad ?_
  filter_upwards [hz] with i hi k hk a b
  rw [scale, Matrix.smul_apply, hi k hk, smul_zero]
end CauchyEstimate
end OAI.NumberTheory.Transcendence.Schanuel.Leakage
end
end

end

section

/-!
# Leakage: masked disk submean

Given an analytic operator disk, a geometric return mask for each row,
and a leakage estimate after aligning the returns, integrate that estimate
to the center. Only require the masks to succeed on their good sets;
the cost of leaving exceptional rows unrotated is charged to an L² error.

-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open OAI.Analysis.MatrixNorm

open CAT Circuit Presentation Filter Matrix Metric Set
open scoped Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}

namespace CauchyEstimate

open Real (exp)
open MeasureTheory

open scoped Classical

variable {V M : ThermalReg w} {E : ThermalSystem w}
variable {J : Type}
variable (masks : J → Mask V)
variable (p : ∀ i, M i → J)

def fails (z : Circle) : ∀ i, Finset (M i) :=
  Failure.badRows p (fun j => (masks j).goodᶜ) z

def route (m : Mask V) (z : Circle) : ∀ i, Equiv.Perm (V i) :=
  if z ∈ m.good then m.perm z else fun _ => Equiv.refl _

/-- Permute all good rows. -/
def paths (z : Circle) : M ◇ V ⇝ M ◇ V :=
  MatrixIso.perm fun i => (Equiv.refl _).prodShear (fun k => route (masks (p i k)) z i)

theorem paths_mat (z : Circle) (i : ι) :
    (paths masks p z).mat i = rowBlockDiagonal (fun k =>
      (route (masks (p i k)) z i).pmat ℂ) := by
  refine Matrix.ext fun ⟨k,a⟩ ⟨j,b⟩ => ?_
  by_cases h : k = j <;> simp [h, paths, rowBlockDiagonal_apply, Equiv.pmat_apply, Equiv.prodShear]

/-- Align rows back by inverse routing. -/
def align (z : Circle) (A : PostMat (M ◇ V)) : PostMat (M ◇ V) :=
  fun i => (paths masks p z).back i * A i

theorem paths_back (z : Circle) (i : ι) :
    (paths masks p z).back i = rowBlockDiagonal (fun k =>
      (route (masks (p i k)) z i).symm.pmat ℂ) := by
  refine Matrix.ext fun ⟨k,a⟩ ⟨j,b⟩ => ?_
  dsimp [paths, MatrixIso.perm]
  by_cases h : k = j <;> simp [h, rowBlockDiagonal_apply, Equiv.pmat_apply, Equiv.prodShear]

theorem align_bound (z : Circle) {A : PostMat (M ◇ V)}
    (ha : Bound w A 0) : Bound w (align masks p z A) 0 := by
  have hb : Bound w (paths masks p z).back 0 := bound_pmat w _
  exact (hb.mmul ha).mono (zero_add _).le

variable (P : RowMaps E.cold)

theorem align_loss [ShearLaws] (x : E V) (z : Circle) (s : ℝ)
    {A : PostMat (M ◇ V)} (ha : Bound w A 0) :
    loss P M x x s (align masks p z A) =
      P.leak (E.cold M ⊠ x) (run (paths masks p z) (E.cold M ⊠ x)) (scale w (-s) A) := by
  let t := paths masks p z
  have ht : Moderate w (invG t).mat := (bound_pmat w _).moderate
  have e := P.law.post (invG t) (E.cold M ⊠ x) (run t (E.cold M ⊠ x))
    ht (ha.moderate.scale (-s))
  rw [run_inv] at e
  refine Eq.trans ?_ e
  apply P.law.congr
  refine .of_forall fun i => ?_
  rw [scale, scale, Matrix.mul_smul]
  rfl

variable [Finite J]

include P in
theorem loops (x y : E V)
    {B τ ω : ℝ} (hb : 0 ≤ B) (ht : 0 ≤ τ)
    (h : ∀ j, (masks j).Success x y (fun z => run (MatrixIso.perm ((masks j).perm z)) x) B τ ω) :
    ∃ f : C(Circle, E (M ◇ V)),
      dist (E.cold M ⊠ y) (wCenter f) ≤ τ ∧
      ∀ z, dist (f z) (run (paths masks p z) (E.cold M ⊠ x)) ≤
        τ + B * Real.sqrt (Failure.limit (fails masks p z)) := by
  choose f hc hf hg using fun j => (h j).2
  refine ⟨P.loop p f, ?_, ?_⟩
  · rw [dist_comm, P.wCenter_loop, ← P.paint_const p y]
    exact P.dist_paint_le p _ _ hc
  intro z
  rw [← P.paint_const p x, P.run_block_paint p
    (fun j => MatrixIso.perm (route (masks j) z)) _
    (.of_forall (paths_mat masks p z))]
  refine Failure.dist_paint P p _ z (fun j => f j z) _ hb ht ?_ ?_
  · intro j hj
    have hj : z ∈ (masks j).good := not_not.mp hj
    rw [route, ite_eq_left hj]
    exact hg j z hj
  · intro j hj
    have e : (MatrixIso.perm (route (masks j) z) : V ⇝ V) = (idG : V ⇝ V) := by
      rw [route, ite_eq_right (show z ∉ (masks j).good from hj)]
      exact MatrixIso.ext (funext fun _ => Equiv.pmat_refl)
    rw [e, run_id]
    exact hf j z

theorem allowance {ω : ℝ} (hw : 0 < ω)
    (h : ∀ j, circleMeasure.real (masks j).goodᶜ ≤ ω)
    (a b : ℝ) (hb : 0 ≤ b) :
    ∃ c : C(Circle, ℝ),
      (∀ z, a + b * Real.sqrt (Failure.limit (fails masks p z)) ≤ c z) ∧
      (∫ z, c z ∂circleMeasure) ≤ a + b * Real.sqrt (2*ω) := by
  obtain ⟨f,hf,hI⟩ := Failure.majorant p (fun j => (masks j).goodᶜ)
    (fun j => (masks j).isOpen_good.isClosed_compl) (b := 2*ω)
    (fun j => (h j).trans_lt (by linarith only [hw]))
  refine ⟨⟨fun z => a + b * Real.sqrt (f z), by fun_prop⟩,
    fun z => add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hf z)) hb), ?_⟩
  change (∫ z, a + b * Real.sqrt (f z) ∂circleMeasure) ≤ _
  rw [integral_add (integrable_const _) (Continuous.integrable_of_hasCompactSupport
    (by fun_prop) (HasCompactSupport.of_compactSpace _)), integral_const_mul, integral_const]
  simpa using add_le_add (le_refl a) (mul_le_mul_of_nonneg_left
    (Failure.integral_sqrt_le f (fun z => (Failure.nonneg _).trans (hf z))
      (by positivity) hI) hb)

theorem lip_right [ShearLaws] (X Y Z : E (M ◇ V)) {r : ℝ}
    (hd : dist Y Z ≤ r) (A : PostMat (M ◇ V)) :
    P.leak X Y A ≤ P.leak X Z A + 2 * r := by
  refine (P.law.lip X Y X Z A).trans ?_
  rw [dist_self, max_eq_right dist_nonneg]
  gcongr

/-- Submean transfer with moving failed rows.
The analytic disk can be tested at cloud-dependent boundary points
limiting to an ordinary phase. Failures and alignment are taken
at that ordinary phase, so no regularity across the rims of the good sets
is needed. -/
theorem masked [ShearLaws] [HasHol E] (x y : E V)
    {B T τ ω : ℝ} (hb : 0 ≤ B) (hT : 0 ≤ T) (ht : 0 ≤ τ) (hw : 0 < ω)
    (h : ∀ j, (masks j).Success x y (fun z => run (MatrixIso.perm ((masks j).perm z)) x) B τ ω)
    (A : ∀ i, ℂ → Matrix (M i × V i) (M i × V i) ℂ)
    (ha : ∀ᶠ i in w.U, AnalyticOnNhd ℂ (A i) (closedBall 0 1))
    (hn : ∀ t : ι → ℂ, (∀ i, ‖t i‖ ≤ 1) → Bound w (fun i => A i (t i)) 0)
    (s L ζ : ℝ)
    (rim : ∀ (t : ι → Circle) (z : Circle), Tendsto t w.U (𝓝 z) →
      loss P M x x s (align masks p z (fun i => A i (t i))) ≤
        L + (1000*ζ + 8*T*Real.sqrt (Failure.limit (fails masks p z)))) :
    loss P M x y s (fun i => A i 0) ≤ L + returnCost B T ζ τ ω := by
  obtain ⟨f,hc,hf⟩ := loops masks p P x y hb ht h
  obtain ⟨c,ch,cI⟩ := allowance masks p hw (fun j => (h j).1)
    (L + 1000*ζ + 2*τ) (2*B + 8*T) (by positivity)
  refine (lip_right P (E.cold M ⊠ x) _ _ hc (scale w (-s) (fun i => A i 0))).trans ?_
  suffices hm : P.leak (E.cold M ⊠ x) (wCenter f) (scale w (-s) (fun i => A i 0)) ≤
      ∫ z, c z ∂circleMeasure by
    unfold returnCost
    linarith only [hm,cI]
  rw [← wCenter_const (E.cold M ⊠ x)]
  refine P.law.major (A := M ◇ V)
    (fun i z => (exp (-s/w.temp i) : ℂ) • A i z)
    (ha.mono fun _ hi => analyticOnNhd_const.smul hi)
    (fun t ht => (hn t ht).moderate.scale (-s))
    _ _ c ?_
  intro t z hz
  refine (lip_right P (E.cold M ⊠ x) _ _ (hf z)
    (scale w (-s) (fun i => A i (t i)))).trans ?_
  rw [← align_loss masks p P x z s (hn (fun i => (t i : ℂ)) (by simp))]
  linarith only [rim t z hz, ch z]
end CauchyEstimate
end OAI.NumberTheory.Transcendence.Schanuel.Leakage
end
end

end

section

/-!
# Leakage: shrinking and extracting

Two uses of analytic lenses for leakage. In the shrinking estimate we
pay to change attenuation, but **only on a small fraction** of rows.
High rows of the lens have already been amplified analytically, for free.
In extraction we use all rows.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open CAT Circuit Presentation Filter Matrix Metric Set
open scoped Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}

namespace CauchyEstimate

open Real (exp)

variable {V : ThermalReg w} {D : ι → ℕ} [∀ i, NeZero (D i)]
variable {η H : ℝ}

local notation "M" => mode w D

/-- Simultaneous evaluations; row-wise and internally varying. -/
def samples (f : ∀ i, ℂ → ModeRow (V i) (D i))
    (z : ∀ i, Fin (D i) → ℂ) : PostMat (M ◇ V) :=
  fun i => rows (fun k => f i (z i k))

omit [∀ i, NeZero (D i)] in
theorem array_bound (tune : Tuned w D η H)
    (A : ∀ i, Fin (D i) → ModeRow (V i) (D i))
    {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ᶠ i in w.U, ∀ k, ‖A i k‖ ≤ c) :
    Bound w (fun i => rows (A i)) 0 := by
  rw [← add_zero (0:ℝ)]
  refine tune.bound_sqrt.of_norm_le_mul (bound_const w c) ?_
  filter_upwards [ha] with i hi
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hc]
  simpa using norm_rows hc hi

variable {f : ∀ i, ℂ → ModeRow (V i) (D i)}

theorem samples_bound (tune : Tuned w D η H)
    (hf : ∀ᶠ i in w.U, Calm (f i))
    {z : ∀ i, Fin (D i) → ℂ}
    (hz : ∀ᶠ i in w.U, ∀ k, ‖z i k‖ ≤ 1) :
    Bound w (samples f z) 0 :=
  array_bound tune _ zero_le_one ((hf.and hz).mono fun _ h k => h.1.norm_le _ (h.2 k))

variable {A : ∀ i, ℂ → ModeMat (V i) (D i)}

omit [∀ i, NeZero (D i)] in
theorem lens_bound (tune : Tuned w D η H)
    (ha : ∀ᶠ i in w.U, Lens (f i) (A i))
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    Bound w (fun i => A i (z i)) 0 := by
  apply tune.bound_sqrt.of_norm_le
  filter_upwards [ha] with i hi
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact hi.norm_le _ (hz i)

variable {E : ThermalSystem w} (P : RowMaps E.cold)

def Outer (x y : E V) (f : ∀ i, ℂ → ModeRow (V i) (D i)) (s L : ℝ) : Prop :=
  ∀ z : ∀ i, Fin (D i) → ℂ, (∀ᶠ i in w.U, ∀ k, ‖z i k‖ = 1) →
    loss P M x y s (samples f z) ≤ L

def Inner (x : E V) (f : ∀ i, ℂ → ModeRow (V i) (D i)) (H s L : ℝ) : Prop :=
  ∀ z : ∀ i, Fin (D i) → ℂ, (∀ᶠ i in w.U, ∀ k, ‖z i k‖ ≤ exp (-H)) →
    loss P M x x s (samples f z) ≤ L

section
variable [ShearLaws] [HasHol E] [TightFix E] {x y : E V} {s L : ℝ}

/-- Transfer outer bound through a lens. -/
theorem lens_loss (tune : Tuned w D η H) (hf : ∀ᶠ i in w.U, Calm (f i))
    (ha : ∀ᶠ i in w.U, Lens (f i) (A i))
    (h : Outer P x y f s L) :
    loss P M x y s (fun i => A i 0) ≤ L := by
  refine P.law.maximum (A := M ◇ V)
    (fun i z => (exp (-s/w.temp i) : ℂ) • A i z)
    ?_ (fun z hz => (lens_bound tune ha z hz).moderate.scale (-s))
    _ _ ?_ (fun _ => 0) (by simp)
  · exact ha.mono fun _ hi => analyticOnNhd_const.smul hi.analytic
  intro t ht
  obtain ⟨z,hz⟩ := select (ha.mono fun i hi => hi.boundary _ (ht i))
  have hb := samples_bound tune hf (z := z) (hz.mono fun _ hi k => (hi.1 k).le)
  exact (loss_unitary P x y s hb (fun i => A i (t i)) (hz.mono fun _ hi => hi.2)).le.trans
    (h z (hz.mono fun _ hi => hi.1))

private def bendScale {d : ℕ} (H : ℝ) (j k : Fin d) : ℂ :=
  if k.val < j.val then 1 else ↑(exp (-((j.val:ℝ)*H)))

private theorem discount (x : E V) (s δ η H : ℝ) (hδ : 0 ≤ δ)
    (j : ∀ i, Fin (D i))
    (hlim : Tendsto (fun i => ((j i).val : ℝ) / D i) w.U (𝓝 (δ / η)))
    (hbig : ∀ᶠ i in w.U, δ / w.temp i ≤ ((j i).val : ℝ) * H)
    (A : PostMat (M ◇ V)) (ha : Bound w A 0) :
    loss P M x x s (fun i =>
      (diagonal (bendScale H (j i)) ⊗ₖ (1 : Matrix (V i) (V i) ℂ)) * A i) ≤
      loss P M x x (s+δ) A + shrinkCost η δ := by
  let d (i) := (exp (δ/w.temp i) : ℂ) • bendScale H (j i)
  let bad i := Finset.Iio (j i)
  have hp : Tendsto (fun i => ((bad i).card : ℝ) / (M).dim i) w.U (𝓝 (δ / η)) := by
    refine hlim.congr fun i => ?_
    have : (M).dim i = D i := by change (Fintype.card (Fin (D i)) : ℝ) = _; simp
    rw [this, Fin.card_Iio]
  have hd : ∀ᶠ i in w.U, ∀ k, ‖d i k‖ ≤ exp ((if k ∈ bad i then δ else 0)/w.temp i) := by
    filter_upwards [hbig] with i hi k
    unfold d bad
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    simp only [Finset.mem_Iio, Fin.lt_def, bendScale]
    split
    · simp
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
        ← Real.exp_add, Real.exp_le_exp, zero_div]
      linarith only [hi]
  refine le_trans (le_of_eq ?_) (P.law.diag (E.cold M ⊠ x) x
    (ha.moderate.scale (-(s+δ))) δ bad _ hδ hp d hd)
  apply P.law.congr
  refine .of_forall fun i => ?_
  unfold d
  rw [scale, scale, diagonal_smul, smul_kronecker, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add, ← add_div]
  rw [show -(s+δ) + δ = -s by ring]

/-- Shrink: estimate inner evaluations with *less attenuation* than
outer evaluations. Crucially the cost is small even summed over iterations:
the change in attenuation is paid only on a fraction of the rows. -/
theorem shrink (tune : Tuned w D η H) (hf : ∀ᶠ i in w.U, Calm (f i))
    (s δ : ℝ) (hδ : 0 < δ) (hd : δ < η)
    (h : Outer P x x f (s+δ) L) :
    Inner P x f H s (L + shrinkCost η δ) := by
  obtain ⟨j,hlim,hbig⟩ := tune.exists_low hδ hd
  intro z hz
  obtain ⟨B,hB⟩ := select ((hf.and hz).mono fun i hi =>
    hi.1.compress tune.2.1 (j i).val hi.2)
  have hl : ∀ᶠ i in w.U, Lens (f i) (B i) := hB.mono fun _ hi => hi.1
  have hle : exp (-H) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr tune.2.1.le)
  have hb := samples_bound tune hf (z := z) (hz.mono fun _ hi k => (hi k).trans hle)
  refine le_trans ?_ ((discount P x s δ η H hδ.le j hlim hbig _
    (lens_bound tune hl (fun _ => 0) (by simp))).trans
      (add_le_add_left (lens_loss P tune hf hl h) _))
  refine (loss_unitary P x x s hb _ ?_).ge
  filter_upwards [hB] with i hi
  obtain ⟨U,hu,e⟩ := hi.2
  exact ⟨U,hu,e.symm⟩

end

variable {band : ∀ i, Band (V i)} {menu : Bool → Finset (Mask V)}
variable {target : ∀ i, ModeMat (V i) (D i)}
variable (blue : AnalyticData V D band η H menu target)

theorem end_lens :
    ∃ B : ∀ i, ℂ → ModeMat (V i) (D i), (∀ᶠ i in w.U, Lens (blue.F i) (B i)) ∧
      ∀ᶠ i in w.U, ∃ d : Fin (D i) → ℂ, (∀ k, ‖d k‖ ≤ exp (10000*η / w.temp i)) ∧
        target i = (diagonal d ⊗ₖ 1) * B i 0 := by
  obtain ⟨B,hB⟩ := select (blue.spec.mono fun _ hi => hi.target_calm.extract)
  refine ⟨B, hB.mono (fun _ hi => hi.1), ?_⟩
  filter_upwards [blue.spec,hB] with i hi he
  obtain ⟨c,hc,e⟩ := hi.target_jet
  let r : ℂ := Real.sqrt (D i)
  have hr : 1 ≤ ‖r‖ := by
    unfold r
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.one_le_sqrt]
    exact_mod_cast NeZero.one_le
  have hr0 : r ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hr)
  refine ⟨r⁻¹ • c, fun k => ?_, ?_⟩
  · rw [Pi.smul_apply, norm_smul, norm_inv]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hr)).trans (hc k)
  · rw [e, he.2, diagonal_smul, smul_kronecker, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, mul_inv_cancel₀ hr0, one_smul]

/-- Jet extraction. -/
theorem finish [ShearLaws] [HasHol E] [TightFix E] {x y : E V} {L : ℝ}
    (tune : Tuned w D η H) (h : Outer P x y blue.F 0 L) :
    P.leak (E.cold M ⊠ x) (E.cold M ⊠ y) target ≤ L + 4*(10000*η) := by
  obtain ⟨B,hB,hd⟩ := end_lens blue
  have hb := lens_bound tune hB (fun _ => 0) (by simp)
  have hn : 0 ≤ 10000*η := mul_nonneg (by norm_num) tune.1.le
  have hl := lens_loss P tune (blue.spec.mono fun _ hi => hi.target_calm) hB h
  have he := (loss_diag («M» := mode w D) P x y 0 hb target hn hd).trans (add_le_add_left hl _)
  simpa only [loss, neg_zero, scale_zero] using he
end CauchyEstimate
end OAI.NumberTheory.Transcendence.Schanuel.Leakage
end
end

end

/-!
# Leakage: the return step

Use finite menu success to pass inner estimates to outer estimates,
for either side of the blueprint. Costs do not depend on how many masks
in the menu. This permits arbitrarily small errors in geometric realizations.

-/

@[expose] public section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open CAT Circuit Presentation Filter Matrix Metric Set
open scoped Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}

namespace CauchyEstimate

open Real (exp)

variable {V : ThermalReg w} {D : ι → ℕ}
variable {η H : ℝ}

local notation "M" => mode w D

variable {band : ∀ i, Band (V i)} {menu : Bool → Finset (Mask V)}
variable {target : ∀ i, ModeMat (V i) (D i)}
variable (blue : AnalyticData V D band η H menu target)

/-- For an array of outer samples, a simultaneous choice of return disks. -/
structure Tour (b : Bool) (v : ∀ i, Fin (D i) → ℂ) where
  p : ∀ i, Fin (D i) → ↥(menu b)
  disk : ∀ i, Fin (D i) → ℂ → ModeRow (V i) (D i)
  returns : ∀ᶠ i in w.U, ∀ k, Return i (band i) H (blue.g i) (blue.F i)
    b (v i k) (p i k).val (disk i k)

variable {b : Bool} {v : ∀ i, Fin (D i) → ℂ}

theorem tour (b : Bool) (hv : ∀ᶠ i in w.U, ∀ k, ‖v i k‖ = 1) :
    Nonempty (Tour blue b v) := by
  have : Nonempty ↥(menu b) := by
    obtain ⟨i,hi⟩ := blue.spec.exists
    obtain ⟨m,hm,_⟩ := hi.returns b 1 (by simp)
    exact ⟨⟨m,hm⟩⟩
  obtain ⟨s,hs,ex⟩ := eventually_iff_exists_mem.mp (blue.spec.and hv)
  have h : ∀ i ∈ s, ∀ k, ∃ m : ↥(menu b), ∃ d, Return i (band i) H (blue.g i) (blue.F i)
      b (v i k) m.val d := by
    intro i hi k
    obtain ⟨m,hm,h⟩ := (ex i hi).1.returns b _ ((ex i hi).2 k)
    exact ⟨⟨m,hm⟩,h⟩
  choose! p d hd using h
  exact ⟨⟨p,d,mem_of_superset hs hd⟩⟩

namespace Tour
variable {blue} (r : Tour blue b v)

def stack (i : ι) (z : ℂ) : ModeMat (V i) (D i) :=
  rows (fun k => r.disk i k z)

theorem analytic :
    ∀ᶠ i in w.U, AnalyticOnNhd ℂ (r.stack i) (closedBall 0 1) :=
  r.returns.mono fun _ hi => analytic_rows fun k => (hi k).calm.analytic

theorem bound (tune : Tuned w D η H) (t : ι → ℂ) (ht : ∀ i, ‖t i‖ ≤ 1) :
    Bound w (fun i => r.stack i (t i)) 0 :=
  array_bound tune _ zero_le_one
    (r.returns.mono fun i hi k => (hi k).calm.norm_le _ (ht i))

variable [∀ i, NeZero (D i)]

def bad (z : Circle) : ∀ i, Finset (Fin (D i)) :=
  fails («M» := M) Subtype.val r.p z

theorem mem_bad (z : Circle) (i : ι) (k) :
    k ∈ r.bad z i ↔ z ∉ (r.p i k).val.good :=
  Failure.mem_badRows («M» := M) r.p _ z i k

/-- On failed rows, use the dummy inner sample `0`, recording an additive discrepancy. -/
def delta (z : Circle) (t : ι → Circle) (i : ι) (k : Fin (D i)) :=
  if k ∈ r.bad z i then r.disk i k (t i) - blue.g i 0 else 0

theorem delta_est (z : Circle) (t : ι → Circle) :
    ∀ᶠ i in w.U, ∀ k, ‖r.delta z t i k‖ ≤ 2 ∧ InRow (band i) (r.delta z t i k) := by
  filter_upwards [r.returns, blue.spec] with i hi he k
  unfold delta
  split
  · exact ⟨(norm_sub_le ..).trans (by
      rw [show (2:ℝ) = 1+1 by norm_num]
      exact add_le_add ((hi k).calm.norm_le _ (by simp))
        (he.source_calm.norm_le _ (by simp))),
      ((hi k).band _).sub (he.band _ (by simp))⟩
  · exact ⟨by simp, fun _ => (band i).zero_mem⟩

/-- Each aligned row matches an inner evaluation up to
the failed-row discrepancy and a scalar ribbon. -/
theorem match_rows (z : Circle) (t : ι → Circle) (ht : Tendsto t w.U (𝓝 z)) :
    ∀ᶠ i in w.U, ∀ k, ∃ u : ℂ, ‖u‖ ≤ exp (-H) ∧ ∃ c,
      (route (r.p i k).val z i).symm.pmat ℂ * r.disk i k (t i) =
        blue.g i u + r.delta z t i k + ribbon (V i) c := by
  have hp : ∀ᶠ i in w.U, ∀ j : ↥(menu b), z ∈ j.val.good →
      t i ∈ j.val.good ∧ j.val.perm (t i) = j.val.perm z := by
    rw [eventually_all]
    intro j
    by_cases h : z ∈ j.val.good
    · exact (ht.eventually (j.val.locally_eq z h)).mono (fun _ e _ => e)
    · simp [h]
  filter_upwards [hp,r.returns] with i he hi k
  unfold route delta
  by_cases h : z ∈ (r.p i k).val.good
  · have hk : k ∉ r.bad z i := by rwa [mem_bad, not_not]
    obtain ⟨hg,hp'⟩ := he _ h
    obtain ⟨u,c,hu,_,e⟩ := (hi k).good _ hg
    refine ⟨u,hu,c,?_⟩
    rw [ite_eq_left h, ite_eq_right hk, add_zero, e, ← Matrix.mul_assoc, hp',
      Equiv.pmat_symm_mul, Matrix.one_mul]
  · refine ⟨0, by simp [Real.exp_nonneg], fun _ => 0, ?_⟩
    have hz : ribbon (V i) (fun _ : Fin (D i) => 0) = 0 :=
      Matrix.ext fun _ _ => zero_mul _
    rw [ite_eq_right h, ite_eq_left ((r.mem_bad z i k).mpr h), hz, add_zero, add_sub_cancel,
      Equiv.refl_symm, Equiv.pmat_refl, Matrix.one_mul]

def errors (z : Circle) (t : ι → Circle) : PostMat (M ◇ V) :=
  fun i => rows (r.delta z t i)

def dock (z : Circle) (t : ι → Circle) : PostMat (M ◇ V) :=
  align Subtype.val r.p z (fun i => r.stack i (t i))

theorem matching (z : Circle) (t : ι → Circle) (ht : Tendsto t w.U (𝓝 z)) :
    ∃ u : ∀ i, Fin (D i) → ℂ, ∀ᶠ i in w.U, (∀ k, ‖u i k‖ ≤ exp (-H)) ∧
      ∃ c : Matrix (Fin (D i)) (Fin (D i)) ℂ,
        r.dock z t i = samples blue.g u i + r.errors z t i +
          c ⊗ₖ (1 : Matrix (V i) (V i) ℂ) := by
  obtain ⟨s,hs,h⟩ := eventually_iff_exists_mem.mp (r.match_rows z t ht)
  choose! u hu he using h
  refine ⟨u, ?_⟩
  filter_upwards [hs] with i hi
  choose c hc using he i hi
  refine ⟨hu i hi, Matrix.of c, ?_⟩
  unfold dock align stack samples errors
  rw [paths_back, cross_rows, ← rows_ribbon, ← rows_add, ← rows_add]
  exact congrArg rows (funext hc)

end Tour

variable [∀ i, NeZero (D i)]
variable {E : ThermalSystem w} {P : RowMaps E.cold}
variable {fee : ∀ {A}, E A → E A → ℝ → ℝ}

variable [ShearLaws] [TightFix E] [HasHol E]
variable {blue} {o x y : E V} {s T ζ L : ℝ}

theorem Tour.rim (r : Tour blue b v)
    (tune : Tuned w D η H)
    (tail : P.Tailed fee) (safe : P.BandInvariant band o)
    (hT : 0 ≤ T) (hζ : 0 ≤ ζ)
    (deep : max (fee x o T) (fee o x T) ≤ ζ)
    (hs : 0 ≤ s)
    (inner : Inner P x blue.g H s L)
    (t : ι → Circle) (z : Circle) (ht : Tendsto t w.U (𝓝 z)) :
    loss P M x x s (r.dock z t) ≤
      L + (1000*ζ + 8*T*Real.sqrt (Failure.limit («M» := M) (r.bad z))) := by
  obtain ⟨u,h⟩ := r.matching z t ht
  have hu : ∀ᶠ i in w.U, ∀ k, ‖u i k‖ ≤ exp (-H) :=
    h.mono fun _ hi => hi.1
  have hb := samples_bound tune (blue.spec.mono fun _ hi => hi.source_calm)
    (z := u) (hu.mono fun _ hi k => (hi k).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr tune.2.1.le)))
  have he : Bound w (r.errors z t) 0 :=
    array_bound tune _ (by norm_num : (0:ℝ) ≤ 2)
      ((r.delta_est z t).mono fun _ hi k => (hi k).1)
  have hd : Bound w (r.dock z t) 0 :=
    align_bound _ _ _ (r.bound tune (fun i => (t i : ℂ)) (by simp))
  refine (loss_ribbon P x hs (hb.add he) hd (h.mono fun _ hi => hi.2)).ge.trans ?_
  refine (loss_add P x x s hb he).trans (add_le_add (inner u hu) ?_)
  refine loss_few P tail safe x hs hT hζ deep he ?_ _ ?_
  · exact (r.delta_est z t).mono fun _ hi => inBand_rows fun k => (hi k).2
  · exact .of_forall fun i k hk a b => by simp [errors,rows_apply,delta,hk]

theorem Tour.center (r : Tour blue b v) (x y : E V)
    (tune : Tuned w D η H) (hs : 0 ≤ s)
    (hv : ∀ᶠ i in w.U, ∀ k, ‖v i k‖ = 1) :
    loss P M x (if b then y else x) s (samples (if b then blue.F else blue.g) v) ≤
    loss P M x (if b then y else x) s (fun i => r.stack i 0) := by
  have hb := r.bound tune (fun _ => 0) (by simp)
  cases b with
  | false =>
    have ha := samples_bound tune (blue.spec.mono fun _ hi => hi.source_calm)
      (z := v) (hv.mono fun _ hi k => (hi k).le)
    refine (loss_ribbon P x hs ha hb ?_).le
    filter_upwards [r.returns] with i hi
    choose c _ hc using fun k => (hi k).source rfl
    refine ⟨Matrix.of c, ?_⟩
    rw [← rows_ribbon, samples, ← rows_add]
    exact congrArg rows (funext hc)
  | true =>
    refine (loss_diag («M» := M) P x y s hb (samples blue.F v) (le_refl 0) ?_).trans ?_
    · filter_upwards [r.returns] with i hi
      choose d hd he using fun k => (hi k).target rfl
      refine ⟨d, by simpa using hd, ?_⟩
      rw [stack, diag_rows]
      exact congrArg rows (funext he)
    · simp

variable {t B τ ω : ℝ}

theorem rebound (tune : Tuned w D η H) (tail : P.Tailed fee)
    (q : ErrorBudget η t T B ζ τ ω)
    (safe : P.BandInvariant band o)
    (deep : max (fee x o T) (fee o x T) ≤ ζ)
    (success : ∀ b, ∀ m ∈ menu b,
      m.Success x (if b then y else x) (fun z => run (MatrixIso.perm (m.perm z)) x) B τ ω)
    (hs : 0 ≤ s)
    (inner : Inner P x blue.g H s L) (b : Bool) :
    Outer P x (if b then y else x) (if b then blue.F else blue.g)
      s (L + returnCost B T ζ τ ω) := by
  intro v hv
  obtain ⟨r⟩ := tour blue b hv
  refine (r.center x y tune hs hv).trans ?_
  exact masked («M» := M) Subtype.val r.p P x (if b then y else x)
    q.B_pos.le q.T_pos.le q.tau_pos.le q.omega_pos
    (fun j => success b j.val j.property)
    r.stack r.analytic (r.bound tune) s L ζ
    (r.rim tune tail safe q.T_pos.le q.zeta_pos.le deep hs inner)

omit [TightFix E] [HasHol E] in
theorem terminal (tune : Tuned w D η H) (tail : P.Tailed fee)
    (safe : P.BandInvariant band o)
    (ht : 0 ≤ t)
    (short : max (fee x o t) (fee o x t) ≤ η) :
    Outer P x x blue.g (2*t) (1000*η) := by
  intro v hv
  have hb := samples_bound tune (blue.spec.mono fun _ hi => hi.source_calm)
    (z := v) (hv.mono fun _ hi k => (hi k).le)
  refine transfer P tail safe x ht tune.1.le short hb ?_
  filter_upwards [hv,blue.spec] with i hi he
  exact inBand_rows fun k => he.band _ (hi k).le

end CauchyEstimate
open CauchyEstimate

/-- Cauchy's bound from the elementary leakage laws. -/
theorem CauchyBound.of_estimates [ShearLaws] : CauchyBound where
  of_span P _ _ _ _ p hb o fix := safe_of_span P p hb o fix
  estimate P _ tail _ _ _ _ η H _ _ blue tune _ _ _ _ _ _ q o x y safe short deep success := by
    obtain ⟨L,hl,hb⟩ := q.iterate (Inner P x blue.g H) (Outer P x x blue.g)
      (terminal tune tail safe q.t_pos.le short)
      (fun _ _ hs h => rebound tune tail q safe deep success hs h false)
      (fun s δ _ _ hδ hd h => shrink P tune
        (blue.spec.mono fun _ hi => hi.source_calm) s δ hδ hd h)
    refine (finish P blue tune (rebound tune tail q safe deep success (le_refl 0) hl true)).trans ?_
    linarith only [hb,q.eta_pos]
