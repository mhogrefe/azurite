/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Leakage/Submean.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Leakage.Diagonal
public import Azurite.Theory.Schanuel.Schanuel.Leakage.Basic
import Azurite.Theory.Schanuel.Schanuel.Leakage.AnalyticData

set_option linter.all false -- as in the upstream build

section

/-!
# Shears as Doors and elementary laws

The shear of a moderate family has determinant one, but use something simpler
than treating general determinant-one gates. Tight shears are immediate.
Now conjugate by a two-level diagonal matrix. This has the advantage of giving the basic
`scale` effect too.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open Filter Topology Presentation Circuit Matrix
open scoped Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}

namespace Derive

open CAT OAI.Analysis.BlockShear

variable {E : ThermalSystem w} {A B : ThermalReg w}

def boost (A : ThermalReg w) (r : ℝ) : double w ◇ A ⇝ double w ◇ A :=
  (binaryScale w r).gate ⨷ idG

private lemma boost_mat (A : ThermalReg w) (r : ℝ) (i : ι) :
    (boost A r).mat i =
      diagonal (fun j => (Real.exp ((binaryScale w r).score i j.1 / w.temp i) : ℂ)) := by
  ext ⟨j, x⟩ ⟨k, y⟩
  simp [boost, TwoLevel.gate_mat, diagonal_apply, Matrix.one_apply, mul_ite,
    ← ite_and, and_comm]

lemma boost_lower (A : ThermalReg w) (r : ℝ) (f : PostMat A) (i : ι) :
    (boost A r).mat i * lower (f i) =
      lower (scale w r f i) * (boost A r).mat i := by
  rw [boost_mat, binaryScale_score]
  ext ⟨j, x⟩ ⟨k, y⟩
  change Fin 2 at j k
  rw [diagonal_mul, mul_diagonal]
  fin_cases j <;> fin_cases k <;>
    simp [lower, blocks_00, blocks_01, blocks_10, blocks_11, Matrix.one_apply, mul_ite, ite_mul, -Complex.ofReal_exp]

  rw [mul_comm (scale w r f i x y), scale, Matrix.smul_apply, smul_eq_mul,
    ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, ← add_div,
    show -(r/2)+r = r/2 from by ring]

lemma lower_cost {f : PostMat A} (hf : Bound w f 0) :
    Bound w (fun i => lower (f i)) 0 := by
  simp only [lower_single]
  apply (bound_one w).add
  simpa only [zero_add] using (bound_const w (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℂ))).kronecker hf

def tightShear {f : PostMat A} (hf : Bound w f 0) : double w ◇ A ⇝ double w ◇ A where
  mat i := lower (f i)
  back i := lower (-f i)
  ok := .tight
    (fun _ => by rw [← lower_add, add_neg_cancel, lower_zero])
    (fun _ => by rw [← lower_add, neg_add_cancel, lower_zero])
    (lower_cost hf) (lower_cost hf.neg)

private lemma existsIso {f : PostMat A} (hf : Moderate w f) :
    ∃ g : double w ◇ A ⇝ double w ◇ A, ∀ i, g.mat i = lower (f i) := by
  obtain ⟨r, hf⟩ := hf
  have hb : Bound w (scale w (-r) f) 0 := by simpa using hf.scale (-r)
  refine ⟨(invG (boost A r)) ⨟ tightShear hb ⨟ boost A r, fun i => ?_⟩
  rw [MatrixIso.mat_seq, MatrixIso.mat_seq, MatrixIso.mat_invG]
  change _ * lower _ * _ = _
  rw [boost_lower, scale_scale, add_neg_cancel, scale_zero, Matrix.mul_assoc,
    MatrixIso.forward, Matrix.mul_one]

lemma matrix (A : ThermalReg w) {f : PostMat A} (hf : Moderate w f) (i : ι) :
    (shear A f).mat i = lower (f i) := by
  rw [shear, dite_eq_left (And.intro hf (existsIso hf))]
  exact Classical.choose_spec (existsIso hf) i

lemma boost_shear (A : ThermalReg w) {f : PostMat A} (hf : Moderate w f) (r : ℝ) :
    shear A f ⨟ boost A r = boost A r ⨟ shear A (scale w r f) := by
  apply MatrixIso.ext; funext i
  rw [MatrixIso.mat_seq, MatrixIso.mat_seq, matrix A hf, matrix A (hf.scale r), boost_lower]

lemma mul_shear (A : ThermalReg w) {f g : PostMat A} (hf : Moderate w f)
    (hg : Moderate w g) :
    shear A g ⨟ shear A f = shear A (fun i => f i + g i) := by
  apply MatrixIso.ext; funext i
  rw [MatrixIso.mat_seq, matrix A hf, matrix A hg, matrix A (hf.add hg), lower_add]

lemma shear_zero (A : ThermalReg w) : shear A (fun _ => 0) = idG := by
  apply MatrixIso.ext; funext i
  rw [MatrixIso.mat_idG, matrix A (moderate_zero w), lower_zero]

/-! ## Gate displacements -/

def cost (g : A ⇝ A) (x : E A) : ℝ := dist x (run g x)

lemma cost_conj (g : A ⇝ A) (h : B ⇝ B) (s : A ⇝ B)
    (hh : g ⨟ s = s ⨟ h) (x : E A) :
    cost h (run s x) = cost g x := by
  rw [cost, cost, ← run_seq, ← hh, run_seq, dist_run]

lemma cost_inv (g : A ⇝ A) (x : E A) :
    cost (invG g) x = cost g x := by
  rw [cost, ← dist_run g, run_inv', dist_comm]
  rfl

lemma cost_lip (g : A ⇝ A) (x y : E A) :
    cost g x ≤ cost g y + 2 * dist x y := by
  unfold cost
  calc
    _ ≤ dist x y + dist y (run g y) + dist (run g y) (run g x) :=
      dist_triangle4 ..
    _ = _ := by rw [dist_run, dist_comm y x]; ring

lemma cost_seq (g h : A ⇝ A) (x : E A) :
    cost (g ⨟ h) x ≤ cost h x + cost g x := by
  rw [cost, run_seq, cost, cost, ← dist_run h x (run g x)]
  exact dist_triangle ..

variable (P : RowMaps E.cold)

lemma cost_shear (x y : E A) (f : PostMat A) :
    cost (shear A f) (P.paste x y) = P.leak x y f := rfl

lemma nonneg (x y : E A) (f : PostMat A) :
    0 ≤ P.leak x y f := dist_nonneg

lemma lip (x y x' y' : E A) (f : PostMat A) :
    P.leak x y f ≤ P.leak x' y' f + 2 * max (dist x x') (dist y y') :=
  (cost_lip (shear A f) (P.paste x y) (P.paste x' y')).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (P.dist_paste_le ..) (by norm_num)))

lemma fallback (x y : E A) {f : PostMat A} (hf : ¬ Moderate w f) :
    P.leak x y f = 0 := by
  rw [RowMaps.leak, shear, dite_eq_right (mt And.left hf), run_id, dist_self]

lemma congr (x y : E A) {f g : PostMat A} (h : ∀ᶠ i in w.U, f i = g i) :
    P.leak x y f = P.leak x y g := by
  by_cases hf : Moderate w f
  · unfold RowMaps.leak
    apply congrArg _
    apply E.run_congr
    filter_upwards [h] with i hi
    rw [matrix A hf, matrix A (hf.congr h), hi]
  · rw [fallback P x y hf, fallback P x y (mt (fun hg => hg.congr (h.mono fun _ e => e.symm)) hf)]

lemma zero (x y : E A) :
    P.leak x y (fun _ => 0) = 0 := by
  rw [RowMaps.leak, shear_zero, run_id, dist_self]

lemma add (x y : E A) {f g : PostMat A} (hf : Moderate w f) (hg : Moderate w g) :
    P.leak x y (fun i => f i + g i) ≤ P.leak x y f + P.leak x y g := by
  rw [← cost_shear, ← mul_shear A hf hg]
  exact cost_seq ..

lemma paste_chord (x y x' y' : E A) (t : unitInterval) :
    P.paste (chord x x' t) (chord y y' t) = chord (P.paste x y) (P.paste x' y') t := by
  have ht : 0 ≤ 1 - (t:ℝ) := sub_nonneg.mpr t.prop.2
  apply eq_chord
  · refine le_of_sq_le_sq ?_ (mul_nonneg t.prop.1 dist_nonneg)
    rw [P.dist_paste_sq, mul_pow, P.dist_paste_sq, dist_chord_left, dist_chord_left]
    exact le_of_eq (by ring)
  · refine le_of_sq_le_sq ?_ (mul_nonneg ht dist_nonneg)
    rw [P.dist_paste_sq, mul_pow, P.dist_paste_sq, dist_chord_right, dist_chord_right]
    exact le_of_eq (by ring)

lemma chord_leak (x y x' y' : E A) (f : PostMat A) (t : unitInterval) :
    P.leak (CAT.chord x x' t) (CAT.chord y y' t) f ≤
      (1 - (t:ℝ)) * P.leak x y f + (t:ℝ) * P.leak x' y' f := by
  unfold RowMaps.leak
  rw [paste_chord, (isometry_run _).map_chord]
  exact dist_chord_le ..

lemma boost_cost (x y : E A) (r : ℝ) :
    cost (boost A r) (P.paste x y) ≤ |r| / 2 := by
  have hs : (cost (boost A r) (P.paste x y)) ^ 2 = r^2 * (1/2) * (1 - 1/2) := by
    let p (i : ι) : double w i → Fin 2 := id
    let s : Fin 2 → ℝ := ![-(r/2), r/2]
    have he : (binaryScale w r).score = fun i j => s (p i j) :=
      funext fun i => binaryScale_score w r i
    refine tendsto_nhds_unique (P.dist_dial_paint_sq p s (binaryScale w r).gate ?_ ![x,y]) ?_
    · rw [← he]
      exact .of_forall fun _ => rfl
    · have h := (binaryScale w r).variance
      rw [he] at h
      exact h
  apply le_of_sq_le_sq _ (by positivity)
  rw [hs, div_pow, sq_abs]
  exact le_of_eq (by ring)

lemma scale_leak (x y : E A) {f : PostMat A} (hf : Moderate w f) (r : ℝ) :
    P.leak x y (scale w r f) ≤ P.leak x y f + |r| := by
  rw [← cost_shear, ← cost_shear]
  apply (cost_lip _ _ (run (boost A r) (P.paste x y))).trans
  rw [cost_conj _ _ _ (boost_shear A hf r)]
  refine add_le_add le_rfl ?_
  change 2 * cost _ _ ≤ _
  linarith [boost_cost P x y r]

lemma par (x y : E A) (z : E B) {f : PostMat A} (hf : Moderate w f) :
    P.leak (x ⊠ z) (y ⊠ z) (fun i => f i ⊗ₖ (1 : Matrix (B i) (B i) ℂ)) =
      P.leak x y f := by
  rw [← cost_shear, P.paste_pack, cost_conj (shear A f ⨷ idG)]
  · rw [cost, run_par, run_id, dist_pack_right]
    rfl
  apply MatrixIso.ext; funext i
  rw [MatrixIso.mat_seq, MatrixIso.mat_seq, MatrixIso.mat_assocG, MatrixIso.mat_par, MatrixIso.mat_idG,
      matrix A hf, matrix (A ◇ B) (hf.kronecker (moderate_one w (N := B))),
      Equiv.pmat_mul, Equiv.mul_pmat]
  ext ⟨j, a, b⟩ ⟨⟨k, a'⟩, b'⟩
  change Fin 2 at j k
  fin_cases j <;> fin_cases k <;>
    simp [lower, blocks_00, blocks_01, blocks_10, blocks_11,
      Matrix.one_apply, ← ite_and, and_comm]

lemma cold [TightFix E] (A : ThermalReg w) {f : PostMat A} (hf : Bound w f 0) :
    P.leak (E.cold A) (E.cold A) f = 0 := by
  have h : shear A f = tightShear hf :=
    MatrixIso.ext (funext (matrix A hf.moderate))
  rw [RowMaps.leak, h, P.paste_self, E.pack_cold, TightFix.run_tight]
  · exact dist_self _
  · exact lower_cost hf
  · exact lower_cost hf.neg

lemma mode [TightFix E] (M : ThermalReg w) (x : E A) {f : PostMat M}
    (hf : Bound w f 0) :
    P.leak (E.cold M ⊠ x) (E.cold M ⊠ x)
      (fun i => f i ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) = 0 :=
  (par P _ _ x hf.moderate).trans (cold P M hf)

private lemma cost_two {c : ι → ℂ} (hc : Bound w c 0) :
    Bound w (fun i => !![1, 0; c i, 1]) 0 := by
  let k : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
  have hk := hc.smul (bound_const w k)
  rw [add_zero] at hk
  refine ((bound_one w).add hk).congr (.of_forall fun i => ?_)
  ext a b
  fin_cases a <;> fin_cases b <;> simp [k]

private def shot {c : ι → ℂ} (hc : Bound w c 0) : double w ⇝ double w where
  mat i := !![1, 0; c i, 1]
  back i := !![1, 0; -c i, 1]
  ok := .tight
    (fun _ => by ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (fun _ => by ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
    (cost_two hc) (cost_two hc.neg)

private lemma shear_shot (A : ThermalReg w) {c : ι → ℂ} (hc : Bound w c 0) :
    shear A (fun i => c i • 1) = shot hc ⨷ idG := by
  apply MatrixIso.ext; funext i
  rw [matrix A (hc.smul (bound_one w (N := A))).moderate, MatrixIso.mat_par, MatrixIso.mat_idG]
  ext ⟨j, a⟩ ⟨k, a'⟩
  change Fin 2 at j k
  fin_cases j <;> fin_cases k <;>
    simp [shot, lower, blocks_00, blocks_01, blocks_10, blocks_11]

lemma one [TightFix E] (x : E A) : P.leak x x (fun _ => 1) = 0 := by
  have hc := bound_const w (1 : ℂ)
  have h : shear A (fun _ => 1) = shot hc ⨷ idG := by
    simpa only [one_smul] using (shear_shot A hc)
  rw [RowMaps.leak, P.paste_self, h, run_par, run_id,
    TightFix.run_tight (shot hc) (cost_two hc) (cost_two hc.neg)]
  exact dist_self _

lemma fee {fee : ∀ {A}, E A → E A → ℝ → ℝ}
    (tail : P.Tailed fee) (x y : E A) {t : ℝ} (ht : 0 ≤ t) :
    P.leak x y (Leakage.scale w (-t) (fun _ => 1)) ≤ 2 * fee x y t := by
  have hc := (bound_rate w (-t)).mono (neg_nonpos.mpr ht)
  unfold RowMaps.leak
  have h : shear A (scale w (-t) (fun _ => 1)) = shot hc ⨷ idG :=
    shear_shot A hc
  rw [h]
  exact tail.shear _ _ ht _ (.of_forall fun _ => rfl)

end Derive

end OAI.NumberTheory.Transcendence.Schanuel.Leakage
end
end

end

/-!
# Leakage submean, contraction and burst estimate
-/

public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open Filter Topology Presentation Circuit Matrix
open scoped Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}

namespace Derive

open CAT OAI.Analysis.BlockShear

variable {E : ThermalSystem w} {A B : ThermalReg w}

open MeasureTheory Metric

variable (P : RowMaps E.cold)

private lemma analytic_lower {m : Type*} [Fintype m] [DecidableEq m]
    {f : ℂ → Matrix m m ℂ} {s : Set ℂ} (hf : AnalyticOnNhd ℂ f s) :
    AnalyticOnNhd ℂ (fun z => lower (f z)) s := by
  refine analyticOnNhd_l2.mpr ?_
  rintro ⟨j, a⟩ ⟨k, b⟩
  simp only [lower_single, Matrix.add_apply, kroneckerMap_apply]
  exact analyticOnNhd_const.add (analyticOnNhd_const.mul (analyticOnNhd_l2.mp hf a b))

lemma major [HasHol E] {A : ThermalReg w}
    (f : ∀ i, ℂ → Matrix (A i) (A i) ℂ)
    (hf : ∀ᶠ i in w.U, AnalyticOnNhd ℂ (f i) (closedBall 0 1))
    (hm : ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) → Moderate w (fun i => f i (z i)))
    (x y : C(Circle, E A)) (c : C(Circle, ℝ))
    (h : ∀ (z : ι → Circle) (p : Circle), Tendsto z w.U (𝓝 p) →
      P.leak (x p) (y p) (fun i => f i (z i)) ≤ c p) :
    P.leak (wCenter x) (wCenter y) (fun i => f i 0) ≤ ∫ z, c z ∂circleMeasure := by
  let l : C(Circle, E (double w ◇ A)) :=
    ⟨fun p => P.paste (x p) (y p),
      P.wMap_paste.continuous.comp (x.continuous.prodMk y.continuous)⟩
  rw [RowMaps.leak, P.wMap_paste.map x y l (fun _ => rfl), dist_comm]
  refine HasHol.major (fun i z => lower (f i z)) ?_
    (fun z => shear A (fun i => f i (z i))) ?_ l l c ?_
  · filter_upwards [hf] with i hi
    exact ⟨(analytic_lower hi).continuousOn, (analytic_lower hi).mono ball_subset_closedBall⟩
  · exact fun z hz => .of_forall (matrix A (hm z hz))
  · intro z p hz
    rw [dist_comm]
    exact h z p hz

lemma maximum [HasHol E] {A : ThermalReg w}
    (f : ∀ i, ℂ → Matrix (A i) (A i) ℂ)
    (hf : ∀ᶠ i in w.U, AnalyticOnNhd ℂ (f i) (closedBall 0 1))
    (hm : ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) → Moderate w (fun i => f i (z i)))
    (x y : E A) {C : ℝ}
    (h : ∀ z : ι → ℂ, (∀ i, ‖z i‖ = 1) →
      P.leak x y (fun i => f i (z i)) ≤ C)
    (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    P.leak x y (fun i => f i (z i)) ≤ C := by
  have ha : ∀ᶠ i in w.U,
      AnalyticOnNhd ℂ (fun t => f i (sandwich (z i) t)) (closedBall 0 1) := by
    filter_upwards [hf] with i hi
    refine hi.comp (sandwich_analytic (z i)) ?_
    intro t ht
    rw [mem_closedBall_zero_iff] at ht ⊢
    exact sandwich_le (hz i) ht
  have hi := major P _ ha
    (fun t ht => hm (fun i => sandwich (z i) (t i)) (fun i => sandwich_le (hz i) (ht i)))
    (.const _ x) (.const _ y) (.const _ C)
    (fun t _ _ => h _ (fun i => sandwich_norm (hz i) (Circle.norm_coe _)))
  simpa only [wCenter_const, sandwich_zero, ContinuousMap.const_apply, integral_const,
    probReal_univ, one_smul] using hi

/-! ## Mode effects -/

-- Here we take the postcomposition law as input; established separately.
@[expose] def PostLaw : Prop :=
  ∀ {A : ThermalReg w} (t : A ⇝ A) (x y : E A)
    (_ : Moderate w t.mat) {f : PostMat A} (_ : Moderate w f),
    P.leak x (run t y) (fun i => t.mat i * f i) = P.leak x y f

variable (law : PostLaw P) {M : ThermalReg w}

private lemma mod_act (g : M ⇝ M) (hg : Moderate w g.mat) :
    Moderate w ((g ⨷ idG) : M ◇ A ⇝ M ◇ A).mat := by
  refine (hg.kronecker (moderate_one w (N := A))).congr (.of_forall fun i => ?_)
  rw [MatrixIso.mat_par, MatrixIso.mat_idG]

include law in
private lemma post_mode (g : M ⇝ M) (hg : Moderate w g.mat)
    (x : E (M ◇ A)) (y : E A)
    {f : PostMat (M ◇ A)} (hf : Moderate w f) :
    P.leak x (run g (E.cold M) ⊠ y)
      (fun i => (g.mat i ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) * f i) =
      P.leak x (E.cold M ⊠ y) f := by
  have h := law _ x (E.cold M ⊠ y) (mod_act g hg) hf
  rw [run_par, run_id] at h
  simpa only [MatrixIso.mat_par, MatrixIso.mat_idG] using h

private lemma findUnitary (u : PostMat M)
    (hu : ∀ᶠ i in w.U, (u i)ᴴ * u i = 1) :
    ∃ g : M ⇝ M, Bound w g.mat 0 ∧ Bound w g.back 0 ∧
      ∀ᶠ i in w.U, u i = g.mat i := by
  classical
  let v : PostMat M := fun i => if (u i)ᴴ * u i = 1 then u i else 1
  have inv (i : ι) : star (v i) * v i = 1 := by
    unfold v
    split
    · exact ‹_›
    · simp
  have hv : Bound w v 0 := by
    refine bound_of_const 1 (.of_forall fun i => ?_)
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq, ← CStarRing.norm_star_mul_self, inv, one_pow]
    exact le_of_eq (norm_one)
  have hb : Bound w (fun i => star (v i)) 0 :=
    hv.of_norm_le (.of_forall fun i => (norm_star _).le)
  let g : M ⇝ M :=
    { mat := v
      back := fun i => star (v i)
      ok := .tight (fun i => mul_eq_one_comm.mpr (inv i)) inv hv hb }
  exact ⟨g, hv, hb, hu.mono fun i hi => (ite_eq_left hi).symm⟩

include law in
lemma unitary [TightFix E] {M A : ThermalReg w}
    (x : E (M ◇ A)) (y : E A) (u : PostMat M)
    (hu : ∀ᶠ i in w.U, (u i)ᴴ * u i = 1) {f : PostMat (M ◇ A)} (hf : Moderate w f) :
    P.leak x (E.cold M ⊠ y)
      (fun i => (u i ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) * f i) =
    P.leak x (E.cold M ⊠ y) f := by
  obtain ⟨g, hg, hb, hu⟩ := findUnitary u hu
  have hp := post_mode P law g hg.moderate x y hf
  rw [TightFix.run_tight g hg hb] at hp
  refine Eq.trans (congr P x _ ?_) hp
  filter_upwards [hu] with i hi
  rw [hi]

private lemma diag_unitary {m : Type} [DecidableEq m] [Fintype m]
    (d : m → ℂ) (h : ∀ j, ‖d j‖ = 1) :
    (diagonal d)ᴴ * diagonal d = 1 := by
  ext j k
  rw [mul_diagonal, conjTranspose_apply]
  by_cases e : j = k
  · subst k; simp [Complex.conj_mul', h]
  · simp [one_apply, e, Ne.symm e]

private lemma analytic_door {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (d : m → ℂ) (f : Matrix (m × n) (m × n) ℂ) :
    AnalyticOnNhd ℂ (fun z =>
      (diagonal (fun j => sandwich (d j) z) ⊗ₖ (1 : Matrix n n ℂ)) * f)
      (closedBall 0 1) := by
  refine AnalyticOnNhd.mul ?_ analyticOnNhd_const
  refine analyticOnNhd_l2.mpr ?_
  rintro ⟨j, a⟩ ⟨k, b⟩
  simp only [kroneckerMap_apply]
  refine AnalyticOnNhd.mul ?_ analyticOnNhd_const
  by_cases e : j = k
  · subst k; simp only [diagonal_apply_eq]; exact sandwich_analytic _
  · simp only [diagonal_apply_ne _ e]
    exact analyticOnNhd_const

include law in
lemma contract [HasHol E] [TightFix E]
    (x : E (M ◇ A)) (y : E A)
    {f : PostMat (M ◇ A)} (hf : Moderate w f)
    (d : ∀ i, M i → ℂ) (hd : ∀ i j, ‖d i j‖ ≤ 1) :
    P.leak x (E.cold M ⊠ y)
      (fun i => (diagonal (d i) ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) * f i) ≤
    P.leak x (E.cold M ⊠ y) f := by
  let u (i : ι) (z : ℂ) := diagonal (fun j => sandwich (d i j) z)
  let F (i : ι) (z : ℂ) := (u i z ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) * f i
  have he : ∀ i, F i 0 = (diagonal (d i) ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) * f i := by
    simp only [F, u, sandwich_zero, implies_true]
  simp only [← he]
  refine maximum P (A := M ◇ A) F (.of_forall fun i => ?_) ?_ x _ ?_ (fun _ => 0) (by simp)
  · exact analytic_door (d i) (f i)
  · intro z hz
    have hu : Bound w (fun i => u i (z i)) 0 := by
      refine bound_diagonal (.of_forall fun i j => ?_)
      rw [zero_div, Real.exp_zero]
      exact sandwich_le (hd i j) (hz i)
    exact (hu.moderate.kronecker (moderate_one w (N := A))).mmul hf
  · intro z hz
    refine (unitary P law x y (fun i => u i (z i)) ?_ hf).le
    exact .of_forall fun i => diag_unitary _ fun j => sandwich_norm (hd i j) (hz i)

include P in
lemma burst_cost (b : TwoLevel M) (hs : 0 ≤ b.S) (y : E A) :
    dist (E.cold M ⊠ y) (run b.gate (E.cold M) ⊠ y) ≤ b.S * Real.sqrt b.ρ := by
  let p (i : ι) (j : M i) := decide (j ∈ b.bad i)
  let s (c : Bool) := (if c then b.S else 0) - b.S * b.ρ
  have he : (fun i j => s (p i j)) = b.score := by
    ext i j
    simp [s, p, TwoLevel.score]
  have hm := P.dist_dial_paint_sq p s b.gate (by rw [he]; exact .of_forall fun _ => rfl)
    (fun _ => y)
  rw [P.paint_const, run_par, run_id] at hm
  have hv := b.variance
  rw [← he] at hv
  apply le_of_sq_le_sq _ (by positivity)
  rw [tendsto_nhds_unique hm hv, mul_pow, Real.sq_sqrt b.frac_nonneg]
  exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) b.frac_nonneg)
    (sub_le_self _ b.frac_nonneg)

include law in
lemma burst (b : TwoLevel M) (hs : 0 ≤ b.S)
    (x : E (M ◇ A)) (y : E A)
    {f : PostMat (M ◇ A)} (hf : Moderate w f) :
    P.leak x (E.cold M ⊠ y)
      (fun i => (b.gate.mat i ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) * f i) ≤
    P.leak x (E.cold M ⊠ y) f + 2 * (b.S * Real.sqrt b.ρ) := by
  apply (lip P x _ x (run b.gate (E.cold M) ⊠ y) _).trans
  rw [post_mode P law _ b.bound_gate.moderate x y hf,
    dist_self, max_eq_right dist_nonneg]
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (burst_cost P b hs y) (by norm_num))

include law in
lemma diag [TightFix E] [HasHol E] {M A : ThermalReg w}
    (x : E (M ◇ A)) (y : E A)
    {f : PostMat (M ◇ A)} (hf : Moderate w f)
    (S : ℝ) (bad : ∀ i, Finset (M i)) (ρ : ℝ)
    (hs : 0 ≤ S) (hp : Tendsto (fun i => ((bad i).card : ℝ) / M.dim i) w.U (𝓝 ρ))
    (d : ∀ i, M i → ℂ)
    (hd : ∀ᶠ i in w.U, ∀ j, ‖d i j‖ ≤ Real.exp ((if j ∈ bad i then S else 0) / w.temp i)) :
    P.leak x (E.cold M ⊠ y)
      (fun i => (diagonal (d i) ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) * f i) ≤
    P.leak x (E.cold M ⊠ y) f + 4 * S * Real.sqrt ρ := by
  let b : TwoLevel M := ⟨S, bad, ρ, hp⟩
  obtain ⟨c, hc, h⟩ := b.factor d hd
  let g := scale w (S*ρ) f
  let G : PostMat (M ◇ A) := fun i =>
    (b.gate.mat i ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) * g i
  have hg : Moderate w g := hf.scale _
  have hG : Moderate w G :=
    (b.bound_gate.moderate.kronecker (moderate_one w (N := A))).mmul hg
  have hρ : 0 ≤ ρ := b.frac_nonneg
  calc
    _ = P.leak x (E.cold M ⊠ y) (fun i =>
          (diagonal (c i) ⊗ₖ (1 : Matrix (A i) (A i) ℂ)) * G i) := by
      apply congr
      filter_upwards [h] with i hi
      dsimp only [G, g]
      rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hi,
        scale, scale, smul_kronecker, Matrix.smul_mul, Matrix.mul_smul]
    _ ≤ P.leak x (E.cold M ⊠ y) G := contract P law x y hG c hc
    _ ≤ P.leak x (E.cold M ⊠ y) g + 2 * (S * Real.sqrt ρ) := burst P law b hs x y hg
    _ ≤ (P.leak x (E.cold M ⊠ y) f + |S*ρ|) + 2 * (S * Real.sqrt ρ) :=
      add_le_add (scale_leak P x _ hf _) le_rfl
    _ ≤ _ := by
      have hp : ρ ≤ Real.sqrt ρ :=
        Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_right hρ b.frac_le)
      rw [abs_of_nonneg (mul_nonneg hs hρ)]
      linarith [mul_nonneg hs (Real.sqrt_nonneg ρ), mul_le_mul_of_nonneg_left hp hs]

end Derive

end OAI.NumberTheory.Transcendence.Schanuel.Leakage
