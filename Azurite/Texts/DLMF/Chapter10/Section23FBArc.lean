/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section23FBContour
public import Azurite.Texts.DLMF.Chapter10.Section23FBZeros
public import Azurite.Texts.DLMF.Chapter10.Section23FBWeak

@[expose] public section

/-!
# DLMF §10.23(iii): the arc term of the Fourier–Bessel kernel

On the arc of radius `R = (k + ½ν + ¼)π` the integrand of `fb_contour` is `O(e^{−(1−x)ℑz})`, so the arc
integral `fbK` is bounded uniformly in `0 < t ≤ 1` (`exists_arc_bound`); and
`∫_0^b t^{ν+½}(tz)^{1/2}J_ν(tz)dt = b^{ν+½}(bz)^{1/2}J_{ν+1}(bz)/z` gains a factor `1/R`. Hence
`∫_0^1 F(t)Re fbK dt → 0` for every integrable `F` (`tendsto_fbK`).
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real

namespace Azurite.DLMF

theorem integrableOn_of_norm_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {f : α → ℂ} {M : ℝ} (hs : μ s ≠ ⊤) (hf : AEStronglyMeasurable f (μ.restrict s))
    (h : ∀ᵐ x ∂(μ.restrict s), ‖f x‖ ≤ M) : IntegrableOn f s μ := by
  haveI : IsFiniteMeasure (μ.restrict s) := ⟨by
    rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 hs⟩
  exact (integrable_const M).mono' hf h

theorem exists_sJ_exp_bound {ν : ℝ} (hν : -(1 / 2) ≤ ν) : ∃ A : ℝ, 0 ≤ A ∧ ∀ z ∈ quadI,
    ‖sJ ν z‖ ≤ A * Real.exp z.im := by
  obtain ⟨C, hC0, hC⟩ := exists_sJ_bound ν
  refine ⟨2 * C, by positivity, fun z hz => ?_⟩
  have := hC z hz
  rw [min_eq_right (by linarith), Real.rpow_zero] at this
  linarith

/-- The arc integrand with `(tz)^{1/2}J_ν(tz)` replaced by `p`. -/
noncomputable def fbW (ν x : ℝ) (z p : ℂ) : ℂ := I * z * (sJ ν (x * z) * p * sH ν z / sJ ν z)

theorem exists_arc_bound {ν x : ℝ} (hν : -(1 / 2) ≤ ν) (hx : 0 < x) (hx1 : x < 1) :
    ∃ (B : ℝ) (k₀ : ℕ), 0 ≤ B ∧ ∀ k ≥ k₀, 1 ≤ fbRad ν k ∧
      (∀ θ ∈ Icc (0 : ℝ) (π / 2), sJ ν (arcPt (fbRad ν k) θ) ≠ 0) ∧
      ∀ D : ℝ, 0 ≤ D → ∀ P : ℝ → ℂ,
        (∀ θ ∈ Icc (0 : ℝ) (π / 2), ‖P θ‖ ≤ D * Real.exp (arcPt (fbRad ν k) θ).im) →
        (∀ θ ∈ Icc (0 : ℝ) (π / 2), ‖fbW ν x (arcPt (fbRad ν k) θ) (P θ)‖ ≤ B * D * fbRad ν k) ∧
        ‖∫ θ in (0 : ℝ)..π / 2, fbW ν x (arcPt (fbRad ν k) θ) (P θ)‖ ≤
          B * D * (π / (2 * (1 - x))) := by
  obtain ⟨A, hA0, hA⟩ := exists_sJ_exp_bound hν
  obtain ⟨c, k₁, hc, h1⟩ := exists_sJ_lower ν
  obtain ⟨C, r, hC0, hr, h2⟩ := exists_sJ_sH_asymp ν
  obtain ⟨k₂, hk₂⟩ := eventually_atTop.1 ((tendsto_fbRad ν).eventually_ge_atTop r)
  refine ⟨A * (1 + C) / c, max k₁ k₂, by positivity, fun k hk => ?_⟩
  set R := fbRad ν k
  have hrR : r ≤ R := hk₂ k ((le_max_right _ _).trans hk)
  obtain ⟨hR0, h3⟩ := h1 k ((le_max_left _ _).trans hk)
  have hlow : ∀ θ ∈ Icc (0 : ℝ) (π / 2), c * Real.exp (arcPt R θ).im ≤ ‖sJ ν (arcPt R θ)‖ :=
    fun θ hθ => h3 _ (arcPt_mem hR0 hθ) (norm_arcPt hR0.le θ)
  refine ⟨hr.trans hrR, fun θ hθ => norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (hlow θ hθ)),
    fun D hD P hP => ?_⟩
  have key : ∀ θ ∈ Icc (0 : ℝ) (π / 2), ‖fbW ν x (arcPt R θ) (P θ)‖ ≤
      A * (1 + C) / c * D * R * Real.exp (-((1 - x) * (R * Real.sin θ))) := fun θ hθ => by
    have hm := arcPt_mem hR0 hθ
    have hn := norm_arcPt hR0.le θ
    have a1 := hA _ (quad_mul hm hx)
    rw [im_ofReal_mul] at a1
    have a2 := (h2 _ hm (by rw [hn]; exact hrR)).2.2.1
    have a3 := hlow θ hθ
    have a4 := hP θ hθ
    have him := arcPt_im R θ
    rw [fbW, norm_mul, norm_mul, norm_I, one_mul, hn, norm_div, norm_mul, norm_mul]
    calc _ ≤ R * (A * Real.exp (x * (arcPt R θ).im) * (D * Real.exp (arcPt R θ).im) *
          ((1 + C) * Real.exp (-(arcPt R θ).im)) / (c * Real.exp (arcPt R θ).im)) := by gcongr
      _ = A * (1 + C) / c * D * R * (Real.exp (x * (arcPt R θ).im) * Real.exp (-(arcPt R θ).im)) := by
          field_simp
      _ = _ := by rw [← Real.exp_add, him]; congr 2; ring
  constructor
  · intro θ hθ
    refine (key θ hθ).trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_))
    have : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have : 0 ≤ (1 - x) * (R * Real.sin θ) := mul_nonneg (by linarith) (by positivity)
    linarith
  · have hx' : 0 < 1 - x := by linarith
    refine ((norm_quarter_arc_le hR0 hx'.le (by positivity) key).2 hx').trans (le_of_eq ?_)
    have hRne : R ≠ 0 := hR0.ne'
    rw [show π / (2 * ((1 - x) * R)) = π / (2 * (1 - x)) / R by field_simp]
    field_simp

/-- The arc term of the kernel. -/
noncomputable def fbK (ν x : ℝ) (k : ℕ) (t : ℝ) : ℂ :=
  ∫ θ in (0 : ℝ)..π / 2, I * arcPt (fbRad ν k) θ * fbG ν x t (arcPt (fbRad ν k) θ)

theorem fbK_eq (ν x : ℝ) (k : ℕ) (t : ℝ) : fbK ν x k t =
    ∫ θ in (0 : ℝ)..π / 2, fbW ν x (arcPt (fbRad ν k) θ) (sJ ν (t * arcPt (fbRad ν k) θ)) := rfl

/-! ### Integration in `t` -/

theorem hasDerivAt_sJ_succ (ν : ℝ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (sJ ((ν + 1 : ℝ) : ℂ)) (sJ ν z - (ν + 1 / 2) / z * sJ ((ν + 1 : ℝ) : ℂ) z) z := by
  have hz0 := slitPlane_ne_zero hz
  have h1 := hasDerivAt_cylinderC 1 0 ((ν + 1 : ℝ) : ℂ) hz
  have h3 := cylinderC_rec 1 0 ((ν + 1 : ℝ) : ℂ) hz0
  rw [show cylinderC 1 0 ((ν + 1 : ℝ) : ℂ) = besselJ ((ν + 1 : ℝ) : ℂ) from
    funext fun w => (cylinderC_besselJ _ _).symm] at h1 h3
  simp only [← cylinderC_besselJ] at h1 h3
  rw [show ((ν + 1 : ℝ) : ℂ) - 1 = (ν : ℂ) by push_cast; ring] at h3
  have h2 := ((hasDerivAt_id z).cpow_const (c := (1 / 2 : ℂ)) hz).mul h1
  refine h2.congr_deriv ?_
  have h4 : z ^ ((1 / 2 : ℂ) - 1) = z ^ (1 / 2 : ℂ) / z := by rw [cpow_sub _ _ hz0, cpow_one]
  simp only [id]
  rw [h4, sJ, sJ]
  have h5 : besselJ (((ν + 1 : ℝ) : ℂ) + 1) z =
      2 * ((ν + 1 : ℝ) : ℂ) / z * besselJ ((ν + 1 : ℝ) : ℂ) z - besselJ ν z := by
    linear_combination h3
  rw [h5]
  push_cast
  ring

theorem integral_rpow_mul_sJ {ν : ℝ} (hν : -(1 / 2) ≤ ν) {z : ℂ} (hz : z ∈ quadI) {b : ℝ} (hb : 0 < b) :
    ∫ t in (0 : ℝ)..b, ((t ^ (ν + 1 / 2) : ℝ) : ℂ) * sJ ν (t * z) =
      ((b ^ (ν + 1 / 2) : ℝ) : ℂ) * sJ ((ν + 1 : ℝ) : ℂ) (b * z) / z := by
  have hz0 := hz.2.2
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hs := quad_slit hz
  set μ := ν + 1 / 2 with hμ
  have hμ0 : 0 ≤ μ := by linarith
  set Φ : ℝ → ℂ := fun t => ((t ^ μ : ℝ) : ℂ) * sJ ((ν + 1 : ℝ) : ℂ) (t * z) / z with hΦ
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt Φ (((t ^ μ : ℝ) : ℂ) * sJ ν (t * z)) t := fun t ht => by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * z) z t := by
      simpa using (hasDerivAt_id (t : ℂ)).comp_ofReal.mul_const z
    have h2 := (hasDerivAt_sJ_succ ν (slit_real_mul ht hs)).comp t h1
    have h3 := (Real.hasDerivAt_rpow_const (p := μ) (Or.inl ht.ne')).ofReal_comp
    refine ((h3.mul h2).div_const z).congr_deriv ?_
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    simp only [Function.comp_apply]
    rw [Real.rpow_sub_one ht.ne', hμ]
    push_cast
    field_simp
    ring
  have hcont : ContinuousOn (fun t : ℝ => ((t ^ μ : ℝ) : ℂ) * sJ ν (t * z)) (Ioc 0 b) := fun t ht => by
    refine (ContinuousAt.mul ?_ ?_).continuousWithinAt
    · exact continuous_ofReal.continuousAt.comp (Real.continuousAt_rpow_const _ _ (Or.inl ht.1.ne'))
    · exact ContinuousAt.comp (f := fun t : ℝ => (t : ℂ) * z) (g := sJ ν)
        (differentiableAt_sJ ν (slit_real_mul ht.1 hs)).continuousAt (by fun_prop)
  obtain ⟨A, hA0, hA⟩ := exists_sJ_exp_bound hν
  have hint : IntervalIntegrable (fun t : ℝ => ((t ^ μ : ℝ) : ℂ) * sJ ν (t * z)) volume 0 b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le]
    refine integrableOn_of_norm_le (M := b ^ μ * (A * Real.exp (b * z.im)))
      (by simp) (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h4 := hA _ (quad_mul hz ht.1)
    rw [im_ofReal_mul] at h4
    have h5 : t ^ μ ≤ b ^ μ := Real.rpow_le_rpow ht.1.le ht.2 hμ0
    have h6 : Real.exp (t * z.im) ≤ Real.exp (b * z.im) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ht.2 hz.2.1)
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    have := ht.1.le
    gcongr
    exact h4.trans (by gcongr)
  have h0 : Tendsto Φ (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨E, hE0, hE⟩ := exists_sJ_small (ν + 1) one_pos
    have h1 : Tendsto (fun t : ℝ => E * (t * ‖z‖) ^ (ν + 1 + 1 / 2) / ‖z‖) (𝓝[>] 0) (𝓝 0) := by
      have h2 : ContinuousAt (fun t : ℝ => E * (t * ‖z‖) ^ (ν + 1 + 1 / 2) / ‖z‖) 0 := by
        refine ContinuousAt.div_const (continuousAt_const.mul (ContinuousAt.rpow_const (by fun_prop) ?_)) _
        exact Or.inr (by linarith)
      have h3 := h2.tendsto
      rw [zero_mul, Real.zero_rpow (by linarith), mul_zero, zero_div] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ h1
    have h4 : 0 < min 1 (1 / ‖z‖) := by positivity
    filter_upwards [Ioo_mem_nhdsGT h4] with t ht
    have ht1 : t ≤ 1 := ht.2.le.trans (min_le_left _ _)
    have ht2 : t * ‖z‖ ≤ 1 := by
      have := ht.2.le.trans (min_le_right _ _); rwa [le_div_iff₀ hn] at this
    have hnt : ‖(t : ℂ) * z‖ = t * ‖z‖ := by rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1.le]
    have h5 := hE _ (quad_mul hz ht.1) (by rw [hnt]; exact ht2)
    rw [ofReal_one, one_mul, hnt] at h5
    simp only [hΦ]
    rw [norm_div, norm_mul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    refine div_le_div_of_nonneg_right ?_ hn.le
    calc _ ≤ 1 * ‖sJ ((ν + 1 : ℝ) : ℂ) (t * z)‖ := by
          gcongr; exact Real.rpow_le_one ht.1.le ht1 hμ0
      _ ≤ _ := by rw [one_mul]; exact h5
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hb (fun t ht => hd t ht.1) hint h0
    ((hd b hb).continuousAt.tendsto.mono_left nhdsWithin_le_nhds), sub_zero]

/-- Fubini on `(0, b] × arc`. -/
theorem fbK_fubini {ν x : ℝ} (hν : -(1 / 2) ≤ ν) (hx : 0 < x) (hx1 : x < 1) :
    ∃ (B : ℝ) (k₀ : ℕ), 0 ≤ B ∧ ∀ k ≥ k₀,
      (∀ t ∈ Ioc (0 : ℝ) 1, ‖fbK ν x k t‖ ≤ B) ∧
      AEStronglyMeasurable (fbK ν x k) (volume.restrict (Ioc 0 1)) ∧
      ∀ b ∈ Ioc (0 : ℝ) 1, ‖∫ t in Ioc 0 b, ((t ^ (ν + 1 / 2) : ℝ) : ℂ) * fbK ν x k t‖ ≤ B / fbRad ν k := by
  have hπ := Real.pi_pos
  have hμ0 : 0 ≤ ν + 1 / 2 := by linarith
  obtain ⟨B, k₀, hB0, hB⟩ := exists_arc_bound hν hx hx1
  obtain ⟨A, hA0, hA⟩ := exists_sJ_exp_bound hν
  obtain ⟨A', hA'0, hA'⟩ := exists_sJ_exp_bound (ν := ν + 1) (by linarith)
  have hx' : 0 < 1 - x := by linarith
  refine ⟨B * (A + A') * (π / (2 * (1 - x))), k₀, by positivity, fun k hk => ?_⟩
  obtain ⟨hR1, hne, h1⟩ := hB k hk
  set R := fbRad ν k with hR
  have hR0 : 0 < R := by linarith
  have hP : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ θ ∈ Icc (0 : ℝ) (π / 2),
      ‖sJ ν (t * arcPt R θ)‖ ≤ A * Real.exp (arcPt R θ).im := fun t ht θ hθ => by
    have hm := arcPt_mem hR0 hθ
    refine (hA _ (quad_mul hm ht.1)).trans ?_
    rw [im_ofReal_mul]
    gcongr
    exact mul_le_of_le_one_left hm.2.1 ht.2
  -- the integrand on the product
  set W : ℝ → ℝ → ℂ := fun t θ => fbW ν x (arcPt R θ) (sJ ν (t * arcPt R θ)) with hW
  have hcW : ContinuousOn (Function.uncurry W) (Ioc 0 1 ×ˢ Ioc 0 (π / 2)) := by
    have hca : ContinuousOn (fun p : ℝ × ℝ => arcPt R p.2) (Ioc 0 1 ×ˢ Ioc 0 (π / 2)) :=
      ((continuous_arcPt R).comp continuous_snd).continuousOn
    have hq : ∀ p ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (π / 2), arcPt R p.2 ∈ quadI := fun p hp =>
      arcPt_mem hR0 (Ioc_subset_Icc_self hp.2)
    refine (continuousOn_const.mul hca).mul (ContinuousOn.div (ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_) ?_
      fun p hp => hne _ (Ioc_subset_Icc_self hp.2))
    · exact (continuousOn_sJ ν).comp (continuousOn_const.mul hca) fun p hp => quad_mul (hq p hp) hx
    · exact (continuousOn_sJ ν).comp ((by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 : ℂ)).continuousOn.mul hca)
        fun p hp => quad_mul (hq p hp) hp.1.1
    · exact (continuousOn_sH ν).comp hca hq
    · exact (continuousOn_sJ ν).comp hca hq
  have hbW : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ θ ∈ Ioc (0 : ℝ) (π / 2), ‖W t θ‖ ≤ B * A * R := fun t ht θ hθ =>
    (h1 A hA0 (fun θ => sJ ν (t * arcPt R θ)) (hP t ht)).1 θ (Ioc_subset_Icc_self hθ)
  have hKW : ∀ t, fbK ν x k t = ∫ θ in Ioc 0 (π / 2), W t θ := fun t => by
    rw [fbK_eq, intervalIntegral.integral_of_le (by positivity)]
  have hWi : Integrable (Function.uncurry W)
      ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioc 0 (π / 2)))) := by
    rw [Measure.prod_restrict]
    refine integrableOn_of_norm_le (M := B * A * R) ?_
      (hcW.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc)) ?_
    · rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top (by simp) (by simp)
    · filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      exact hbW p.1 hp.1 p.2 hp.2
  refine ⟨fun t ht => ?_, ?_, fun b hb => ?_⟩
  · have h2 := (h1 A hA0 _ (hP t ht)).2
    rw [fbK_eq]
    refine h2.trans ?_
    have : 0 ≤ π / (2 * (1 - x)) := by positivity
    gcongr
    linarith
  · exact hWi.integral_prod_left.aestronglyMeasurable.congr
      (Eventually.of_forall fun t => (hKW t).symm)
  · have hsub : Ioc (0 : ℝ) b ⊆ Ioc 0 1 := Ioc_subset_Ioc_right hb.2
    set V : ℝ → ℝ → ℂ := fun t θ => ((t ^ (ν + 1 / 2) : ℝ) : ℂ) * W t θ with hV
    have hVi : Integrable (Function.uncurry V)
        ((volume.restrict (Ioc 0 b)).prod (volume.restrict (Ioc 0 (π / 2)))) := by
      rw [Measure.prod_restrict]
      have hcV : ContinuousOn (Function.uncurry V) (Ioc 0 b ×ˢ Ioc 0 (π / 2)) := by
        refine ContinuousOn.mul ?_ (hcW.mono (prod_mono_left hsub))
        exact continuous_ofReal.comp_continuousOn (continuousOn_fst.rpow_const fun p hp =>
          Or.inl hp.1.1.ne')
      refine integrableOn_of_norm_le (M := 1 * (B * A * R)) ?_
        (hcV.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc)) ?_
      · rw [Measure.prod_prod]
        exact ENNReal.mul_ne_top (by simp) (by simp)
      · filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
        have hp1 := hsub hp.1
        simp only [Function.uncurry, hV]
        rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hp1.1.le _)]
        gcongr
        · exact Real.rpow_le_one hp1.1.le hp1.2 hμ0
        · exact hbW p.1 hp1 p.2 hp.2
    have e1 : ∫ t in Ioc 0 b, ((t ^ (ν + 1 / 2) : ℝ) : ℂ) * fbK ν x k t =
        ∫ θ in (0 : ℝ)..π / 2, fbW ν x (arcPt R θ)
          (((b ^ (ν + 1 / 2) : ℝ) : ℂ) * sJ ((ν + 1 : ℝ) : ℂ) (b * arcPt R θ) / arcPt R θ) := by
      have e2 : ∀ t, ((t ^ (ν + 1 / 2) : ℝ) : ℂ) * fbK ν x k t = ∫ θ in Ioc 0 (π / 2), V t θ := fun t => by
        rw [hKW, ← integral_const_mul]
      simp only [e2]
      rw [integral_integral_swap hVi, intervalIntegral.integral_of_le (by positivity)]
      refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
      have hm := arcPt_mem hR0 (Ioc_subset_Icc_self hθ)
      beta_reduce
      rw [← integral_rpow_mul_sJ hν hm hb.1, intervalIntegral.integral_of_le hb.1.le]
      have e3 : ∀ p : ℂ, fbW ν x (arcPt R θ) p = (I * arcPt R θ * (sJ ν (x * arcPt R θ) *
          sH ν (arcPt R θ) / sJ ν (arcPt R θ))) * p := fun p => by rw [fbW]; ring
      rw [e3, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [hV, hW]
      rw [e3]; ring
    rw [e1]
    have h2 := (h1 (A' / R) (by positivity) (fun θ => ((b ^ (ν + 1 / 2) : ℝ) : ℂ) *
      sJ ((ν + 1 : ℝ) : ℂ) (b * arcPt R θ) / arcPt R θ) fun θ hθ => by
        have hm := arcPt_mem hR0 hθ
        have h3 := hA' _ (quad_mul hm hb.1)
        rw [im_ofReal_mul] at h3
        have h4 : Real.exp (b * (arcPt R θ).im) ≤ Real.exp (arcPt R θ).im :=
          Real.exp_le_exp.2 (mul_le_of_le_one_left hm.2.1 hb.2)
        rw [norm_div, norm_mul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hb.1.le _),
          norm_arcPt hR0.le, div_mul_eq_mul_div]
        refine div_le_div_of_nonneg_right ?_ hR0.le
        calc _ ≤ 1 * (A' * Real.exp (arcPt R θ).im) := by
              gcongr
              · exact Real.rpow_le_one hb.1.le hb.2 hμ0
              · exact h3.trans (by gcongr)
          _ = _ := one_mul _).2
    refine h2.trans ?_
    rw [show B * (A' / R) * (π / (2 * (1 - x))) = B * A' * (π / (2 * (1 - x))) / R by ring]
    have : 0 ≤ π / (2 * (1 - x)) := by positivity
    gcongr
    linarith

/-- **The arc term tends to `0` weakly.** -/
theorem tendsto_fbK {ν x : ℝ} (hν : -(1 / 2) ≤ ν) (hx : 0 < x) (hx1 : x < 1) {F : ℝ → ℂ}
    (hF : IntegrableOn F (Ioc 0 1)) :
    (∀ᶠ k in atTop, IntegrableOn (fun t => F t * ((fbK ν x k t).re : ℂ)) (Ioc 0 1)) ∧
    Tendsto (fun k => ∫ t in Ioc (0 : ℝ) 1, F t * ((fbK ν x k t).re : ℂ)) atTop (𝓝 0) := by
  obtain ⟨B, k₀, hB0, hB⟩ := fbK_fubini hν hx hx1
  have hμ0 : 0 ≤ ν + 1 / 2 := by linarith
  set μ := ν + 1 / 2 with hμ
  have hmre : ∀ k ≥ k₀, AEStronglyMeasurable (fun t => ((fbK ν x k t).re : ℂ))
      (volume.restrict (Ioc 0 1)) := fun k hk =>
    (continuous_ofReal.comp Complex.continuous_re).comp_aestronglyMeasurable (hB k hk).2.1
  have hbre : ∀ k ≥ k₀, ∀ t ∈ Ioc (0 : ℝ) 1, ‖((fbK ν x k t).re : ℂ)‖ ≤ B := fun k hk t ht => by
    rw [norm_real]; exact (abs_re_le_norm _).trans ((hB k hk).1 t ht)
  have hae : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), t ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  constructor
  · filter_upwards [eventually_ge_atTop k₀] with k hk
    exact hF.mul_bdd (hmre k hk) (hae.mono fun t ht => hbre k hk t ht)
  -- the weighted measure
  have hwm : Measurable fun t : ℝ => ENNReal.ofReal (t ^ μ) := by fun_prop
  set m : Measure ℝ := (volume.restrict (Ioc (0 : ℝ) 1)).withDensity fun t => ENNReal.ofReal (t ^ μ) with hm
  have hwi : IntegrableOn (fun t : ℝ => t ^ μ) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  haveI : IsFiniteMeasure m := isFiniteMeasure_withDensity_ofReal hwi.2
  have hac : m ≪ volume.restrict (Ioc 0 1) := withDensity_absolutelyContinuous _ _
  have hconv : ∀ g : ℝ → ℂ, ∫ t, g t ∂m = ∫ t in Ioc (0 : ℝ) 1, ((t ^ μ : ℝ) : ℂ) * g t := fun g => by
    rw [hm, integral_withDensity_eq_integral_toReal_smul hwm (Eventually.of_forall fun t => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (hae.mono fun t ht => ?_)
    beta_reduce
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg ht.1.le _), real_smul]
  have hb0 : ∀ b ∈ Ioc (0 : ℝ) 1, Tendsto (fun k => ∫ t in Ioc 0 b,
      ((t ^ μ : ℝ) : ℂ) * ((fbK ν x (k + k₀) t).re : ℂ)) atTop (𝓝 0) := fun b hb => by
    have h1 : Tendsto (fun k => B / fbRad ν (k + k₀)) atTop (𝓝 0) :=
      ((tendsto_fbRad ν).comp (tendsto_add_atTop_nat k₀)).const_div_atTop B
    refine squeeze_zero_norm (fun k => ?_) h1
    have hk : k + k₀ ≥ k₀ := Nat.le_add_left _ _
    refine le_trans ?_ ((hB _ hk).2.2 b hb)
    have hsub : Ioc (0 : ℝ) b ⊆ Ioc 0 1 := Ioc_subset_Ioc_right hb.2
    have hi : IntegrableOn (fun t => ((t ^ μ : ℝ) : ℂ) * fbK ν x (k + k₀) t) (Ioc 0 b) := by
      have : IntegrableOn (fun t => ((t ^ μ : ℝ) : ℂ) * fbK ν x (k + k₀) t) (Ioc 0 1) :=
        (Integrable.ofReal hwi).mul_bdd (hB _ hk).2.1 (hae.mono fun t ht => (hB _ hk).1 t ht)
      exact this.mono_set hsub
    have e : ∫ t in Ioc 0 b, ((t ^ μ : ℝ) : ℂ) * ((fbK ν x (k + k₀) t).re : ℂ) =
        (((∫ t in Ioc 0 b, ((t ^ μ : ℝ) : ℂ) * fbK ν x (k + k₀) t).re : ℝ) : ℂ) := by
      have h2 := Complex.reCLM.integral_comp_comm hi
      simp only [reCLM_apply] at h2
      rw [← h2, ← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      beta_reduce
      rw [re_ofReal_mul]; push_cast; rfl
    rw [e, norm_real]
    exact abs_re_le_norm _
  have hweak := tendsto_integral_mul_of_bounded (m := m) (C := B)
    (K := fun k t => ((fbK ν x (k + k₀) t).re : ℂ)) (f := fun t => ((t ^ (-μ) : ℝ) : ℂ) * F t) hB0
    (fun k => (hmre _ (Nat.le_add_left _ _)).mono_ac hac)
    (fun k => hac.ae_le (hae.mono fun t ht => hbre _ (Nat.le_add_left _ _) t ht))
    (fun b => by
      have e : ∀ k, ∫ t in Iic b, ((fbK ν x (k + k₀) t).re : ℂ) ∂m =
          ∫ t in Ioc 0 1 ∩ Iic b, ((t ^ μ : ℝ) : ℂ) * ((fbK ν x (k + k₀) t).re : ℂ) := fun k => by
        rw [← integral_indicator measurableSet_Iic, hconv, ← setIntegral_indicator measurableSet_Iic]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        beta_reduce
        by_cases ht : t ∈ Iic b
        · rw [indicator_of_mem ht, indicator_of_mem ht]
        · rw [indicator_of_notMem ht, indicator_of_notMem ht, mul_zero]
      simp only [e]
      rcases le_or_gt b 0 with hb | hb
      · have : Ioc (0 : ℝ) 1 ∩ Iic b = ∅ := by
          ext t; simp only [mem_inter_iff, mem_Ioc, mem_Iic, mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2⟩; linarith [h1.1]
        simp [this]
      · rw [show Ioc (0 : ℝ) 1 ∩ Iic b = Ioc 0 (min 1 b) by rw [← Ioc_inter_Iic]]
        exact hb0 _ ⟨lt_min one_pos hb, min_le_left _ _⟩)
    (by simp only [hconv]; exact hb0 1 ⟨one_pos, le_rfl⟩)
    ((integrable_withDensity_iff_integrable_smul' hwm
      (Eventually.of_forall fun t => ENNReal.ofReal_lt_top)).2 (by
        refine hF.congr (hae.mono fun t ht => ?_)
        beta_reduce
        rw [ENNReal.toReal_ofReal (Real.rpow_nonneg ht.1.le _), real_smul, ← mul_assoc, ← ofReal_mul,
          ← Real.rpow_add ht.1, add_neg_cancel, Real.rpow_zero, ofReal_one, one_mul]))
  refine (tendsto_add_atTop_iff_nat k₀).1 (hweak.congr fun k => ?_)
  rw [hconv]
  refine integral_congr_ae (hae.mono fun t ht => ?_)
  beta_reduce
  rw [← mul_assoc, ← mul_assoc, ← ofReal_mul, ← Real.rpow_add ht.1, add_neg_cancel, Real.rpow_zero,
    ofReal_one, one_mul]

end Azurite.DLMF
