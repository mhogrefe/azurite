/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section11Rays
public import Azurite.Texts.DLMF.Chapter2.Section4LaplaceMethod

@[expose] public section

/-!
# §8.11: Laplace's method along a ray from the origin

The hypotheses `LaplaceContour` of DLMF §2.4(iii) (`dlmf_2_4_12`) for the ray `t = r e^{iω}`,
`r ∈ (0, ∞)`, parametrized by `r = u/(1 − u)`, `u ∈ (0, 1)` (`rayPath`), and phase and amplitude
analytic on `1 + t ∉ (−∞, 0]` (`rayLaplaceContour`). The conditions (b), (c) follow from

`ℜ(e^{iθ} p(r e^{iω})) > 0` and `≥ κ ln(1 + r) − κ′`, `|q| ≤ C_q` on the ray,

uniformly in `θ ∈ [θ₁, θ₂]`. The integral is the ray integral of `rotRay`
(`laplaceContour_rayPath`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat Interval

namespace Azurite.DLMF

/-- The ray `t = r e^{iω}` with `r = u/(1 − u)`. -/
noncomputable def rayPath (ω u : ℝ) : ℂ := ((u / (1 - u) : ℝ) : ℂ) * cexp (ω * I)

noncomputable def rayPath' (ω u : ℝ) : ℂ := ((1 / (1 - u) ^ 2 : ℝ) : ℂ) * cexp (ω * I)

/-- The domain `1 + t ∉ (−∞, 0]`. -/
def raySlit : Set ℂ := {t | 1 + t ∈ slitPlane}

theorem isOpen_raySlit : IsOpen raySlit :=
  isOpen_slitPlane.preimage (continuous_const.add continuous_id)

theorem hasDerivAt_rayParam {u : ℝ} (hu : u < 1) :
    HasDerivAt (fun u : ℝ => u / (1 - u)) (1 / (1 - u) ^ 2) u := by
  have h := (hasDerivAt_id u).div ((hasDerivAt_id u).const_sub 1) (by linarith : (1 : ℝ) - u ≠ 0)
  refine h.congr_deriv ?_
  simp only [id]
  have : (1 : ℝ) - u ≠ 0 := by linarith
  field_simp
  ring

theorem hasDerivAt_rayPath (ω : ℝ) {u : ℝ} (hu : u < 1) :
    HasDerivAt (rayPath ω) (rayPath' ω u) u :=
  ((hasDerivAt_rayParam hu).ofReal_comp).mul_const _

theorem div_one_sub_pos {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : 0 < u / (1 - u) :=
  div_pos hu.1 (by linarith [hu.2])

theorem log_one_add_div_one_sub {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    Real.log (1 + u / (1 - u)) = -Real.log (1 - u) := by
  have h1 : (1 : ℝ) - u ≠ 0 := by linarith [hu.2]
  rw [show 1 + u / (1 - u) = (1 - u)⁻¹ by field_simp; ring, Real.log_inv]

theorem rayPath_mem (ω : ℝ) (hω : |ω| < π) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    rayPath ω u ∈ raySlit :=
  one_add_polar_mem_slitPlane hω (div_one_sub_pos hu).le

theorem image_div_one_sub : (fun u : ℝ => u / (1 - u)) '' Ioo 0 1 = Ioi 0 := by
  ext r
  constructor
  · rintro ⟨u, hu, rfl⟩; exact div_one_sub_pos hu
  · intro hr
    have hr0 : (0 : ℝ) < r := hr
    refine ⟨r / (1 + r), ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩, ?_⟩
    field_simp
    ring

theorem injOn_rayParam : InjOn (fun u : ℝ => u / (1 - u)) (Ioo 0 1) := by
  intro x hx y hy h
  have h1 : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
  have h2 : (1 : ℝ) - y ≠ 0 := by linarith [hy.2]
  simp only at h
  rw [div_eq_div_iff h1 h2] at h
  linarith

/-- The integral over the parametrized ray is the ray integral. -/
theorem integral_rayPath (F : ℂ → ℂ) (ω : ℝ) :
    ∫ u in Ioo (0 : ℝ) 1, F (rayPath ω u) * rayPath' ω u = ∫ r in Ioi (0 : ℝ), rotRay F ω r := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := Ioo (0 : ℝ) 1)
    (f := fun u : ℝ => u / (1 - u)) (f' := fun u => 1 / (1 - u) ^ 2) measurableSet_Ioo
    (fun u hu => (hasDerivAt_rayParam hu.2).hasDerivWithinAt) injOn_rayParam
    (fun r => rotRay F ω r)
  rw [image_div_one_sub] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  have : (0 : ℝ) ≤ 1 / (1 - u) ^ 2 := by positivity
  simp only [rotRay, rayPath, rayPath', abs_of_nonneg this, Complex.real_smul]
  ring

theorem laplaceContour_rayPath (p q : ℂ → ℂ) (ω : ℝ) (z : ℂ) :
    laplaceContour p q (rayPath ω) (rayPath' ω) 1 z =
      ∫ r in Ioi (0 : ℝ), rotRay (fun t => cexp (-(z * p t)) * q t) ω r :=
  integral_rayPath (fun t => cexp (-(z * p t)) * q t) ω

/-! ### The hypotheses of §2.4(iii) on a ray -/

theorem re_mul_eq_norm_mul (z p : ℂ) :
    (z * p).re = ‖z‖ * (cexp (arg z * I) * p).re := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z, mul_assoc, re_ofReal_mul]

theorem brPow_zero_exponent (ω : ℝ) (z : ℂ) : brPow ω 0 z = 1 := by simp [brPow]

/-- The pointwise bound of the integrand: `≤ C_q exp(|z| κ′ − (|z| κ − 2) L)`, `L = −ln(1 − u)`. -/
theorem norm_ray_integrand_le {p q : ℂ → ℂ} {ω θ₁ θ₂ κ κ' Cq : ℝ}
    (hgrow : ∀ θ ∈ Icc θ₁ θ₂, ∀ r : ℝ, 0 < r →
      κ * Real.log (1 + r) - κ' ≤ (cexp (θ * I) * p (r * cexp (ω * I))).re)
    (hqb : ∀ r : ℝ, 0 < r → ‖q (r * cexp (ω * I))‖ ≤ Cq)
    {z : ℂ} (h1 : θ₁ ≤ arg z) (h2 : arg z ≤ θ₂) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ‖cexp (-(z * p (rayPath ω u))) * q (rayPath ω u) * rayPath' ω u‖ ≤
      Cq * Real.exp (‖z‖ * κ' - (‖z‖ * κ - 2) * -Real.log (1 - u)) := by
  have hr := div_one_sub_pos hu
  have h1u : 0 < 1 - u := by linarith [hu.2]
  have hg := hgrow (arg z) ⟨h1, h2⟩ _ hr
  rw [log_one_add_div_one_sub hu] at hg
  have hq := hqb _ hr
  have hCq : 0 ≤ Cq := (norm_nonneg _).trans hq
  rw [norm_mul, norm_mul, Complex.norm_exp, neg_re, re_mul_eq_norm_mul]
  have hγ' : ‖rayPath' ω u‖ = Real.exp (2 * -Real.log (1 - u)) := by
    rw [rayPath', norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_neg, Real.exp_neg, ← Real.log_rpow h1u,
      Real.exp_log (by positivity)]
    norm_num
  rw [hγ']
  have he : Real.exp (-(‖z‖ * (cexp (arg z * I) * p (rayPath ω u)).re)) ≤
      Real.exp (-(‖z‖ * (κ * -Real.log (1 - u) - κ'))) := by
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)))
    exact hg
  calc _ ≤ Real.exp (-(‖z‖ * (κ * -Real.log (1 - u) - κ'))) * Cq *
        Real.exp (2 * -Real.log (1 - u)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul he hq (norm_nonneg _) (Real.exp_pos _).le)
          (Real.exp_pos _).le
    _ = Cq * Real.exp (‖z‖ * κ' - (‖z‖ * κ - 2) * -Real.log (1 - u)) := by
        rw [mul_right_comm, ← Real.exp_add, mul_comm]; congr 2; ring

/-- **`LaplaceContour` for a ray from the origin.** -/
theorem rayLaplaceContour {p q P Q : ℂ → ℂ} {ω μ ρ α θ₁ θ₂ κ κ' Cq : ℝ} (hω : |ω| < π)
    (hp : DifferentiableOn ℂ p raySlit) (hq : DifferentiableOn ℂ q raySlit)
    (uset : UnifSetup 0 0 μ ρ P) (hQ : DifferentiableOn ℂ Q (Metric.ball 0 ρ))
    (hα0 : 0 < α) (hα : α ≤ π / 2) (p0 : p 0 = 0)
    (p_eq : ∀ t, t ∈ sectorBr ω α → ‖t‖ < ρ → p t = brPow ω μ t * P t)
    (q_eq : ∀ t, t ∈ sectorBr ω α → ‖t‖ < ρ → q t = Q t)
    (θ_lt : θ₂ - θ₁ < π) (θ₁_gt : -π < θ₁) (θ₂_le : θ₂ ≤ π) (θ_le : θ₁ ≤ θ₂) (hκ : 0 < κ)
    (hpos : ∀ θ ∈ Icc θ₁ θ₂, ∀ r : ℝ, 0 < r → 0 < (cexp (θ * I) * p (r * cexp (ω * I))).re)
    (hgrow : ∀ θ ∈ Icc θ₁ θ₂, ∀ r : ℝ, 0 < r →
      κ * Real.log (1 + r) - κ' ≤ (cexp (θ * I) * p (r * cexp (ω * I))).re)
    (hqb : ∀ r : ℝ, 0 < r → ‖q (r * cexp (ω * I))‖ ≤ Cq)
    (branch₁ : |θ₁ + μ * ω + 0| < π / 2) (branch₂ : |θ₂ + μ * ω + 0| < π / 2) :
    LaplaceContour p q (rayPath ω) (rayPath' ω) 1 0 ω raySlit P Q 1 μ 0 ρ α θ₁ θ₂ (3 / κ) := by
  have hCq : 0 ≤ Cq := (norm_nonneg _).trans (hqb 1 one_pos)
  have hcont : ∀ z : ℂ, ContinuousOn
      (fun u => cexp (-(z * p (rayPath ω u))) * q (rayPath ω u) * rayPath' ω u) (Ioo 0 1) := by
    intro z u hu
    have hγ : ContinuousAt (rayPath ω) u := (hasDerivAt_rayPath ω hu.2).continuousAt
    have hmem := rayPath_mem ω hω hu
    have hpc : ContinuousAt (fun u => p (rayPath ω u)) u :=
      ContinuousAt.comp (g := p) (hp.differentiableAt (isOpen_raySlit.mem_nhds hmem)).continuousAt hγ
    have hqc : ContinuousAt (fun u => q (rayPath ω u)) u :=
      ContinuousAt.comp (g := q) (hq.differentiableAt (isOpen_raySlit.mem_nhds hmem)).continuousAt hγ
    have hγ' : ContinuousAt (rayPath' ω) u := by
      unfold rayPath'
      have : (1 - u) ^ 2 ≠ 0 := pow_ne_zero _ (by linarith [hu.2])
      exact ((Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.div ((continuousAt_const.sub continuousAt_id).pow 2) this)).mul
        continuousAt_const)
    exact (((continuousAt_const.mul hpc).neg.cexp.mul hqc).mul hγ').continuousWithinAt
  -- uniform bound for `|z| κ ≥ 3` and `−ln(1 − u) ≥ κ′/κ`
  have hunif : ∀ z : ℂ, θ₁ ≤ arg z → arg z ≤ θ₂ → 3 / κ ≤ ‖z‖ → ∀ u ∈ Ioo (0 : ℝ) 1,
      κ' / κ ≤ -Real.log (1 - u) →
      ‖cexp (-(z * p (rayPath ω u))) * q (rayPath ω u) * rayPath' ω u‖ ≤
        Cq * Real.exp (3 * κ' / κ) * (1 - u) := by
    intro z h1 h2 hz u hu hL
    have h1u : 0 < 1 - u := by linarith [hu.2]
    refine (norm_ray_integrand_le hgrow hqb h1 h2 hu).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hCq
    rw [show (1 - u) = Real.exp (Real.log (1 - u)) from (Real.exp_log h1u).symm, ← Real.exp_add,
      Real.log_exp]
    refine Real.exp_le_exp.2 ?_
    have hs : 0 ≤ ‖z‖ * κ - 3 := by
      rw [div_le_iff₀ hκ] at hz; linarith
    have hL' : κ' ≤ κ * -Real.log (1 - u) := by rw [div_le_iff₀ hκ] at hL; linarith
    have key : ‖z‖ * κ' - (‖z‖ * κ - 2) * -Real.log (1 - u) =
        3 * κ' / κ + Real.log (1 - u) + (‖z‖ * κ - 3) / κ * (κ' - κ * -Real.log (1 - u)) := by
      field_simp
      ring
    rw [key]
    have : (‖z‖ * κ - 3) / κ * (κ' - κ * -Real.log (1 - u)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg hs hκ.le) (by linarith)
    linarith
  exact
  { B_pos := one_pos
    γ_zero := by simp [rayPath]
    γ_deriv := fun u hu => hasDerivAt_rayPath ω hu.2
    γ'_cont := fun u hu => by
      unfold rayPath'
      have : (1 - u) ^ 2 ≠ 0 := pow_ne_zero _ (by linarith [hu.2])
      exact ((Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.div ((continuousAt_const.sub continuousAt_id).pow 2) this)).mul
        continuousAt_const).continuousWithinAt
    γ'_ne := by simp [rayPath']
    γ'_dir := by simp [rayPath', Complex.norm_exp_ofReal_mul_I]
    T_open := isOpen_raySlit
    γ_mem := fun u hu => rayPath_mem ω hω hu
    p_diff := hp
    q_diff := hq
    uset := uset
    lam_re := by simp
    Q_diff := hQ
    α_pos := hα0
    α_le := hα
    p_eq := fun t ht hρ => by
      rw [sub_zero] at ht hρ ⊢; rw [p0, zero_add]; exact p_eq t ht hρ
    q_eq := fun t ht hρ => by
      rw [sub_zero] at ht hρ ⊢; rw [sub_self, brPow_zero_exponent, one_mul]; exact q_eq t ht hρ
    θ_lt := θ_lt
    θ₁_gt := θ₁_gt
    θ₂_le := θ₂_le
    θ_le := θ_le
    Z_pos := by positivity
    integrable := fun z h1 h2 hz => by
      have hzκ : 0 ≤ ‖z‖ * κ - 2 := by rw [div_le_iff₀ hκ] at hz; linarith
      refine Integrable.mono' (g := fun _ => Cq * Real.exp (‖z‖ * κ'))
        (integrableOn_const (by simp)) ((hcont z).aestronglyMeasurable measurableSet_Ioo)
        ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun u hu => ?_))
      refine (norm_ray_integrand_le hgrow hqb h1 h2 hu).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hCq
      have hL : 0 ≤ -Real.log (1 - u) := by
        rw [neg_nonneg]; exact Real.log_nonpos (by linarith [hu.2]) (by linarith [hu.1])
      nlinarith
    unif_tail := fun ε hε => by
      -- `U` with `−ln(1 − U) ≥ κ′/κ` and `C (1 − U) ≤ ε`
      set M := Cq * Real.exp (3 * κ' / κ) with hM
      have hM0 : 0 ≤ M := by positivity
      set d := min (min (1 / 2) (Real.exp (-(κ' / κ)))) (ε / (M + 1)) with hd
      have hd0 : 0 < d := by positivity
      have hd1 : d ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
      have hd2 : d ≤ Real.exp (-(κ' / κ)) := (min_le_left _ _).trans (min_le_right _ _)
      have hd3 : d ≤ ε / (M + 1) := min_le_right _ _
      refine ⟨1 - d, ⟨by linarith, by linarith⟩, fun z h1 h2 hz => ?_⟩
      have hb : ∀ u ∈ Ioo (1 - d) 1,
          ‖cexp (-(z * p (rayPath ω u))) * q (rayPath ω u) * rayPath' ω u‖ ≤ ε := by
        intro u hu
        have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
        have h1u : 0 < 1 - u := by linarith [hu.2]
        have hL : κ' / κ ≤ -Real.log (1 - u) := by
          rw [le_neg, ← Real.log_exp (-(κ' / κ))]
          exact Real.log_le_log h1u (by linarith [hu.1])
        refine (hunif z h1 h2 hz u hu' hL).trans ?_
        calc M * (1 - u) ≤ M * d := mul_le_mul_of_nonneg_left (by linarith [hu.1]) hM0
          _ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hd3 hM0
          _ ≤ ε := by
              rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      have hint : IntegrableOn (fun u => ‖cexp (-(z * p (rayPath ω u))) * q (rayPath ω u) *
          rayPath' ω u‖) (Ioo (1 - d) 1) :=
        Integrable.mono' (g := fun _ => ε) (integrableOn_const (by simp))
          (((hcont z).mono (Ioo_subset_Ioo_left (by linarith))).norm.aestronglyMeasurable
            measurableSet_Ioo)
          ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun u hu => by
            rw [norm_norm]; exact hb u hu))
      calc ∫ u in Ioo (1 - d) 1, ‖cexp (-(z * p (rayPath ω u))) * q (rayPath ω u) *
            rayPath' ω u‖ ≤ ∫ _u in Ioo (1 - d) 1, ε :=
            setIntegral_mono_on hint (integrableOn_const (by simp)) measurableSet_Ioo hb
        _ = d * ε := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioo,
              ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
            ring
        _ ≤ ε := by nlinarith
    re_pos := fun θ hθ u hu => by
      rw [p0, sub_zero]; exact hpos θ hθ _ (div_one_sub_pos hu)
    re_tail := by
      set L₀ := max ((1 + κ') / κ) 1 with hL₀
      have hL₀1 : 1 ≤ L₀ := le_max_right _ _
      have he : Real.exp (-L₀) < 1 := by
        rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
      refine ⟨1, one_pos, 1 - Real.exp (-L₀), ⟨by linarith, by linarith [Real.exp_pos (-L₀)]⟩,
        fun θ hθ u hu => ?_⟩
      have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
      have h1u : 0 < 1 - u := by linarith [hu.2]
      have hg := hgrow θ hθ _ (div_one_sub_pos hu')
      rw [log_one_add_div_one_sub hu'] at hg
      have hL : L₀ ≤ -Real.log (1 - u) := by
        rw [le_neg, ← Real.log_exp (-L₀)]
        exact Real.log_le_log h1u (by linarith [hu.1])
      have h2 : (1 + κ') / κ ≤ -Real.log (1 - u) := (le_max_left _ _).trans hL
      rw [div_le_iff₀ hκ] at h2
      rw [p0, sub_zero]
      show 1 ≤ (cexp (θ * I) * p (((u / (1 - u) : ℝ) : ℂ) * cexp (ω * I))).re
      linarith
    branch₁ := branch₁
    branch₂ := branch₂ }

end Azurite.DLMF
