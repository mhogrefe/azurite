/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section32

@[expose] public section

/-!
# DLMF 10.32.11: Basset's integral

By parts, `x∫₀^R cos(xt)(t² + z²)^{−ν−½} dt` is a boundary term plus `(2ν + 1)∫₀^R t sin(xt)(t² + z²)^{−ν−3/2} dt`,
which converges absolutely for `ℜν > −½` (`bassetS`). For `z > 0` the latter is evaluated by Fubini, from
`Γ(a)A^{−a} = ∫₀^∞ u^{a−1}e^{−Au} du` with the Gaussian sine integral (`integral_sin_mul_gauss`) and 10.32.10;
it is continued to `ℜz > 0`.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### The Gaussian sine integral -/

theorem integral_cos_gauss {u : ℝ} (hu : 0 < u) (x : ℝ) :
    IntegrableOn (fun t : ℝ => Complex.cos (x * t) * cexp (-(u * (t : ℂ) ^ 2))) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), Complex.cos (x * t) * cexp (-(u * (t : ℂ) ^ 2)) =
      1 / 2 * (π / u : ℂ) ^ (1 / 2 : ℂ) * cexp (-((x : ℂ) ^ 2 / (4 * u))) := by
  have hu' : 0 < (u : ℂ).re := by simpa using hu
  have h := fourierIntegral_gaussian hu' (x : ℂ)
  have hb : ∀ c : ℂ, c.re = 0 → Integrable fun t : ℝ => cexp (c * t) * cexp (-(u : ℂ) * (t : ℂ) ^ 2) :=
    fun c hc => by
      refine (integrable_exp_neg_mul_sq hu).mono' (by fun_prop) (Eventually.of_forall fun t => ?_)
      rw [norm_mul, norm_cexp_neg_mul_sq, norm_exp, re_mul_ofReal, hc, zero_mul, Real.exp_zero, one_mul,
        ofReal_re]
  have h1 := hb (I * x) (by simp)
  have h2 := hb (-(I * x)) (by simp)
  have e : ∀ t : ℝ, Complex.cos (x * t) * cexp (-(u * (t : ℂ) ^ 2)) =
      1 / 2 * (cexp (I * x * t) * cexp (-(u : ℂ) * (t : ℂ) ^ 2) +
        cexp (-(I * x) * t) * cexp (-(u : ℂ) * (t : ℂ) ^ 2)) := fun t => by
    rw [Complex.cos, neg_mul]; ring_nf
  constructor
  · exact (((h1.add h2).const_mul (1 / 2)).integrableOn).congr_fun (fun t _ => (e t).symm)
      measurableSet_Ioi
  · rw [integral_eq_integral_Ioi_add_neg h1] at h
    simp_rw [e]
    rw [integral_const_mul]
    have e2 : ∀ t : ℝ, cexp (I * x * t) * cexp (-(u : ℂ) * (t : ℂ) ^ 2) +
        cexp (-(I * x) * t) * cexp (-(u : ℂ) * (t : ℂ) ^ 2) =
        cexp (I * x * t) * cexp (-(u : ℂ) * (t : ℂ) ^ 2) +
          cexp (I * x * ((-t : ℝ) : ℂ)) * cexp (-(u : ℂ) * ((-t : ℝ) : ℂ) ^ 2) := fun t => by
      push_cast; ring_nf
    simp_rw [e2]
    rw [h, neg_div]; ring

theorem integrableOn_id_mul_gauss {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun t : ℝ => t * Real.exp (-(u * t ^ 2))) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t * Real.exp (-(u * t ^ 2)) = (2 * u)⁻¹ := by
  constructor
  · simpa only [neg_mul] using (integrable_mul_exp_neg_mul_sq hu).integrableOn (s := Ioi 0)
  · have h := integral_mul_cexp_neg_mul_sq (b := (u : ℂ)) (by simpa using hu)
    have e : ∀ t : ℝ, (t : ℂ) * cexp (-(u : ℂ) * (t : ℂ) ^ 2) = ((t * Real.exp (-(u * t ^ 2)) : ℝ) : ℂ) :=
      fun t => by push_cast; ring_nf
    simp_rw [e] at h
    rw [integral_complex_ofReal] at h
    exact_mod_cast h

/-- `∫₀^∞ t sin(xt) e^{−ut²} dt = (x/(4u))(π/u)^{1/2} e^{−x²/(4u)}`. -/
theorem integral_sin_mul_gauss {u : ℝ} (hu : 0 < u) (x : ℝ) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) * Complex.sin (x * t) * cexp (-(u * (t : ℂ) ^ 2)) =
      x / (4 * u) * (π / u : ℂ) ^ (1 / 2 : ℂ) * cexp (-((x : ℂ) ^ 2 / (4 * u))) := by
  have huc : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 hu.ne'
  obtain ⟨hc, hcv⟩ := integral_cos_gauss hu x
  have hsn : ∀ t : ℝ, ‖Complex.sin (x * t)‖ ≤ 1 := fun t => by
    rw [← ofReal_mul, ← ofReal_sin, norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one _
  have hgn : ∀ t : ℝ, ‖cexp (-(u * (t : ℂ) ^ 2))‖ = Real.exp (-(u * t ^ 2)) := fun t => by
    rw [← neg_mul, norm_cexp_neg_mul_sq]; simp
  have hs : IntegrableOn (fun t : ℝ => (t : ℂ) * Complex.sin (x * t) * cexp (-(u * (t : ℂ) ^ 2)))
      (Ioi 0) := by
    refine (integrableOn_id_mul_gauss hu).1.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : (0 : ℝ) < t := ht
    rw [norm_mul, norm_mul, hgn, norm_real, Real.norm_eq_abs, abs_of_pos ht']
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact mul_le_of_le_one_right ht'.le (hsn t)
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ => Complex.sin (x * t) * cexp (-(u * (t : ℂ) ^ 2)))
      (x * (Complex.cos (x * t) * cexp (-(u * (t : ℂ) ^ 2))) -
        2 * u * ((t : ℂ) * Complex.sin (x * t) * cexp (-(u * (t : ℂ) ^ 2)))) t := fun t _ => by
    have h1 : HasDerivAt (fun w : ℂ => Complex.sin (x * w) * cexp (-(u * w ^ 2)))
        (x * (Complex.cos (x * t) * cexp (-(u * (t : ℂ) ^ 2))) -
          2 * u * ((t : ℂ) * Complex.sin (x * t) * cexp (-(u * (t : ℂ) ^ 2)))) (t : ℂ) := by
      have a := ((hasDerivAt_id (t : ℂ)).const_mul (x : ℂ)).csin
      have b := (((hasDerivAt_pow 2 (t : ℂ)).const_mul (u : ℂ)).neg).cexp
      refine (a.mul b).congr_deriv ?_
      simp only [id, Pi.neg_apply]; push_cast; ring
    exact h1.comp_ofReal
  have ht0 : Tendsto (fun t : ℝ => Complex.sin (x * t) * cexp (-(u * (t : ℂ) ^ 2))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun t : ℝ => Real.exp (-(u * t ^ 2))) (fun t => ?_) ?_
    · rw [norm_mul, hgn]; exact mul_le_of_le_one_left (Real.exp_pos _).le (hsn t)
    · exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hu)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd ((hc.const_mul (x : ℂ)).sub (hs.const_mul (2 * u : ℂ))) ht0
  rw [integral_sub (hc.const_mul (x : ℂ)) (hs.const_mul (2 * u : ℂ)), integral_const_mul,
    integral_const_mul, hcv] at h
  simp only [ofReal_zero, mul_zero, Complex.sin_zero, zero_mul, sub_zero] at h
  generalize ∫ t in Ioi (0 : ℝ), (t : ℂ) * Complex.sin (x * t) * cexp (-(u * (t : ℂ) ^ 2)) = J at h ⊢
  have h2 : J = (x * (1 / 2 * (π / u : ℂ) ^ (1 / 2 : ℂ) * cexp (-((x : ℂ) ^ 2 / (4 * u))))) / (2 * u) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero huc)]; linear_combination -h
  rw [h2]; field_simp; ring

/-! ### `S(z) = ∫₀^∞ t sin(xt)(t² + z²)^{−(ν+3/2)} dt` -/

/-- `∫₀^∞ t sin(xt)(t² + z²)^{−(ν+3/2)} dt`. -/
noncomputable def bassetS (ν : ℂ) (x : ℝ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (t : ℂ) * Complex.sin (x * t) * ((t : ℂ) ^ 2 + z ^ 2) ^ (-(ν + 3 / 2))

theorem basset_mem_slitPlane {z : ℂ} (hz : 0 < z.re) (t : ℝ) : (t : ℂ) ^ 2 + z ^ 2 ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  have h1 : ((t : ℂ) ^ 2 + z ^ 2).re = t ^ 2 + (z.re ^ 2 - z.im ^ 2) := by
    rw [add_re, ← ofReal_pow, ofReal_re, sq z, mul_re]; ring
  have h2 : ((t : ℂ) ^ 2 + z ^ 2).im = 2 * (z.re * z.im) := by
    rw [add_im, ← ofReal_pow, ofReal_im, sq z, mul_im]; ring
  by_cases h : z.im = 0
  · left; rw [h1, h]; nlinarith [sq_nonneg t]
  · right; rw [h2]; exact mul_ne_zero two_ne_zero (mul_ne_zero hz.ne' h)

/-- `|t² + z²| ≥ (1 + t²)/M`, uniformly for `ℜz ≥ a > 0`, `|ℑz| ≤ Y`. -/
theorem basset_lower {a Y : ℝ} (ha : 0 < a) {z : ℂ} (h1 : a ≤ z.re) (h2 : |z.im| ≤ Y) (t : ℝ) :
    (1 + t ^ 2) / (2 + (2 * Y ^ 2 + 1) / a ^ 2) ≤ ‖(t : ℂ) ^ 2 + z ^ 2‖ := by
  set M := 2 + (2 * Y ^ 2 + 1) / a ^ 2 with hM
  have hM0 : 0 < M := by positivity
  have hy : z.im ^ 2 ≤ Y ^ 2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
  have key : ∀ s : ℝ, 1 + (s + z.im) ^ 2 ≤ M * (s ^ 2 + z.re ^ 2) := fun s => by
    have e1 : (2 * Y ^ 2 + 1) ≤ (2 * Y ^ 2 + 1) / a ^ 2 * z.re ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le h1 2) (by positivity)
    have e2 : 0 ≤ (2 * Y ^ 2 + 1) / a ^ 2 * s ^ 2 := by positivity
    rw [hM]
    nlinarith [sq_nonneg (s - z.im), sq_nonneg z.re]
  have k1 := key (t - z.im)
  have k2 := key (-t - z.im)
  have e : ‖(t : ℂ) ^ 2 + z ^ 2‖ ^ 2 = ((t - z.im) ^ 2 + z.re ^ 2) * ((-t - z.im) ^ 2 + z.re ^ 2) := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [add_re, add_im, sq, mul_re, mul_im, ofReal_re, ofReal_im]; ring
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (norm_nonneg _))
  rw [e, div_pow, div_le_iff₀ (by positivity)]
  have k1' : 1 + t ^ 2 ≤ M * ((t - z.im) ^ 2 + z.re ^ 2) := by simpa using k1
  have k2' : 1 + t ^ 2 ≤ M * ((-t - z.im) ^ 2 + z.re ^ 2) := by simpa using k2
  calc (1 + t ^ 2) ^ 2 = (1 + t ^ 2) * (1 + t ^ 2) := sq _
    _ ≤ (M * ((t - z.im) ^ 2 + z.re ^ 2)) * (M * ((-t - z.im) ^ 2 + z.re ^ 2)) :=
        mul_le_mul k1' k2' (by positivity) (by positivity)
    _ = _ := by ring

/-- `‖(t² + z²)^{−s}‖ ≤ C (1 + t²)^{−ℜs}` for `ℜs ≥ 0`, locally uniformly in `z`. -/
theorem norm_basset_cpow_le {a Y : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 ≤ s.re) {z : ℂ} (h1 : a ≤ z.re)
    (h2 : |z.im| ≤ Y) (t : ℝ) : ‖((t : ℂ) ^ 2 + z ^ 2) ^ (-s)‖ ≤
      Real.exp (π * |s.im|) * (2 + (2 * Y ^ 2 + 1) / a ^ 2) ^ s.re * (1 + t ^ 2) ^ (-s.re) := by
  set M := 2 + (2 * Y ^ 2 + 1) / a ^ 2 with hM
  have hM0 : 0 < M := by positivity
  have h3 := basset_lower ha h1 h2 t
  have h4 : 0 < (1 + t ^ 2) / M := by positivity
  refine (norm_cpow_le_exp _ _).trans ?_
  rw [neg_re, neg_im, abs_neg]
  have h5 : ‖(t : ℂ) ^ 2 + z ^ 2‖ ^ (-s.re) ≤ ((1 + t ^ 2) / M) ^ (-s.re) :=
    Real.rpow_le_rpow_of_nonpos h4 h3 (by linarith)
  have h6 : ((1 + t ^ 2) / M) ^ (-s.re) = M ^ s.re * (1 + t ^ 2) ^ (-s.re) := by
    rw [Real.div_rpow (by positivity) hM0.le, Real.rpow_neg hM0.le, div_inv_eq_mul, mul_comm]
  rw [h6] at h5
  calc _ ≤ M ^ s.re * (1 + t ^ 2) ^ (-s.re) * Real.exp (π * |s.im|) :=
        mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
    _ = _ := by ring

/-- `∫₀^∞ t (1 + t²)^{−s} dt < ∞` for `s > 1`. -/
theorem integrableOn_id_mul_one_add_sq_rpow {s : ℝ} (hs : 1 < s) :
    IntegrableOn (fun t : ℝ => t * (1 + t ^ 2) ^ (-s)) (Ioi 0) := by
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ => -(1 / (2 * (s - 1))) * (1 + t ^ 2) ^ (1 - s))
      (t * (1 + t ^ 2) ^ (-s)) t := fun t _ => by
    have h0 : (0 : ℝ) < 1 + t ^ 2 := by positivity
    have h1 := (((hasDerivAt_pow 2 t).const_add 1).rpow_const (p := 1 - s) (Or.inl h0.ne')).const_mul
      (-(1 / (2 * (s - 1))))
    refine h1.congr_deriv ?_
    rw [show 1 - s - 1 = -s by ring]
    have : s - 1 ≠ 0 := by linarith
    push_cast; field_simp; ring
  refine integrableOn_Ioi_deriv_of_nonneg' hd (fun t ht => ?_) (l := 0) ?_
  · have : (0 : ℝ) < t := ht
    positivity
  · have h1 : Tendsto (fun t : ℝ => 1 + t ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
    have h2 := ((tendsto_rpow_neg_atTop (y := s - 1) (by linarith)).comp h1).const_mul (-(1 / (2 * (s - 1))))
    rw [mul_zero] at h2
    refine h2.congr fun t => ?_
    simp only [Function.comp, neg_sub]

theorem norm_sin_ofReal_mul_le (x t : ℝ) : ‖Complex.sin (x * t)‖ ≤ 1 := by
  rw [← ofReal_mul, ← ofReal_sin, norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one _

theorem continuous_basset_cpow {z : ℂ} (hz : 0 < z.re) (s : ℂ) :
    Continuous fun t : ℝ => ((t : ℂ) ^ 2 + z ^ 2) ^ s :=
  Continuous.cpow (by fun_prop) continuous_const fun t => basset_mem_slitPlane hz t

theorem integrableOn_bassetS {ν : ℂ} (hν : -1 / 2 < ν.re) (x : ℝ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) * Complex.sin (x * t) * ((t : ℂ) ^ 2 + z ^ 2) ^ (-(ν + 3 / 2)))
      (Ioi 0) := by
  have hs : (ν + 3 / 2).re = ν.re + 3 / 2 := by simp
  have hi := (integrableOn_id_mul_one_add_sq_rpow (s := (ν + 3 / 2).re) (by rw [hs]; linarith)).const_mul
    (Real.exp (π * |(ν + 3 / 2).im|) * (2 + (2 * |z.im| ^ 2 + 1) / z.re ^ 2) ^ (ν + 3 / 2).re)
  have hm := continuous_basset_cpow hz (-(ν + 3 / 2))
  refine hi.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : (0 : ℝ) < t := ht
  have h1 := norm_basset_cpow_le hz (s := ν + 3 / 2) (by rw [hs]; linarith) le_rfl le_rfl t
  rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos ht']
  calc t * ‖Complex.sin (x * t)‖ * ‖((t : ℂ) ^ 2 + z ^ 2) ^ (-(ν + 3 / 2))‖
      ≤ t * 1 * _ := mul_le_mul (mul_le_mul_of_nonneg_left (norm_sin_ofReal_mul_le x t) ht'.le) h1
        (norm_nonneg _) (by linarith)
    _ = _ := by ring

theorem differentiableOn_bassetS {ν : ℂ} (hν : -1 / 2 < ν.re) (x : ℝ) :
    DifferentiableOn ℂ (bassetS ν x) {z | 0 < z.re} := by
  have hs : (ν + 3 / 2).re = ν.re + 3 / 2 := by simp
  refine differentiableOn_integral_of_holo
    (F := fun z (t : ℝ) => (t : ℂ) * Complex.sin (x * t) * ((t : ℂ) ^ 2 + z ^ 2) ^ (-(ν + 3 / 2)))
    (F' := fun z (t : ℝ) => (t : ℂ) * Complex.sin (x * t) * (-(ν + 3 / 2) *
      ((t : ℂ) ^ 2 + z ^ 2) ^ (-(ν + 3 / 2) - 1) * (2 * z)))
    (fun z hz => ?_) (fun z hz => ?_) ?_
  · have := continuous_basset_cpow hz (-(ν + 3 / 2))
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · have := continuous_basset_cpow hz (-(ν + 3 / 2) - 1)
    exact Continuous.aestronglyMeasurable (by fun_prop)
  intro z₀ hz₀
  have hz₀' : 0 < z₀.re := hz₀
  have hre : ∀ z ∈ Metric.closedBall z₀ (2 * (z₀.re / 4)), z₀.re / 2 ≤ z.re := fun z hz => by
    have h1 := (abs_le.1 (abs_re_le_norm (z - z₀))).1
    rw [mem_closedBall_iff_norm] at hz
    rw [sub_re] at h1; linarith
  have him : ∀ z ∈ Metric.closedBall z₀ (2 * (z₀.re / 4)), |z.im| ≤ |z₀.im| + z₀.re := fun z hz => by
    have h1 := abs_im_le_norm (z - z₀)
    rw [mem_closedBall_iff_norm] at hz
    rw [sub_im] at h1
    have h2 := abs_sub_abs_le_abs_sub z.im z₀.im
    linarith
  refine ⟨z₀.re / 4, by positivity, fun z hz => ?_, _,
    (integrableOn_id_mul_one_add_sq_rpow (s := (ν + 3 / 2).re) (by rw [hs]; linarith)).const_mul
    (Real.exp (π * |(ν + 3 / 2).im|) *
      (2 + (2 * (|z₀.im| + z₀.re) ^ 2 + 1) / (z₀.re / 2) ^ 2) ^ (ν + 3 / 2).re), ?_, ?_⟩
  · have := hre z (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith)) hz)
    change 0 < z.re; linarith
  · refine Eventually.of_forall fun t z hz => ?_
    have hzr : 0 < z.re := by linarith [hre z hz]
    have h1 : HasDerivAt (fun z : ℂ => (t : ℂ) ^ 2 + z ^ 2) (2 * z) z := by
      simpa using (hasDerivAt_pow 2 z).const_add ((t : ℂ) ^ 2)
    exact (h1.cpow_const (c := -(ν + 3 / 2)) (basset_mem_slitPlane hzr t)).const_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have ht' : (0 : ℝ) < t := ht
    have h1 := norm_basset_cpow_le (half_pos hz₀') (s := ν + 3 / 2) (by rw [hs]; linarith) (hre z hz)
      (him z hz) t
    rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos ht']
    calc t * ‖Complex.sin (x * t)‖ * ‖((t : ℂ) ^ 2 + z ^ 2) ^ (-(ν + 3 / 2))‖
        ≤ t * 1 * _ := mul_le_mul (mul_le_mul_of_nonneg_left (norm_sin_ofReal_mul_le x t) ht'.le) h1
          (norm_nonneg _) (by linarith)
      _ = _ := by ring

/-- `Γ(ν + 3/2) S(z) = ½ x √π x^ν (2z)^{−ν} K_ν(xz)` for `z > 0`. -/
theorem bassetS_real {ν : ℂ} (hν : -1 / 2 < ν.re) {x z : ℝ} (hx : 0 < x) (hz : 0 < z) :
    Gamma (ν + 3 / 2) * bassetS ν x z =
      x * ((√π : ℝ) : ℂ) / 2 * (x : ℂ) ^ ν * (2 * z : ℂ) ^ (-ν) * besselK ν (x * z) := by
  have hs : (ν + 3 / 2).re = ν.re + 3 / 2 := by simp
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hzc : (z : ℂ) ≠ 0 := ofReal_ne_zero.2 hz.ne'
  set f : ℝ → ℝ → ℂ := fun t u => (t : ℂ) * Complex.sin (x * t) * cexp (-(u * (t : ℂ) ^ 2)) *
    ((u : ℂ) ^ (ν + 3 / 2 - 1) * cexp (-(((z ^ 2 : ℝ) : ℂ) * u))) with hf
  have hfm : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    refine Measurable.aestronglyMeasurable ?_
    simp only [hf]; unfold Function.uncurry; fun_prop
  -- the norm
  have hn : ∀ t ∈ Ioi (0 : ℝ), ∀ u ∈ Ioi (0 : ℝ), ‖f t u‖ ≤ t * Real.exp (-(u * t ^ 2)) *
      (u ^ (ν.re + 1 / 2) * Real.exp (-(z ^ 2 * u))) := fun t ht u hu => by
    have ht' : (0 : ℝ) < t := ht
    have hu' : (0 : ℝ) < u := hu
    have e1 : ‖cexp (-(u * (t : ℂ) ^ 2))‖ = Real.exp (-(u * t ^ 2)) := by
      rw [← neg_mul, norm_cexp_neg_mul_sq]; simp
    have e2 : ‖cexp (-(((z ^ 2 : ℝ) : ℂ) * u))‖ = Real.exp (-(z ^ 2 * u)) := by
      rw [← ofReal_mul, ← ofReal_neg, ← ofReal_exp, norm_real, Real.norm_eq_abs, Real.abs_exp]
    have e3 : ‖(u : ℂ) ^ (ν + 3 / 2 - 1)‖ = u ^ (ν.re + 1 / 2) := by
      rw [norm_cpow_eq_rpow_re_of_pos hu']; congr 1; simp; ring
    simp only [hf, norm_mul, e1, e2, e3]
    rw [norm_real, Real.norm_eq_abs, abs_of_pos ht']
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (by positivity)
    exact mul_le_of_le_one_right ht'.le (norm_sin_ofReal_mul_le x t)
  have hfi : Integrable (Function.uncurry f) ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff' hfm]
    have hin : ∀ u ∈ Ioi (0 : ℝ), IntegrableOn (fun t : ℝ => t * Real.exp (-(u * t ^ 2)) *
        (u ^ (ν.re + 1 / 2) * Real.exp (-(z ^ 2 * u)))) (Ioi 0) := fun u hu =>
      (integrableOn_id_mul_gauss (show 0 < u from hu)).1.mul_const _
    have hfu : ∀ u ∈ Ioi (0 : ℝ), IntegrableOn (fun t => f t u) (Ioi 0) := fun u hu => by
      refine (hin u hu).mono' (Measurable.aestronglyMeasurable (by simp only [hf]; fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hn t ht u hu
    refine ⟨(ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hfu), ?_⟩
    have hg : IntegrableOn (fun u : ℝ => 1 / 2 * (u ^ (ν.re + 1 / 2 - 1) * Real.exp (-(z ^ 2 * u)))) (Ioi 0) :=
      (integrableOn_rpow_mul_exp_neg' (β := ν.re + 1 / 2) (by linarith) (by positivity)).const_mul _
    refine hg.mono' hfm.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : (0 : ℝ) < u := hu
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine (setIntegral_mono_on (hfu u hu).norm (hin u hu) measurableSet_Ioi
      fun t ht => hn t ht u hu).trans (le_of_eq ?_)
    rw [integral_mul_const, (integrableOn_id_mul_gauss hu').2, Real.rpow_sub_one hu'.ne']
    field_simp
  have hsw := integral_integral_swap hfi
  -- the `u`-integral first
  have hL : ∫ t in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), f t u = Gamma (ν + 3 / 2) * bassetS ν x z := by
    rw [bassetS, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    have hA : 0 < (((t ^ 2 + z ^ 2 : ℝ)) : ℂ).re := by rw [ofReal_re]; positivity
    have h := integral_cpow_mul_cexp_neg (a := ν + 3 / 2) (by rw [hs]; linarith) hA
    have e : ∀ u : ℝ, f t u = (t : ℂ) * Complex.sin (x * t) * ((u : ℂ) ^ (ν + 3 / 2 - 1) *
        cexp (-(((t ^ 2 + z ^ 2 : ℝ) : ℂ) * u))) := fun u => by
      simp only [hf]
      rw [show -(((t ^ 2 + z ^ 2 : ℝ) : ℂ) * u) = -(u * (t : ℂ) ^ 2) + -(((z ^ 2 : ℝ) : ℂ) * u) by
        push_cast; ring, Complex.exp_add]; ring
    simp only [e]
    rw [integral_const_mul, h]; push_cast; ring
  -- the `t`-integral first
  have hc : 0 < x / (2 * z) := by positivity
  have hR : ∫ u in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), f t u =
      x * ((√π : ℝ) : ℂ) / 4 * (2 * ((x / (2 * z) : ℝ) : ℂ) ^ ν * besselK ν ((x * z : ℝ) : ℂ)) := by
    rw [← integral_cpow_mul_exp_add_inv (mul_pos hx hz) hc ν, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu' : (0 : ℝ) < u := hu
    have huc : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 hu'.ne'
    simp only [hf]
    rw [integral_mul_const, integral_sin_mul_gauss hu' x]
    have hp : (π / u : ℂ) ^ (1 / 2 : ℂ) = ((√π : ℝ) : ℂ) * (u : ℂ) ^ (-(1 / 2) : ℂ) := by
      rw [show (π / u : ℂ) = ((π / u : ℝ) : ℂ) by push_cast; rfl, Real.sqrt_eq_rpow, cpow_neg,
        ← div_eq_mul_inv, ofReal_div, div_cpow_ofReal' hu']
    have hu2 : (u : ℂ) ^ (ν + 3 / 2 - 1) * (u : ℂ) ^ (-(1 / 2) : ℂ) = (u : ℂ) ^ (ν - 1) * u := by
      rw [← cpow_add _ _ huc, show ν + 3 / 2 - 1 + -(1 / 2) = (ν - 1) + 1 by ring, cpow_add _ _ huc,
        cpow_one]
    have hE : cexp (-((x : ℂ) ^ 2 / (4 * u))) * cexp (-(((z ^ 2 : ℝ) : ℂ) * u)) =
        cexp (-(((x * z : ℝ) : ℂ) / 2 * (u / ((x / (2 * z) : ℝ) : ℂ) + ((x / (2 * z) : ℝ) : ℂ) / u))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; field_simp; ring
    rw [hp, ← hE]
    calc _ = x * ((√π : ℝ) : ℂ) / (4 * u) * ((u : ℂ) ^ (ν + 3 / 2 - 1) * (u : ℂ) ^ (-(1 / 2) : ℂ)) *
          (cexp (-((x : ℂ) ^ 2 / (4 * u))) * cexp (-(((z ^ 2 : ℝ) : ℂ) * u))) := by ring
      _ = _ := by rw [hu2]; field_simp
  rw [hL, hR] at hsw
  rw [hsw]
  have hcp : ((x / (2 * z) : ℝ) : ℂ) ^ ν = (x : ℂ) ^ ν * (2 * z : ℂ) ^ (-ν) := by
    have h2z : (0 : ℝ) < 2 * z := by positivity
    rw [cpow_neg, ← div_eq_mul_inv, show (2 * z : ℂ) = ((2 * z : ℝ) : ℂ) by push_cast; rfl, ofReal_div,
      div_cpow_ofReal hx h2z]
  rw [hcp, ofReal_mul]; ring
where
  div_cpow_ofReal {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {s : ℂ} :
      ((x : ℂ) / y) ^ s = (x : ℂ) ^ s / (y : ℂ) ^ s := by
    rw [← ofReal_div, cpow_def_of_ne_zero (ofReal_ne_zero.2 (div_pos hx hy).ne'),
      cpow_def_of_ne_zero (ofReal_ne_zero.2 hx.ne'), cpow_def_of_ne_zero (ofReal_ne_zero.2 hy.ne'),
      ← Complex.exp_sub, ← ofReal_log (div_pos hx hy).le, ← ofReal_log hx.le, ← ofReal_log hy.le,
      Real.log_div hx.ne' hy.ne']
    congr 1; push_cast; ring
  div_cpow_ofReal' {u : ℝ} (hu : 0 < u) : ((π : ℂ) / u) ^ (1 / 2 : ℂ) =
      ((π ^ (1 / 2 : ℝ) : ℝ) : ℂ) / (u : ℂ) ^ (1 / 2 : ℂ) := by
    rw [div_cpow_ofReal Real.pi_pos hu, ofReal_cpow Real.pi_pos.le]; push_cast; rfl

/-- The same for `ℜz > 0`. -/
theorem bassetS_eq {ν : ℂ} (hν : -1 / 2 < ν.re) {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : 0 < z.re) :
    Gamma (ν + 3 / 2) * bassetS ν x z =
      x * ((√π : ℝ) : ℂ) / 2 * (x : ℂ) ^ ν * (2 * z) ^ (-ν) * besselK ν (x * z) := by
  set U : Set ℂ := {z | 0 < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hR : DifferentiableOn ℂ (fun z => x * ((√π : ℝ) : ℂ) / 2 * (x : ℂ) ^ ν * (2 * z) ^ (-ν) *
      besselK ν (x * z)) U := by
    refine DifferentiableOn.mul (fun z hz => ?_) ?_
    · have h2 : 2 * z ∈ slitPlane := by
        rw [mem_slitPlane_iff]; left
        have : 0 < z.re := hz
        simpa using this
      exact (((by fun_prop : DifferentiableAt ℂ (fun z : ℂ => 2 * z) z).cpow_const
        h2).const_mul _).differentiableWithinAt
    · refine (differentiableOn_besselK ν).comp (by fun_prop) fun z hz => ?_
      have : 0 < z.re := hz
      change 0 < ((x : ℂ) * z).re
      rw [re_ofReal_mul]; positivity
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (((differentiableOn_bassetS hν x).const_mul _).analyticOnNhd hUo) (hR.analyticOnNhd hUo)
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 1) (by simp [hU]) ?_ hz
  exact frequently_real_near_one fun y hy => bassetS_real hν hx hy

/-! ### 10.32.11 -/

/-- By parts: `x∫₀^R cos(xt)f = sin(xR)f(R) + (2ν+1)∫₀^R t sin(xt)(t² + z²)^{−ν−3/2} dt`,
`f = (t² + z²)^{−ν−½}`. -/
theorem basset_by_parts (ν : ℂ) (x : ℝ) {z : ℂ} (hz : 0 < z.re) (R : ℝ) :
    x * ∫ t in (0 : ℝ)..R, Complex.cos (x * t) * ((t : ℂ) ^ 2 + z ^ 2) ^ (-(ν + 1 / 2)) =
      Complex.sin (x * R) * ((R : ℂ) ^ 2 + z ^ 2) ^ (-(ν + 1 / 2)) + (2 * ν + 1) *
        ∫ t in (0 : ℝ)..R, (t : ℂ) * Complex.sin (x * t) * ((t : ℂ) ^ 2 + z ^ 2) ^ (-(ν + 3 / 2)) := by
  have c1 := continuous_basset_cpow hz (-(ν + 1 / 2))
  have c2 := continuous_basset_cpow hz (-(ν + 3 / 2))
  have hd : ∀ t ∈ uIcc (0 : ℝ) R, HasDerivAt
      (fun t : ℝ => Complex.sin (x * t) * ((t : ℂ) ^ 2 + z ^ 2) ^ (-(ν + 1 / 2)))
      (x * (Complex.cos (x * t) * ((t : ℂ) ^ 2 + z ^ 2) ^ (-(ν + 1 / 2))) - (2 * ν + 1) *
        ((t : ℂ) * Complex.sin (x * t) * ((t : ℂ) ^ 2 + z ^ 2) ^ (-(ν + 3 / 2)))) t := fun t _ => by
    have a := ((hasDerivAt_id (t : ℂ)).const_mul (x : ℂ)).csin
    have b : HasDerivAt (fun w : ℂ => w ^ 2 + z ^ 2) (2 * t) (t : ℂ) := by
      simpa using (hasDerivAt_pow 2 (t : ℂ)).add_const (z ^ 2)
    have b' := b.cpow_const (c := -(ν + 1 / 2)) (basset_mem_slitPlane hz t)
    have h := (a.mul b').comp_ofReal
    refine h.congr_deriv ?_
    simp only [id]
    rw [show -(ν + 1 / 2) - 1 = -(ν + 3 / 2) by ring]; ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  simp only [ofReal_zero, mul_zero, Complex.sin_zero, zero_mul, sub_zero] at h
  linear_combination h

/-- **DLMF 10.32.11** (Basset's integral): for `ℜν > −½`, `x > 0`, `|ph z| < ½π`,
`K_ν(xz) = Γ(ν+½)(2z)^ν/(π^{1/2}x^ν) ∫₀^∞ cos(xt) dt/(t² + z²)^{ν+½}` (limit of `∫₀^R`; for `ℜν ≤ 0` the
convergence is conditional). -/
theorem dlmf_10_32_11 {ν : ℂ} (hν : -1 / 2 < ν.re) {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun R : ℝ => Gamma (ν + 1 / 2) * (2 * z) ^ ν / (((√π : ℝ) : ℂ) * (x : ℂ) ^ ν) *
      ∫ t in (0 : ℝ)..R, Complex.cos (x * t) / ((t : ℂ) ^ 2 + z ^ 2) ^ (ν + 1 / 2)) atTop
      (𝓝 (besselK ν (x * z))) := by
  have hs : (ν + 1 / 2).re = ν.re + 1 / 2 := by simp
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; exact lt_irrefl _ hz
  have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hΓ : Gamma (ν + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by rw [hs]; linarith)
  have hν2 : ν + 1 / 2 ≠ 0 := fun h => by
    have := congrArg Complex.re h; rw [hs, zero_re] at this; linarith
  have hΓ3 : Gamma (ν + 3 / 2) = (ν + 1 / 2) * Gamma (ν + 1 / 2) := by
    rw [← Complex.Gamma_add_one _ hν2]; congr 1; ring
  have h1 : Tendsto (fun R : ℝ => Complex.sin (x * R) * ((R : ℂ) ^ 2 + z ^ 2) ^ (-(ν + 1 / 2))) atTop
      (𝓝 0) := by
    have t1 : Tendsto (fun t : ℝ => 1 + t ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
    have t2 := ((tendsto_rpow_neg_atTop (y := (ν + 1 / 2).re) (by rw [hs]; linarith)).comp t1).const_mul
      (Real.exp (π * |(ν + 1 / 2).im|) * (2 + (2 * |z.im| ^ 2 + 1) / z.re ^ 2) ^ (ν + 1 / 2).re)
    rw [mul_zero] at t2
    refine squeeze_zero_norm (fun R => ?_) t2
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_sin_ofReal_mul_le x R)).trans
      (norm_basset_cpow_le hz (by rw [hs]; linarith) le_rfl le_rfl R)
  have h2 := intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_bassetS hν x hz) tendsto_id
  have h3 := ((h1.add (h2.const_mul (2 * ν + 1))).const_mul
    (Gamma (ν + 1 / 2) * (2 * z) ^ ν / (((√π : ℝ) : ℂ) * (x : ℂ) ^ ν) * (1 / x)))
  refine (h3.congr fun R => ?_).trans (le_of_eq (congrArg 𝓝 ?_))
  · simp only [id]
    rw [← basset_by_parts ν x hz R, ← mul_assoc, mul_assoc (_ / _) (1 / (x : ℂ)) (x : ℂ),
      one_div_mul_cancel hxc, mul_one]
    congr 1
    exact intervalIntegral.integral_congr fun t _ => by simp only [cpow_neg, div_eq_mul_inv]
  · have hS := bassetS_eq hν hx hz
    rw [bassetS, hΓ3] at hS
    have hxν : (x : ℂ) ^ ν ≠ 0 := by rw [cpow_def_of_ne_zero hxc]; exact Complex.exp_ne_zero _
    have h2z : (2 * z) ^ ν ≠ 0 := by
      rw [cpow_def_of_ne_zero (mul_ne_zero two_ne_zero hz0)]; exact Complex.exp_ne_zero _
    rw [cpow_neg] at hS
    generalize ∫ t in Ioi (0 : ℝ), (t : ℂ) * Complex.sin (x * t) *
      ((t : ℂ) ^ 2 + z ^ 2) ^ (-(ν + 3 / 2)) = J at hS ⊢
    generalize (2 * z) ^ ν = q at hS h2z ⊢
    generalize (x : ℂ) ^ ν = p at hS hxν ⊢
    generalize Gamma (ν + 1 / 2) = G at hS hΓ ⊢
    rw [zero_add, show G * q / (((√π : ℝ) : ℂ) * p) * (1 / x) * ((2 * ν + 1) * J) =
      2 * q / (((√π : ℝ) : ℂ) * p * x) * ((ν + 1 / 2) * G * J) by field_simp, hS]
    field_simp

end Azurite.DLMF
