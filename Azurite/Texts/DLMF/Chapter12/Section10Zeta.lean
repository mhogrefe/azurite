/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section10AiryExact

@[expose] public section

/-!
# DLMF 12.10.39, 12.10.40: `ζ` and `φ(ζ)` near `t = 1`

`ξ = (t − 1)^{3/2}K(t)`, `K(t) = ∫₀¹2v²(2 + v²(t − 1))^{½}dv` (`lgKf`), for `ℑt ≥ 0`, `|t − 1| < 1` (`lgξ_eq_lgKf`). `K` is holomorphic in `|t − 1| < 1` with `ℜK ≥ ⅔`. Hence
`ζ = (t − 1)(3K/2)^{2/3}` (`pcfζc`) and `φ = (ζ/(t² − 1))^{¼}` (`pcfφc`) are holomorphic at `t = 1`, and near `1` they satisfy the relations `LGAiry` for `ℑt ≥ 0`, `t ≠ 1`
(`exists_lgAiry_disk`).
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real Interval

namespace Azurite.DLMF

/-- `∫₀¹2v²(2 + v²(t − 1))^{½}dv`. -/
noncomputable def lgKf (t : ℂ) : ℂ := ∫ v in (0 : ℝ)..1, 2 * (v : ℂ) ^ 2 * (2 + (v : ℂ) ^ 2 * (t - 1)) ^ (1 / 2 : ℂ)

theorem lgKf_re {t : ℂ} (ht : ‖t - 1‖ < 1) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : 1 ≤ (2 + (v : ℂ) ^ 2 * (t - 1)).re := by
  have h1 : ‖(v : ℂ) ^ 2 * (t - 1)‖ ≤ 1 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hv.1]
    exact (mul_le_mul (pow_le_one₀ hv.1 hv.2) ht.le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have h2 := (abs_le.1 ((abs_re_le_norm _).trans h1)).1
  rw [add_re]; norm_num at h2 ⊢; linarith

theorem cpow_half_re_ge {w : ℂ} (hw : 1 ≤ w.re) : 1 ≤ (w ^ (1 / 2 : ℂ)).re := by
  have hs : w ∈ slitPlane := Or.inl (by linarith)
  have h1 : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by rw [← cpow_nat_mul]; norm_num
  have h2 : 0 < (w ^ (1 / 2 : ℂ)).re := by
    have := lgr_re_pos (c := 0) (t := w ^ (1 / 2 : ℂ)) (by rw [lgq, sub_zero, h1]; exact hs)
    rwa [lgr, lgq, sub_zero, h1] at this
  have h3 := congrArg re h1
  rw [sq, mul_re] at h3
  nlinarith [mul_self_nonneg (w ^ (1 / 2 : ℂ)).im]

theorem hasDerivAt_lgKf {t : ℂ} (ht : ‖t - 1‖ < 1) : HasDerivAt lgKf (∫ v in (0 : ℝ)..1, (v : ℂ) ^ 4 * (2 + (v : ℂ) ^ 2 * (t - 1)) ^ (-(1 / 2) : ℂ)) t := by
  have hU : {s : ℂ | ‖s - 1‖ < 1} ∈ 𝓝 t := (isOpen_lt (by fun_prop) continuous_const).mem_nhds ht
  have hcont (s : ℂ) (hs : ‖s - 1‖ < 1) (e : ℂ) : ContinuousOn (fun v : ℝ => (2 + (v : ℂ) ^ 2 * (s - 1)) ^ e) (Icc 0 1) := fun v hv =>
    (ContinuousAt.cpow (by fun_prop) continuousAt_const (Or.inl (by have := lgKf_re hs hv; linarith))).continuousWithinAt
  have huIcc : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hsub : ∀ v ∈ Ι (0 : ℝ) 1, v ∈ Icc (0 : ℝ) 1 := fun v hv => by rw [uIoc_of_le zero_le_one] at hv; exact Ioc_subset_Icc_self hv
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (s := {s : ℂ | ‖s - 1‖ < 1}) (bound := fun _ => 1)
    (F := fun s (v : ℝ) => 2 * (v : ℂ) ^ 2 * (2 + (v : ℂ) ^ 2 * (s - 1)) ^ (1 / 2 : ℂ)) (F' := fun s (v : ℝ) => (v : ℂ) ^ 4 * (2 + (v : ℂ) ^ 2 * (s - 1)) ^ (-(1 / 2) : ℂ))
    hU ?_ ?_ ?_ ?_ (intervalIntegrable_const) ?_).2
  · filter_upwards [hU] with s hs
    exact ((ContinuousOn.mul (by fun_prop) (hcont s hs _)).mono hsub).aestronglyMeasurable measurableSet_uIoc
  · exact (ContinuousOn.mul (by fun_prop) (by rw [huIcc]; exact hcont t ht _)).intervalIntegrable
  · exact ((ContinuousOn.mul (by fun_prop) (hcont t ht _)).mono hsub).aestronglyMeasurable measurableSet_uIoc
  · refine Eventually.of_forall fun v hv s hs => ?_
    have hv' := hsub v hv
    have h1 := lgKf_re hs hv'
    have h2 : 1 ≤ ‖2 + (v : ℂ) ^ 2 * (s - 1)‖ := h1.trans (re_le_norm _)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hv'.1, show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real]
    exact (mul_le_mul (pow_le_one₀ hv'.1 hv'.2) (Real.rpow_le_one_of_one_le_of_nonpos h2 (by norm_num)) (by positivity) zero_le_one).trans_eq (one_mul 1)
  · refine Eventually.of_forall fun v hv s hs => ?_
    have h1 := lgKf_re hs (hsub v hv)
    have h2 : HasDerivAt (fun s : ℂ => 2 + (v : ℂ) ^ 2 * (s - 1)) ((v : ℂ) ^ 2) s := by simpa using (((hasDerivAt_id s).sub_const 1).const_mul ((v : ℂ) ^ 2)).const_add 2
    have h3 := (h2.cpow_const (c := 1 / 2) (Or.inl (by linarith))).const_mul (2 * (v : ℂ) ^ 2)
    refine h3.congr_deriv ?_
    rw [show (1 / 2 - 1 : ℂ) = -(1 / 2) by norm_num]; ring

/-- `(3/2)K + (t − 1)K′ = (t + 1)^{½}`. -/
theorem lgKf_ode {t : ℂ} (ht : ‖t - 1‖ < 1) : 3 / 2 * lgKf t + (t - 1) * deriv lgKf t = (t + 1) ^ (1 / 2 : ℂ) := by
  have hcont (e : ℂ) : ContinuousOn (fun v : ℝ => (2 + (v : ℂ) ^ 2 * (t - 1)) ^ e) (Icc 0 1) := fun v hv =>
    (ContinuousAt.cpow (by fun_prop) continuousAt_const (Or.inl (by have := lgKf_re ht hv; linarith))).continuousWithinAt
  have huIcc : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have i1 : IntervalIntegrable (fun v : ℝ => 2 * (v : ℂ) ^ 2 * (2 + (v : ℂ) ^ 2 * (t - 1)) ^ (1 / 2 : ℂ)) volume 0 1 :=
    (ContinuousOn.mul (by fun_prop) (by rw [huIcc]; exact hcont _)).intervalIntegrable
  have i2 : IntervalIntegrable (fun v : ℝ => (v : ℂ) ^ 4 * (2 + (v : ℂ) ^ 2 * (t - 1)) ^ (-(1 / 2) : ℂ)) volume 0 1 :=
    (ContinuousOn.mul (by fun_prop) (by rw [huIcc]; exact hcont _)).intervalIntegrable
  have hd : ∀ v ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun v : ℝ => (v : ℂ) ^ 3 * (2 + (v : ℂ) ^ 2 * (t - 1)) ^ (1 / 2 : ℂ))
      (3 / 2 * (2 * (v : ℂ) ^ 2 * (2 + (v : ℂ) ^ 2 * (t - 1)) ^ (1 / 2 : ℂ)) + (t - 1) * ((v : ℂ) ^ 4 * (2 + (v : ℂ) ^ 2 * (t - 1)) ^ (-(1 / 2) : ℂ))) v := fun v hv => by
    rw [huIcc] at hv
    have h1 : HasDerivAt (fun v : ℂ => 2 + v ^ 2 * (t - 1)) (2 * (v : ℂ) * (t - 1)) (v : ℂ) := by
      simpa using ((hasDerivAt_pow 2 (v : ℂ)).mul_const (t - 1)).const_add 2
    have h2 := (hasDerivAt_pow 3 (v : ℂ)).mul (h1.cpow_const (c := 1 / 2) (Or.inl (by have := lgKf_re ht hv; linarith)))
    refine h2.comp_ofReal.congr_deriv ?_
    rw [show (1 / 2 - 1 : ℂ) = -(1 / 2) by norm_num]; push_cast; ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((i1.const_mul _).add (i2.const_mul _))
  rw [intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  rw [(hasDerivAt_lgKf ht).deriv, lgKf, h]
  simp only [ofReal_one, one_pow, one_mul, ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_zero]
  congr 1; ring

/-- `ℜK ≥ ⅔`. -/
theorem lgKf_re_ge {t : ℂ} (ht : ‖t - 1‖ < 1) : 2 / 3 ≤ (lgKf t).re := by
  have hcont : ContinuousOn (fun v : ℝ => 2 * (v : ℂ) ^ 2 * (2 + (v : ℂ) ^ 2 * (t - 1)) ^ (1 / 2 : ℂ)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ContinuousOn.mul (by fun_prop) fun v hv => (ContinuousAt.cpow (by fun_prop) continuousAt_const (Or.inl (by have := lgKf_re ht hv; linarith))).continuousWithinAt
  have h1 : (lgKf t).re = ∫ v in (0 : ℝ)..1, (2 * (v : ℂ) ^ 2 * (2 + (v : ℂ) ^ 2 * (t - 1)) ^ (1 / 2 : ℂ)).re := (reCLM.intervalIntegral_comp_comm hcont.intervalIntegrable).symm
  have h2 : ∫ v in (0 : ℝ)..1, 2 * v ^ 2 = 2 / 3 := by rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num
  rw [h1, ← h2]
  refine intervalIntegral.integral_mono_on zero_le_one ((by fun_prop : Continuous fun v : ℝ => 2 * v ^ 2).intervalIntegrable _ _) (continuous_re.comp_continuousOn hcont).intervalIntegrable fun v hv => ?_
  have h3 := cpow_half_re_ge (lgKf_re ht hv)
  rw [show 2 * (v : ℂ) ^ 2 = ((2 * v ^ 2 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]
  exact le_mul_of_one_le_right (by positivity) h3

/-- `K` is real on the real axis. -/
theorem lgKf_ofReal {x : ℝ} (hx : |x - 1| < 1) : lgKf x = ((lgKf x).re : ℝ) := by
  have h : ∀ v ∈ uIcc (0 : ℝ) 1, 2 * (v : ℂ) ^ 2 * (2 + (v : ℂ) ^ 2 * ((x : ℂ) - 1)) ^ (1 / 2 : ℂ) = ((2 * v ^ 2 * (2 + v ^ 2 * (x - 1)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := fun v hv => by
    rw [uIcc_of_le zero_le_one] at hv
    have h1 := lgKf_re (t := x) (by rw [← ofReal_one, ← ofReal_sub, Complex.norm_real]; exact hx) hv
    have e : (2 + (v : ℂ) ^ 2 * ((x : ℂ) - 1)) = ((2 + v ^ 2 * (x - 1) : ℝ) : ℂ) := by push_cast; ring
    rw [e, ofReal_re] at h1
    rw [e, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow (by linarith)]; push_cast; ring
  rw [lgKf, intervalIntegral.integral_congr h, intervalIntegral.integral_ofReal, ofReal_re]

/-! ### `ξ = (t − 1)^{3/2}K(t)` -/

/-- `ln((t − 1)w) = ln(t − 1) + ln w` in the closed upper half plane. -/
theorem log_mul_upper {a b : ℂ} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha : 0 ≤ a.im) (hb : |arg b| < π / 2) (hab : 0 ≤ (a * b).im) :
    arg a + arg b ∈ Ioc (-π) π ∧ log (a * b) = log a + log b ∧ arg (a * b) = arg a + arg b := by
  have hπ := Real.pi_pos
  obtain ⟨l, u⟩ := abs_lt.1 hb
  have a1 := arg_nonneg_iff.2 ha
  have a2 := arg_le_pi a
  have hm : arg a + arg b ∈ Ioc (-π) π := by
    refine ⟨by linarith, not_lt.1 fun h => ?_⟩
    have him : (a * b).im = ‖a‖ * ‖b‖ * Real.sin (arg a + arg b) := by
      rw [mul_im, Real.sin_add]
      have e1 := norm_mul_cos_arg a; have e2 := norm_mul_sin_arg a; have e3 := norm_mul_cos_arg b; have e4 := norm_mul_sin_arg b
      rw [← e1, ← e2, ← e3, ← e4]; ring
    have hs : Real.sin (arg a + arg b) < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (x := arg a + arg b - π) (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at this; linarith
    have : (a * b).im < 0 := by rw [him]; exact mul_neg_of_pos_of_neg (mul_pos (norm_pos_iff.2 ha0) (norm_pos_iff.2 hb0)) hs
    linarith
  exact ⟨hm, Complex.log_mul ha0 hb0 hm, arg_mul ha0 hb0 hm⟩

section Disk
variable {t : ℂ} (ht : ‖t - 1‖ < 1)
include ht

theorem disk_re : 0 < t.re := by
  have h := (abs_le.1 (abs_re_le_norm (t - 1))).1
  rw [sub_re, one_re] at h; linarith

theorem disk_add_one : t + 1 ≠ 0 ∧ |arg (t + 1)| < π / 2 := by
  have h := disk_re ht
  have h1 : 0 < (t + 1).re := by rw [add_re, one_re]; linarith
  exact ⟨fun h0 => by rw [h0] at h1; simp at h1, abs_arg_lt_pi_div_two_iff.2 (Or.inl h1)⟩

/-- `ln(t² − 1) = ln(t − 1) + ln(t + 1)` for `ℑt ≥ 0`. -/
theorem disk_log_q (h1 : t ≠ 1) (him : 0 ≤ t.im) : lgq 1 t ≠ 0 ∧ log (lgq 1 t) = log (t - 1) + log (t + 1) := by
  obtain ⟨h2, h3⟩ := disk_add_one ht
  have h4 := sub_ne_zero.2 h1
  have e : lgq 1 t = (t - 1) * (t + 1) := by rw [lgq]; ring
  have h5 : 0 ≤ ((t - 1) * (t + 1)).im := by
    have := disk_re ht
    simp only [mul_im, sub_re, add_re, one_re, sub_im, add_im, one_im]; nlinarith
  rw [e]
  exact ⟨mul_ne_zero h4 h2, (log_mul_upper h4 h2 (by simpa using him) h3 h5).2.1⟩

end Disk

theorem lgξ_eq_lgKf_aux {t : ℂ} (ht : ‖t - 1‖ < 1) (him : 0 < t.im) : lgξ 1 t = (t - 1) ^ (3 / 2 : ℂ) * lgKf t := by
  set U : Set ℂ := {t : ℂ | ‖t - 1‖ < 1} ∩ {t : ℂ | 0 < t.im} with hU
  have hUo : IsOpen U := (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt continuous_const continuous_im)
  have hUc : Convex ℝ U := by
    have h1 : Convex ℝ {t : ℂ | ‖t - 1‖ < 1} := by
      have : {t : ℂ | ‖t - 1‖ < 1} = Metric.ball 1 1 := by ext; simp [dist_eq_norm]
      rw [this]; exact convex_ball _ _
    exact h1.inter (convex_halfSpace_im_gt 0)
  have hslit {s : ℂ} (hs : s ∈ U) : lgq 1 s ∈ slitPlane ∧ 0 < (s + lgr 1 s).re ∧ s - 1 ∈ slitPlane := by
    have h1 := disk_re hs.1
    have h2 : 0 < s.im := hs.2
    have h3 : lgq 1 s ∈ slitPlane := Or.inr (by simp only [lgq, sub_im, one_im, sub_zero, sq, mul_im]; positivity)
    exact ⟨h3, by rw [Complex.add_re]; have := lgr_re_pos h3; linarith, Or.inr (by simpa using h2.ne')⟩
  -- the difference is constant
  have hd : ∀ s ∈ U, HasDerivAt (fun s => lgξ 1 s - (s - 1) ^ (3 / 2 : ℂ) * lgKf s) 0 s := fun s hs => by
    obtain ⟨h1, h2, h3⟩ := hslit hs
    have hs1 : s ≠ 1 := fun h => by have : 0 < s.im := hs.2; rw [h] at this; simp at this
    have hs0 := sub_ne_zero.2 hs1
    have d1 := hasDerivAt_lgξ h1 h2
    have d2 : HasDerivAt (fun s : ℂ => (s - 1) ^ (3 / 2 : ℂ)) (3 / 2 * (s - 1) ^ (1 / 2 : ℂ)) s := by
      have := (((hasDerivAt_id s).sub_const 1).cpow_const (c := 3 / 2) h3)
      refine this.congr_deriv ?_
      rw [show (3 / 2 - 1 : ℂ) = 1 / 2 by norm_num, mul_one]; rfl
    have d3 := hasDerivAt_lgKf hs.1
    refine (d1.sub (d2.mul d3)).congr_deriv ?_
    have hode := lgKf_ode hs.1
    rw [d3.deriv] at hode
    obtain ⟨hq0, hlog⟩ := disk_log_q hs.1 hs1 (le_of_lt hs.2)
    have hr : lgr 1 s = (s - 1) ^ (1 / 2 : ℂ) * (s + 1) ^ (1 / 2 : ℂ) := by
      rw [lgr, cpow_def_of_ne_zero hq0, hlog, cpow_def_of_ne_zero hs0, cpow_def_of_ne_zero (disk_add_one hs.1).1, ← Complex.exp_add]; congr 1; ring
    have h32 : (s - 1) ^ (3 / 2 : ℂ) = (s - 1) ^ (1 / 2 : ℂ) * (s - 1) := by
      rw [show (3 / 2 : ℂ) = 1 / 2 + 1 by norm_num, cpow_add _ _ hs0, cpow_one]
    rw [hr, h32, ← hode]; ring
  have hconst {s : ℂ} (hs : s ∈ U) : lgξ 1 s - (s - 1) ^ (3 / 2 : ℂ) * lgKf s = lgξ 1 t - (t - 1) ^ (3 / 2 : ℂ) * lgKf t :=
    hUo.is_const_of_deriv_eq_zero hUc.isPreconnected (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hd z hz).deriv) hs ⟨ht, him⟩
  -- the limit at `t = 1`
  have hl : Tendsto (fun ε : ℝ => (1 : ℂ) + ε * I) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous fun ε : ℝ => (1 : ℂ) + ε * I := by fun_prop
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h
  have hr0 : Tendsto (fun ε : ℝ => lgr 1 ((1 : ℂ) + ε * I)) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun ε : ℝ => √‖lgq 1 ((1 : ℂ) + ε * I)‖) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun t : ℂ => √‖lgq 1 t‖ := by unfold lgq; fun_prop
      have := (hc.tendsto 1).comp hl
      simpa [lgq, Function.comp_def] using this
    refine h1.congr fun ε => ?_
    rw [← lgr_sq, norm_pow, Real.sqrt_sq (norm_nonneg _)]
  have hlim : Tendsto (fun ε : ℝ => lgξ 1 ((1 : ℂ) + ε * I) - ((1 : ℂ) + ε * I - 1) ^ (3 / 2 : ℂ) * lgKf ((1 : ℂ) + ε * I)) (𝓝[>] 0) (𝓝 0) := by
    have k1 : Tendsto (fun ε : ℝ => lgξ 1 ((1 : ℂ) + ε * I)) (𝓝[>] 0) (𝓝 0) := by
      have h2 := hl.add hr0
      rw [add_zero] at h2
      have h3 := (continuousAt_clog (one_mem_slitPlane)).tendsto.comp h2
      rw [log_one] at h3
      have h4 := ((hl.const_mul (1 / 2)).mul hr0).sub (h3.const_mul (1 / 2 * 1))
      simpa [lgξ, Function.comp_def] using h4
    have k2 : Tendsto (fun ε : ℝ => ((1 : ℂ) + ε * I - 1) ^ (3 / 2 : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Tendsto (fun ε : ℝ => (1 : ℂ) + ε * I - 1) (𝓝[>] 0) (𝓝 0) := by simpa using hl.sub_const 1
      have h3 := (continuousAt_cpow_const_of_re_pos (z := 0) (w := 3 / 2) (Or.inl le_rfl) (by norm_num)).tendsto.comp h2
      rw [zero_cpow (by norm_num)] at h3; exact h3
    have k3 : Tendsto (fun ε : ℝ => lgKf ((1 : ℂ) + ε * I)) (𝓝[>] 0) (𝓝 (lgKf 1)) := (hasDerivAt_lgKf (t := 1) (by simp)).continuousAt.tendsto.comp hl
    simpa using k1.sub (k2.mul k3)
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, lgξ 1 ((1 : ℂ) + ε * I) - ((1 : ℂ) + ε * I - 1) ^ (3 / 2 : ℂ) * lgKf ((1 : ℂ) + ε * I) = lgξ 1 t - (t - 1) ^ (3 / 2 : ℂ) * lgKf t := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with ε hε
    exact hconst ⟨by simp [abs_of_pos hε.1, hε.2], by simp [hε.1]⟩
  have := tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
  exact (sub_eq_zero.1 this.symm)

/-- **`ξ = (t − 1)^{3/2}K(t)`**, `ℑt ≥ 0`, `0 < |t − 1| < 1`. -/
theorem lgξ_eq_lgKf {t : ℂ} (ht : ‖t - 1‖ < 1) (h1 : t ≠ 1) (him : 0 ≤ t.im) : lgξ 1 t = (t - 1) ^ (3 / 2 : ℂ) * lgKf t := by
  rcases him.lt_or_eq with h | h
  · exact lgξ_eq_lgKf_aux ht h
  -- the real axis, from above
  have hU : {s : ℂ | ‖s - 1‖ < 1} ∈ 𝓝 t := (isOpen_lt (by fun_prop) continuous_const).mem_nhds ht
  have hl : Tendsto (fun ε : ℝ => t + ε * I) (𝓝[>] 0) (𝓝 t) := by
    have : Continuous fun ε : ℝ => t + ε * I := by fun_prop
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ‖t + ε * I - 1‖ < 1 := by
    filter_upwards [self_mem_nhdsWithin, hl.eventually hU] with ε h1 h2 using ⟨h1, h2⟩
  have hK : Tendsto (fun ε : ℝ => lgKf (t + ε * I)) (𝓝[>] 0) (𝓝 (lgKf t)) := (hasDerivAt_lgKf ht).continuousAt.tendsto.comp hl
  have et : t = (t.re : ℂ) := Complex.ext (by simp) (by simp [← h])
  have hre := disk_re ht
  have hx1 : t.re ≠ 1 := fun h0 => h1 (by rw [et, h0, ofReal_one])
  rcases lt_or_gt_of_ne hx1 with hx | hx
  · -- `0 < t < 1`
    have hup : LGUp t := by rw [et]; exact lgUp_of_real (by rw [abs_of_pos hre]; exact hx)
    have hq : lgq (-1) (-1 * I * t) ∈ slitPlane := by
      rw [lgUp_q (-1) (Or.inr rfl), et, show -lgq 1 ((t.re : ℝ) : ℂ) = ((1 - t.re ^ 2 : ℝ) : ℂ) by rw [lgq]; push_cast; ring]
      exact ofReal_mem_slitPlane (by nlinarith)
    have hre2 : 0 < (-1 * I * t + lgr (-1) (-1 * I * t)).re := by
      rw [Complex.add_re]; have := lgr_re_pos hq
      have e : (-1 * I * t).re = t.im := by simp
      rw [e, ← h]; linarith
    have c1 : Tendsto (fun ε : ℝ => -lgξ (-1) (-1 * I * (t + ε * I)) - π / 4 * I) (𝓝[>] 0) (𝓝 (-lgξ (-1) (-1 * I * t) - π / 4 * I)) :=
      (((hasDerivAt_lgξ hq hre2).continuousAt.tendsto.comp (hl.const_mul (-1 * I))).neg).sub_const _
    have c2 : Tendsto (fun ε : ℝ => -I * (1 - (t + ε * I)) ^ (3 / 2 : ℂ)) (𝓝[>] 0) (𝓝 (-I * (1 - t) ^ (3 / 2 : ℂ))) := by
      have hs : 1 - t ∈ slitPlane := Or.inl (by rw [sub_re, one_re]; linarith)
      exact ((continuousAt_id.cpow continuousAt_const hs).tendsto.comp (hl.const_sub 1)).const_mul _
    -- `(t − 1)^{3/2} = −i(1 − t)^{3/2}`
    have hpow {s : ℂ} (hs1 : s - 1 ≠ 0) (hs : 0 < (s - 1).im ∨ (s - 1).im = 0 ∧ (s - 1).re < 0) : (s - 1) ^ (3 / 2 : ℂ) = -I * (1 - s) ^ (3 / 2 : ℂ) := by
      have ha := (arg_neg_eq_arg_sub_pi_iff (x := s - 1)).2 hs
      have hlog : log (1 - s) = log (s - 1) - π * I := by rw [← neg_sub s 1, log, log, norm_neg, ha]; push_cast; ring
      have hs2 : 1 - s ≠ 0 := by rw [← neg_sub s 1]; exact neg_ne_zero.2 hs1
      rw [cpow_def_of_ne_zero hs1, cpow_def_of_ne_zero hs2, hlog, sub_mul, Complex.exp_sub, show (π * I * (3 / 2) : ℂ) = π * I + π / 2 * I by ring, Complex.exp_add, Complex.exp_pi_mul_I,
        exp_pi_div_two_mul_I]
      field_simp
    have h2 := tendsto_nhds_unique (c1.congr' ?_) (c2.mul hK)
    · have h3 := hup.ξ_neg
      rw [hpow (sub_ne_zero.2 h1) (Or.inr ⟨by simp [← h], by rw [sub_re, one_re]; linarith⟩), ← h2, h3]; ring
    · filter_upwards [hev] with ε hε
      have h4 : 0 < (t + ε * I).im := by simp [← h, hε.1]
      have h5 := lgξ_eq_lgKf_aux hε.2 h4
      have h6 := (lgUp_of_quadrant h4 (disk_re hε.2)).ξ_neg
      rw [hpow (fun h0 => by have := congrArg im h0; simp at this; simp [this] at h4) (Or.inl (by simpa using h4))] at h5
      rw [← h5, h6]; ring
  · -- `t > 1`
    have hq : lgq 1 t ∈ slitPlane := by
      rw [et, show lgq 1 ((t.re : ℝ) : ℂ) = ((t.re ^ 2 - 1 : ℝ) : ℂ) by rw [lgq]; push_cast; rfl]; exact ofReal_mem_slitPlane (by nlinarith)
    have hre2 : 0 < (t + lgr 1 t).re := by rw [Complex.add_re]; have := lgr_re_pos hq; linarith
    have c1 : Tendsto (fun ε : ℝ => lgξ 1 (t + ε * I)) (𝓝[>] 0) (𝓝 (lgξ 1 t)) := (hasDerivAt_lgξ hq hre2).continuousAt.tendsto.comp hl
    have c2 : Tendsto (fun ε : ℝ => (t + ε * I - 1) ^ (3 / 2 : ℂ)) (𝓝[>] 0) (𝓝 ((t - 1) ^ (3 / 2 : ℂ))) := by
      have hs : t - 1 ∈ slitPlane := Or.inl (by rw [sub_re, one_re]; linarith)
      exact (continuousAt_id.cpow continuousAt_const hs).tendsto.comp (hl.sub_const 1)
    refine tendsto_nhds_unique (c1.congr' ?_) (c2.mul hK)
    filter_upwards [hev] with ε hε
    exact lgξ_eq_lgKf_aux hε.2 (by simp [← h, hε.1])

/-! ### `ζ` and `φ` near `t = 1` -/

/-- `(3K/2)^{2/3}`. -/
noncomputable def lgκf (t : ℂ) : ℂ := (3 / 2 * lgKf t) ^ (2 / 3 : ℂ)
/-- `ζ(t)`, `|t − 1| < 1`. -/
noncomputable def pcfζc (t : ℂ) : ℂ := (t - 1) * lgκf t
/-- `φ(ζ) = (ζ/(t² − 1))^{¼}`, `|t − 1| < 1`. -/
noncomputable def pcfφc (t : ℂ) : ℂ := (lgκf t / (t + 1)) ^ (1 / 4 : ℂ)

section Disk2
variable {t : ℂ} (ht : ‖t - 1‖ < 1)
include ht

theorem lgKf_slit : 3 / 2 * lgKf t ∈ slitPlane ∧ 0 < (3 / 2 * lgKf t).re := by
  have h := lgKf_re_ge ht
  have h1 : 0 < (3 / 2 * lgKf t).re := by rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]; linarith
  exact ⟨Or.inl h1, h1⟩

theorem lgκf_facts : lgκf t ≠ 0 ∧ |arg (lgκf t)| < π / 3 ∧ lgκf t ^ (3 / 2 : ℂ) = 3 / 2 * lgKf t ∧ DifferentiableAt ℂ lgκf t := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := lgKf_slit ht
  have h0 := slitPlane_ne_zero h1
  have ha := abs_arg_lt_pi_div_two_iff.2 (Or.inl h2)
  obtain ⟨l, u⟩ := abs_lt.1 ha
  have him : (log (3 / 2 * lgKf t) * (2 / 3)).im = 2 / 3 * arg (3 / 2 * lgKf t) := by
    rw [show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; rfl, im_mul_ofReal, log_im, mul_comm]
  have hl : log (lgκf t) = log (3 / 2 * lgKf t) * (2 / 3) := by
    rw [lgκf, cpow_def_of_ne_zero h0, Complex.log_exp] <;> rw [him] <;> linarith
  have hne : lgκf t ≠ 0 := by rw [lgκf, cpow_def_of_ne_zero h0]; exact Complex.exp_ne_zero _
  refine ⟨hne, by rw [← log_im, hl, him, abs_lt]; constructor <;> linarith, ?_, ?_⟩
  · rw [cpow_def_of_ne_zero hne, hl, show log (3 / 2 * lgKf t) * (2 / 3) * (3 / 2) = log (3 / 2 * lgKf t) by ring, Complex.exp_log h0]
  · exact (((hasDerivAt_lgKf ht).const_mul (3 / 2)).cpow_const (c := 2 / 3) h1).differentiableAt

theorem pcfφc_facts : pcfφc t ≠ 0 ∧ DifferentiableAt ℂ pcfφc t ∧ lgκf t / (t + 1) ≠ 0 ∧ log (lgκf t / (t + 1)) = log (lgκf t) - log (t + 1) := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2, -, h4⟩ := lgκf_facts ht
  obtain ⟨h5, h6⟩ := disk_add_one ht
  have h7 := div_ne_zero h1 h5
  obtain ⟨l1, u1⟩ := abs_lt.1 h2
  obtain ⟨l2, u2⟩ := abs_lt.1 h6
  have him : (log (lgκf t) - log (t + 1)).im = arg (lgκf t) - arg (t + 1) := by rw [sub_im, log_im, log_im]
  have hl : log (lgκf t / (t + 1)) = log (lgκf t) - log (t + 1) := by
    have e : lgκf t / (t + 1) = cexp (log (lgκf t) - log (t + 1)) := by rw [Complex.exp_sub, Complex.exp_log h1, Complex.exp_log h5]
    rw [e, Complex.log_exp] <;> rw [him] <;> linarith
  have hs : lgκf t / (t + 1) ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨by rw [← log_im, hl, him]; exact ne_of_lt (by linarith), h7⟩
  refine ⟨by rw [pcfφc, cpow_def_of_ne_zero h7]; exact Complex.exp_ne_zero _, ?_, h7, hl⟩
  exact ((h4.div (differentiableAt_id.add_const _) h5).hasDerivAt.cpow_const (c := 1 / 4) hs).differentiableAt

end Disk2

/-- The disk where `ζ` maps the upper half to the upper half plane. -/
theorem exists_lgAiry_disk : ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧ ∀ t : ℂ, ‖t - 1‖ ≤ r → 0 ≤ t.im → t ≠ 1 → LGAiry t (pcfζc t) (pcfφc t) ∧ arg (pcfζc t) = arg (t - 1) + arg (lgκf t) ∧
    |arg (lgκf t)| ≤ π / 12 := by
  have hπ := Real.pi_pos
  have h1 : ‖(1 : ℂ) - 1‖ < 1 := by simp
  obtain ⟨k1, k2, k3, k4⟩ := lgκf_facts h1
  -- `κ(1) > 0`
  have hK1 : 0 < (lgκf 1).re ∧ (lgκf 1).im = 0 := by
    have h2 := lgKf_ofReal (x := 1) (by simp)
    have h3 := lgKf_re_ge h1
    rw [ofReal_one] at h2
    have h4 : 0 < 3 / 2 * (lgKf 1).re := by linarith
    have e : lgκf 1 = (((3 / 2 * (lgKf 1).re) ^ (2 / 3 : ℝ) : ℝ) : ℂ) := by
      rw [lgκf, h2, show (3 / 2 : ℂ) * ((lgKf 1).re : ℝ) = ((3 / 2 * (lgKf 1).re : ℝ) : ℂ) by push_cast; rfl, show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow h4.le, ofReal_re]
    rw [e, ofReal_re, ofReal_im]; exact ⟨Real.rpow_pos_of_pos h4 _, rfl⟩
  have harg1 : arg (lgκf 1) = 0 := arg_eq_zero_iff.2 ⟨hK1.1.le, hK1.2⟩
  have hdiff : DifferentiableOn ℂ pcfζc {t : ℂ | ‖t - 1‖ < 1} := fun s hs => ((differentiableAt_id.sub_const 1).mul (lgκf_facts hs).2.2.2).differentiableWithinAt
  have hDo : IsOpen {t : ℂ | ‖t - 1‖ < 1} := isOpen_lt (by fun_prop) continuous_const
  have hd1 : deriv pcfζc 1 = lgκf 1 := by
    have := (((hasDerivAt_id (1 : ℂ)).sub_const 1).mul k4.hasDerivAt).deriv
    refine this.trans ?_
    simp
  have ev1 : ∀ᶠ s in 𝓝 (1 : ℂ), |arg (lgκf s)| < π / 12 := by
    have hc : ContinuousAt (fun s => |arg (lgκf s)|) 1 := ((continuousAt_arg (Or.inl hK1.1)).comp k4.continuousAt).abs
    refine hc.eventually_lt continuousAt_const ?_
    rw [harg1, abs_zero]; positivity
  have ev2 : ∀ᶠ s in 𝓝 (1 : ℂ), 0 < (deriv pcfζc s).re := by
    have hc : ContinuousAt (fun s => (deriv pcfζc s).re) 1 := continuous_re.continuousAt.comp ((hdiff.deriv hDo).continuousOn.continuousAt (hDo.mem_nhds h1))
    exact continuousAt_const.eventually_lt hc (by rw [hd1]; exact hK1.1)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (ev1.and ev2)
  refine ⟨min (ε / 2) (1 / 2), by positivity, min_le_right _ _, fun t ht him ht1 => ?_⟩
  have htε : ‖t - 1‖ < ε := lt_of_le_of_lt (ht.trans (min_le_left _ _)) (by linarith)
  have ht2 : ‖t - 1‖ < 1 := lt_of_le_of_lt (ht.trans (min_le_right _ _)) (by norm_num)
  have hκ := (hball t (by rwa [Metric.mem_ball, dist_eq_norm])).1
  obtain ⟨q1, -, q3, -⟩ := lgκf_facts ht2
  have hs1 := sub_ne_zero.2 ht1
  -- `ℑζ ≥ 0`
  have hζim : 0 ≤ (pcfζc t).im := by
    have hx : |t.re - 1| < 1 := by have := abs_re_le_norm (t - 1); rw [sub_re, one_re] at this; linarith
    have hreal : (pcfζc t.re).im = 0 := by
      have h2 := lgKf_ofReal hx
      have h3 := lgKf_re_ge (t := (t.re : ℂ)) (by rw [← ofReal_one, ← ofReal_sub, Complex.norm_real]; exact hx)
      have h4 : 0 ≤ 3 / 2 * (lgKf t.re).re := by linarith
      rw [pcfζc, lgκf, h2, show (3 / 2 : ℂ) * ((lgKf t.re).re : ℝ) = ((3 / 2 * (lgKf t.re).re : ℝ) : ℂ) by push_cast; rfl, show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; rfl,
        ← ofReal_cpow h4, ← ofReal_one, ← ofReal_sub, ← ofReal_mul, ofReal_im]
    have hmem (s : ℝ) (hs : s ∈ Icc 0 t.im) : ‖(t.re : ℂ) + s * I - 1‖ ≤ ‖t - 1‖ := by
      refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, one_re, sub_im, add_im, mul_im, zero_add, one_im, sub_zero]
      nlinarith [hs.1, hs.2]
    have hd (s : ℝ) (hs : s ∈ Icc 0 t.im) : HasDerivAt (fun s : ℝ => (pcfζc ((t.re : ℂ) + s * I)).im) (deriv pcfζc ((t.re : ℂ) + s * I)).re s := by
      have h2 : DifferentiableAt ℂ pcfζc ((t.re : ℂ) + s * I) := (hdiff _ (lt_of_le_of_lt (hmem s hs) ht2)).differentiableAt (hDo.mem_nhds (lt_of_le_of_lt (hmem s hs) ht2))
      have h3 : HasDerivAt (fun s : ℝ => (t.re : ℂ) + s * I) I s := by simpa using (((hasDerivAt_id (s : ℂ)).mul_const I).const_add (t.re : ℂ)).comp_ofReal
      have h4 := imCLM.hasFDerivAt.comp_hasDerivAt s (HasDerivAt.comp (h₂ := pcfζc) s h2.hasDerivAt h3)
      refine h4.congr_deriv ?_
      simp
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t.im) (fun s hs => (hd s hs).continuousAt.continuousWithinAt) (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [(hd s (interior_subset hs)).deriv]
        exact ((hball _ (by rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_le_of_lt (hmem s (interior_subset hs)) htε)).2).le)
    have := hmono (left_mem_Icc.2 him) (right_mem_Icc.2 him) him
    simpa [hreal] using this
  obtain ⟨hm, hlog, harg⟩ := log_mul_upper hs1 q1 (by simpa using him) (lt_of_lt_of_le hκ (by linarith)) hζim
  obtain ⟨p1, -, p3, p4⟩ := pcfφc_facts ht2
  obtain ⟨hq0, hlq⟩ := disk_log_q ht2 ht1 him
  have hζ0 : pcfζc t ≠ 0 := mul_ne_zero hs1 q1
  refine ⟨⟨hζ0, p1, by rw [lgρ, cpow_def_of_ne_zero hq0]; exact Complex.exp_ne_zero _, arg_nonneg_iff.2 hζim, ?_, ?_⟩, harg, hκ.le⟩
  · have e : pcfζc t ^ (3 / 2 : ℂ) = (t - 1) ^ (3 / 2 : ℂ) * lgκf t ^ (3 / 2 : ℂ) := by
      rw [cpow_def_of_ne_zero hζ0, pcfζc, hlog, cpow_def_of_ne_zero hs1, cpow_def_of_ne_zero q1, ← Complex.exp_add]; congr 1; ring
    rw [e, q3, lgξ_eq_lgKf ht2 ht1 him]; ring
  · rw [pcfφc, lgρ, cpow_def_of_ne_zero p3, cpow_def_of_ne_zero hq0, cpow_def_of_ne_zero hζ0, pcfζc, hlog, p4, hlq, ← Complex.exp_add]; congr 1; ring

end Azurite.DLMF
