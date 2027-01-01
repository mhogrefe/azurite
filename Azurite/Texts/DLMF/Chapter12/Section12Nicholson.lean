/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section3Modulus
public import Azurite.Texts.DLMF.Chapter12.Section5Contour
public import Azurite.Texts.DLMF.Chapter10.Section22WSTail

@[expose] public section

/-!
# DLMF 12.12.4: the Nicholson-type integral

The formula for real `a`, `z` is `pcfF_sq_eq_integral` (§12.3), with `y = e^{−2t}`. Both sides are entire in `z` and holomorphic in `a` for `ℜa < ½`, so it holds for all complex `z` and `ℜa < ½`
(`pcf_nicholson_y`, `dlmf_12_12_4`). `Ū(a, z) = Γ(½ − a)V(a, z)` (12.2.21).
-/

open Complex Set MeasureTheory Filter Topology
open scoped Real

namespace Azurite.DLMF

/-- `y^{s−1}(1 − y²)^{−½}e^{½z²(1−y)/(1+y)}`. -/
noncomputable def pcfNc (s z : ℂ) (y : ℝ) : ℂ := (y : ℂ) ^ (s - 1) * (((1 - y ^ 2) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * cexp (pcfKap y * z ^ 2 / 2)

theorem integrableOn_pcfW {σ : ℝ} (hσ : 0 < σ) : IntegrableOn (pcfW σ) (Ioo 0 1) := by
  have h := (integral_rpow_mul_one_sub_sq hσ).1
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h
  exact h

theorem aestronglyMeasurable_pcfNc (s z : ℂ) : AEStronglyMeasurable (pcfNc s z) (volume.restrict (Ioo 0 1)) := by
  refine ContinuousOn.aestronglyMeasurable (fun y hy => ?_) measurableSet_Ioo
  have h1 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have c1 : ContinuousAt (fun y : ℝ => (1 - y ^ 2) ^ (-(1 / 2) : ℝ)) y := ContinuousAt.rpow_const (by fun_prop) (Or.inl h1.ne')
  have c2 := continuous_pcfKap
  have c3 : Continuous fun y : ℝ => cexp (pcfKap y * z ^ 2 / 2) := by fun_prop
  exact (((hasDerivAt_cpow_ofReal (s - 1) hy.1).continuousAt.mul (continuous_ofReal.continuousAt.comp c1)).mul c3.continuousAt).continuousWithinAt

theorem norm_pcfNc_le (s z : ℂ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : ‖pcfNc s z y‖ ≤ Real.exp (‖z‖ ^ 2) * pcfW s.re y := by
  have h1 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  have h2 : 0 ≤ pcfKap y ∧ pcfKap y ≤ 1 := by
    rw [pcfKap, abs_of_pos hy.1]
    exact ⟨div_nonneg (by linarith [hy.2]) (by linarith [hy.1]), by rw [div_le_one (by linarith [hy.1])]; linarith [hy.1]⟩
  have h3 : ‖cexp (pcfKap y * z ^ 2 / 2)‖ ≤ Real.exp (‖z‖ ^ 2) := by
    refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg h2.1, norm_pow, RCLike.norm_ofNat]
    nlinarith [sq_nonneg ‖z‖, mul_le_mul_of_nonneg_right h2.2 (sq_nonneg ‖z‖)]
  rw [pcfNc, norm_mul, norm_mul, norm_cpow_ofReal_pos hy.1, sub_re, one_re, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right h3 (by have := hy.1; positivity)

theorem integrableOn_pcfNc {s : ℂ} (hs : 0 < s.re) (z : ℂ) : IntegrableOn (pcfNc s z) (Ioo 0 1) :=
  Integrable.mono' ((integrableOn_pcfW hs).const_mul _) (aestronglyMeasurable_pcfNc s z) ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun _ hy => norm_pcfNc_le s z hy))

/-- Real arguments. -/
theorem pcfNc_real {a : ℝ} (ha : a < 1 / 2) (x : ℝ) : pcfU a x ^ 2 + (Gamma (1 / 2 - a) * pcfV a x) ^ 2 = 2 / π * Gamma (1 / 2 - a) * ∫ y in Ioo (0 : ℝ) 1, pcfNc (1 / 2 - a) x y := by
  have h := pcfF_sq_eq_integral ha x
  have hG : Gamma (1 / 2 - (a : ℂ)) = (Real.Gamma (1 / 2 - a) : ℝ) := by rw [← Gamma_ofReal]; push_cast; rfl
  have hI : ∫ y in Ioo (0 : ℝ) 1, pcfNc (1 / 2 - a) x y = (pcfN (1 / 2 - a) pcfK0 x : ℝ) := by
    rw [pcfN, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine Eq.trans (setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_) (integral_ofReal (𝕜 := ℂ))
    simp only [pcfNc, pcfW, pcfK0]
    rw [show (1 / 2 - (a : ℂ) - 1) = ((1 / 2 - a - 1 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hy.1.le,
      show cexp (pcfKap y * (x : ℂ) ^ 2 / 2) = ((Real.exp (pcfKap y * x ^ 2 / 2) : ℝ) : ℂ) by rw [ofReal_exp]; push_cast; rfl, ← ofReal_mul, ← ofReal_mul]
    rfl
  rw [(pcf_ofReal a x).1, (pcf_ofReal a x).2, hG, hI, show ((pcfUr a x : ℝ) : ℂ) ^ 2 + ((Real.Gamma (1 / 2 - a) : ℝ) * (pcfVr a x : ℝ) : ℂ) ^ 2 = ((pcfF a x ^ 2 : ℝ) : ℂ) by
    rw [(pcfF_sq a x).1, pcfUbar]; push_cast; ring, h]
  push_cast; ring

/-- Two entire functions that agree on the real axis are equal; local form. -/
theorem frequently_nhds_of_real (c : ℝ) {P : ℂ → Prop} (h : ∀ᶠ x : ℝ in 𝓝 c, P x) : ∃ᶠ z in 𝓝[≠] (c : ℂ), P z := by
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] c) (𝓝[≠] (c : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_ofReal.tendsto c).mono_left nhdsWithin_le_nhds, by filter_upwards [self_mem_nhdsWithin] with x hx; exact fun h0 => hx (show x = c from ofReal_injective h0)⟩
  exact ht.frequently (Eventually.frequently (nhdsWithin_le_nhds h))

/-- 12.12.4 with `y = e^{−2t}`. -/
theorem pcf_nicholson_y {a : ℂ} (ha : a.re < 1 / 2) (z : ℂ) : pcfU a z ^ 2 + (Gamma (1 / 2 - a) * pcfV a z) ^ 2 = 2 / π * Gamma (1 / 2 - a) * ∫ y in Ioo (0 : ℝ) 1, pcfNc (1 / 2 - a) z y := by
  have hreS (a : ℂ) : (1 / 2 - a).re = 1 / 2 - a.re := by rw [show (1 / 2 - a : ℂ) = ((1 / 2 : ℝ) : ℂ) - a by push_cast; rfl, sub_re, ofReal_re]
  -- real `a`, complex `z`
  have h1 {a : ℝ} (ha : a < 1 / 2) (z : ℂ) : pcfU a z ^ 2 + (Gamma (1 / 2 - a) * pcfV a z) ^ 2 = 2 / π * Gamma (1 / 2 - a) * ∫ y in Ioo (0 : ℝ) 1, pcfNc (1 / 2 - a) z y := by
    have hs : 0 < (1 / 2 - (a : ℂ)).re := by rw [hreS, ofReal_re]; linarith
    have d1 : Differentiable ℂ fun z => pcfU a z ^ 2 + (Gamma (1 / 2 - a) * pcfV a z) ^ 2 :=
      ((dlmf_12_2_i_entire a 0 0).1.1.pow 2).add (((dlmf_12_2_i_entire a 0 0).1.2.1.const_mul _).pow 2)
    have d2 : DifferentiableOn ℂ (fun z => ∫ y in Ioo (0 : ℝ) 1, pcfNc (1 / 2 - a) z y) univ := by
      refine differentiableOn_param_integral measurableSet_Ioo isOpen_univ (fun z => aestronglyMeasurable_pcfNc _ z) (fun y _ => by unfold pcfNc; fun_prop) fun z₀ _ =>
        ⟨1, one_pos, fun y => Real.exp ((‖z₀‖ + 1) ^ 2) * pcfW (1 / 2 - (a : ℂ)).re y, (integrableOn_pcfW hs).const_mul _, fun z hz y hy => (norm_pcfNc_le _ z hy).trans ?_⟩
      have h3 : ‖z‖ ≤ ‖z₀‖ + 1 := by have := norm_le_norm_add_norm_sub' z z₀; linarith
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (pow_le_pow_left₀ (norm_nonneg _) h3 2)) (by unfold pcfW; have := hy.1; have : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
                                                                                                       positivity)
    have d3 : DifferentiableOn ℂ (fun z => 2 / π * Gamma (1 / 2 - a) * ∫ y in Ioo (0 : ℝ) 1, pcfNc (1 / 2 - a) z y) univ := d2.const_mul _
    exact (d1.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_frequently_eq (d3.analyticOnNhd isOpen_univ) isPreconnected_univ (mem_univ ((0 : ℝ) : ℂ))
      (frequently_nhds_of_real 0 (Eventually.of_forall fun x => pcfNc_real ha x)) (mem_univ z)
  -- complex `a`
  have hU : IsOpen {a : ℂ | a.re < 1 / 2} := isOpen_lt continuous_re continuous_const
  have gG : DifferentiableOn ℂ (fun a : ℂ => Gamma (1 / 2 - a)) {a : ℂ | a.re < 1 / 2} := fun a ha => by
    have ha' : a.re < 1 / 2 := ha
    refine (DifferentiableAt.comp (g := Gamma) a (differentiableAt_Gamma _ fun m h => ?_) (by fun_prop)).differentiableWithinAt
    have h3 := congrArg re h
    rw [hreS, neg_re, natCast_re] at h3
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith
  have d1 : DifferentiableOn ℂ (fun a : ℂ => pcfU a z ^ 2 + (Gamma (1 / 2 - a) * pcfV a z) ^ 2) {a : ℂ | a.re < 1 / 2} :=
    ((dlmf_12_2_i_entire 0 0 z).2.1.differentiableOn.pow 2).add ((gG.mul (dlmf_12_2_i_entire 0 0 z).2.2.1.differentiableOn).pow 2)
  have d2 : DifferentiableOn ℂ (fun a : ℂ => ∫ y in Ioo (0 : ℝ) 1, pcfNc (1 / 2 - a) z y) {a : ℂ | a.re < 1 / 2} := by
    refine differentiableOn_param_integral measurableSet_Ioo hU (fun a => aestronglyMeasurable_pcfNc _ z) (fun y hy => ?_) fun a₀ ha₀ => ?_
    · have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.1.ne'
      have h1 : Differentiable ℂ fun a : ℂ => (y : ℂ) ^ (1 / 2 - a - 1) := fun a => DifferentiableAt.const_cpow (by fun_prop) (Or.inl hy')
      exact (h1.mul_const _).mul_const _
    · have ha₀' : a₀.re < 1 / 2 := ha₀
      set δ := (1 / 2 - a₀.re) / 2 with hδ
      have hδ0 : 0 < δ := by rw [hδ]; linarith
      refine ⟨δ, hδ0, fun y => Real.exp (‖z‖ ^ 2) * pcfW δ y, (integrableOn_pcfW hδ0).const_mul _, fun a h y hy => (norm_pcfNc_le _ z hy).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)⟩
      have h2 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      have hre := (abs_le.1 ((abs_re_le_norm (a - a₀)).trans h)).2
      rw [sub_re] at hre
      rw [pcfW, pcfW, hreS]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hy.1 hy.2.le (by linarith)) (by positivity)
  have d3 : DifferentiableOn ℂ (fun a : ℂ => 2 / π * Gamma (1 / 2 - a) * ∫ y in Ioo (0 : ℝ) 1, pcfNc (1 / 2 - a) z y) {a : ℂ | a.re < 1 / 2} := (gG.const_mul _).mul d2
  exact (d1.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq (d3.analyticOnNhd hU) (convex_halfSpace_re_lt _).isPreconnected (show ((0 : ℝ) : ℂ) ∈ {a : ℂ | a.re < 1 / 2} by show ((0 : ℝ) : ℂ).re < _; rw [ofReal_re]; norm_num)
    (frequently_nhds_of_real 0 ((gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)).mono fun a ha => h1 ha z)) ha

/-! ### The variable `t` -/

theorem exp_neg_two_image : (fun t : ℝ => Real.exp (-(2 * t))) '' Ioi 0 = Ioo 0 1 := by
  ext y; constructor
  · rintro ⟨t, ht, rfl⟩
    have ht0 : 0 < t := ht
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith)⟩
  · rintro ⟨h0, h1⟩
    refine ⟨-(Real.log y / 2), ?_, ?_⟩
    · have := Real.log_neg h0 h1; show 0 < -(Real.log y / 2); linarith
    · show Real.exp (-(2 * -(Real.log y / 2))) = y
      rw [show -(2 * -(Real.log y / 2)) = Real.log y by ring, Real.exp_log h0]

/-- The substitution `y = e^{−2t}`. -/
theorem pcfNc_subst (a z : ℂ) {t : ℝ} (ht : 0 < t) : |(-(2 * Real.exp (-(2 * t))))| • pcfNc (1 / 2 - a) z (Real.exp (-(2 * t))) =
    (√2 : ℝ) * (cexp (2 * a * t + 1 / 2 * z ^ 2 * Real.tanh t) / (√(Real.sinh (2 * t)) : ℝ)) := by
  have hy := Real.exp_pos (-(2 * t))
  have hsh : 0 < Real.sinh (2 * t) := Real.sinh_pos_iff.2 (by linarith)
  have hs2 : 0 < √2 := by positivity
  have h1 : 1 - Real.exp (-(2 * t)) ^ 2 = 2 * Real.exp (-(2 * t)) * Real.sinh (2 * t) := by
    have : Real.exp (-(2 * t)) * Real.exp (2 * t) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [Real.sinh_eq]; linear_combination -this
  have h2 : (1 - Real.exp (-(2 * t)) ^ 2) ^ (-(1 / 2) : ℝ) = Real.exp t / (√2 * √(Real.sinh (2 * t))) := by
    rw [h1, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity), Real.sqrt_mul two_pos.le, Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul, show -(2 * t) * (1 / 2) = -t by ring, Real.exp_neg]
    field_simp
  have h3 : pcfKap (Real.exp (-(2 * t))) = Real.tanh t := by
    rw [pcfKap, abs_of_pos hy, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, show -(2 * t) = -t + -t by ring, Real.exp_add]
    have : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h0 := Real.exp_pos t
    have h0' := Real.exp_pos (-t)
    rw [div_eq_div_iff (by positivity) (by positivity)]
    generalize Real.exp t = u at *
    generalize Real.exp (-t) = v at *
    linear_combination (-v) * this
  have h4 : ((Real.exp (-(2 * t)) : ℝ) : ℂ) ^ (1 / 2 - a - 1) = cexp (2 * a * t + t) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 hy.ne'), ← ofReal_log hy.le, Real.log_exp]; congr 1; push_cast; ring
  have hs2c : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by exact_mod_cast Real.mul_self_sqrt two_pos.le
  have hs0 : ((√2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs2.ne'
  have hsh0 : ((√(Real.sinh (2 * t)) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hsh).ne'
  rw [abs_neg, abs_of_pos (by positivity), Complex.real_smul, pcfNc, h2, h3, h4]
  have h5 : cexp (2 * a * t + t) * ((Real.exp (-(2 * t)) : ℝ) : ℂ) * ((Real.exp t : ℝ) : ℂ) = cexp (2 * a * t) := by
    rw [ofReal_exp, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [Complex.exp_add (2 * a * t) (1 / 2 * z ^ 2 * ((Real.tanh t : ℝ) : ℂ)), show (1 / 2 * z ^ 2 * ((Real.tanh t : ℝ) : ℂ)) = ((Real.tanh t : ℝ) : ℂ) * z ^ 2 / 2 by ring, ← h5]
  simp only [ofReal_div, ofReal_mul, ofReal_ofNat]
  generalize cexp (2 * a * t + t) = E₁
  generalize ((Real.exp (-(2 * t)) : ℝ) : ℂ) = E₂
  generalize ((Real.exp t : ℝ) : ℂ) = E₃
  generalize cexp (((Real.tanh t : ℝ) : ℂ) * z ^ 2 / 2) = E₄
  generalize ((√(Real.sinh (2 * t)) : ℝ) : ℂ) = S at *
  generalize ((√2 : ℝ) : ℂ) = R at *
  field_simp
  linear_combination (-(E₂ * E₁ * E₃ * E₄)) * hs2c

/-- **DLMF 12.12.4**: `U(a, z)² + Ū(a, z)² = (2^{3/2}/π)Γ(½ − a)∫₀^∞e^{2at+½z²tanh t}(sinh(2t))^{−½}dt`, `ℜa < ½`, every complex `z`; `Ū(a, z) = Γ(½ − a)V(a, z)`. -/
theorem dlmf_12_12_4 {a : ℂ} (ha : a.re < 1 / 2) (z : ℂ) : IntegrableOn (fun t : ℝ => cexp (2 * a * t + 1 / 2 * z ^ 2 * Real.tanh t) / (√(Real.sinh (2 * t)) : ℝ)) (Ioi 0) ∧
    pcfU a z ^ 2 + (Gamma (1 / 2 - a) * pcfV a z) ^ 2 = (2 : ℂ) ^ (3 / 2 : ℂ) / π * Gamma (1 / 2 - a) * ∫ t in Ioi (0 : ℝ), cexp (2 * a * t + 1 / 2 * z ^ 2 * Real.tanh t) / (√(Real.sinh (2 * t)) : ℝ) := by
  have hs : 0 < (1 / 2 - a).re := by rw [show (1 / 2 - a : ℂ) = ((1 / 2 : ℝ) : ℂ) - a by push_cast; rfl, sub_re, ofReal_re]; linarith
  have hd (t : ℝ) (_ : t ∈ Ioi (0 : ℝ)) : HasDerivWithinAt (fun t : ℝ => Real.exp (-(2 * t))) (-(2 * Real.exp (-(2 * t)))) (Ioi 0) t := by
    refine HasDerivAt.hasDerivWithinAt ((((hasDerivAt_id t).const_mul 2).neg.exp).congr_deriv ?_)
    simp only [Pi.neg_apply, id]; ring
  have hinj : InjOn (fun t : ℝ => Real.exp (-(2 * t))) (Ioi 0) := fun x _ y _ h => by have := Real.exp_injective h; linarith
  have hs0 : ((√2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have i1 := integrableOn_pcfNc hs z
  rw [← exp_neg_two_image, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hinj] at i1
  constructor
  · refine IntegrableOn.congr_fun (Integrable.const_mul i1 (((√2 : ℝ) : ℂ)⁻¹)) (fun t ht => ?_) measurableSet_Ioi
    rw [pcfNc_subst a z ht, ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
  · have h32 : (2 : ℂ) ^ (3 / 2 : ℂ) = 2 * (√2 : ℝ) := by
      rw [show (3 / 2 : ℂ) = 1 + ((1 / 2 : ℝ) : ℂ) by push_cast; ring, cpow_add _ _ two_ne_zero, cpow_one, Real.sqrt_eq_rpow, ofReal_cpow two_pos.le]; push_cast; rfl
    rw [pcf_nicholson_y ha z, ← exp_neg_two_image, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj, setIntegral_congr_fun measurableSet_Ioi fun t ht => pcfNc_subst a z ht, integral_const_mul, h32]
    ring

/-- "When `z (= x)` is real the left-hand side equals `(F(a, x))²`", `a` real. -/
theorem dlmf_12_12_4_real {a : ℝ} (ha : a < 1 / 2) (x : ℝ) : pcfF a x ^ 2 = 2 ^ (3 / 2 : ℝ) / π * Real.Gamma (1 / 2 - a) * ∫ t in Ioi (0 : ℝ), Real.exp (2 * a * t + 1 / 2 * x ^ 2 * Real.tanh t) / √(Real.sinh (2 * t)) := by
  have h := (dlmf_12_12_4 (a := a) (by rwa [ofReal_re]) x).2
  have hG : Gamma (1 / 2 - (a : ℂ)) = (Real.Gamma (1 / 2 - a) : ℝ) := by rw [← Gamma_ofReal]; push_cast; rfl
  have hI : ∫ t in Ioi (0 : ℝ), cexp (2 * a * t + 1 / 2 * (x : ℂ) ^ 2 * Real.tanh t) / (√(Real.sinh (2 * t)) : ℝ) = ((∫ t in Ioi (0 : ℝ), Real.exp (2 * a * t + 1 / 2 * x ^ 2 * Real.tanh t) / √(Real.sinh (2 * t)) : ℝ) : ℂ) := by
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun t => ?_)) (integral_ofReal (𝕜 := ℂ))
    show _ = ((Real.exp (2 * a * t + 1 / 2 * x ^ 2 * Real.tanh t) / √(Real.sinh (2 * t)) : ℝ) : ℂ)
    rw [ofReal_div, ofReal_exp]; push_cast; rfl
  have h2 : (2 : ℂ) ^ (3 / 2 : ℂ) = ((2 ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by rw [ofReal_cpow two_pos.le]; push_cast; rfl
  rw [(pcf_ofReal a x).1, (pcf_ofReal a x).2, hG, hI, h2] at h
  rw [(pcfF_sq a x).1, pcfUbar]
  exact_mod_cast h

end Azurite.DLMF
