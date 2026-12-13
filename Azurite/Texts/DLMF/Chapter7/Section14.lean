/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section14Aux

@[expose] public section

/-!
# §7.14(i): integrals of the error functions

* **7.14.1**, Fourier transform of `erfc(bt)`: `dlmf_7_14_1`, `a ≠ 0`. For `a = 0`,
  `dlmf_7_14_1_zero` gives the value and `dlmf_7_14_1_limit` shows that the right side tends to
  it, as DLMF says ("the limit is taken").
* **7.14.2–7.14.3**, Laplace transforms of `erf(bt)` and `erf √(bt)`: `dlmf_7_14_2`,
  `dlmf_7_14_3`.

Each integrand has an explicit antiderivative in terms of `erf`/`erfc`. The integral is then the
difference of the limits at `∞` and `0+` (`integral_Ioi_eq_sub_of_deriv`). The `erfc` decay
bounds of `Section14Aux` give the limit at `∞` and integrability.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

theorem integrableOn_Ioi_of_le_exp {f : ℝ → ℂ} {C δ : ℝ} (hδ : 0 < δ)
    (hc : ContinuousOn f (Ioi 0)) (hb : ∀ t ∈ Ioi (0 : ℝ), ‖f t‖ ≤ C * Real.exp (-δ * t)) :
    IntegrableOn f (Ioi 0) :=
  Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hδ).const_mul C)
    (hc.aestronglyMeasurable measurableSet_Ioi) (ae_restrict_of_forall_mem measurableSet_Ioi hb)

theorem quad_le_lin {c d t : ℝ} (hd : 0 < d) : c * t - d * t ^ 2 ≤ (c + 1) ^ 2 / (4 * d) - t := by
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (2 * d * t - (c + 1))]

theorem exp_quad_le {c d t : ℝ} (hd : 0 < d) :
    Real.exp (c * t - d * t ^ 2) ≤ Real.exp ((c + 1) ^ 2 / (4 * d)) * Real.exp (-1 * t) := by
  rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [quad_le_lin (c := c) (t := t) hd])

theorem tendsto_exp_neg_mul_atTop {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t : ℝ => Real.exp (-δ * t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))

/-- `|ph b| < π/4` gives `ℜb > 0` and `ℜ(b²) > 0`. -/
theorem re_pos_of_abs_arg_lt {b : ℂ} (hb0 : b ≠ 0) (hb : |arg b| < π / 4) :
    0 < b.re ∧ 0 < (b ^ 2).re := by
  have h := abs_im_lt_re_of_abs_arg_lt hb0 hb
  have h0 : 0 < b.re := lt_of_le_of_lt (abs_nonneg _) h
  refine ⟨h0, ?_⟩
  rw [sq, mul_re]
  have := abs_lt.1 h
  nlinarith

theorem norm_erf_le_two {z : ℂ} (hz : 0 ≤ z.re) (hz2 : 0 ≤ (z ^ 2).re) : ‖erf z‖ ≤ 2 := by
  have h : erf z = 1 - erfc z := by rw [dlmf_7_2_2]; ring
  rw [h]
  refine (norm_sub_le _ _).trans ?_
  have := (norm_erfc_le_exp hz).trans (Real.exp_le_one_iff.2 (by linarith))
  rw [norm_one]; linarith

theorem erf_zero' : erf 0 = 0 := by simp [erf]

/-- `ℜ((bt + c)²) ≥ ℜ(c²) − ℜ(bc)²/ℜ(b²)` for `ℜ(b²) > 0`. -/
theorem re_sq_lin_ge (b c : ℂ) (hb2 : 0 < (b ^ 2).re) (t : ℝ) :
    -((b * c).re ^ 2 / (b ^ 2).re - (c ^ 2).re) ≤ ((b * t + c) ^ 2).re := by
  have e : ((b * t + c) ^ 2).re = (b ^ 2).re * t ^ 2 + 2 * (b * c).re * t + (c ^ 2).re := by
    have : (b * t + c) ^ 2 = b ^ 2 * ((t ^ 2 : ℝ) : ℂ) + (2 * (b * c)) * (t : ℂ) + c ^ 2 := by
      push_cast; ring
    have h2 : (2 * (b * c)).re = 2 * (b * c).re := by simp
    rw [this, add_re, add_re, re_mul_ofReal, re_mul_ofReal, h2]
  rw [e]
  have h : 0 ≤ ((b ^ 2).re * t + (b * c).re) ^ 2 / (b ^ 2).re := by positivity
  have e2 : ((b ^ 2).re * t + (b * c).re) ^ 2 / (b ^ 2).re =
      (b ^ 2).re * t ^ 2 + 2 * (b * c).re * t + (b * c).re ^ 2 / (b ^ 2).re := by
    field_simp; ring
  linarith

/-- **DLMF 7.14.2**: `∫_0^∞ e^{−at} erf(bt) dt = (1/a) e^{a²/(4b²)} erfc(a/(2b))`,
`ℜa > 0`, `|ph b| < π/4`. -/
theorem dlmf_7_14_2 {a b : ℂ} (ha : 0 < a.re) (hb0 : b ≠ 0) (hb : |arg b| < π / 4) :
    ∫ t in Ioi (0 : ℝ), cexp (-a * t) * erf (b * t) =
      1 / a * cexp (a ^ 2 / (4 * b ^ 2)) * erfc (a / (2 * b)) := by
  obtain ⟨hbr, hb2⟩ := re_pos_of_abs_arg_lt hb0 hb
  have ha0 : a ≠ 0 := fun h => by rw [h, zero_re] at ha; exact lt_irrefl _ ha
  set Ψ : ℝ → ℂ := fun t => -(1 / a) * (cexp (-a * t) * erf (b * t) +
    cexp (a ^ 2 / (4 * b ^ 2)) * erfc (b * t + a / (2 * b))) with hΨ
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt Ψ (cexp (-a * t) * erf (b * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => b * (t : ℂ)) b t := by
      simpa using ((hasDerivAt_id (t : ℂ)).const_mul b).comp_ofReal
    have h2 : HasDerivAt (fun t : ℝ => -a * (t : ℂ)) (-a) t := by
      simpa using ((hasDerivAt_id (t : ℂ)).const_mul (-a)).comp_ofReal
    have h3 : HasDerivAt (fun t : ℝ => b * (t : ℂ) + a / (2 * b)) b t := h1.add_const _
    have := ((h2.cexp.mul ((hasDerivAt_erf _).comp t h1)).add
      (((hasDerivAt_erfc_complex _).comp t h3).const_mul (cexp (a ^ 2 / (4 * b ^ 2))))).const_mul
      (-(1 / a))
    refine this.congr_deriv ?_
    have e : cexp (-a * t) * cexp (-(b * t) ^ 2) =
        cexp (a ^ 2 / (4 * b ^ 2)) * cexp (-(b * t + a / (2 * b)) ^ 2) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; field_simp; ring
    have h : 1 / a * a = 1 := by field_simp
    simp only [Function.comp_def]
    linear_combination (-(1 / a) * (2 / ((√π : ℝ) : ℂ)) * b) * e +
      (cexp (-a * t) * erf (b * t)) * h
  have hint : IntegrableOn (fun t : ℝ => cexp (-a * t) * erf (b * t)) (Ioi 0) := by
    refine integrableOn_Ioi_of_le_exp (C := 2) ha ?_ fun t ht => ?_
    · have := dlmf_7_2_i_erf_entire.continuous
      exact Continuous.continuousOn (by fun_prop)
    · rw [norm_mul, Complex.norm_exp]
      have hre : (-a * (t : ℂ)).re = -a.re * t := by simp
      rw [hre]
      have : ‖erf (b * t)‖ ≤ 2 := norm_erf_le_two (by simp; exact mul_nonneg hbr.le ht.out.le)
        (by rw [mul_pow, ← ofReal_pow, mul_comm, re_ofReal_mul]; positivity)
      nlinarith [Real.exp_pos (-a.re * t)]
  have hcont : Continuous Ψ := by
    have := dlmf_7_2_i_erf_entire.continuous
    have := dlmf_7_2_i_erfc_entire.continuous
    simp only [hΨ]; fun_prop
  have h0 : Tendsto Ψ (𝓝[>] 0) (𝓝 (-(1 / a) * (cexp (a ^ 2 / (4 * b ^ 2)) *
      erfc (a / (2 * b))))) := by
    have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    convert this using 2
    simp [hΨ, erf_zero']
  have hX : Tendsto (fun t : ℝ => cexp (-a * t) * erf (b * t)) atTop (𝓝 0) := by
    have hlim := (tendsto_exp_neg_mul_atTop ha).const_mul 2
    rw [mul_zero] at hlim
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [norm_mul, Complex.norm_exp]
    have hre : (-a * (t : ℂ)).re = -a.re * t := by simp
    rw [hre]
    have : ‖erf (b * t)‖ ≤ 2 := norm_erf_le_two (by simp; exact mul_nonneg hbr.le ht)
      (by rw [mul_pow, ← ofReal_pow, mul_comm, re_ofReal_mul]; positivity)
    nlinarith [Real.exp_pos (-a.re * t)]
  have hY : Tendsto (fun t : ℝ => erfc (b * t + a / (2 * b))) atTop (𝓝 0) :=
    tendsto_erfc_zero_of (M := ((b * (a / (2 * b))).re ^ 2 / (b ^ 2).re - ((a / (2 * b)) ^ 2).re))
      (by
        have : Tendsto (fun t : ℝ => b.re * t + (a / (2 * b)).re) atTop atTop :=
          tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hbr)
        exact this.congr fun t => by simp)
      (Eventually.of_forall fun t => re_sq_lin_ge b _ hb2 t)
  have hinf : Tendsto Ψ atTop (𝓝 0) := by
    have := (hX.add (hY.const_mul (cexp (a ^ 2 / (4 * b ^ 2))))).const_mul (-(1 / a))
    simpa [hΨ] using this
  rw [integral_Ioi_eq_sub_of_deriv hd hint h0 hinf]
  ring

theorem faddeeva_eq_dawson (z : ℂ) :
    faddeeva z = cexp (-z ^ 2) + 2 * I / ((√π : ℝ) : ℂ) * dawson z := by
  unfold faddeeva dawson; ring

theorem erfc_zero' : erfc 0 = 1 := by rw [dlmf_7_2_2, erf_zero']; ring

theorem dawson_zero : dawson 0 = 0 := by simp [dawson]

theorem hasDerivAt_ofReal_mul (c : ℂ) (t : ℝ) : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c t := by
  simpa using ((hasDerivAt_id (t : ℂ)).const_mul c).comp_ofReal

/-- `F′(0) = 1`. -/
theorem hasDerivAt_dawson_zero : HasDerivAt dawson 1 0 := by
  have hs := sqrt_pi_ne_zero
  have e : dawson = fun z => ((√π : ℝ) : ℂ) / (2 * I) *
      (cexp (-z ^ 2) * (erfc (-I * z) - 1)) := by
    funext z
    have h := faddeeva_eq_dawson z
    rw [dlmf_7_2_3] at h
    rw [show cexp (-z ^ 2) * (erfc (-I * z) - 1) = 2 * I / ((√π : ℝ) : ℂ) * dawson z by
      linear_combination h]
    field_simp
  rw [e]
  have h1 : HasDerivAt (fun z : ℂ => cexp (-z ^ 2)) (cexp (-(0 : ℂ) ^ 2) * (-(2 * 0))) 0 := by
    have := ((hasDerivAt_pow 2 (0 : ℂ)).neg).cexp
    simpa using this
  have h2 : HasDerivAt (fun z : ℂ => erfc (-I * z) - 1)
      (-(2 / ((√π : ℝ) : ℂ) * cexp (-(-I * 0) ^ 2)) * (-I)) 0 :=
    ((hasDerivAt_erfc_complex _).comp 0 ((hasDerivAt_id (0 : ℂ)).const_mul (-I) |>.congr_deriv
      (by simp))).sub_const 1
  have := (h1.mul h2).const_mul (((√π : ℝ) : ℂ) / (2 * I))
  refine this.congr_deriv ?_
  simp only [mul_zero, neg_zero, Complex.exp_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, erfc_zero', sub_self, one_mul, zero_add]
  field_simp

/-- **DLMF 7.14.1**: `∫_0^∞ e^{2iat} erfc(bt) dt = F(a/b)/(a√π) + (i/(2a))(1 − e^{−(a/b)²})`,
`a ≠ 0`, `|ph b| < π/4`. -/
theorem dlmf_7_14_1 {a b : ℂ} (ha : a ≠ 0) (hb0 : b ≠ 0) (hb : |arg b| < π / 4) :
    ∫ t in Ioi (0 : ℝ), cexp (2 * I * a * t) * erfc (b * t) =
      1 / (a * ((√π : ℝ) : ℂ)) * dawson (a / b) + I / (2 * a) * (1 - cexp (-(a / b) ^ 2)) := by
  obtain ⟨hbr, hb2⟩ := re_pos_of_abs_arg_lt hb0 hb
  have hs := sqrt_pi_ne_zero
  set w := a / b with hw
  set Ψ : ℝ → ℂ := fun t => 1 / (2 * I * a) * (cexp (2 * I * a * t) * erfc (b * t) -
    cexp (-w ^ 2) * erfc (b * t + -I * w)) with hΨ
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt Ψ (cexp (2 * I * a * t) * erfc (b * t)) t := by
    intro t _
    have h1 := hasDerivAt_ofReal_mul b t
    have h2 := (hasDerivAt_ofReal_mul (2 * I * a) t).cexp
    have h3 : HasDerivAt (fun t : ℝ => b * (t : ℂ) + -I * w) b t := h1.add_const _
    have := ((h2.mul ((hasDerivAt_erfc_complex _).comp t h1)).sub
      (((hasDerivAt_erfc_complex _).comp t h3).const_mul (cexp (-w ^ 2)))).const_mul
      (1 / (2 * I * a))
    refine this.congr_deriv ?_
    have e : cexp (2 * I * a * t) * cexp (-(b * t) ^ 2) =
        cexp (-w ^ 2) * cexp (-(b * t + -I * w) ^ 2) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
      rw [hw]; field_simp; linear_combination (a ^ 2) * I_sq
    have h : 1 / (2 * I * a) * (2 * I * a) = 1 := by field_simp
    simp only [Function.comp_def]
    linear_combination (1 / (2 * I * a) * (-(2 / ((√π : ℝ) : ℂ))) * b) * e +
      (cexp (2 * I * a * t) * erfc (b * t)) * h
  set d := (b ^ 2).re
  set c := -2 * a.im
  have hbound : ∀ t : ℝ, 0 ≤ t → ‖cexp (2 * I * a * t) * erfc (b * t)‖ ≤
      Real.exp ((c + 1) ^ 2 / (4 * d)) * Real.exp (-1 * t) := by
    intro t ht
    rw [norm_mul, Complex.norm_exp]
    have hre : (2 * I * a * (t : ℂ)).re = c * t := by simp [c]
    rw [hre]
    have h1 := norm_erfc_le_exp (z := b * t) (by simp; exact mul_nonneg hbr.le ht)
    have h2 : ((b * (t : ℂ)) ^ 2).re = d * t ^ 2 := by
      rw [mul_pow, ← ofReal_pow, re_mul_ofReal]
    rw [h2] at h1
    calc Real.exp (c * t) * ‖erfc (b * t)‖ ≤ Real.exp (c * t) * Real.exp (-(d * t ^ 2)) := by
          gcongr
      _ = Real.exp (c * t - d * t ^ 2) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := exp_quad_le hb2
  have hint : IntegrableOn (fun t : ℝ => cexp (2 * I * a * t) * erfc (b * t)) (Ioi 0) := by
    refine integrableOn_Ioi_of_le_exp one_pos ?_ fun t ht => hbound t ht.out.le
    have := dlmf_7_2_i_erfc_entire.continuous
    exact Continuous.continuousOn (by fun_prop)
  have hcont : Continuous Ψ := by
    have := dlmf_7_2_i_erfc_entire.continuous
    simp only [hΨ]; fun_prop
  have h0 : Tendsto Ψ (𝓝[>] 0) (𝓝 (1 / (2 * I * a) * (1 - faddeeva w))) := by
    have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    convert this using 2
    simp [hΨ, erfc_zero', dlmf_7_2_3]
  have hX : Tendsto (fun t : ℝ => cexp (2 * I * a * t) * erfc (b * t)) atTop (𝓝 0) := by
    have hlim := (tendsto_exp_neg_mul_atTop one_pos).const_mul
      (Real.exp ((c + 1) ^ 2 / (4 * d)))
    rw [mul_zero] at hlim
    exact squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun t ht => hbound t ht) hlim
  have hY : Tendsto (fun t : ℝ => erfc (b * t + -I * w)) atTop (𝓝 0) :=
    tendsto_erfc_zero_of (M := ((b * (-I * w)).re ^ 2 / (b ^ 2).re - ((-I * w) ^ 2).re))
      (by
        have : Tendsto (fun t : ℝ => b.re * t + (-I * w).re) atTop atTop :=
          tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hbr)
        exact this.congr fun t => by simp)
      (Eventually.of_forall fun t => re_sq_lin_ge b _ hb2 t)
  have hinf : Tendsto Ψ atTop (𝓝 0) := by
    have := (hX.sub (hY.const_mul (cexp (-w ^ 2)))).const_mul (1 / (2 * I * a))
    simpa [hΨ] using this
  rw [integral_Ioi_eq_sub_of_deriv hd hint h0 hinf, faddeeva_eq_dawson]
  field_simp
  linear_combination (-(1 - cexp (-w ^ 2)) * ((√π : ℝ) : ℂ)) * I_sq

/-- **DLMF 7.14.1** at `a = 0`: `∫_0^∞ erfc(bt) dt = 1/(b√π)`. -/
theorem dlmf_7_14_1_zero {b : ℂ} (hb0 : b ≠ 0) (hb : |arg b| < π / 4) :
    ∫ t in Ioi (0 : ℝ), erfc (b * t) = 1 / (b * ((√π : ℝ) : ℂ)) := by
  obtain ⟨hbr, hb2⟩ := re_pos_of_abs_arg_lt hb0 hb
  have hs := sqrt_pi_ne_zero
  set Ψ : ℝ → ℂ := fun t => (t : ℂ) * erfc (b * t) - cexp (-(b * t) ^ 2) / (b * ((√π : ℝ) : ℂ))
    with hΨ
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt Ψ (erfc (b * t)) t := by
    intro t _
    have h1 := hasDerivAt_ofReal_mul b t
    have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
      simpa using (hasDerivAt_id (t : ℂ)).comp_ofReal
    have := (hid.mul ((hasDerivAt_erfc_complex _).comp t h1)).sub
      (((h1.pow 2).neg.cexp).div_const (b * ((√π : ℝ) : ℂ)))
    refine this.congr_deriv ?_
    simp only [Function.comp_def, Pi.pow_apply, Pi.neg_apply]
    field_simp
    ring
  set d := (b ^ 2).re
  have hbd : ∀ t : ℝ, 0 ≤ t → ‖erfc (b * t)‖ ≤ Real.exp (-(d * t ^ 2)) := fun t ht => by
    have h1 := norm_erfc_le_exp (z := b * t) (by simp; exact mul_nonneg hbr.le ht)
    rwa [mul_pow, ← ofReal_pow, re_mul_ofReal] at h1
  have hq : ∀ t : ℝ, Real.exp (-(d * t ^ 2)) ≤
      Real.exp ((0 + 1) ^ 2 / (4 * d)) * Real.exp (-1 * t) := fun t => by
    have := exp_quad_le (c := 0) (t := t) hb2; simpa using this
  have hint : IntegrableOn (fun t : ℝ => erfc (b * t)) (Ioi 0) := by
    refine integrableOn_Ioi_of_le_exp one_pos ?_ fun t ht => (hbd t ht.out.le).trans (hq t)
    have := dlmf_7_2_i_erfc_entire.continuous
    exact Continuous.continuousOn (by fun_prop)
  have hcont : Continuous Ψ := by
    have := dlmf_7_2_i_erfc_entire.continuous
    simp only [hΨ]; fun_prop
  have h0 : Tendsto Ψ (𝓝[>] 0) (𝓝 (-(1 / (b * ((√π : ℝ) : ℂ))))) := by
    have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    convert this using 2
    simp [hΨ]
  have hlim := (tendsto_exp_neg_mul_atTop one_pos).const_mul
    (Real.exp (((1 : ℝ) + 1) ^ 2 / (4 * d)))
  rw [mul_zero] at hlim
  have hX : Tendsto (fun t : ℝ => (t : ℂ) * erfc (b * t)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
    have h1 : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have h2 := exp_quad_le (c := 1) (t := t) hb2
    calc t * ‖erfc (b * t)‖ ≤ Real.exp t * Real.exp (-(d * t ^ 2)) := by
          gcongr; exact hbd t ht
      _ = Real.exp (1 * t - d * t ^ 2) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp ((1 + 1) ^ 2 / (4 * d)) * Real.exp (-1 * t) := h2
  have hlim0 := (tendsto_exp_neg_mul_atTop one_pos).const_mul (Real.exp ((0 + 1) ^ 2 / (4 * d)))
  rw [mul_zero] at hlim0
  have hY : Tendsto (fun t : ℝ => cexp (-(b * t) ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim0
    refine Eventually.of_forall fun t => ?_
    rw [norm_cexp_neg_sq, mul_pow, ← ofReal_pow, re_mul_ofReal]
    exact hq t
  have hinf : Tendsto Ψ atTop (𝓝 0) := by
    have := hX.sub (hY.div_const (b * ((√π : ℝ) : ℂ)))
    simpa [hΨ] using this
  rw [integral_Ioi_eq_sub_of_deriv hd hint h0 hinf]
  ring

/-- **DLMF 7.14.1**, "when `a = 0` the limit is taken": the right side tends to
`∫_0^∞ erfc(bt) dt = 1/(b√π)` as `a → 0`. -/
theorem dlmf_7_14_1_limit {b : ℂ} (hb0 : b ≠ 0) :
    Tendsto (fun a : ℂ => 1 / (a * ((√π : ℝ) : ℂ)) * dawson (a / b) +
      I / (2 * a) * (1 - cexp (-(a / b) ^ 2))) (𝓝[≠] 0) (𝓝 (1 / (b * ((√π : ℝ) : ℂ)))) := by
  have hs := sqrt_pi_ne_zero
  have h1 := hasDerivAt_dawson_zero.tendsto_slope_zero
  have hdiv : Tendsto (fun a : ℂ => a / b) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := ((continuous_id.div_const b).tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa using this
    · exact eventually_nhdsWithin_of_forall fun a ha => div_ne_zero ha hb0
  have hφ : HasDerivAt (fun a : ℂ => 1 - cexp (-(a / b) ^ 2)) 0 0 := by
    have := ((((hasDerivAt_id (0 : ℂ)).div_const b).pow 2).neg.cexp).const_sub 1
    simpa using this
  have h2 := hφ.tendsto_slope_zero
  have := ((h1.comp hdiv).const_mul (1 / (b * ((√π : ℝ) : ℂ)))).add (h2.const_mul (I / 2))
  rw [mul_one, mul_zero, add_zero] at this
  refine this.congr' (eventually_nhdsWithin_of_forall fun a ha => ?_)
  simp only [Function.comp_def, zero_add, dawson_zero, sub_zero, smul_eq_mul]
  have ha : a ≠ 0 := ha
  field_simp
  simp

/-- `ℜ(β/γ) > 0` when `|ℑβ| < ℜβ` and `|ℑγ| < ℜγ`. -/
theorem re_div_pos_of_sector {β γ : ℂ} (hβ : |β.im| < β.re) (hγ : |γ.im| < γ.re) :
    0 < (β / γ).re := by
  have hγ0 : γ ≠ 0 := fun h => by rw [h] at hγ; simp at hγ
  rw [Complex.div_re]
  have h1 := abs_lt.1 hβ
  have h2 := abs_lt.1 hγ
  have hn : 0 < Complex.normSq γ := Complex.normSq_pos.2 hγ0
  have : 0 < β.re * γ.re + β.im * γ.im := by nlinarith [abs_nonneg β.im, abs_nonneg γ.im]
  have e : β.re * γ.re / Complex.normSq γ + β.im * γ.im / Complex.normSq γ =
      (β.re * γ.re + β.im * γ.im) / Complex.normSq γ := by ring
  rw [e]; positivity

/-- `(bt)^{1/2} = b^{1/2}√t` for `ℜb > 0`, `t > 0`. -/
theorem cpow_half_mul_ofReal {b : ℂ} (hb : 0 < b.re) {t : ℝ} (ht : 0 < t) :
    (b * t) ^ (1 / 2 : ℂ) = b ^ (1 / 2 : ℂ) * ((√t : ℝ) : ℂ) := by
  obtain ⟨h1, h2, -⟩ := cpow_half_props hb
  refine cpow_half_eq_of_sq ?_ ?_
  · rw [mul_pow, h1, ← ofReal_pow, Real.sq_sqrt ht.le]
  · rw [re_mul_ofReal]; exact mul_pos h2 (Real.sqrt_pos.2 ht)

theorem hasDerivAt_erf_mul_sqrt (β : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => erf (β * ((√t : ℝ) : ℂ)))
      (2 / ((√π : ℝ) : ℂ) * cexp (-(β * ((√t : ℝ) : ℂ)) ^ 2) *
        (β * ((1 / (2 * √t) : ℝ) : ℂ))) t := by
  have h1 : HasDerivAt (fun t : ℝ => ((√t : ℝ) : ℂ)) ((1 / (2 * √t) : ℝ) : ℂ) t :=
    (Real.hasDerivAt_sqrt ht.ne').ofReal_comp
  exact (hasDerivAt_erf _).comp t (h1.const_mul β)

/-- **DLMF 7.14.3**: `∫_0^∞ e^{−at} erf √(bt) dt = (1/a) √(b/(a + b))`, `ℜa > 0`, `ℜb > 0`. -/
theorem dlmf_7_14_3 {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    ∫ t in Ioi (0 : ℝ), cexp (-a * t) * erf ((b * t) ^ (1 / 2 : ℂ)) =
      1 / a * (b / (a + b)) ^ (1 / 2 : ℂ) := by
  have hab : 0 < (a + b).re := by simp; linarith
  have ha0 : a ≠ 0 := fun h => by rw [h, zero_re] at ha; exact lt_irrefl _ ha
  obtain ⟨hβ2, hβr, hβs⟩ := cpow_half_props hb
  obtain ⟨hγ2, hγr, hγs⟩ := cpow_half_props hab
  set β := b ^ (1 / 2 : ℂ)
  set γ := (a + b) ^ (1 / 2 : ℂ)
  have hγ0 : γ ≠ 0 := fun h => by rw [h, zero_re] at hγr; exact lt_irrefl _ hγr
  have hs := sqrt_pi_ne_zero
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t : ℝ => cexp (-a * t) *
    erf (β * ((√t : ℝ) : ℂ))) fun t ht => by rw [cpow_half_mul_ofReal hb ht]]
  set Ψ : ℝ → ℂ := fun t => -(1 / a) * (cexp (-a * t) * erf (β * ((√t : ℝ) : ℂ)) -
    β / γ * erf (γ * ((√t : ℝ) : ℂ))) with hΨ
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt Ψ (cexp (-a * t) * erf (β * ((√t : ℝ) : ℂ))) t := by
    intro t ht
    have ht : 0 < t := ht
    have h2 := (hasDerivAt_ofReal_mul (-a) t).cexp
    have := ((h2.mul (hasDerivAt_erf_mul_sqrt β ht)).sub
      ((hasDerivAt_erf_mul_sqrt γ ht).const_mul (β / γ))).const_mul (-(1 / a))
    refine this.congr_deriv ?_
    have hsq : ∀ δ : ℂ, (δ * ((√t : ℝ) : ℂ)) ^ 2 = δ ^ 2 * t := fun δ => by
      rw [mul_pow, ← ofReal_pow, Real.sq_sqrt ht.le]
    have e : cexp (-a * t) * cexp (-(β * ((√t : ℝ) : ℂ)) ^ 2) =
        cexp (-(γ * ((√t : ℝ) : ℂ)) ^ 2) := by
      rw [← Complex.exp_add, hsq, hsq, hβ2, hγ2]; congr 1; ring
    have h : 1 / a * a = 1 := by field_simp
    have hg : β / γ * γ = β := by field_simp
    linear_combination (-(1 / a) * (2 / ((√π : ℝ) : ℂ)) * β * ((1 / (2 * √t) : ℝ) : ℂ)) * e +
      ((1 / a) * (2 / ((√π : ℝ) : ℂ)) * ((1 / (2 * √t) : ℝ) : ℂ) *
        cexp (-(γ * ((√t : ℝ) : ℂ)) ^ 2)) * hg +
      (cexp (-a * t) * erf (β * ((√t : ℝ) : ℂ))) * h
  have hbound : ∀ t ∈ Ioi (0 : ℝ), ‖cexp (-a * t) * erf (β * ((√t : ℝ) : ℂ))‖ ≤
      2 * Real.exp (-a.re * t) := by
    intro t ht
    have ht : 0 < t := ht
    rw [norm_mul, Complex.norm_exp]
    have hre : (-a * (t : ℂ)).re = -a.re * t := by simp
    rw [hre]
    have : ‖erf (β * ((√t : ℝ) : ℂ))‖ ≤ 2 := by
      refine norm_erf_le_two ?_ ?_
      · rw [re_mul_ofReal]; exact mul_nonneg hβr.le (Real.sqrt_nonneg _)
      · rw [mul_pow, ← ofReal_pow, Real.sq_sqrt ht.le, hβ2, re_mul_ofReal]
        exact mul_nonneg hb.le ht.le
    nlinarith [Real.exp_pos (-a.re * t)]
  have hcont : Continuous Ψ := by
    have := dlmf_7_2_i_erf_entire.continuous
    have := Real.continuous_sqrt
    simp only [hΨ]; fun_prop
  have hint : IntegrableOn (fun t : ℝ => cexp (-a * t) * erf (β * ((√t : ℝ) : ℂ))) (Ioi 0) := by
    refine integrableOn_Ioi_of_le_exp ha ?_ hbound
    have := dlmf_7_2_i_erf_entire.continuous
    have := Real.continuous_sqrt
    exact Continuous.continuousOn (by fun_prop)
  have h0 : Tendsto Ψ (𝓝[>] 0) (𝓝 0) := by
    have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    convert this using 2
    simp [hΨ, erf_zero']
  have hX : Tendsto (fun t : ℝ => cexp (-a * t) * erf (β * ((√t : ℝ) : ℂ))) atTop (𝓝 0) := by
    have hlim := (tendsto_exp_neg_mul_atTop ha).const_mul 2
    rw [mul_zero] at hlim
    exact squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun t ht => hbound t ht) hlim
  have hY : Tendsto (fun t : ℝ => erf (γ * ((√t : ℝ) : ℂ))) atTop (𝓝 1) := by
    have h := tendsto_erfc_zero_of (z := fun t : ℝ => γ * ((√t : ℝ) : ℂ)) (M := 0)
      ((tendsto_sqrt_atTop'.const_mul_atTop hγr).congr fun t => by simp)
      ((eventually_gt_atTop 0).mono fun t ht => by
        rw [mul_pow, ← ofReal_pow, Real.sq_sqrt ht.le, hγ2, re_mul_ofReal]
        nlinarith)
    have e : ∀ t : ℝ, erf (γ * ((√t : ℝ) : ℂ)) = 1 - erfc (γ * ((√t : ℝ) : ℂ)) := fun t => by
      rw [dlmf_7_2_2]; ring
    simp_rw [e]
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub h
  have hinf : Tendsto Ψ atTop (𝓝 (-(1 / a) * (0 - β / γ * 1))) :=
    (hX.sub (hY.const_mul (β / γ))).const_mul (-(1 / a))
  rw [integral_Ioi_eq_sub_of_deriv hd hint h0 hinf]
  have hq : (b / (a + b)) ^ (1 / 2 : ℂ) = β / γ := by
    refine cpow_half_eq_of_sq ?_ (re_div_pos_of_sector hβs hγs)
    rw [div_pow, hβ2, hγ2]
  rw [hq]
  ring

end Azurite.DLMF
