/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter5.Section12Holo
public import Azurite.Texts.DLMF.Chapter7.Section7

@[expose] public section

/-!
# DLMF 7.7.2–7.7.4: integral representations by analytic continuation

Each identity is first proved for real values of a parameter and then continued analytically
with the identity theorem (`eqOn_of_seq`); holomorphy of the parametric integrals comes from
`differentiableOn_integral_of_holo` (§5.12).

* 7.7.2 (`ℑz > 0`): on the imaginary axis it is 7.7.1 after `t = ys`.
* 7.7.3 (`ℜa > 0`): for `a = 1` it is the definition of `erfc` along the horizontal ray together
  with 7.2.3 and 7.5.1; for real `a > 0` substitute `t = s/√a`.
* 7.7.4 (`ℜa > 0`, `ℜz > 0`): for real `a, z > 0` substitute `t = s² + 2zs` and use 7.7.6; then
  continue in `z`, then in `a`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Interval

namespace Azurite.DLMF

/-- The identity theorem along a sequence `uₙ → z₀`, `uₙ ≠ z₀`. -/
theorem eqOn_of_seq {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    {u : ℕ → ℂ} (hu : Tendsto u atTop (𝓝 z₀)) (hne : ∀ n, u n ≠ z₀)
    (hfg : ∀ n, f (u n) = g (u n)) : EqOn f g U := by
  refine (hf.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd hU) hUc
    hz₀ ?_
  have hu' : Tendsto u atTop (𝓝[≠] z₀) := tendsto_nhdsWithin_iff.2 ⟨hu, Eventually.of_forall hne⟩
  exact hu'.frequently (Frequently.of_forall hfg)

/-- `1 + 1/(n+1) → 1`, a sequence of real numbers `> 1`. -/
theorem tendsto_one_add_inv_succ :
    Tendsto (fun n : ℕ => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1) : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at h
  have h2 := (continuous_ofReal.tendsto 1).comp h
  rw [ofReal_one] at h2
  exact h2

theorem one_add_inv_succ_pos (n : ℕ) : 0 < (1 + 1 / ((n : ℝ) + 1) : ℝ) := by positivity

theorem one_add_inv_succ_ne_one (n : ℕ) : ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) ≠ 1 := by
  rw [Ne, ← ofReal_one, ofReal_inj]
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

theorem isOpen_im_pos : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im

theorem isPreconnected_im_pos : IsPreconnected {z : ℂ | 0 < z.im} :=
  (convex_halfSpace_gt Complex.imLm.isLinear 0).isPreconnected

theorem isOpen_re_pos : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re

theorem isPreconnected_re_pos : IsPreconnected {z : ℂ | 0 < z.re} :=
  (convex_halfSpace_gt Complex.reLm.isLinear 0).isPreconnected

theorem norm_cexp_neg_ofReal_sq (t : ℝ) : ‖cexp (-(t : ℂ) ^ 2)‖ = Real.exp (-t ^ 2) := by
  rw [Complex.norm_exp, ← ofReal_pow, ← ofReal_neg, ofReal_re]

/-! ### 7.7.2 -/

/-- `|t² − z²| ≥ (ℑz)²` for real `t`. -/
theorem im_sq_le_norm_sq_sub {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    z.im ^ 2 ≤ ‖(t : ℂ) ^ 2 - z ^ 2‖ := by
  have h1 : z.im ≤ ‖(t : ℂ) - z‖ := by
    have := Complex.abs_im_le_norm ((t : ℂ) - z)
    simp only [sub_im, ofReal_im, zero_sub, abs_neg, abs_of_nonneg hz] at this
    exact this
  have h2 : z.im ≤ ‖(t : ℂ) + z‖ := by
    have := Complex.abs_im_le_norm ((t : ℂ) + z)
    simp only [add_im, ofReal_im, zero_add, abs_of_nonneg hz] at this
    exact this
  rw [show (t : ℂ) ^ 2 - z ^ 2 = ((t : ℂ) - z) * ((t : ℂ) + z) by ring, norm_mul, sq]
  exact mul_le_mul h1 h2 hz (norm_nonneg _)

theorem sq_sub_sq_ne_zero {z : ℂ} (hz : 0 < z.im) (t : ℝ) : (t : ℂ) ^ 2 - z ^ 2 ≠ 0 := by
  intro h
  have := im_sq_le_norm_sq_sub hz.le t
  rw [h, norm_zero] at this
  nlinarith

/-- The integral of 7.7.2 is holomorphic in the upper half-plane. -/
theorem differentiableOn_integral_gs_im :
    DifferentiableOn ℂ (fun z => ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 2) / ((t : ℂ) ^ 2 - z ^ 2))
      {z | 0 < z.im} := by
  refine differentiableOn_integral_of_holo
    (F' := fun z (t : ℝ) => cexp (-(t : ℂ) ^ 2) * (2 * z) / ((t : ℂ) ^ 2 - z ^ 2) ^ 2)
    (fun z hz => (Continuous.div (by fun_prop) (by fun_prop)
      (sq_sub_sq_ne_zero hz)).aestronglyMeasurable)
    (fun z hz => (Continuous.div (by fun_prop) (by fun_prop)
      (fun t => pow_ne_zero 2 (sq_sub_sq_ne_zero hz t))).aestronglyMeasurable) ?_
  intro z₀ hz₀
  have hz₀' : 0 < z₀.im := hz₀
  refine ⟨z₀.im / 4, by positivity, ?_, fun t => Real.exp (-t ^ 2) / (z₀.im / 2) ^ 2, ?_, ?_, ?_⟩
  · intro z hz
    have := Complex.abs_im_le_norm (z - z₀)
    rw [Metric.mem_ball, dist_eq_norm] at hz
    simp only [sub_im] at this
    show 0 < z.im
    linarith [abs_le.1 (this.trans hz.le)]
  · exact ((integrable_exp_neg_mul_sq one_pos).div_const ((z₀.im / 2) ^ 2)).integrableOn.congr_fun
      (fun t _ => by simp) measurableSet_Ioi
  all_goals
    refine ae_of_all _ fun t z hz => ?_
    have hzim : z₀.im / 2 ≤ z.im := by
      have := Complex.abs_im_le_norm (z - z₀)
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      simp only [sub_im] at this
      linarith [abs_le.1 (this.trans hz)]
    have hz' : 0 < z.im := by linarith
  · have hne := sq_sub_sq_ne_zero hz' t
    have h := (hasDerivAt_const z (cexp (-(t : ℂ) ^ 2))).div
      ((hasDerivAt_pow 2 z).const_sub ((t : ℂ) ^ 2)) hne
    refine h.congr_deriv ?_
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    simp only [Nat.cast_ofNat]
    field_simp
    ring
  · rw [norm_div, norm_cexp_neg_ofReal_sq]
    refine div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) ?_
    calc (z₀.im / 2) ^ 2 ≤ z.im ^ 2 := by gcongr
      _ ≤ _ := im_sq_le_norm_sq_sub hz'.le t

/-- The integral of 7.7.2 on the imaginary axis, by `t = ys`. -/
theorem integral_gs_imag {y : ℝ} (hy : 0 < y) :
    ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 2) / ((t : ℂ) ^ 2 - (I * y) ^ 2) =
      1 / y * ∫ s in Ioi (0 : ℝ), cexp (-(y : ℂ) ^ 2 * s ^ 2) / (s ^ 2 + 1) := by
  have h := integral_comp_mul_left_Ioi
    (fun t : ℝ => cexp (-(t : ℂ) ^ 2) / ((t : ℂ) ^ 2 - (I * y) ^ 2)) 0 hy
  rw [mul_zero] at h
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have hpt : ∀ s : ℝ, cexp (-((y * s : ℝ) : ℂ) ^ 2) / (((y * s : ℝ) : ℂ) ^ 2 - (I * y) ^ 2) =
      1 / (y : ℂ) ^ 2 * (cexp (-(y : ℂ) ^ 2 * s ^ 2) / (s ^ 2 + 1)) := by
    intro s
    have := sq_ofReal_add_one_ne_zero s
    have := one_add_sq_ofReal_ne_zero s
    push_cast
    rw [mul_pow I, I_sq, show -((y : ℂ) * s) ^ 2 = -(y : ℂ) ^ 2 * s ^ 2 by ring,
      show ((y : ℂ) * s) ^ 2 - -1 * (y : ℂ) ^ 2 = (y : ℂ) ^ 2 * ((s : ℂ) ^ 2 + 1) by ring,
      ← div_div, div_eq_mul_inv, div_eq_mul_inv, one_div]
    ring
  simp_rw [hpt] at h
  rw [integral_const_mul, real_smul] at h
  have hyinv : ((y⁻¹ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (inv_ne_zero hy.ne')
  push_cast at h
  field_simp at h ⊢
  linear_combination -h

/-- **7.7.2** (second form): `w(z) = (2z/(πi)) ∫_0^∞ e^{−t²}/(t² − z²) dt`, `ℑz > 0`. -/
theorem dlmf_7_7_2_half {z : ℂ} (hz : 0 < z.im) :
    faddeeva z =
      2 * z / (π * I) * ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 2) / ((t : ℂ) ^ 2 - z ^ 2) := by
  have hpi : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero
  refine eqOn_of_seq (U := {z | 0 < z.im}) isOpen_im_pos isPreconnected_im_pos
    dlmf_7_2_i_faddeeva_entire.differentiableOn
    (((differentiable_id.const_mul 2).div_const _).differentiableOn.mul
      differentiableOn_integral_gs_im)
    (z₀ := I) (by simp) (u := fun n => I * ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ))
    (by simpa using tendsto_one_add_inv_succ.const_mul I)
    (fun n h => one_add_inv_succ_ne_one n (by simpa using h)) (fun n => ?_) hz
  set y := (1 + 1 / ((n : ℝ) + 1) : ℝ)
  have hy : 0 < y := one_add_inv_succ_pos n
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  simp only [Pi.mul_apply]
  rw [faddeeva_I_mul, integral_gs_imag hy]
  have h1 := dlmf_7_7_1 (z := (y : ℂ)) (by
    rw [arg_ofReal_of_nonneg hy.le, abs_zero]; positivity)
  rw [h1]
  have he : cexp ((y : ℂ) ^ 2) * cexp (-(y : ℂ) ^ 2) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hq : 2 * (I * (y : ℂ)) / (π * I) * (1 / y) = 2 / π := by
    field_simp
  simp only [id]
  linear_combination (2 / π * ∫ s in Ioi (0 : ℝ), cexp (-(y : ℂ) ^ 2 * s ^ 2) / (s ^ 2 + 1)) *
    he - (∫ s in Ioi (0 : ℝ), cexp (-(y : ℂ) ^ 2 * s ^ 2) / (s ^ 2 + 1)) * hq

/-- **7.7.2** (first form): `w(z) = (1/(πi)) ∫_{−∞}^{∞} e^{−t²}/(t − z) dt`, `ℑz > 0`. -/
theorem dlmf_7_7_2 {z : ℂ} (hz : 0 < z.im) :
    faddeeva z = 1 / (π * I) * ∫ t : ℝ, cexp (-(t : ℂ) ^ 2) / (t - z) := by
  have hne : ∀ t : ℝ, (t : ℂ) - z ≠ 0 := fun t h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  have hne' : ∀ t : ℝ, (t : ℂ) + z ≠ 0 := fun t h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  set h : ℝ → ℂ := fun t => cexp (-(t : ℂ) ^ 2) / (t - z)
  have hint : Integrable h := by
    refine ((integrable_exp_neg_mul_sq one_pos).div_const z.im).mono'
      (Continuous.div (by fun_prop) (by fun_prop) hne).aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    simp only [h]
    rw [norm_div, norm_cexp_neg_ofReal_sq, neg_mul, one_mul]
    refine div_le_div_of_nonneg_left (Real.exp_pos _).le hz ?_
    have := Complex.abs_im_le_norm ((t : ℂ) - z)
    simp only [sub_im, ofReal_im, zero_sub, abs_neg, abs_of_pos hz] at this
    exact this
  have hsplit : ∫ t : ℝ, h t = ∫ t in Ioi (0 : ℝ), (h (-t) + h t) := by
    rw [integral_add (hint.comp_neg.integrableOn) hint.integrableOn, integral_comp_neg_Ioi,
      neg_zero, ← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint.integrableOn hint.integrableOn, Iic_union_Ioi, setIntegral_univ]
  have hpt : ∀ t : ℝ, h (-t) + h t = 2 * z * (cexp (-(t : ℂ) ^ 2) / ((t : ℂ) ^ 2 - z ^ 2)) := by
    intro t
    simp only [h]
    have h1 := hne t
    have h2 := hne' t
    have h3 : (((-t : ℝ) : ℂ) - z) = -((t : ℂ) + z) := by push_cast; ring
    have h4 : (t : ℂ) ^ 2 - z ^ 2 = ((t : ℂ) - z) * ((t : ℂ) + z) := by ring
    rw [h3, h4]
    push_cast
    field_simp
    ring
  rw [hsplit]
  simp_rw [hpt]
  rw [integral_const_mul, dlmf_7_7_2_half hz]
  ring

/-! ### 7.7.3 -/

/-- 7.7.3 for `a = 1`: `∫_0^∞ e^{−t²+2izt} dt = (√π/2) e^{−z²} + i F(z)`. -/
theorem integral_exp_neg_sq_add_two_I_mul (z : ℂ) :
    ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 2 + 2 * I * z * t) =
      ((√π : ℝ) : ℂ) / 2 * cexp (-z ^ 2) + I * dawson z := by
  have hpt : ∀ t : ℝ, cexp (-(t : ℂ) ^ 2 + 2 * I * z * t) =
      cexp (-z ^ 2) * cexp (-(-I * z + t) ^ 2) := by
    intro t
    rw [← Complex.exp_add]
    congr 1
    linear_combination z ^ 2 * I_sq
  simp_rw [hpt]
  rw [integral_const_mul]
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have herfc : ∫ s in Ioi (0 : ℝ), cexp (-(-I * z + s) ^ 2) =
      ((√π : ℝ) : ℂ) / 2 * erfc (-I * z) := by
    rw [erfc]
    field_simp
  rw [herfc, (dlmf_7_5_1 z).1, dlmf_7_2_3]
  linear_combination (-(((√π : ℝ) : ℂ) / 2 * (cexp (-z ^ 2) - cexp (-z ^ 2) * erfc (-I * z)))) *
    I_sq

theorem ofReal_cpow_one_half {x : ℝ} (hx : 0 ≤ x) : (x : ℂ) ^ (1 / 2 : ℂ) = ((√x : ℝ) : ℂ) := by
  rw [Real.sqrt_eq_rpow, ofReal_cpow hx]
  push_cast
  rfl

theorem slitPlane_of_re_pos {a : ℂ} (ha : 0 < a.re) : a ∈ slitPlane :=
  Complex.mem_slitPlane_iff.2 (Or.inl ha)

theorem re_pi_div_pos {a : ℂ} (ha : 0 < a.re) : 0 < ((π : ℂ) / a).re := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  rw [Complex.div_re]
  simp only [ofReal_re, ofReal_im, zero_mul, zero_div, add_zero]
  exact div_pos (mul_pos Real.pi_pos ha) (Complex.normSq_pos.2 ha0)

theorem differentiableAt_cpow_half {a : ℂ} (ha : 0 < a.re) :
    DifferentiableAt ℂ (fun a : ℂ => a ^ (1 / 2 : ℂ)) a :=
  differentiableAt_id.cpow_const (slitPlane_of_re_pos ha)

theorem differentiableAt_cpow_half_pi_div {a : ℂ} (ha : 0 < a.re) :
    DifferentiableAt ℂ (fun a : ℂ => ((π : ℂ) / a) ^ (1 / 2 : ℂ)) a := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  exact (differentiableAt_const _ |>.div differentiableAt_id ha0).cpow_const
    (slitPlane_of_re_pos (re_pi_div_pos ha))

theorem cpow_half_ne_zero {a : ℂ} (ha : 0 < a.re) : a ^ (1 / 2 : ℂ) ≠ 0 := by
  intro h
  have := (cpow_half_props ha).2.1
  rw [h, zero_re] at this
  exact lt_irrefl _ this

/-- **7.7.3**: `∫_0^∞ e^{−at²+2izt} dt = ½√(π/a) e^{−z²/a} + (i/√a) F(z/√a)`, `ℜa > 0`. -/
theorem dlmf_7_7_3 {a : ℂ} (ha : 0 < a.re) (z : ℂ) :
    ∫ t in Ioi (0 : ℝ), cexp (-a * t ^ 2 + 2 * I * z * t) =
      1 / 2 * ((π : ℂ) / a) ^ (1 / 2 : ℂ) * cexp (-z ^ 2 / a) +
        I / a ^ (1 / 2 : ℂ) * dawson (z / a ^ (1 / 2 : ℂ)) := by
  refine eqOn_of_seq (U := {a | 0 < a.re}) isOpen_re_pos isPreconnected_re_pos
    (f := fun a => ∫ t in Ioi (0 : ℝ), cexp (-a * t ^ 2 + 2 * I * z * t))
    (g := fun a => 1 / 2 * ((π : ℂ) / a) ^ (1 / 2 : ℂ) * cexp (-z ^ 2 / a) +
        I / a ^ (1 / 2 : ℂ) * dawson (z / a ^ (1 / 2 : ℂ))) ?_ ?_
    (z₀ := 1) (by simp) (u := fun n => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ))
    tendsto_one_add_inv_succ one_add_inv_succ_ne_one ?_ ha
  · -- the left side is holomorphic
    refine differentiableOn_integral_of_holo
      (F' := fun a (t : ℝ) => cexp (-a * t ^ 2 + 2 * I * z * t) * (-(t : ℂ) ^ 2))
      (fun a _ => (by fun_prop : Continuous fun t : ℝ =>
        cexp (-a * t ^ 2 + 2 * I * z * t)).aestronglyMeasurable)
      (fun a _ => (by fun_prop : Continuous fun t : ℝ =>
        cexp (-a * t ^ 2 + 2 * I * z * t) * (-(t : ℂ) ^ 2)).aestronglyMeasurable) ?_
    intro a₀ ha₀
    have ha₀' : 0 < a₀.re := ha₀
    set c := a₀.re / 2
    have hc : 0 < c := by positivity
    refine ⟨a₀.re / 4, by positivity, ?_,
      fun t => ‖cexp (-(c : ℂ) * t ^ 2 + (2 * ‖z‖ : ℝ) * t + 0)‖, ?_, ?_, ?_⟩
    · intro a ha
      have := Complex.abs_re_le_norm (a - a₀)
      rw [Metric.mem_ball, dist_eq_norm] at ha
      simp only [sub_re] at this
      show 0 < a.re
      linarith [abs_le.1 (this.trans ha.le)]
    · exact (integrable_cexp_quadratic (b := (c : ℂ)) (by simpa using hc) _ _).norm.integrableOn
    · refine ae_of_all _ fun t a _ => ?_
      have := (((hasDerivAt_id a).neg.mul_const ((t : ℂ) ^ 2)).add_const
        (2 * I * z * t)).cexp
      refine this.congr_deriv ?_
      simp
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht a ha => ?_)
      have ht' : (0 : ℝ) < t := ht
      have hare : c ≤ a.re := by
        have := Complex.abs_re_le_norm (a - a₀)
        rw [Metric.mem_closedBall, dist_eq_norm] at ha
        simp only [sub_re] at this
        show a₀.re / 2 ≤ a.re
        linarith [abs_le.1 (this.trans ha)]
      beta_reduce
      rw [Complex.norm_exp, Complex.norm_exp]
      refine Real.exp_le_exp.2 ?_
      have h1 : (-a * (t : ℂ) ^ 2 + 2 * I * z * t).re = -(a.re * t ^ 2) - 2 * z.im * t := by
        rw [show -a * (t : ℂ) ^ 2 + 2 * I * z * t = ((t ^ 2 : ℝ) : ℂ) * (-a) + (t : ℂ) * (2 * I * z)
          by push_cast; ring, add_re, re_ofReal_mul, re_ofReal_mul]
        simp
        ring
      have h2 : (-(c : ℂ) * t ^ 2 + ((2 * ‖z‖ : ℝ) : ℂ) * t + 0).re =
          -(c * t ^ 2) + 2 * ‖z‖ * t := by
        rw [add_zero, show -(c : ℂ) * t ^ 2 + ((2 * ‖z‖ : ℝ) : ℂ) * t =
          ((-(c * t ^ 2) + 2 * ‖z‖ * t : ℝ) : ℂ) by push_cast; ring, ofReal_re]
      rw [h1, h2]
      have h3 : -z.im ≤ ‖z‖ := by linarith [neg_abs_le z.im, Complex.abs_im_le_norm z]
      nlinarith [sq_nonneg t]
  · -- the right side is holomorphic
    intro a ha
    have ha' : 0 < a.re := ha
    have ha0 : a ≠ 0 := fun h => by simp [h] at ha'
    refine DifferentiableAt.differentiableWithinAt ?_
    refine (((differentiableAt_const _).mul (differentiableAt_cpow_half_pi_div ha')).mul
      ((differentiableAt_const _).div differentiableAt_id ha0).cexp).add
      (((differentiableAt_const _).div (differentiableAt_cpow_half ha')
        (cpow_half_ne_zero ha')).mul ?_)
    exact (dlmf_7_2_ii_dawson_entire _).comp a
      ((differentiableAt_const _).div (differentiableAt_cpow_half ha') (cpow_half_ne_zero ha'))
  · -- real values of `a`: substitute `t = s/√a`
    intro n
    set x := (1 + 1 / ((n : ℝ) + 1) : ℝ)
    have hx : 0 < x := one_add_inv_succ_pos n
    have hsx : 0 < √x := Real.sqrt_pos.2 hx
    have hsx0 : ((√x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsx.ne'
    have hxre : 0 < (x : ℂ).re := by simpa using hx
    rw [cpow_half_pi_div hxre, ofReal_cpow_one_half hx.le]
    have h := integral_comp_mul_left_Ioi
      (fun s : ℝ => cexp (-(s : ℂ) ^ 2 + 2 * I * (z / ((√x : ℝ) : ℂ)) * s)) 0 hsx
    rw [mul_zero, integral_exp_neg_sq_add_two_I_mul, real_smul] at h
    have hpt : ∀ t : ℝ, cexp (-((√x * t : ℝ) : ℂ) ^ 2 + 2 * I * (z / ((√x : ℝ) : ℂ)) *
        ((√x * t : ℝ) : ℂ)) = cexp (-(x : ℂ) * t ^ 2 + 2 * I * z * t) := by
      intro t
      congr 1
      have hsq : ((√x : ℝ) : ℂ) ^ 2 = x := by rw [← ofReal_pow, Real.sq_sqrt hx.le]
      push_cast
      field_simp
      linear_combination (-(t : ℂ) ^ 2) * hsq
    simp only [hpt] at h
    rw [h]
    have hsq : ((√x : ℝ) : ℂ) ^ 2 = x := by rw [← ofReal_pow, Real.sq_sqrt hx.le]
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
    rw [show -(z / ((√x : ℝ) : ℂ)) ^ 2 = -z ^ 2 / x by rw [div_pow, hsq]; ring]
    push_cast
    field_simp

/-! ### 7.7.4 -/

/-- `|t + z²| ≥ d²` for `t ≥ 0` and `0 ≤ d ≤ ℜz`. -/
theorem sq_le_norm_ofReal_add_sq {z : ℂ} {d t : ℝ} (hd : 0 ≤ d) (hdz : d ≤ z.re) (ht : 0 ≤ t) :
    d ^ 2 ≤ ‖(t : ℂ) + z ^ 2‖ := by
  have hn : ‖(t : ℂ) + z ^ 2‖ ^ 2 = (t + z.re ^ 2 - z.im ^ 2) ^ 2 + (2 * z.re * z.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, ofReal_re, add_im, ofReal_im, zero_add, sq, mul_re, mul_im]
    ring
  have hx2 : d ^ 2 ≤ z.re ^ 2 := pow_le_pow_left₀ hd hdz 2
  have hx4 : (d ^ 2) ^ 2 ≤ (z.re ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg d) hx2 2
  have h4 : (d ^ 2) ^ 2 ≤ ‖(t : ℂ) + z ^ 2‖ ^ 2 := by
    rw [hn]
    by_cases h : z.im ^ 2 ≤ z.re ^ 2
    · have h1 : (z.re ^ 2) ^ 2 ≤ (z.re ^ 2 - z.im ^ 2) ^ 2 + (2 * z.re * z.im) ^ 2 := by
        nlinarith [sq_nonneg z.im, sq_nonneg z.re, sq_nonneg (z.re * z.im)]
      have h2 : (z.re ^ 2 - z.im ^ 2) ^ 2 ≤ (t + z.re ^ 2 - z.im ^ 2) ^ 2 := by
        nlinarith [mul_nonneg ht (sub_nonneg.2 h), sq_nonneg t]
      linarith
    · push Not at h
      have h1 : (z.re ^ 2) ^ 2 ≤ (2 * z.re * z.im) ^ 2 := by
        nlinarith [sq_nonneg z.re]
      nlinarith [sq_nonneg (t + z.re ^ 2 - z.im ^ 2)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h4

theorem ofReal_add_sq_mem_slitPlane {z : ℂ} (hz : 0 < z.re) {t : ℝ} (ht : 0 ≤ t) :
    (t : ℂ) + z ^ 2 ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases hy : z.im = 0
  · left
    simp only [add_re, ofReal_re, sq, mul_re, hy, mul_zero, sub_zero]
    nlinarith
  · right
    simp only [add_im, ofReal_im, zero_add, sq, mul_im]
    intro h
    have : 2 * z.re * z.im = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · exact hy h1

theorem le_norm_cpow_half {w : ℂ} {d : ℝ} (h : d ^ 2 ≤ ‖w‖) :
    d ≤ ‖w ^ (1 / 2 : ℂ)‖ := by
  have h1 : ‖w ^ (1 / 2 : ℂ)‖ ^ 2 = ‖w‖ := by rw [← norm_pow, sq_cpow_one_half]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (h1 ▸ h)

/-- 7.7.4 for real `a, z > 0`: substitute `t = s² + 2zs` and use 7.7.6. -/
theorem dlmf_7_7_4_real {a z : ℝ} (ha : 0 < a) (hz : 0 < z) :
    ∫ t in Ioi (0 : ℝ), cexp (-(a : ℂ) * t) / ((t : ℂ) + (z : ℂ) ^ 2) ^ (1 / 2 : ℂ) =
      ((π : ℂ) / a) ^ (1 / 2 : ℂ) * cexp (a * (z : ℂ) ^ 2) * erfc ((a : ℂ) ^ (1 / 2 : ℂ) * z) := by
  set g : ℝ → ℝ := fun t => Real.exp (-a * t) / √(t + z ^ 2) with hg
  have hcast : ∫ t in Ioi (0 : ℝ), cexp (-(a : ℂ) * t) / ((t : ℂ) + (z : ℂ) ^ 2) ^ (1 / 2 : ℂ) =
      ((∫ t in Ioi (0 : ℝ), g t : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht' : (0 : ℝ) < t := ht
    simp only [hg]
    rw [show (t : ℂ) + (z : ℂ) ^ 2 = ((t + z ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      ofReal_cpow_one_half (by positivity)]
    push_cast
    rfl
  set f : ℝ → ℝ := fun s => s ^ 2 + 2 * z * s with hf
  have hfpos : ∀ s : ℝ, 0 < s → 0 < f s := fun s hs => by simp only [hf]; positivity
  have hsqrt : ∀ s : ℝ, 0 ≤ s → √(f s + z ^ 2) = s + z := by
    intro s hs
    rw [show f s + z ^ 2 = (s + z) ^ 2 by simp only [hf]; ring, Real.sqrt_sq (by linarith)]
  have hgf : ∀ s : ℝ, 0 ≤ s → (g ∘ f) s * (2 * s + 2 * z) =
      2 * Real.exp (-(a * s ^ 2 + 2 * (a * z) * s + 0)) := by
    intro s hs
    simp only [Function.comp_apply, hg]
    rw [hsqrt s hs]
    have : s + z ≠ 0 := by linarith
    field_simp
    simp only [hf]
    ring_nf
  have hgbound : ∀ t : ℝ, 0 ≤ t → ‖g t‖ ≤ Real.exp (-a * t) / z := by
    intro t ht
    simp only [hg]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    refine div_le_div_of_nonneg_left (Real.exp_pos _).le hz ?_
    calc z = √(z ^ 2) := (Real.sqrt_sq hz.le).symm
      _ ≤ √(t + z ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hgint : IntegrableOn g (Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine ((exp_neg_integrableOn_Ioi 0 ha).div_const z).mono'
      (by simp only [hg]; fun_prop : Measurable g).aestronglyMeasurable ?_
    exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => hgbound t (le_of_lt ht))
  have hsub := integral_comp_mul_deriv_Ioi (f := f) (f' := fun s => 2 * s + 2 * z) (g := g)
    (a := 0) (by simp only [hf]; fun_prop)
    (by
      simp only [hf]
      refine tendsto_atTop_mono' _ ?_ (tendsto_pow_atTop (α := ℝ) two_ne_zero)
      filter_upwards [eventually_ge_atTop 0] with s hs
      nlinarith)
    (fun s _ => by
      have := ((hasDerivAt_pow 2 s).add ((hasDerivAt_id s).const_mul (2 * z))).hasDerivWithinAt
        (s := Ioi s)
      convert this using 1
      · funext x; simp [hf]
      · norm_num)
    (by
      intro u hu
      obtain ⟨s, hs, rfl⟩ := hu
      have hu' := hfpos s hs
      refine ContinuousAt.continuousWithinAt ?_
      simp only [hg]
      exact ContinuousAt.div (by fun_prop) (by fun_prop)
        (Real.sqrt_ne_zero'.2 (by positivity)))
    (hgint.mono_set (by
      rintro u ⟨s, hs, rfl⟩
      simp only [mem_Ici] at hs ⊢
      simp only [hf]
      positivity))
    (by
      refine (((integrable_exp_neg_mul_sq ha).const_mul 2).integrableOn).mono'
        (by simp only [hg, hf, Function.comp_def]; fun_prop :
          Measurable fun s : ℝ => (g ∘ f) s * (2 * s + 2 * z)).aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ici).2 (ae_of_all _ fun s hs => ?_))
      have hs' : (0 : ℝ) ≤ s := hs
      rw [hgf s hs', Real.norm_eq_abs, abs_of_pos (by positivity)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
      nlinarith [mul_nonneg (mul_nonneg ha.le hz.le) hs'])
  have hf0 : f 0 = 0 := by simp [hf]
  rw [hf0] at hsub
  have hreal : ∫ t in Ioi (0 : ℝ), g t =
      ∫ s in Ioi (0 : ℝ), 2 * Real.exp (-(a * s ^ 2 + 2 * (a * z) * s + 0)) := by
    rw [← hsub]
    exact setIntegral_congr_fun measurableSet_Ioi fun s hs => hgf s (le_of_lt hs)
  have hsa : 0 < √a := Real.sqrt_pos.2 ha
  have hα : |(((√a : ℝ) : ℂ)).im| < (((√a : ℝ) : ℂ)).re := by simpa using hsa
  have hsq : ((√a : ℝ) : ℂ) ^ 2 = a := by rw [← ofReal_pow, Real.sq_sqrt ha.le]
  have hq := integral_exp_neg_quadratic_Ioi hα ((a : ℂ) * z) 0 0
  rw [hsq] at hq
  have hcx : ∫ t in Ioi (0 : ℝ), cexp (-((a : ℂ) * t ^ 2 + 2 * ((a : ℂ) * z) * t + 0)) =
      ((∫ s in Ioi (0 : ℝ), Real.exp (-(a * s ^ 2 + 2 * (a * z) * s + 0)) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    congr 1
    funext t
    push_cast
    rfl
  have hsa0 : ((√a : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsa.ne'
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have harg : ((√a : ℝ) : ℂ) * ((0 : ℝ) : ℂ) + (a : ℂ) * z / ((√a : ℝ) : ℂ) =
      ((√a : ℝ) : ℂ) * z := by
    simp only [ofReal_zero, mul_zero, zero_add]
    rw [div_eq_iff hsa0, ← hsq]
    ring
  have hexp : (((a : ℂ) * z) ^ 2 - (a : ℂ) * 0) / (a : ℂ) = (a : ℂ) * (z : ℂ) ^ 2 := by
    field_simp; ring
  rw [hcast, hreal, integral_const_mul]
  push_cast
  rw [← hcx, hq, harg, hexp, cpow_half_pi_div (by simpa using ha), ofReal_cpow_one_half ha.le]
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  field_simp

/-- 7.7.4 for real `a > 0` and complex `z`, `ℜz > 0` (analytic continuation in `z`). -/
theorem dlmf_7_7_4_real_a {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Ioi (0 : ℝ), cexp (-(a : ℂ) * t) / ((t : ℂ) + z ^ 2) ^ (1 / 2 : ℂ) =
      ((π : ℂ) / a) ^ (1 / 2 : ℂ) * cexp (a * z ^ 2) * erfc ((a : ℂ) ^ (1 / 2 : ℂ) * z) := by
  refine eqOn_of_seq (U := {z | 0 < z.re}) isOpen_re_pos isPreconnected_re_pos
    (f := fun z => ∫ t in Ioi (0 : ℝ), cexp (-(a : ℂ) * t) / ((t : ℂ) + z ^ 2) ^ (1 / 2 : ℂ))
    (g := fun z => ((π : ℂ) / a) ^ (1 / 2 : ℂ) * cexp (a * z ^ 2) *
      erfc ((a : ℂ) ^ (1 / 2 : ℂ) * z)) ?_ ?_
    (z₀ := 1) (by simp) (u := fun n => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ))
    tendsto_one_add_inv_succ one_add_inv_succ_ne_one
    (fun n => dlmf_7_7_4_real ha (one_add_inv_succ_pos n)) hz
  · refine differentiableOn_integral_of_holo
      (F' := fun z (t : ℝ) => (0 * ((t : ℂ) + z ^ 2) ^ (1 / 2 : ℂ) - cexp (-(a : ℂ) * t) *
        ((1 / 2 : ℂ) * ((t : ℂ) + z ^ 2) ^ ((1 / 2 : ℂ) - 1) * (((2 : ℕ) : ℂ) * z ^ (2 - 1)))) /
          (((t : ℂ) + z ^ 2) ^ (1 / 2 : ℂ)) ^ 2)
      (fun z _ => (by fun_prop : Measurable fun t : ℝ =>
        cexp (-(a : ℂ) * t) / ((t : ℂ) + z ^ 2) ^ (1 / 2 : ℂ)).aestronglyMeasurable)
      (fun z _ => (by fun_prop : Measurable fun t : ℝ =>
        (0 * ((t : ℂ) + z ^ 2) ^ (1 / 2 : ℂ) - cexp (-(a : ℂ) * t) *
        ((1 / 2 : ℂ) * ((t : ℂ) + z ^ 2) ^ ((1 / 2 : ℂ) - 1) * (((2 : ℕ) : ℂ) * z ^ (2 - 1)))) /
          (((t : ℂ) + z ^ 2) ^ (1 / 2 : ℂ)) ^ 2).aestronglyMeasurable) ?_
    intro z₀ hz₀
    have hz₀' : 0 < z₀.re := hz₀
    set d := z₀.re / 2
    have hdpos : 0 < d := by positivity
    have hre : ∀ z ∈ Metric.closedBall z₀ (2 * (z₀.re / 4)), d ≤ z.re := by
      intro z hz
      have := Complex.abs_re_le_norm (z - z₀)
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      simp only [sub_re] at this
      show z₀.re / 2 ≤ z.re
      linarith [abs_le.1 (this.trans hz)]
    refine ⟨z₀.re / 4, by positivity, ?_, fun t => Real.exp (-a * t) / d,
      (exp_neg_integrableOn_Ioi 0 ha).div_const d, ?_, ?_⟩
    · intro z hz
      have := Complex.abs_re_le_norm (z - z₀)
      rw [Metric.mem_ball, dist_eq_norm] at hz
      simp only [sub_re] at this
      show 0 < z.re
      linarith [abs_le.1 (this.trans hz.le)]
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht z hz => ?_)
      have ht' : (0 : ℝ) ≤ t := le_of_lt ht
      have hzr := hre z hz
      have hsl := ofReal_add_sq_mem_slitPlane (lt_of_lt_of_le hdpos hzr) ht'
      have hne : ((t : ℂ) + z ^ 2) ^ (1 / 2 : ℂ) ≠ 0 := by
        intro h
        have := le_norm_cpow_half (sq_le_norm_ofReal_add_sq hdpos.le hzr ht')
        rw [h, norm_zero] at this
        linarith
      exact (hasDerivAt_const z (cexp (-(a : ℂ) * t))).div
        (((hasDerivAt_pow 2 z).const_add (t : ℂ)).cpow_const hsl) hne
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht z hz => ?_)
      have ht' : (0 : ℝ) ≤ t := le_of_lt ht
      have hzr := hre z hz
      rw [norm_div, Complex.norm_exp, show -(a : ℂ) * t = ((-a * t : ℝ) : ℂ) by push_cast; ring,
        ofReal_re]
      exact div_le_div_of_nonneg_left (Real.exp_pos _).le hdpos
        (le_norm_cpow_half (sq_le_norm_ofReal_add_sq hdpos.le hzr ht'))
  · exact (((differentiable_const _).mul (by fun_prop)).mul
      (dlmf_7_2_i_erfc_entire.comp ((differentiable_const _).mul
        differentiable_id))).differentiableOn

/-- **7.7.4**: `∫_0^∞ e^{−at}/√(t + z²) dt = √(π/a) e^{az²} erfc(√a z)`, `ℜa > 0`, `ℜz > 0`. -/
theorem dlmf_7_7_4 {a z : ℂ} (ha : 0 < a.re) (hz : 0 < z.re) :
    ∫ t in Ioi (0 : ℝ), cexp (-a * t) / ((t : ℂ) + z ^ 2) ^ (1 / 2 : ℂ) =
      ((π : ℂ) / a) ^ (1 / 2 : ℂ) * cexp (a * z ^ 2) * erfc (a ^ (1 / 2 : ℂ) * z) := by
  have hd : ∀ t : ℝ, 0 ≤ t → z.re ≤ ‖((t : ℂ) + z ^ 2) ^ (1 / 2 : ℂ)‖ := fun t ht =>
    le_norm_cpow_half (sq_le_norm_ofReal_add_sq hz.le le_rfl ht)
  refine eqOn_of_seq (U := {a | 0 < a.re}) isOpen_re_pos isPreconnected_re_pos
    (f := fun a => ∫ t in Ioi (0 : ℝ), cexp (-a * t) / ((t : ℂ) + z ^ 2) ^ (1 / 2 : ℂ))
    (g := fun a => ((π : ℂ) / a) ^ (1 / 2 : ℂ) * cexp (a * z ^ 2) * erfc (a ^ (1 / 2 : ℂ) * z))
    ?_ ?_ (z₀ := 1) (by simp) (u := fun n => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ))
    tendsto_one_add_inv_succ one_add_inv_succ_ne_one
    (fun n => dlmf_7_7_4_real_a (one_add_inv_succ_pos n) hz) ha
  · refine differentiableOn_integral_of_holo
      (F' := fun a (t : ℝ) => cexp (-a * t) * (-1 * (t : ℂ)) / ((t : ℂ) + z ^ 2) ^ (1 / 2 : ℂ))
      (fun a _ => (by fun_prop : Measurable fun t : ℝ =>
        cexp (-a * t) / ((t : ℂ) + z ^ 2) ^ (1 / 2 : ℂ)).aestronglyMeasurable)
      (fun a _ => (by fun_prop : Measurable fun t : ℝ =>
        cexp (-a * t) * (-1 * (t : ℂ)) / ((t : ℂ) + z ^ 2) ^ (1 / 2 : ℂ)).aestronglyMeasurable) ?_
    intro a₀ ha₀
    have ha₀' : 0 < a₀.re := ha₀
    have hc : 0 < a₀.re / 2 := by positivity
    refine ⟨a₀.re / 4, by positivity, ?_, fun t => Real.exp (-(a₀.re / 2) * t) / z.re,
      (exp_neg_integrableOn_Ioi 0 hc).div_const z.re, ?_, ?_⟩
    · intro a ha
      have := Complex.abs_re_le_norm (a - a₀)
      rw [Metric.mem_ball, dist_eq_norm] at ha
      simp only [sub_re] at this
      show 0 < a.re
      linarith [abs_le.1 (this.trans ha.le)]
    · refine ae_of_all _ fun t a _ => ?_
      exact (((hasDerivAt_id a).neg.mul_const (t : ℂ)).cexp).div_const _
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht a ha => ?_)
      have ht' : (0 : ℝ) ≤ t := le_of_lt ht
      have hare : a₀.re / 2 ≤ a.re := by
        have := Complex.abs_re_le_norm (a - a₀)
        rw [Metric.mem_closedBall, dist_eq_norm] at ha
        simp only [sub_re] at this
        linarith [abs_le.1 (this.trans ha)]
      rw [norm_div, Complex.norm_exp, show -a * (t : ℂ) = (t : ℂ) * (-a) by ring,
        re_ofReal_mul, neg_re]
      refine div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (by nlinarith)) hz (hd t ht')
  · intro a ha
    have ha' : 0 < a.re := ha
    refine DifferentiableAt.differentiableWithinAt ?_
    exact ((differentiableAt_cpow_half_pi_div ha').mul ((differentiableAt_id.mul_const _).cexp)).mul
      ((dlmf_7_2_i_erfc_entire _).comp a ((differentiableAt_cpow_half ha').mul_const z))

end Azurite.DLMF
