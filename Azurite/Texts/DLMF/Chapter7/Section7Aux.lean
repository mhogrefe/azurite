/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section7Analytic

@[expose] public section

/-!
# DLMF §7.7(ii) Integral Representations: Auxiliary Functions

7.7.10–7.7.12 and 7.7.15–7.7.16 (7.7.13–7.7.14 are in `Section7Barnes.lean`).

* 7.7.10, 7.7.11: with `t = s²` the integrals become `2∫_0^∞ e^{−πz²s²/2} s^{0,2}/(s⁴+1) ds`
  (`fresnelIntA`, `fresnelIntB`). For real `x > 0`, partial fractions
  `1/(s⁴+1) = (1/(s²−i) − 1/(s²+i))/(2i)` and 7.7.2 at the points `iκx`, `iκ′x`
  (`κ, κ′ = ½√π(1 ∓ i)`), with 7.5.10, give both identities (`fresnelInt_real`); they continue to
  `|ℑz| < ℜz` by the identity theorem and to the closed sector by continuity.
* 7.7.12 is 7.5.5 written with the integral `𝓕(z)` of 7.2.6.
* 7.7.15, 7.7.16: `∫_0^∞ e^{−at+it²} dt = √(π/2) e^{πiz²/2} 𝓕(iz)` (`z = a/√(2π)`, horizontal
  path, 7.2.6), which is `√(π/2)(f(z) + i g(z))` by 7.5.5 and 7.4.7; the `e^{−it²}` integral follows
  by conjugation symmetry.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Interval ComplexConjugate

namespace Azurite.DLMF

theorem differentiable_fresnelC : Differentiable ℂ fresnelC := fun z =>
  (hasDerivAt_fresnelC z).differentiableAt

theorem differentiable_fresnelS : Differentiable ℂ fresnelS := fun z =>
  (hasDerivAt_fresnelS z).differentiableAt

theorem differentiable_fresnelAuxF : Differentiable ℂ fresnelAuxF := by
  have hC := differentiable_fresnelC
  have hS := differentiable_fresnelS
  intro z
  show DifferentiableAt ℂ (fun z => (1 / 2 - fresnelS z) * Complex.cos (π / 2 * z ^ 2) -
    (1 / 2 - fresnelC z) * Complex.sin (π / 2 * z ^ 2)) z
  fun_prop

theorem differentiable_fresnelAuxG : Differentiable ℂ fresnelAuxG := by
  have hC := differentiable_fresnelC
  have hS := differentiable_fresnelS
  intro z
  show DifferentiableAt ℂ (fun z => (1 / 2 - fresnelC z) * Complex.cos (π / 2 * z ^ 2) +
    (1 / 2 - fresnelS z) * Complex.sin (π / 2 * z ^ 2)) z
  fun_prop

/-! ### 7.7.12 -/

/-- **7.7.12**: `g(z) + i f(z) = e^{−πiz²/2} ∫_z^∞ e^{πit²/2} dt`, the integral `𝓕(z)` of 7.2.6
taken along the ray from `z` in the direction `e^{πi/4}`. -/
theorem dlmf_7_7_12 (z : ℂ) :
    fresnelAuxG z + I * fresnelAuxF z = cexp (-(π / 2 * I * z ^ 2)) *
      ∫ s in Ioi (0 : ℝ), cexp (π / 2 * I * (z + s * fresnelω) ^ 2) * fresnelω :=
  (dlmf_7_5_5 z).symm

/-- 7.7.12 with the horizontal path, `ℑz ≥ 0`. -/
theorem dlmf_7_7_12_horizontal {z : ℂ} (hz : 0 ≤ z.im) :
    Tendsto (fun R : ℝ => cexp (-(π / 2 * I * z ^ 2)) *
      ∫ s in (0 : ℝ)..R, cexp (π / 2 * I * (z + s) ^ 2)) atTop
      (𝓝 (fresnelAuxG z + I * fresnelAuxF z)) := by
  rw [← dlmf_7_5_5]
  exact (dlmf_7_2_6_horizontal hz).const_mul _

/-! ### The open sector `|ℑz| < ℜz` -/

theorem isOpen_sector : IsOpen {z : ℂ | |z.im| < z.re} :=
  isOpen_lt (continuous_abs.comp continuous_im) continuous_re

theorem isPreconnected_sector : IsPreconnected {z : ℂ | |z.im| < z.re} := by
  have h : {z : ℂ | |z.im| < z.re} = {z | 0 < (Complex.reLm - Complex.imLm) z} ∩
      {z | 0 < (Complex.reLm + Complex.imLm) z} := by
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, LinearMap.sub_apply, LinearMap.add_apply,
      Complex.reLm_coe, Complex.imLm_coe, abs_lt]
    constructor
    · intro h; constructor <;> linarith [h.1, h.2]
    · intro h; constructor <;> linarith [h.1, h.2]
  rw [h]
  exact ((convex_halfSpace_gt (Complex.reLm - Complex.imLm).isLinear 0).inter
    (convex_halfSpace_gt (Complex.reLm + Complex.imLm).isLinear 0)).isPreconnected

/-! ### 7.7.10 and 7.7.11 -/

/-- `2 fresnelIntA z = ∫_0^∞ e^{−πz²t/2}/(√t (t²+1)) dt` (`t = s²`). -/
noncomputable def fresnelIntA (z : ℂ) : ℂ :=
  ∫ s in Ioi (0 : ℝ), cexp (-(π / 2 * z ^ 2) * s ^ 2) / ((s : ℂ) ^ 4 + 1)

/-- `2 fresnelIntB z = ∫_0^∞ √t e^{−πz²t/2}/(t²+1) dt` (`t = s²`). -/
noncomputable def fresnelIntB (z : ℂ) : ℂ :=
  ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ 2 * cexp (-(π / 2 * z ^ 2) * s ^ 2) / ((s : ℂ) ^ 4 + 1)

theorem norm_cexp_pi_half_le {z : ℂ} (hz : 0 ≤ (z ^ 2).re) (s : ℝ) :
    ‖cexp (-(π / 2 * z ^ 2) * (s : ℂ) ^ 2)‖ ≤ 1 := by
  rw [Complex.norm_exp]
  have : (-(π / 2 * z ^ 2) * (s : ℂ) ^ 2).re = -(π / 2 * s ^ 2) * (z ^ 2).re := by
    rw [show -(π / 2 * z ^ 2) * (s : ℂ) ^ 2 = ((-(π / 2 * s ^ 2) : ℝ) : ℂ) * z ^ 2 by
      push_cast; ring, re_ofReal_mul]
  rw [this]
  refine Real.exp_le_one_iff.2 ?_
  have : 0 ≤ π / 2 * s ^ 2 := by positivity
  nlinarith

theorem norm_pow_four_add_one (s : ℝ) : ‖(s : ℂ) ^ 4 + 1‖ = s ^ 4 + 1 := by
  rw [show (s : ℂ) ^ 4 + 1 = ((s ^ 4 + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity)]

theorem pow_four_add_one_ne_zero (s : ℝ) : (s : ℂ) ^ 4 + 1 ≠ 0 := by
  rw [show (s : ℂ) ^ 4 + 1 = ((s ^ 4 + 1 : ℝ) : ℂ) by push_cast; rfl, ofReal_ne_zero]
  positivity

theorem norm_intA_le {z : ℂ} (hz : 0 ≤ (z ^ 2).re) (s : ℝ) :
    ‖cexp (-(π / 2 * z ^ 2) * s ^ 2) / ((s : ℂ) ^ 4 + 1)‖ ≤ 2 * (1 + s ^ 2)⁻¹ := by
  rw [norm_div, norm_pow_four_add_one]
  calc ‖cexp (-(π / 2 * z ^ 2) * (s : ℂ) ^ 2)‖ / (s ^ 4 + 1) ≤ 1 / (s ^ 4 + 1) :=
        div_le_div_of_nonneg_right (norm_cexp_pi_half_le hz s) (by positivity)
    _ ≤ 2 * (1 + s ^ 2)⁻¹ := by
        rw [div_le_iff₀ (by positivity), ← div_eq_mul_inv, div_mul_eq_mul_div,
          le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (s ^ 2 - 1), sq_nonneg s]

theorem norm_intB_le {z : ℂ} (hz : 0 ≤ (z ^ 2).re) (s : ℝ) :
    ‖(s : ℂ) ^ 2 * cexp (-(π / 2 * z ^ 2) * s ^ 2) / ((s : ℂ) ^ 4 + 1)‖ ≤ 2 * (1 + s ^ 2)⁻¹ := by
  rw [norm_div, norm_mul, norm_pow_four_add_one, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]
  calc s ^ 2 * ‖cexp (-(π / 2 * z ^ 2) * (s : ℂ) ^ 2)‖ / (s ^ 4 + 1) ≤ s ^ 2 * 1 / (s ^ 4 + 1) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_cexp_pi_half_le hz s)
          (sq_nonneg s)) (by positivity)
    _ ≤ 2 * (1 + s ^ 2)⁻¹ := by
        rw [div_le_iff₀ (by positivity), ← div_eq_mul_inv, div_mul_eq_mul_div,
          le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (s ^ 2 - 1), sq_nonneg s, sq_nonneg (s ^ 2)]

theorem integrableOn_two_inv_one_add_sq :
    IntegrableOn (fun s : ℝ => 2 * (1 + s ^ 2)⁻¹) (Ioi 0) :=
  (integrable_inv_one_add_sq.const_mul 2).integrableOn

/-- The integrals of 7.7.10–7.7.11 are holomorphic in `|ℑz| < ℜz`. -/
theorem differentiableOn_fresnelInt :
    DifferentiableOn ℂ fresnelIntA {z | |z.im| < z.re} ∧
      DifferentiableOn ℂ fresnelIntB {z | |z.im| < z.re} := by
  have hloc : ∀ z₀ ∈ {z : ℂ | |z.im| < z.re}, ∃ r > 0, Metric.ball z₀ r ⊆ {z : ℂ | |z.im| < z.re} ∧
      Metric.closedBall z₀ (2 * r) ⊆ {z : ℂ | |z.im| < z.re} := by
    intro z₀ hz₀
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 isOpen_sector z₀ hz₀
    refine ⟨ε / 3, by positivity, (Metric.ball_subset_ball (by linarith)).trans hsub,
      (Metric.closedBall_subset_ball (by linarith)).trans hsub⟩
  constructor
  · refine differentiableOn_integral_of_holo
      (F' := fun z (s : ℝ) => cexp (-(π / 2 * z ^ 2) * s ^ 2) *
        (-(π / 2 * ((2 : ℕ) * z ^ (2 - 1))) * s ^ 2) / ((s : ℂ) ^ 4 + 1))
      (fun z _ => (Continuous.div (by fun_prop) (by fun_prop)
        pow_four_add_one_ne_zero).aestronglyMeasurable)
      (fun z _ => (Continuous.div (by fun_prop) (by fun_prop)
        pow_four_add_one_ne_zero).aestronglyMeasurable) ?_
    intro z₀ hz₀
    obtain ⟨r, hr, h1, h2⟩ := hloc z₀ hz₀
    refine ⟨r, hr, h1, fun s => 2 * (1 + s ^ 2)⁻¹, integrableOn_two_inv_one_add_sq,
      ae_of_all _ fun s z _ => ?_, ae_of_all _ fun s z hz => ?_⟩
    · exact ((((hasDerivAt_pow 2 z).const_mul ((π : ℂ) / 2)).neg.mul_const
        ((s : ℂ) ^ 2)).cexp).div_const _
    · exact norm_intA_le (re_sq_of_abs_im_lt (h2 hz)).le s
  · refine differentiableOn_integral_of_holo
      (F' := fun z (s : ℝ) => (s : ℂ) ^ 2 * (cexp (-(π / 2 * z ^ 2) * s ^ 2) *
        (-(π / 2 * ((2 : ℕ) * z ^ (2 - 1))) * s ^ 2)) / ((s : ℂ) ^ 4 + 1))
      (fun z _ => (Continuous.div (by fun_prop) (by fun_prop)
        pow_four_add_one_ne_zero).aestronglyMeasurable)
      (fun z _ => (Continuous.div (by fun_prop) (by fun_prop)
        pow_four_add_one_ne_zero).aestronglyMeasurable) ?_
    intro z₀ hz₀
    obtain ⟨r, hr, h1, h2⟩ := hloc z₀ hz₀
    refine ⟨r, hr, h1, fun s => 2 * (1 + s ^ 2)⁻¹, integrableOn_two_inv_one_add_sq,
      ae_of_all _ fun s z _ => ?_, ae_of_all _ fun s z hz => ?_⟩
    · exact (((((hasDerivAt_pow 2 z).const_mul ((π : ℂ) / 2)).neg.mul_const
        ((s : ℂ) ^ 2)).cexp).const_mul ((s : ℂ) ^ 2)).div_const _
    · exact norm_intB_le (re_sq_of_abs_im_lt (h2 hz)).le s

/-- `∫_0^∞ e^{−b²s²}/(s² − z²/b²) ds = b (πi/(2z)) w(z)` for `ℑz > 0`, `b > 0` (7.7.2 after
`r = bs`). -/
theorem integral_gauss_div_sq_sub {z : ℂ} (hz : 0 < z.im) {b : ℝ} (hb : 0 < b) :
    ∫ s in Ioi (0 : ℝ), cexp (-(b : ℂ) ^ 2 * s ^ 2) / ((s : ℂ) ^ 2 - z ^ 2 / (b : ℂ) ^ 2) =
      b * (π * I / (2 * z)) * faddeeva z := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hb0 : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  have hpi : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero
  have h := integral_comp_mul_left_Ioi
    (fun r : ℝ => cexp (-(r : ℂ) ^ 2) / ((r : ℂ) ^ 2 - z ^ 2)) 0 hb
  rw [mul_zero, real_smul] at h
  have hpt : ∀ s : ℝ, cexp (-((b * s : ℝ) : ℂ) ^ 2) / (((b * s : ℝ) : ℂ) ^ 2 - z ^ 2) =
      1 / (b : ℂ) ^ 2 * (cexp (-(b : ℂ) ^ 2 * s ^ 2) / ((s : ℂ) ^ 2 - z ^ 2 / (b : ℂ) ^ 2)) := by
    intro s
    have hne : ((b * s : ℝ) : ℂ) ^ 2 - z ^ 2 ≠ 0 := sq_sub_sq_ne_zero hz _
    push_cast at hne ⊢
    rw [show -((b : ℂ) * s) ^ 2 = -(b : ℂ) ^ 2 * s ^ 2 by ring]
    have hne' : (s : ℂ) ^ 2 - z ^ 2 / (b : ℂ) ^ 2 ≠ 0 := by
      intro h0; apply hne
      field_simp at h0 ⊢
      linear_combination h0
    field_simp
  simp_rw [hpt] at h
  rw [integral_const_mul] at h
  have hw := dlmf_7_7_2_half hz
  have hI : ∫ r in Ioi (0 : ℝ), cexp (-(r : ℂ) ^ 2) / ((r : ℂ) ^ 2 - z ^ 2) =
      π * I / (2 * z) * faddeeva z := by
    rw [hw]; field_simp
  rw [hI] at h
  have hbinv : ((b⁻¹ : ℝ) : ℂ) = (b : ℂ)⁻¹ := by push_cast; rfl
  rw [hbinv] at h
  calc ∫ s in Ioi (0 : ℝ), cexp (-(b : ℂ) ^ 2 * s ^ 2) / ((s : ℂ) ^ 2 - z ^ 2 / (b : ℂ) ^ 2)
      = (b : ℂ) ^ 2 * (1 / (b : ℂ) ^ 2 * ∫ s in Ioi (0 : ℝ),
          cexp (-(b : ℂ) ^ 2 * s ^ 2) / ((s : ℂ) ^ 2 - z ^ 2 / (b : ℂ) ^ 2)) := by field_simp
    _ = (b : ℂ) ^ 2 * ((b : ℂ)⁻¹ * (π * I / (2 * z) * faddeeva z)) := by rw [h]
    _ = _ := by field_simp

theorem one_add_I_ne_zero : (1 + I : ℂ) ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

theorem one_sub_I_ne_zero : (1 - I : ℂ) ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

theorem sqrt_two_ne_zero_complex : ((√2 : ℝ) : ℂ) ≠ 0 :=
  ofReal_ne_zero.mpr (Real.sqrt_pos.2 two_pos).ne'

theorem sq_sqrt_two_complex : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; rfl

theorem sq_sub_I_ne_zero (s : ℝ) (σ : ℂ) (hσ : σ = I ∨ σ = -I) : (s : ℂ) ^ 2 - σ ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  rcases hσ with rfl | rfl <;> simp [← ofReal_pow] at this

theorem norm_sq_sub_I_ge (s : ℝ) (σ : ℂ) (hσ : σ = I ∨ σ = -I) : 1 ≤ ‖(s : ℂ) ^ 2 - σ‖ := by
  have := Complex.abs_im_le_norm ((s : ℂ) ^ 2 - σ)
  rcases hσ with rfl | rfl <;> simpa [← ofReal_pow] using this

theorem sq_sub_I_mul (s : ℝ) : ((s : ℂ) ^ 2 - I) * ((s : ℂ) ^ 2 - -I) = (s : ℂ) ^ 4 + 1 := by
  linear_combination (-1 : ℂ) * I_sq

theorem partial_frac_A (s : ℝ) (E : ℂ) :
    E / ((s : ℂ) ^ 4 + 1) = 1 / (2 * I) * (E / ((s : ℂ) ^ 2 - I) - E / ((s : ℂ) ^ 2 - -I)) := by
  have h1 := sq_sub_I_ne_zero s I (Or.inl rfl)
  have h2 := sq_sub_I_ne_zero s (-I) (Or.inr rfl)
  rw [div_sub_div _ _ h1 h2, sq_sub_I_mul,
    show E * ((s : ℂ) ^ 2 - -I) - ((s : ℂ) ^ 2 - I) * E = 2 * I * E by ring]
  field_simp

theorem partial_frac_B (s : ℝ) (E : ℂ) :
    (s : ℂ) ^ 2 * E / ((s : ℂ) ^ 4 + 1) =
      1 / 2 * (E / ((s : ℂ) ^ 2 - I) + E / ((s : ℂ) ^ 2 - -I)) := by
  have h1 := sq_sub_I_ne_zero s I (Or.inl rfl)
  have h2 := sq_sub_I_ne_zero s (-I) (Or.inr rfl)
  rw [div_add_div _ _ h1 h2, sq_sub_I_mul,
    show E * ((s : ℂ) ^ 2 - -I) + ((s : ℂ) ^ 2 - I) * E = 2 * ((s : ℂ) ^ 2 * E) by ring]
  field_simp

/-- 7.7.10–7.7.11 for real `x > 0`, in the forms `A(x) = (π/√2) f(x)`, `B(x) = (π/√2) g(x)`. -/
theorem fresnelInt_real {x : ℝ} (hx : 0 < x) :
    fresnelIntA x = π / ((√2 : ℝ) : ℂ) * fresnelAuxF x ∧
      fresnelIntB x = π / ((√2 : ℝ) : ℂ) * fresnelAuxG x := by
  set b : ℝ := x * √π / √2 with hbdef
  have hb : 0 < b := by positivity
  have hs2 := sqrt_two_ne_zero_complex
  have hsp : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hb2 : (b : ℂ) ^ 2 = π / 2 * (x : ℂ) ^ 2 := by
    rw [hbdef]
    push_cast
    rw [div_pow, mul_pow, sqrt_pi_sq_complex, sq_sqrt_two_complex]
    ring
  set zm := I * (fresnelκ * x) with hzm
  set zp := I * (fresnelκ' * x) with hzp
  have hzm' : zm = ((√π / 2 * x : ℝ) : ℂ) * (1 + I) := by
    rw [hzm, fresnelκ]; push_cast; ring_nf; rw [I_sq]; ring
  have hzp' : zp = ((√π / 2 * x : ℝ) : ℂ) * (I - 1) := by
    rw [hzp, fresnelκ']; push_cast; ring_nf; rw [I_sq]; ring
  have hc : 0 < √π / 2 * x := by positivity
  have hzmi : 0 < zm.im := by rw [hzm']; simpa using hc
  have hzpi : 0 < zp.im := by rw [hzp']; simpa using hc
  have hzm2 : zm ^ 2 / (b : ℂ) ^ 2 = I := by
    rw [hb2, hzm, mul_pow, mul_pow, I_sq, fresnelκ_sq]; field_simp
  have hzp2 : zp ^ 2 / (b : ℂ) ^ 2 = -I := by
    rw [hb2, hzp, mul_pow, mul_pow, I_sq, fresnelκ'_sq]; field_simp
  have Jm := integral_gauss_div_sq_sub hzmi hb
  have Jp := integral_gauss_div_sq_sub hzpi hb
  rw [hzm2] at Jm
  rw [hzp2] at Jp
  have wm : faddeeva zm = 2 / (1 + I) * (fresnelAuxG x + I * fresnelAuxF x) := by
    rw [hzm, faddeeva_I_mul, dlmf_7_5_10_plus]
    have := one_add_I_ne_zero
    field_simp
  have wp : faddeeva zp = 2 / (1 - I) * (fresnelAuxG x - I * fresnelAuxF x) := by
    rw [hzp, faddeeva_I_mul, dlmf_7_5_10_minus]
    have := one_sub_I_ne_zero
    field_simp
  have fm : (b : ℂ) * (π * I / (2 * zm)) * (2 / (1 + I)) = π / ((√2 : ℝ) : ℂ) := by
    have := one_add_I_ne_zero
    have := one_sub_I_ne_zero
    rw [hzm, fresnelκ, hbdef]
    push_cast
    field_simp
    linear_combination I_sq
  have fp : (b : ℂ) * (π * I / (2 * zp)) * (2 / (1 - I)) = π / ((√2 : ℝ) : ℂ) := by
    have := one_add_I_ne_zero
    have := one_sub_I_ne_zero
    rw [hzp, fresnelκ', hbdef]
    push_cast
    field_simp
    linear_combination I_sq
  have Jm' : ∫ s in Ioi (0 : ℝ), cexp (-(b : ℂ) ^ 2 * s ^ 2) / ((s : ℂ) ^ 2 - I) =
      π / ((√2 : ℝ) : ℂ) * (fresnelAuxG x + I * fresnelAuxF x) := by
    rw [Jm, wm, ← fm]; ring
  have Jp' : ∫ s in Ioi (0 : ℝ), cexp (-(b : ℂ) ^ 2 * s ^ 2) / ((s : ℂ) ^ 2 - -I) =
      π / ((√2 : ℝ) : ℂ) * (fresnelAuxG x - I * fresnelAuxF x) := by
    rw [Jp, wp, ← fp]; ring
  have hgauss : Integrable fun s : ℝ => cexp (-(b : ℂ) ^ 2 * s ^ 2) :=
    integrable_exp_neg_sq_mul_sq (a := (b : ℂ)) (by simpa using hb)
  have hint : ∀ σ : ℂ, (σ = I ∨ σ = -I) →
      IntegrableOn (fun s : ℝ => cexp (-(b : ℂ) ^ 2 * s ^ 2) / ((s : ℂ) ^ 2 - σ)) (Ioi 0) := by
    intro σ hσ
    refine hgauss.norm.integrableOn.mono'
      (Continuous.div (by fun_prop) (by fun_prop)
        (fun s => sq_sub_I_ne_zero s σ hσ)).aestronglyMeasurable (ae_of_all _ fun s => ?_)
    rw [norm_div]
    exact div_le_self (norm_nonneg _) (norm_sq_sub_I_ge s σ hσ)
  have hE : ∀ s : ℝ, cexp (-(π / 2 * (x : ℂ) ^ 2) * s ^ 2) = cexp (-(b : ℂ) ^ 2 * s ^ 2) := by
    intro s; rw [hb2]
  constructor
  · have hA : fresnelIntA x = 1 / (2 * I) *
        ((∫ s in Ioi (0 : ℝ), cexp (-(b : ℂ) ^ 2 * s ^ 2) / ((s : ℂ) ^ 2 - I)) -
          ∫ s in Ioi (0 : ℝ), cexp (-(b : ℂ) ^ 2 * s ^ 2) / ((s : ℂ) ^ 2 - -I)) := by
      rw [← integral_sub (hint I (Or.inl rfl)) (hint (-I) (Or.inr rfl)), ← integral_const_mul,
        fresnelIntA]
      congr 1
      funext s
      rw [hE]
      exact partial_frac_A s _
    rw [hA, Jm', Jp']
    field_simp
    ring
  · have hB : fresnelIntB x = 1 / 2 *
        ((∫ s in Ioi (0 : ℝ), cexp (-(b : ℂ) ^ 2 * s ^ 2) / ((s : ℂ) ^ 2 - I)) +
          ∫ s in Ioi (0 : ℝ), cexp (-(b : ℂ) ^ 2 * s ^ 2) / ((s : ℂ) ^ 2 - -I)) := by
      rw [← integral_add (hint I (Or.inl rfl)) (hint (-I) (Or.inr rfl)), ← integral_const_mul,
        fresnelIntB]
      congr 1
      funext s
      rw [hE]
      exact partial_frac_B s _
    rw [hB, Jm', Jp']
    ring

/-- 7.7.10–7.7.11 in the open sector `|ℑz| < ℜz` (identity theorem). -/
theorem fresnelInt_of_lt {z : ℂ} (hz : |z.im| < z.re) :
    fresnelIntA z = π / ((√2 : ℝ) : ℂ) * fresnelAuxF z ∧
      fresnelIntB z = π / ((√2 : ℝ) : ℂ) * fresnelAuxG z :=
  ⟨eqOn_of_seq isOpen_sector isPreconnected_sector differentiableOn_fresnelInt.1
    ((differentiable_fresnelAuxF.const_mul _).differentiableOn) (z₀ := 1) (by simp)
    (u := fun n => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) tendsto_one_add_inv_succ
    one_add_inv_succ_ne_one (fun n => (fresnelInt_real (one_add_inv_succ_pos n)).1) hz,
   eqOn_of_seq isOpen_sector isPreconnected_sector differentiableOn_fresnelInt.2
    ((differentiable_fresnelAuxG.const_mul _).differentiableOn) (z₀ := 1) (by simp)
    (u := fun n => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) tendsto_one_add_inv_succ
    one_add_inv_succ_ne_one (fun n => (fresnelInt_real (one_add_inv_succ_pos n)).2) hz⟩

/-- 7.7.10–7.7.11 on the closed sector `|ℑz| ≤ ℜz` (continuity along `z + ε`). -/
theorem fresnelInt_of_le {z : ℂ} (hz : |z.im| ≤ z.re) :
    fresnelIntA z = π / ((√2 : ℝ) : ℂ) * fresnelAuxF z ∧
      fresnelIntB z = π / ((√2 : ℝ) : ℂ) * fresnelAuxG z := by
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hsq : ∀ ε : ℝ, 0 < ε → 0 ≤ ((z + ε) ^ 2).re := by
    intro ε hε
    have : ((z + ε) ^ 2).re = (z.re + ε) ^ 2 - z.im ^ 2 := by
      rw [sq, Complex.mul_re]; simp; ring
    rw [this]
    nlinarith [abs_nonneg z.im, sq_abs z.im, abs_le.1 hz]
  have hz' : Tendsto (fun ε : ℝ => z + ε) (𝓝[>] 0) (𝓝 z) := by
    have : Tendsto (fun ε : ℝ => z + ε) (𝓝 0) (𝓝 (z + ((0 : ℝ) : ℂ))) :=
      (by fun_prop : Continuous fun ε : ℝ => z + ε).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hlt : ∀ ε : ℝ, 0 < ε → |(z + ε).im| < (z + ε).re := by
    intro ε hε
    simp only [add_im, ofReal_im, add_zero, add_re, ofReal_re]
    linarith
  have hA : Tendsto (fun ε : ℝ => fresnelIntA (z + ε)) (𝓝[>] 0) (𝓝 (fresnelIntA z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s => 2 * (1 + s ^ 2)⁻¹)
      (Eventually.of_forall fun ε => (Continuous.div (by fun_prop) (by fun_prop)
        pow_four_add_one_ne_zero).aestronglyMeasurable) ?_ integrableOn_two_inv_one_add_sq
      (ae_of_all _ fun s => ?_)
    · filter_upwards [hpos] with ε hε
      exact ae_of_all _ fun s => norm_intA_le (hsq ε hε) s
    · exact ((by fun_prop : Continuous fun w : ℂ =>
        cexp (-(π / 2 * w ^ 2) * (s : ℂ) ^ 2) / ((s : ℂ) ^ 4 + 1)).tendsto z).comp hz'
  have hB : Tendsto (fun ε : ℝ => fresnelIntB (z + ε)) (𝓝[>] 0) (𝓝 (fresnelIntB z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s => 2 * (1 + s ^ 2)⁻¹)
      (Eventually.of_forall fun ε => (Continuous.div (by fun_prop) (by fun_prop)
        pow_four_add_one_ne_zero).aestronglyMeasurable) ?_ integrableOn_two_inv_one_add_sq
      (ae_of_all _ fun s => ?_)
    · filter_upwards [hpos] with ε hε
      exact ae_of_all _ fun s => norm_intB_le (hsq ε hε) s
    · exact ((by fun_prop : Continuous fun w : ℂ =>
        (s : ℂ) ^ 2 * cexp (-(π / 2 * w ^ 2) * (s : ℂ) ^ 2) / ((s : ℂ) ^ 4 + 1)).tendsto z).comp hz'
  have hF : Tendsto (fun ε : ℝ => π / ((√2 : ℝ) : ℂ) * fresnelAuxF (z + ε)) (𝓝[>] 0)
      (𝓝 (π / ((√2 : ℝ) : ℂ) * fresnelAuxF z)) :=
    ((differentiable_fresnelAuxF.continuous.tendsto z).comp hz').const_mul _
  have hG : Tendsto (fun ε : ℝ => π / ((√2 : ℝ) : ℂ) * fresnelAuxG (z + ε)) (𝓝[>] 0)
      (𝓝 (π / ((√2 : ℝ) : ℂ) * fresnelAuxG z)) :=
    ((differentiable_fresnelAuxG.continuous.tendsto z).comp hz').const_mul _
  refine ⟨tendsto_nhds_unique hA (hF.congr' ?_), tendsto_nhds_unique hB (hG.congr' ?_)⟩
  · filter_upwards [hpos] with ε hε
    exact (fresnelInt_of_lt (hlt ε hε)).1.symm
  · filter_upwards [hpos] with ε hε
    exact (fresnelInt_of_lt (hlt ε hε)).2.symm

/-- The substitution `t = s²` for the integrals of 7.7.10–7.7.11. -/
theorem integral_subst_sq_Ioi (h : ℝ → ℂ) :
    ∫ t in Ioi (0 : ℝ), h t = ∫ s in Ioi (0 : ℝ), 2 * (s : ℂ) * h (s ^ 2) := by
  rw [← integral_comp_rpow_Ioi h (two_ne_zero : (2 : ℝ) ≠ 0)]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs' : (0 : ℝ) < s := hs
  simp only [abs_two, real_smul]
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two]
  push_cast
  rfl

/-- **7.7.10**: `f(z) = (1/(π√2)) ∫_0^∞ e^{−πz²t/2}/(√t (t²+1)) dt`, `|ph z| ≤ π/4`. -/
theorem dlmf_7_7_10 {z : ℂ} (hz : |arg z| ≤ π / 4) :
    fresnelAuxF z = 1 / (π * ((√2 : ℝ) : ℂ)) *
      ∫ t in Ioi (0 : ℝ), cexp (-(π * z ^ 2 * t / 2)) / (((√t : ℝ) : ℂ) * ((t : ℂ) ^ 2 + 1)) := by
  have hsub : ∫ t in Ioi (0 : ℝ), cexp (-(π * z ^ 2 * t / 2)) /
      (((√t : ℝ) : ℂ) * ((t : ℂ) ^ 2 + 1)) = 2 * fresnelIntA z := by
    rw [integral_subst_sq_Ioi (fun t : ℝ => cexp (-(π * z ^ 2 * t / 2)) /
      (((√t : ℝ) : ℂ) * ((t : ℂ) ^ 2 + 1))), fresnelIntA, ← integral_const_mul]
    · refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have hs' : (0 : ℝ) < s := hs
      have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs'.ne'
      have h4 := pow_four_add_one_ne_zero s
      rw [Real.sqrt_sq hs'.le,
        show -(π * z ^ 2 * (((s ^ 2 : ℝ)) : ℂ) / 2) = -(π / 2 * z ^ 2) * (s : ℂ) ^ 2 by
          push_cast; ring]
      push_cast
      field_simp
  rw [hsub, (fresnelInt_of_le (abs_im_le_re_of_abs_arg_le hz)).1]
  have hs2 := sqrt_two_ne_zero_complex
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  rw [sq_sqrt_two_complex]

/-- **7.7.11**: `g(z) = (1/(π√2)) ∫_0^∞ √t e^{−πz²t/2}/(t²+1) dt`, `|ph z| ≤ π/4`. -/
theorem dlmf_7_7_11 {z : ℂ} (hz : |arg z| ≤ π / 4) :
    fresnelAuxG z = 1 / (π * ((√2 : ℝ) : ℂ)) *
      ∫ t in Ioi (0 : ℝ), ((√t : ℝ) : ℂ) * cexp (-(π * z ^ 2 * t / 2)) / ((t : ℂ) ^ 2 + 1) := by
  have hsub : ∫ t in Ioi (0 : ℝ), ((√t : ℝ) : ℂ) * cexp (-(π * z ^ 2 * t / 2)) /
      ((t : ℂ) ^ 2 + 1) = 2 * fresnelIntB z := by
    rw [integral_subst_sq_Ioi (fun t : ℝ => ((√t : ℝ) : ℂ) * cexp (-(π * z ^ 2 * t / 2)) /
      ((t : ℂ) ^ 2 + 1)), fresnelIntB, ← integral_const_mul]
    · refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      have hs' : (0 : ℝ) < s := hs
      have h4 := pow_four_add_one_ne_zero s
      rw [Real.sqrt_sq hs'.le,
        show -(π * z ^ 2 * (((s ^ 2 : ℝ)) : ℂ) / 2) = -(π / 2 * z ^ 2) * (s : ℂ) ^ 2 by
          push_cast; ring]
      push_cast
      field_simp
  rw [hsub, (fresnelInt_of_le (abs_im_le_re_of_abs_arg_le hz)).2]
  have hs2 := sqrt_two_ne_zero_complex
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  rw [sq_sqrt_two_complex]

/-! ### 7.7.15 and 7.7.16 -/

theorem fresnelC_conj (z : ℂ) : fresnelC (conj z) = conj (fresnelC z) := by
  rw [fresnelC, fresnelC, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, ← integral_conj]
  congr 1; funext s
  rw [map_mul, ← Complex.cos_conj]
  simp only [map_mul, map_div₀, map_pow, conj_ofReal, map_ofNat]

theorem fresnelS_conj (z : ℂ) : fresnelS (conj z) = conj (fresnelS z) := by
  rw [fresnelS, fresnelS, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, ← integral_conj]
  congr 1; funext s
  rw [map_mul, ← Complex.sin_conj]
  simp only [map_mul, map_div₀, map_pow, conj_ofReal, map_ofNat]

theorem fresnelAuxF_conj (z : ℂ) : fresnelAuxF (conj z) = conj (fresnelAuxF z) := by
  simp only [fresnelAuxF, fresnelC_conj, fresnelS_conj, map_sub, map_mul, map_div₀, map_one,
    map_ofNat, ← Complex.cos_conj, ← Complex.sin_conj, map_pow, conj_ofReal]

theorem fresnelAuxG_conj (z : ℂ) : fresnelAuxG (conj z) = conj (fresnelAuxG z) := by
  simp only [fresnelAuxG, fresnelC_conj, fresnelS_conj, map_add, map_sub, map_mul, map_div₀,
    map_one, map_ofNat, ← Complex.cos_conj, ← Complex.sin_conj, map_pow, conj_ofReal]

/-- `e^{−πi/4} + i e^{πi/4} = 0`, the cancellation in `g(iz) + i f(iz) = f(z) + i g(z)`. -/
theorem exp_pi_div_four_cancel (w : ℂ) :
    cexp (-(π / 4 * I) - w) + I * cexp (π / 4 * I - w) = 0 := by
  obtain ⟨hc, hs⟩ := cos_sin_pi_div_four_complex
  rw [sub_eq_add_neg, sub_eq_add_neg, Complex.exp_add, Complex.exp_add,
    show -(π / 4 * I) = (-(π / 4 : ℂ)) * I by ring, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, hc, hs]
  linear_combination (((√2 : ℝ) : ℂ) / 2 * cexp (-w)) * I_sq

/-- `g(iz) + i f(iz) = f(z) + i g(z)` (7.4.7). -/
theorem fresnelAux_I_mul (z : ℂ) :
    fresnelAuxG (I * z) + I * fresnelAuxF (I * z) = fresnelAuxF z + I * fresnelAuxG z := by
  rw [dlmf_7_4_7_f, dlmf_7_4_7_g]
  have h := exp_pi_div_four_cancel (π / 2 * I * z ^ 2)
  linear_combination (1 / ((√2 : ℝ) : ℂ)) * h + (-fresnelAuxF z) * I_sq

/-- `∫_0^∞ e^{−at+it²} dt = √(π/2)(f(z) + i g(z))`, `z = a/√(2π)`, `ℜa > 0`. -/
theorem integral_exp_neg_mul_add_I_sq {a : ℂ} (ha : 0 < a.re) :
    ∫ t in Ioi (0 : ℝ), cexp (-a * t) * cexp (I * (t : ℂ) ^ 2) =
      ((√(π / 2) : ℝ) : ℂ) * (fresnelAuxF (a / ((√(2 * π) : ℝ) : ℂ)) +
        I * fresnelAuxG (a / ((√(2 * π) : ℝ) : ℂ))) := by
  set q : ℝ := √(2 * π) with hq
  set c : ℝ := √(π / 2) with hcdef
  set z := a / (q : ℂ) with hz
  have hqpos : 0 < q := Real.sqrt_pos.2 (by positivity)
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hq0 : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr hqpos.ne'
  have hc0 : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  have hc2 : (c : ℂ) ^ 2 = π / 2 := by
    rw [hcdef, ← ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  have hcq : (c : ℂ) * q = π := by
    rw [hcdef, hq, ← ofReal_mul, ← Real.sqrt_mul (by positivity),
      show π / 2 * (2 * π) = π ^ 2 by ring, Real.sqrt_sq Real.pi_pos.le]
  have hac : a * c = π * z := by
    rw [hz, ← hcq]; field_simp
  have hzre : 0 < z.re := by
    rw [hz, show a / (q : ℂ) = ((q⁻¹ : ℝ) : ℂ) * a by push_cast; ring, re_ofReal_mul]
    positivity
  -- the horizontal Fresnel integral from `iz`
  have hint : IntegrableOn (fun s : ℝ => cexp (π / 2 * I * (I * z + s) ^ 2)) (Ioi 0) := by
    have hre : ∀ s : ℝ, (π / 2 * I * (I * z + s) ^ 2).re = (π / 2 * I * (I * z) ^ 2).re +
        -(π * z.re) * s := by
      intro s
      rw [show (π : ℂ) / 2 * I * (I * z + s) ^ 2 = π / 2 * I * (I * z) ^ 2 + (s : ℂ) * (-(π * z)) +
        ((s ^ 2 : ℝ) : ℂ) * (π / 2 * I) by push_cast; ring_nf; rw [I_sq]; ring,
        add_re, add_re, re_ofReal_mul, re_ofReal_mul]
      simp
      ring
    refine (((exp_neg_integrableOn_Ioi 0 (show 0 < π * z.re by positivity)).const_mul
      (Real.exp (π / 2 * I * (I * z) ^ 2).re))).mono'
      (by fun_prop : Continuous fun s : ℝ =>
        cexp (π / 2 * I * (I * z + s) ^ 2)).aestronglyMeasurable
      (ae_of_all _ fun s => ?_)
    rw [Complex.norm_exp, hre, Real.exp_add]
  have hF : ∫ s in Ioi (0 : ℝ), cexp (π / 2 * I * (I * z + s) ^ 2) = fresnelF (I * z) :=
    tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id)
      (dlmf_7_2_6_horizontal (by simpa using hzre.le))
  -- substitution `t = cs`
  have h := integral_comp_mul_left_Ioi
    (fun t : ℝ => cexp (-a * t) * cexp (I * (t : ℂ) ^ 2)) 0 hc
  rw [mul_zero, real_smul] at h
  have hpt : ∀ s : ℝ, cexp (-a * ((c * s : ℝ) : ℂ)) * cexp (I * ((c * s : ℝ) : ℂ) ^ 2) =
      cexp (π / 2 * I * z ^ 2) * cexp (π / 2 * I * (I * z + s) ^ 2) := by
    intro s
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (-(s : ℂ)) * hac + (I * (s : ℂ) ^ 2) * hc2 +
      (-(π / 2 * I * z ^ 2 + π * z * s)) * I_sq
  simp_rw [hpt] at h
  rw [integral_const_mul, hF] at h
  have h75 := dlmf_7_5_5 (I * z)
  rw [show -(π / 2 * I * (I * z) ^ 2) = π / 2 * I * z ^ 2 by
    linear_combination (-(π / 2 * I * z ^ 2)) * I_sq, fresnelAux_I_mul] at h75
  rw [h75] at h
  have hcinv : ((c⁻¹ : ℝ) : ℂ) = (c : ℂ)⁻¹ := by push_cast; rfl
  rw [hcinv] at h
  calc ∫ t in Ioi (0 : ℝ), cexp (-a * t) * cexp (I * (t : ℂ) ^ 2)
      = (c : ℂ) * ((c : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ), cexp (-a * t) * cexp (I * (t : ℂ) ^ 2)) :=
        (mul_inv_cancel_left₀ hc0 _).symm
    _ = _ := by rw [← h]

/-- `∫_0^∞ e^{−at−it²} dt = √(π/2)(f(z) − i g(z))`, `z = a/√(2π)`, `ℜa > 0` (conjugation). -/
theorem integral_exp_neg_mul_sub_I_sq {a : ℂ} (ha : 0 < a.re) :
    ∫ t in Ioi (0 : ℝ), cexp (-a * t) * cexp (-(I * (t : ℂ) ^ 2)) =
      ((√(π / 2) : ℝ) : ℂ) * (fresnelAuxF (a / ((√(2 * π) : ℝ) : ℂ)) -
        I * fresnelAuxG (a / ((√(2 * π) : ℝ) : ℂ))) := by
  have h := integral_exp_neg_mul_add_I_sq (a := conj a) (by simpa using ha)
  have h2 := congrArg conj h
  rw [← integral_conj] at h2
  have hz : conj a / ((√(2 * π) : ℝ) : ℂ) = conj (a / ((√(2 * π) : ℝ) : ℂ)) := by
    simp [map_div₀]
  rw [hz, fresnelAuxF_conj, fresnelAuxG_conj] at h2
  simp only [map_mul, map_add, conj_ofReal, Complex.conj_conj, conj_I] at h2
  convert h2 using 1
  · congr 1; funext t
    rw [← Complex.exp_conj, ← Complex.exp_conj]
    simp [map_mul, map_neg, map_pow]
  · ring

theorem integrableOn_exp_neg_mul_exp_I_sq {a : ℂ} (ha : 0 < a.re) (σ : ℂ) (hσ : σ.re = 0) :
    IntegrableOn (fun t : ℝ => cexp (-a * t) * cexp (σ * (t : ℂ) ^ 2)) (Ioi 0) := by
  refine (exp_neg_integrableOn_Ioi 0 ha).mono'
    (by fun_prop : Continuous fun t : ℝ =>
      cexp (-a * t) * cexp (σ * (t : ℂ) ^ 2)).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  rw [norm_mul, Complex.norm_exp, Complex.norm_exp,
    show σ * (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) * σ by push_cast; ring, re_ofReal_mul, hσ,
    mul_zero, Real.exp_zero, mul_one, show -a * (t : ℂ) = (t : ℂ) * (-a) by ring, re_ofReal_mul,
    neg_re]
  exact le_of_eq (by ring_nf)

/-- **7.7.15**: `∫_0^∞ e^{−at} cos(t²) dt = √(π/2) f(a/√(2π))`, `ℜa > 0`. -/
theorem dlmf_7_7_15 {a : ℂ} (ha : 0 < a.re) :
    ∫ t in Ioi (0 : ℝ), cexp (-a * t) * Real.cos (t ^ 2) =
      ((√(π / 2) : ℝ) : ℂ) * fresnelAuxF (a / ((√(2 * π) : ℝ) : ℂ)) := by
  have hpt : ∀ t : ℝ, cexp (-a * t) * (Real.cos (t ^ 2) : ℂ) =
      1 / 2 * (cexp (-a * t) * cexp (I * (t : ℂ) ^ 2) +
        cexp (-a * t) * cexp (-(I * (t : ℂ) ^ 2))) := by
    intro t
    rw [ofReal_cos, Complex.cos]
    push_cast
    ring_nf
  simp_rw [hpt]
  rw [integral_const_mul, integral_add (integrableOn_exp_neg_mul_exp_I_sq ha I (by simp))
    ((integrableOn_exp_neg_mul_exp_I_sq ha (-I) (by simp)).congr_fun
      (fun t _ => by simp only [neg_mul]) measurableSet_Ioi),
    integral_exp_neg_mul_add_I_sq ha, integral_exp_neg_mul_sub_I_sq ha]
  ring

/-- **7.7.16**: `∫_0^∞ e^{−at} sin(t²) dt = √(π/2) g(a/√(2π))`, `ℜa > 0`. -/
theorem dlmf_7_7_16 {a : ℂ} (ha : 0 < a.re) :
    ∫ t in Ioi (0 : ℝ), cexp (-a * t) * Real.sin (t ^ 2) =
      ((√(π / 2) : ℝ) : ℂ) * fresnelAuxG (a / ((√(2 * π) : ℝ) : ℂ)) := by
  have hpt : ∀ t : ℝ, cexp (-a * t) * (Real.sin (t ^ 2) : ℂ) =
      1 / (2 * I) * (cexp (-a * t) * cexp (I * (t : ℂ) ^ 2) -
        cexp (-a * t) * cexp (-(I * (t : ℂ) ^ 2))) := by
    intro t
    rw [ofReal_sin, Complex.sin]
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_sub (integrableOn_exp_neg_mul_exp_I_sq ha I (by simp))
    ((integrableOn_exp_neg_mul_exp_I_sq ha (-I) (by simp)).congr_fun
      (fun t _ => by simp only [neg_mul]) measurableSet_Ioi),
    integral_exp_neg_mul_add_I_sq ha, integral_exp_neg_mul_sub_I_sq ha]
  field_simp
  ring

end Azurite.DLMF
