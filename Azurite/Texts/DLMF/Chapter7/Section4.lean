/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section3

@[expose] public section

/-!
# DLMF §7.4: symmetry

Formalizations of <https://dlmf.nist.gov/7.4>, equations 7.4.1–7.4.8, for every complex `z`.

* 7.4.1–7.4.4: `erf`, `F` odd (the segment integrals), `erfc(−z) = 2 − erfc z` (from 7.2.2),
  `w(−z) = 2e^{−z²} − w(z)` (from 7.2.3).
* 7.4.5–7.4.6: `C`, `S` odd, `C(iz) = iC(z)`, `S(iz) = −iS(z)` (substituting in the segment
  integrals, `cos`, `sin` of `−πz²/2`).
* 7.4.7–7.4.8: the auxiliary functions, by trigonometric algebra
  (`cos(π/4) = sin(π/4) = √2/2`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Interval

namespace Azurite.DLMF

/-- **DLMF 7.4.1**: `erf(−z) = −erf z`. -/
theorem dlmf_7_4_1 (z : ℂ) : erf (-z) = -erf z := erf_neg z

/-- **DLMF 7.4.2**: `erfc(−z) = 2 − erfc z`. -/
theorem dlmf_7_4_2 (z : ℂ) : erfc (-z) = 2 - erfc z := by
  rw [dlmf_7_2_2, dlmf_7_2_2, erf_neg]; ring

/-- **DLMF 7.4.3**: `w(−z) = 2e^{−z²} − w(z)`. -/
theorem dlmf_7_4_3 (z : ℂ) : faddeeva (-z) = 2 * cexp (-z ^ 2) - faddeeva z := by
  rw [dlmf_7_2_3, dlmf_7_2_3, show -I * -z = -(-I * z) by ring, dlmf_7_4_2, neg_sq]
  ring

/-- **DLMF 7.4.4**: `F(−z) = −F(z)`. -/
theorem dlmf_7_4_4 (z : ℂ) : dawson (-z) = -dawson z := by
  rw [dawson_eq, dawson_eq, show -I * -z = -(-I * z) by ring, erfPrim_neg, neg_sq]
  ring

/-- **DLMF 7.4.5**: `C(−z) = −C(z)`. -/
theorem dlmf_7_4_5_C (z : ℂ) : fresnelC (-z) = -fresnelC z := by
  rw [fresnelC, fresnelC, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [neg_mul, neg_sq, mul_neg]

/-- **DLMF 7.4.5**: `S(−z) = −S(z)`. -/
theorem dlmf_7_4_5_S (z : ℂ) : fresnelS (-z) = -fresnelS z := by
  rw [fresnelS, fresnelS, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [neg_mul, neg_sq, mul_neg]

/-- **DLMF 7.4.6**: `C(iz) = iC(z)`. -/
theorem dlmf_7_4_6_C (z : ℂ) : fresnelC (I * z) = I * fresnelC z := by
  rw [fresnelC, fresnelC, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have h : (π : ℂ) / 2 * (I * z * s) ^ 2 = -(π / 2 * (z * s) ^ 2) := by
    ring_nf; rw [I_sq]; ring
  rw [h, Complex.cos_neg]
  ring

/-- **DLMF 7.4.6**: `S(iz) = −iS(z)`. -/
theorem dlmf_7_4_6_S (z : ℂ) : fresnelS (I * z) = -I * fresnelS z := by
  rw [fresnelS, fresnelS, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have h : (π : ℂ) / 2 * (I * z * s) ^ 2 = -(π / 2 * (z * s) ^ 2) := by
    ring_nf; rw [I_sq]; ring
  rw [h, Complex.sin_neg]
  ring

/-- `cos(π/4) = sin(π/4) = √2/2` in `ℂ`. -/
theorem cos_sin_pi_div_four_complex :
    Complex.cos (π / 4) = ((√2 : ℝ) : ℂ) / 2 ∧ Complex.sin (π / 4) = ((√2 : ℝ) : ℂ) / 2 := by
  have e : (π : ℂ) / 4 = ((π / 4 : ℝ) : ℂ) := by push_cast; ring
  rw [e, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  exact ⟨rfl, rfl⟩

theorem sqrt_two_mul_self_complex : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
  rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; ring

/-- **DLMF 7.4.7**: `f(iz) = (1/√2) e^{πi/4 − πiz²/2} − i f(z)`. -/
theorem dlmf_7_4_7_f (z : ℂ) :
    fresnelAuxF (I * z) =
      1 / ((√2 : ℝ) : ℂ) * cexp (π / 4 * I - π / 2 * I * z ^ 2) - I * fresnelAuxF z := by
  obtain ⟨hc, hs⟩ := cos_sin_pi_div_four_complex
  have h2 := sqrt_two_mul_self_complex
  have hne : ((√2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hsq : (π : ℂ) / 2 * (I * z) ^ 2 = -(π / 2 * z ^ 2) := by
    ring_nf; rw [I_sq]; ring
  rw [show (π : ℂ) / 4 * I - π / 2 * I * z ^ 2 = (π / 4 - π / 2 * z ^ 2) * I by ring,
    Complex.exp_mul_I, Complex.cos_sub, Complex.sin_sub, hc, hs]
  unfold fresnelAuxF
  rw [dlmf_7_4_6_C, dlmf_7_4_6_S, hsq, Complex.cos_neg, Complex.sin_neg]
  field_simp
  ring

/-- **DLMF 7.4.7**: `g(iz) = (1/√2) e^{−πi/4 − πiz²/2} + i g(z)`. -/
theorem dlmf_7_4_7_g (z : ℂ) :
    fresnelAuxG (I * z) =
      1 / ((√2 : ℝ) : ℂ) * cexp (-(π / 4 * I) - π / 2 * I * z ^ 2) + I * fresnelAuxG z := by
  obtain ⟨hc, hs⟩ := cos_sin_pi_div_four_complex
  have hne : ((√2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hsq : (π : ℂ) / 2 * (I * z) ^ 2 = -(π / 2 * z ^ 2) := by
    ring_nf; rw [I_sq]; ring
  rw [show -((π : ℂ) / 4 * I) - π / 2 * I * z ^ 2 = (-(π / 4) - π / 2 * z ^ 2) * I by ring,
    Complex.exp_mul_I, Complex.cos_sub, Complex.sin_sub, Complex.cos_neg, Complex.sin_neg, hc, hs]
  unfold fresnelAuxG
  rw [dlmf_7_4_6_C, dlmf_7_4_6_S, hsq, Complex.cos_neg, Complex.sin_neg]
  field_simp
  ring_nf

/-- **DLMF 7.4.8**: `f(−z) = √2 cos(π/4 + πz²/2) − f(z)`. -/
theorem dlmf_7_4_8_f (z : ℂ) :
    fresnelAuxF (-z) = ((√2 : ℝ) : ℂ) * Complex.cos (π / 4 + π / 2 * z ^ 2) - fresnelAuxF z := by
  obtain ⟨hc, hs⟩ := cos_sin_pi_div_four_complex
  have h2 := sqrt_two_mul_self_complex
  unfold fresnelAuxF
  rw [dlmf_7_4_5_C, dlmf_7_4_5_S, neg_sq, Complex.cos_add, hc, hs]
  linear_combination (Complex.sin (π / 2 * z ^ 2) - Complex.cos (π / 2 * z ^ 2)) * h2 / 2

/-- **DLMF 7.4.8**: `g(−z) = √2 sin(π/4 + πz²/2) − g(z)`. -/
theorem dlmf_7_4_8_g (z : ℂ) :
    fresnelAuxG (-z) = ((√2 : ℝ) : ℂ) * Complex.sin (π / 4 + π / 2 * z ^ 2) - fresnelAuxG z := by
  obtain ⟨hc, hs⟩ := cos_sin_pi_div_four_complex
  have h2 := sqrt_two_mul_self_complex
  unfold fresnelAuxG
  rw [dlmf_7_4_5_C, dlmf_7_4_5_S, neg_sq, Complex.sin_add, hc, hs]
  linear_combination (-Complex.sin (π / 2 * z ^ 2) - Complex.cos (π / 2 * z ^ 2)) * h2 / 2

end Azurite.DLMF
