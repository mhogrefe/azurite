/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Transcendental.InverseTrig

@[expose] public section

/-!
# The inverse hyperbolic functions

`carcsinh`, `carctanh` and `carccosh` are the principal values of DLMF §4.37(ii), with one side chosen on each branch cut: the right side
for `arcsinh`, whose cuts are the numbers `iy` with `|y| > 1`, and the upper side for `arctanh` and `arccosh`, whose cuts are the real numbers with
`|x| > 1` and with `x < 1`.  With `swapC (x + iy) = y + ix`, the reflection `z ↦ i conj z`,

  `arcsinh z = swapC (arcsin (swapC z))`, `arctanh z = swapC (arctan (swapC z))`,

and `arccosh z = ±i arccos z`, with the sign for which the real part is not negative.
-/

namespace Azurite

/-- The reflection that exchanges the parts, `z ↦ i conj z`. -/
def swapC (z : ℂ) : ℂ := ⟨z.im, z.re⟩

theorem swapC_eq (z : ℂ) : swapC z = Complex.I * (starRingEnd ℂ) z := by
  apply Complex.ext <;> simp [swapC]

theorem swapC_swapC (z : ℂ) : swapC (swapC z) = z := rfl

/-- **`arcsinh z`**, the principal value of DLMF §4.37(ii); on the cuts, the value on the right side. -/
noncomputable def carcsinh (z : ℂ) : ℂ := swapC (carcsin (swapC z))

/-- **`arctanh z`**, the principal value of DLMF §4.37(ii); on the cuts, the value on the upper side. -/
noncomputable def carctanh (z : ℂ) : ℂ := swapC (Complex.arctan (swapC z))

/-- **`arccosh z`**, the principal value of DLMF §4.37(ii); on the cut, the value on the upper side. -/
noncomputable def carccosh (z : ℂ) : ℂ :=
  ⟨Real.arsinh (invDelta z.re z.im), upSign z.im * Real.arccos (invBeta z.re z.im)⟩

theorem upSign_mul_self (y : ℝ) : upSign y * upSign y = 1 := by unfold upSign; split_ifs <;> norm_num

/-- `arccosh z = ±i arccos z`. -/
theorem carccosh_eq (z : ℂ) : carccosh z = (upSign z.im : ℂ) * (Complex.I * carccos z) := by
  apply Complex.ext
  · simp only [carccosh, carccos, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination -(Real.arsinh (invDelta z.re z.im)) * upSign_mul_self z.im
  · simp only [carccosh, carccos, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring

/-- `sinh (arcsinh z) = z`. -/
theorem sinh_carcsinh (z : ℂ) : Complex.sinh (carcsinh z) = z := by
  rw [carcsinh, swapC_eq, mul_comm, Complex.sinh_mul_I, Complex.sin_conj, sin_carcsin, mul_comm, ← swapC_eq, swapC_swapC]

/-- `cosh (arccosh z) = z`. -/
theorem cosh_carccosh (z : ℂ) : Complex.cosh (carccosh z) = z := by
  have hc : Complex.cos (carccos z) = z := by
    rw [carccos_eq]; push_cast; rw [Complex.cos_pi_div_two_sub, sin_carcsin]
  rw [carccosh_eq]
  unfold upSign
  split_ifs
  · rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, Complex.cosh_neg, mul_comm, Complex.cosh_mul_I, hc]
  · rw [Complex.ofReal_one, one_mul, mul_comm, Complex.cosh_mul_I, hc]

end Azurite
