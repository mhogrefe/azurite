/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Transcendental.InverseHyp

@[expose] public section

/-!
# The inverses of the reciprocal functions

`carccsc`, `carcsec`, `carccot`, `carccsch`, `carcsech` and `carccoth` are the principal values of DLMF 4.23.7–4.23.9 and
4.37.7–4.37.9, the functions `arcsin`, `arccos`, `arctan`, `arcsinh`, `arccosh` and `arctanh` at `1/z`, with one side chosen on each branch
cut.  They are written as the conjugates of the values at `recipC z = z/|z|² = 1/conj z`.  So the cuts, which are segments, go with the same
side of `z` as those of the other functions: the cuts on the real axis with the upper side, those on the imaginary axis with the right side.
-/

namespace Azurite

/-- `z/|z|² = 1/conj z`. -/
noncomputable def recipC (z : ℂ) : ℂ := ((starRingEnd ℂ) z)⁻¹

/-- **`arccsc z = arcsin (1/z)`**; on the cut `(−1, 1)`, the value on the upper side. -/
noncomputable def carccsc (z : ℂ) : ℂ := (starRingEnd ℂ) (carcsin (recipC z))

/-- **`arcsec z = arccos (1/z)`**; on the cut `(−1, 1)`, the value on the upper side. -/
noncomputable def carcsec (z : ℂ) : ℂ := (starRingEnd ℂ) (carccos (recipC z))

/-- **`arccot z = arctan (1/z)`**; on the cut from `−i` to `i`, the value on the right side. -/
noncomputable def carccot (z : ℂ) : ℂ := (starRingEnd ℂ) (Complex.arctan (recipC z))

/-- **`arccsch z = arcsinh (1/z)`**; on the cut from `−i` to `i`, the value on the right side. -/
noncomputable def carccsch (z : ℂ) : ℂ := (starRingEnd ℂ) (carcsinh (recipC z))

/-- **`arcsech z = arccosh (1/z)`**; on the cuts `(−∞, 0)` and `(1, ∞)`, the value on the upper side. -/
noncomputable def carcsech (z : ℂ) : ℂ := (starRingEnd ℂ) (carccosh (recipC z))

/-- **`arccoth z = arctanh (1/z)`**; on the cut `(−1, 1)`, the value on the upper side. -/
noncomputable def carccoth (z : ℂ) : ℂ := (starRingEnd ℂ) (carctanh (recipC z))

theorem recipC_re (z : ℂ) : (recipC z).re = z.re / (z.re ^ 2 + z.im ^ 2) := by
  unfold recipC
  rw [Complex.inv_re, Complex.normSq_conj, Complex.normSq_apply, Complex.conj_re]; congr 1; ring

theorem recipC_im (z : ℂ) : (recipC z).im = z.im / (z.re ^ 2 + z.im ^ 2) := by
  unfold recipC
  rw [Complex.inv_im, Complex.normSq_conj, Complex.normSq_apply, Complex.conj_im, neg_neg]; congr 1; ring

theorem conj_recipC (z : ℂ) : (starRingEnd ℂ) (recipC z) = z⁻¹ := by unfold recipC; rw [map_inv₀, Complex.conj_conj]

theorem recipC_swapC (z : ℂ) : recipC (swapC z) = swapC (recipC z) := by
  apply Complex.ext
  · rw [recipC_re]; show z.im / (z.im ^ 2 + z.re ^ 2) = (recipC z).im; rw [recipC_im, add_comm]
  · rw [recipC_im]; show z.re / (z.im ^ 2 + z.re ^ 2) = (recipC z).re; rw [recipC_re, add_comm]

/-- `sin (arccsc z) = 1/z`. -/
theorem sin_carccsc (z : ℂ) : Complex.sin (carccsc z) = z⁻¹ := by
  rw [carccsc, Complex.sin_conj, sin_carcsin, conj_recipC]

/-- `cos (arcsec z) = 1/z`. -/
theorem cos_carcsec (z : ℂ) : Complex.cos (carcsec z) = z⁻¹ := by
  rw [carcsec, Complex.cos_conj, carccos_eq]
  push_cast
  rw [Complex.cos_pi_div_two_sub, sin_carcsin, conj_recipC]

/-- `sinh (arccsch z) = 1/z`. -/
theorem sinh_carccsch (z : ℂ) : Complex.sinh (carccsch z) = z⁻¹ := by
  rw [carccsch, Complex.sinh_conj, sinh_carcsinh, conj_recipC]

/-- `cosh (arcsech z) = 1/z`. -/
theorem cosh_carcsech (z : ℂ) : Complex.cosh (carcsech z) = z⁻¹ := by
  rw [carcsech, Complex.cosh_conj, cosh_carccosh, conj_recipC]

end Azurite
