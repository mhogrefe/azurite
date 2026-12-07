/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianRat.Unary
public import Azurite.AzGaussianRat.Equiv.Basic
public import Azurite.AzGaussianInt.Equiv.Unary
public import Azurite.AzRat.Equiv.Construct
public import Mathlib.Algebra.QuadraticAlgebra.Basic

@[expose] public section

/-!
# Negation, conjugation and the squared absolute value agree with Mathlib

* `toGaussianRat_neg`: negation is negation in `ℚ(i)`;
* `toGaussianRat_conj`: conjugation is Mathlib's `star` (for `ω² = −1`, `star (x + yω) = x − yω`);
* `toRat_absSquared`: `|z|²` is Mathlib's `QuadraticAlgebra.norm`, `x² + y²`;
* `neg_neg`, `conj_conj`, `conj_neg`, `absSquared_neg`, `absSquared_conj`,
  `absSquared_eq_zero_iff`.
-/

namespace Azurite.AzGaussianRat

@[simp] theorem toGaussianRat_neg (z : AzGaussianRat) : (-z).toGaussianRat = -z.toGaussianRat := by
  ext <;> simp [AzInt.toInt_neg, neg_div]

@[simp] theorem toGaussianRat_conj (z : AzGaussianRat) :
    z.conj.toGaussianRat = star z.toGaussianRat := by
  ext <;> simp [AzInt.toInt_neg, neg_div]

/-- **`|z|²` is the norm `x² + y²` of `z = x + yω` in `ℚ(i)`.** -/
theorem toRat_absSquared (z : AzGaussianRat) :
    (absSquared z).toRat = QuadraticAlgebra.norm z.toGaussianRat := by
  have hd : (z.den.toNat : ℚ) ≠ 0 := by exact_mod_cast z.den_toNat_ne_zero
  have hn : ((AbsSquared.absSquared z.num).toNat : ℚ)
      = (z.num.re.toInt : ℚ) * z.num.re.toInt + (z.num.im.toInt : ℚ) * z.num.im.toInt := by
    have h := AzGaussianInt.toNat_absSquared_cast z.num
    rw [Zsqrtd.norm_def] at h
    have h' : ((AbsSquared.absSquared z.num).toNat : ℤ)
        = z.num.re.toInt * z.num.re.toInt + z.num.im.toInt * z.num.im.toInt := by
      rw [show AbsSquared.absSquared z.num = AzGaussianInt.absSquared z.num from rfl, h]
      simp only [AzGaussianInt.toGaussianInt_re, AzGaussianInt.toGaussianInt_im]
      ring
    exact_mod_cast h'
  rw [absSquared, AzRat.toRat_ofAzNats, hn, AzNat.toNat_absSquared, QuadraticAlgebra.norm_def,
    toGaussianRat_re, toGaussianRat_im]
  push_cast
  field_simp
  ring

theorem toRat_absSquared' (z : AzGaussianRat) :
    (AbsSquared.absSquared z).toRat = QuadraticAlgebra.norm z.toGaussianRat :=
  toRat_absSquared z

theorem neg_neg (z : AzGaussianRat) : - -z = z :=
  toGaussianRat_injective (by simp)

theorem conj_conj (z : AzGaussianRat) : z.conj.conj = z :=
  toGaussianRat_injective (by simp)

theorem conj_neg (z : AzGaussianRat) : (-z).conj = -z.conj :=
  toGaussianRat_injective (by ext <;> simp)

theorem absSquared_neg (z : AzGaussianRat) : absSquared (-z) = absSquared z :=
  AzRat.toRat_injective (by
    rw [toRat_absSquared, toRat_absSquared, toGaussianRat_neg, QuadraticAlgebra.norm_def,
      QuadraticAlgebra.norm_def]
    simp)

theorem absSquared_conj (z : AzGaussianRat) : absSquared z.conj = absSquared z :=
  AzRat.toRat_injective (by
    rw [toRat_absSquared, toRat_absSquared, toGaussianRat_conj, QuadraticAlgebra.norm_def,
      QuadraticAlgebra.norm_def]
    simp)

theorem absSquared_eq_zero_iff (z : AzGaussianRat) : absSquared z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h1 := congrArg AzRat.toRat h
    rw [toRat_absSquared, QuadraticAlgebra.norm_def] at h1
    have h0 : AzRat.toRat 0 = 0 := rfl
    rw [h0] at h1
    apply toGaussianRat_injective
    rw [toGaussianRat_zero]
    set x := z.toGaussianRat.re
    set y := z.toGaussianRat.im
    have hsum : x * x + y * y = 0 := by linarith
    have hre : x = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y]
    have him : y = 0 := by nlinarith [mul_self_nonneg x, mul_self_nonneg y]
    ext
    · exact hre
    · exact him
  · rintro rfl
    apply AzRat.toRat_injective
    rw [toRat_absSquared, toGaussianRat_zero, QuadraticAlgebra.norm_def]
    simp

end Azurite.AzGaussianRat
