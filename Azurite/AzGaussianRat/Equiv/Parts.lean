/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianRat.Parts
public import Azurite.AzGaussianRat.Equiv.Basic
public import Azurite.AzRat.Equiv.Construct
public import Azurite.AzInt.Equiv.Mul

@[expose] public section

/-!
# The parts of a Gaussian rational agree with Mathlib

* `toRat_re`, `toRat_im`: the getters are the parts of the element of `ℚ(i)`;
* `toGaussianRat_ofParts`: `ofParts x y` is `x + yω`;
* `toGaussianRat_setRe`, `toGaussianRat_setIm`: a setter changes one part and keeps the other;
* `re_ofParts`, `im_ofParts`, `ofParts_re_im`, `re_setRe`, `im_setRe`, `re_setIm`,
  `im_setIm`: the getters and setters undo each other;
* `ext_iff_parts`: two Gaussian rationals are equal when their parts are.
-/

namespace Azurite.AzGaussianRat

/-- An `AzRat` is its signed numerator over its denominator. -/
theorem _root_.Azurite.AzRat.toRat_eq_numInt_div (q : AzRat) :
    q.toRat = (q.numInt.toInt : ℚ) / (q.den.toNat : ℚ) := by
  conv_lhs => rw [← Rat.num_div_den q.toRat]
  rfl

theorem toInt_toAzInt (n : AzNat) : n.toAzInt.toInt = n.toNat := rfl

theorem den_toNat_mul_ne_zero (x y : AzRat) : (x.den * y.den) ≠ 0 := by
  intro h
  have h1 := congrArg AzNat.toNat h
  rw [AzNat.toNat_mul, AzNat.toNat_zero] at h1
  have hx : x.den.toNat ≠ 0 := fun h => x.den_nz (AzNat.toNat_injective
    (h.trans AzNat.toNat_zero.symm))
  have hy : y.den.toNat ≠ 0 := fun h => y.den_nz (AzNat.toNat_injective
    (h.trans AzNat.toNat_zero.symm))
  exact Nat.mul_ne_zero hx hy h1

@[simp] theorem toRat_re (z : AzGaussianRat) : z.re.toRat = z.toGaussianRat.re := by
  rw [re, AzRat.toRat_ofAzInts, toInt_toAzInt, toGaussianRat_re, Int.cast_natCast]

@[simp] theorem toRat_im (z : AzGaussianRat) : z.im.toRat = z.toGaussianRat.im := by
  rw [im, AzRat.toRat_ofAzInts, toInt_toAzInt, toGaussianRat_im, Int.cast_natCast]

/-- **`ofParts x y` is `x + yω`.** -/
@[simp] theorem toGaussianRat_ofParts (x y : AzRat) :
    (ofParts x y).toGaussianRat = ⟨x.toRat, y.toRat⟩ := by
  have hx : (x.den.toNat : ℚ) ≠ 0 := by
    exact_mod_cast fun (h : x.den.toNat = 0) =>
      x.den_nz (AzNat.toNat_injective (h.trans AzNat.toNat_zero.symm))
  have hy : (y.den.toNat : ℚ) ≠ 0 := by
    exact_mod_cast fun (h : y.den.toNat = 0) =>
      y.den_nz (AzNat.toNat_injective (h.trans AzNat.toNat_zero.symm))
  rw [ofParts, toGaussianRat_ofNumDen _ _ (den_toNat_mul_ne_zero x y),
    AzRat.toRat_eq_numInt_div x, AzRat.toRat_eq_numInt_div y]
  ext
  · simp only [AzInt.toInt_mul, toInt_toAzInt, AzNat.toNat_mul]
    push_cast
    rw [mul_div_mul_right _ _ hy]
  · simp only [AzInt.toInt_mul, toInt_toAzInt, AzNat.toNat_mul]
    push_cast
    rw [mul_comm (x.den.toNat : ℚ), mul_div_mul_right _ _ hx]

@[simp] theorem re_ofParts (x y : AzRat) : (ofParts x y).re = x :=
  AzRat.toRat_injective (by rw [toRat_re, toGaussianRat_ofParts])

@[simp] theorem im_ofParts (x y : AzRat) : (ofParts x y).im = y :=
  AzRat.toRat_injective (by rw [toRat_im, toGaussianRat_ofParts])

/-- Two Gaussian rationals are equal when their real and imaginary parts are. -/
theorem ext_iff_parts {z w : AzGaussianRat} : z = w ↔ z.re = w.re ∧ z.im = w.im := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    apply toGaussianRat_injective
    ext
    · rw [← toRat_re, ← toRat_re, h1]
    · rw [← toRat_im, ← toRat_im, h2]

@[simp] theorem ofParts_re_im (z : AzGaussianRat) : ofParts z.re z.im = z :=
  ext_iff_parts.mpr ⟨re_ofParts _ _, im_ofParts _ _⟩

@[simp] theorem toGaussianRat_setRe (z : AzGaussianRat) (x : AzRat) :
    (z.setRe x).toGaussianRat = ⟨x.toRat, z.toGaussianRat.im⟩ := by
  rw [setRe, toGaussianRat_ofParts, toRat_im]

@[simp] theorem toGaussianRat_setIm (z : AzGaussianRat) (y : AzRat) :
    (z.setIm y).toGaussianRat = ⟨z.toGaussianRat.re, y.toRat⟩ := by
  rw [setIm, toGaussianRat_ofParts, toRat_re]

@[simp] theorem re_setRe (z : AzGaussianRat) (x : AzRat) : (z.setRe x).re = x := re_ofParts _ _

@[simp] theorem im_setRe (z : AzGaussianRat) (x : AzRat) : (z.setRe x).im = z.im :=
  im_ofParts _ _

@[simp] theorem re_setIm (z : AzGaussianRat) (y : AzRat) : (z.setIm y).re = z.re :=
  re_ofParts _ _

@[simp] theorem im_setIm (z : AzGaussianRat) (y : AzRat) : (z.setIm y).im = y := im_ofParts _ _

@[simp] theorem setRe_re (z : AzGaussianRat) : z.setRe z.re = z := ofParts_re_im z

@[simp] theorem setIm_im (z : AzGaussianRat) : z.setIm z.im = z := ofParts_re_im z

end Azurite.AzGaussianRat
