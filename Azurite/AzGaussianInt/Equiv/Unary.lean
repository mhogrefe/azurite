/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianInt.Unary
public import Azurite.AzGaussianInt.Equiv.Basic

@[expose] public section

/-!
# Negation, conjugation and the squared absolute value agree with Mathlib

* `toGaussianInt_neg`: negation is negation in `GaussianInt`;
* `toGaussianInt_conj`: conjugation is Mathlib's `star`;
* `toNat_absSquared`: `|z|²` is the norm `Zsqrtd.norm` (as a natural number, `natAbs` of it);
  `toNat_absSquared_cast` states it in `ℤ`, and `toNat_absSquared_eq_normSq` as Mathlib's
  `Complex.normSq` of the complex number `z`;
* `neg_neg`, `conj_conj`, `conj_neg`, `absSquared_neg`, `absSquared_conj`, and
  `absSquared_eq_zero_iff`.
-/

namespace Azurite.AzGaussianInt

@[simp] theorem toGaussianInt_neg (z : AzGaussianInt) : (-z).toGaussianInt = -z.toGaussianInt := by
  ext <;> simp [AzInt.toInt_neg]

@[simp] theorem toGaussianInt_conj (z : AzGaussianInt) :
    z.conj.toGaussianInt = star z.toGaussianInt := by
  ext <;> simp [AzInt.toInt_neg]

theorem neg_neg (z : AzGaussianInt) : - -z = z :=
  toGaussianInt_injective (by simp)

theorem conj_conj (z : AzGaussianInt) : z.conj.conj = z :=
  toGaussianInt_injective (by simp)

theorem conj_neg (z : AzGaussianInt) : (-z).conj = -z.conj :=
  toGaussianInt_injective (by ext <;> simp)

/-- **`|z|²` as an integer is the norm of `z` in `ℤ[i]`.** -/
theorem toNat_absSquared_cast (z : AzGaussianInt) :
    ((absSquared z).toNat : ℤ) = Zsqrtd.norm z.toGaussianInt := by
  unfold absSquared
  rw [AzNat.toNat_add, Nat.cast_add, AzInt.toNat_absSquared_cast,
    AzInt.toNat_absSquared_cast, Zsqrtd.norm_def]
  simp only [toGaussianInt_re, toGaussianInt_im]
  ring

/-- **`|z|²` is the norm of `z` in `ℤ[i]`**, as a natural number. -/
theorem toNat_absSquared (z : AzGaussianInt) :
    (absSquared z).toNat = (Zsqrtd.norm z.toGaussianInt).natAbs := by
  rw [← Int.natAbs_natCast (absSquared z).toNat, toNat_absSquared_cast]

theorem toNat_absSquared' (z : AzGaussianInt) :
    (AbsSquared.absSquared z).toNat = (Zsqrtd.norm z.toGaussianInt).natAbs :=
  toNat_absSquared z

/-- **`|z|²` is the squared modulus of the complex number `z`.** -/
theorem toNat_absSquared_eq_normSq (z : AzGaussianInt) :
    ((absSquared z).toNat : ℝ) = Complex.normSq (z.toGaussianInt : ℂ) := by
  rw [← GaussianInt.intCast_real_norm, ← toNat_absSquared_cast]
  push_cast
  rfl

theorem absSquared_neg (z : AzGaussianInt) : absSquared (-z) = absSquared z := by
  apply AzNat.toNat_injective
  rw [toNat_absSquared, toNat_absSquared, toGaussianInt_neg, Zsqrtd.norm_neg]

theorem absSquared_conj (z : AzGaussianInt) : absSquared z.conj = absSquared z := by
  apply AzNat.toNat_injective
  rw [toNat_absSquared, toNat_absSquared, toGaussianInt_conj, Zsqrtd.norm_conj]

theorem absSquared_eq_zero_iff (z : AzGaussianInt) : absSquared z = 0 ↔ z = 0 := by
  rw [← toGaussianInt_inj, toGaussianInt_zero, ← GaussianInt.norm_eq_zero,
    ← toNat_absSquared_cast, Nat.cast_eq_zero, ← AzNat.toNat_zero]
  exact ⟨fun h => by rw [h], fun h => AzNat.toNat_injective h⟩

end Azurite.AzGaussianInt
