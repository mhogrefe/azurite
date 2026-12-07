/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianInt.Arith
public import Azurite.AzGaussianInt.Equiv.Unary

@[expose] public section

/-!
# Addition, subtraction and multiplication agree with Mathlib

`toGaussianInt` maps `+`, `−`, `*` and the natural and integer casts of `AzGaussianInt` to those
of Mathlib's `GaussianInt`; for `*` this is the correctness of the three-multiplication
formula.
-/

namespace Azurite.AzGaussianInt

@[simp] theorem toGaussianInt_add (z w : AzGaussianInt) :
    (z + w).toGaussianInt = z.toGaussianInt + w.toGaussianInt := by
  ext <;> simp [AzInt.toInt_add]

@[simp] theorem toGaussianInt_sub (z w : AzGaussianInt) :
    (z - w).toGaussianInt = z.toGaussianInt - w.toGaussianInt := by
  ext <;> simp [AzInt.toInt_sub]

@[simp] theorem toGaussianInt_mul (z w : AzGaussianInt) :
    (z * w).toGaussianInt = z.toGaussianInt * w.toGaussianInt := by
  ext
  · rw [toGaussianInt_re, mul_re]
    simp [AzInt.toInt_sub, AzInt.toInt_add, AzInt.toInt_mul]
    ring
  · rw [toGaussianInt_im, mul_im]
    simp [AzInt.toInt_sub, AzInt.toInt_add, AzInt.toInt_mul]
    ring

@[simp] theorem toGaussianInt_natCast (n : ℕ) : (n : AzGaussianInt).toGaussianInt = n := by
  ext <;> simp

@[simp] theorem toGaussianInt_intCast (n : ℤ) : (n : AzGaussianInt).toGaussianInt = n := by
  ext <;> simp

/-- **`|z|² = z · conj z`.** -/
theorem mul_conj (z : AzGaussianInt) : z * z.conj = ((absSquared z).toNat : AzGaussianInt) :=
  toGaussianInt_injective (by
    rw [toGaussianInt_mul, toGaussianInt_conj, toGaussianInt_natCast, ← Zsqrtd.norm_eq_mul_conj,
      ← toNat_absSquared_cast, Int.cast_natCast])

end Azurite.AzGaussianInt
