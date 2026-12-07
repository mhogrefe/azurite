/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianInt.Basic
public import Azurite.AzInt.Instances

@[expose] public section

/-!
# Negation, conjugation and the squared absolute value of Gaussian integers

* `neg z = −z = −re − im·i` (the `Neg` instance);
* `conj z = re − im·i`, the complex conjugate;
* `absSquared z = |z|² = re² + im²`, an `AzNat` (the `AbsSquared AzGaussianInt AzNat` instance):
  the norm of `z` in `ℤ[i]`, computed by squaring the magnitudes of the two parts.

Their specifications against Mathlib's `GaussianInt` are in `AzGaussianInt/Equiv/Unary.lean`.
-/

namespace Azurite.AzGaussianInt

/-- Negation: `−(a + bi) = −a − bi`. -/
def neg (z : AzGaussianInt) : AzGaussianInt := ⟨-z.re, -z.im⟩

instance : Neg AzGaussianInt := ⟨neg⟩

@[simp] theorem neg_re (z : AzGaussianInt) : (-z).re = -z.re := rfl

@[simp] theorem neg_im (z : AzGaussianInt) : (-z).im = -z.im := rfl

/-- The complex conjugate: `conj (a + bi) = a − bi`. -/
def conj (z : AzGaussianInt) : AzGaussianInt := ⟨z.re, -z.im⟩

@[simp] theorem conj_re (z : AzGaussianInt) : z.conj.re = z.re := rfl

@[simp] theorem conj_im (z : AzGaussianInt) : z.conj.im = -z.im := rfl

/-- The squared absolute value `|a + bi|² = a² + b²`, the norm in `ℤ[i]`. -/
def absSquared (z : AzGaussianInt) : AzNat :=
  AbsSquared.absSquared z.re + AbsSquared.absSquared z.im

instance : AbsSquared AzGaussianInt AzNat := ⟨absSquared⟩

end Azurite.AzGaussianInt
