/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianInt.Unary

@[expose] public section

/-!
# Addition, subtraction and multiplication of Gaussian integers

* `add z w = (a + c) + (b + d)i` and `sub z w = (a − c) + (b − d)i`, componentwise;
* `mul z w = (ac − bd) + (ad + bc)i`, with three `AzInt` multiplications instead of four
  (Gauss's trick, the Karatsuba idea for complex numbers): with `k₁ = c(a + b)`,
  `k₂ = a(d − c)` and `k₃ = b(c + d)`, the product is `(k₁ − k₃) + (k₁ + k₂)i`. It trades one
  multiplication for three additions and subtractions, a gain once the parts are large.

for `z = a + bi`, `w = c + di`. The `Add`, `Sub` and `Mul` instances use them, and the natural
and integer casts embed through `AzInt`. Their specifications against Mathlib's `GaussianInt`
are in `AzGaussianInt/Equiv/Arith.lean`, and the `CommRing` structure is in
`AzGaussianInt/Instances.lean`.
-/

namespace Azurite.AzGaussianInt

/-- Addition: `(a + bi) + (c + di) = (a + c) + (b + d)i`. -/
def add (z w : AzGaussianInt) : AzGaussianInt := ⟨z.re + w.re, z.im + w.im⟩

instance : Add AzGaussianInt := ⟨add⟩

@[simp] theorem add_re (z w : AzGaussianInt) : (z + w).re = z.re + w.re := rfl

@[simp] theorem add_im (z w : AzGaussianInt) : (z + w).im = z.im + w.im := rfl

/-- Subtraction: `(a + bi) − (c + di) = (a − c) + (b − d)i`. -/
def sub (z w : AzGaussianInt) : AzGaussianInt := ⟨z.re - w.re, z.im - w.im⟩

instance : Sub AzGaussianInt := ⟨sub⟩

@[simp] theorem sub_re (z w : AzGaussianInt) : (z - w).re = z.re - w.re := rfl

@[simp] theorem sub_im (z w : AzGaussianInt) : (z - w).im = z.im - w.im := rfl

/-- Multiplication: `(a + bi)(c + di) = (ac − bd) + (ad + bc)i`, by three multiplications:
`k₁ = c(a + b)`, `k₂ = a(d − c)`, `k₃ = b(c + d)`, and the product is `(k₁ − k₃) + (k₁ + k₂)i`. -/
def mul (z w : AzGaussianInt) : AzGaussianInt :=
  let k₁ := w.re * (z.re + z.im)
  let k₂ := z.re * (w.im - w.re)
  let k₃ := z.im * (w.re + w.im)
  ⟨k₁ - k₃, k₁ + k₂⟩

instance : Mul AzGaussianInt := ⟨mul⟩

theorem mul_re (z w : AzGaussianInt) :
    (z * w).re = w.re * (z.re + z.im) - z.im * (w.re + w.im) := rfl

theorem mul_im (z w : AzGaussianInt) :
    (z * w).im = w.re * (z.re + z.im) + z.re * (w.im - w.re) := rfl

/-- The natural number `n` as a Gaussian integer. -/
instance : NatCast AzGaussianInt := ⟨fun n => ⟨(n : AzInt), 0⟩⟩

/-- The integer `n` as a Gaussian integer. -/
instance : IntCast AzGaussianInt := ⟨fun n => ⟨(n : AzInt), 0⟩⟩

@[simp] theorem natCast_re (n : ℕ) : (n : AzGaussianInt).re = (n : AzInt) := rfl

@[simp] theorem natCast_im (n : ℕ) : (n : AzGaussianInt).im = 0 := rfl

@[simp] theorem intCast_re (n : ℤ) : (n : AzGaussianInt).re = (n : AzInt) := rfl

@[simp] theorem intCast_im (n : ℤ) : (n : AzGaussianInt).im = 0 := rfl

end Azurite.AzGaussianInt
