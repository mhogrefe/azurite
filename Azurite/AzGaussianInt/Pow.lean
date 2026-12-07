/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianInt.Equiv.Arith
public import Azurite.Algorithm.SlidingWindowPow

@[expose] public section

/-!
# Squaring and exponentiation of Gaussian integers

* `square z = (a + b)(a − b) + 2ab·i` for `z = a + bi`: two `AzInt` multiplications, against
  three for a general product. It is the `Square` instance, so the generic powering algorithms
  use it.
* `pow z n = zⁿ`, by left-to-right sliding-window exponentiation (`slidingWindowPow`):
  `O(log n)` squarings and multiplications. It is the `npow` of the `CommRing` instance in
  `AzGaussianInt/Instances.lean`, so `z ^ n` runs it.

`toGaussianInt_square` and `toGaussianInt_pow` are in `AzGaussianInt/Equiv/Pow.lean`.
-/

namespace Azurite.AzGaussianInt

/-- The square `(a + bi)² = (a + b)(a − b) + 2ab·i`, with two multiplications. -/
def square (z : AzGaussianInt) : AzGaussianInt :=
  let p := z.re * z.im
  ⟨(z.re + z.im) * (z.re - z.im), p + p⟩

theorem square_re (z : AzGaussianInt) : (square z).re = (z.re + z.im) * (z.re - z.im) := rfl

theorem square_im (z : AzGaussianInt) : (square z).im = z.re * z.im + z.re * z.im := rfl

theorem toGaussianInt_square (z : AzGaussianInt) :
    (square z).toGaussianInt = z.toGaussianInt * z.toGaussianInt := by
  ext
  · rw [toGaussianInt_re, square_re]
    simp [AzInt.toInt_sub, AzInt.toInt_add, AzInt.toInt_mul]
    ring
  · rw [toGaussianInt_im, square_im]
    simp [AzInt.toInt_add, AzInt.toInt_mul]
    ring

/-- Squaring with two multiplications. -/
instance instSquare : Square AzGaussianInt where
  square := square
  square_eq z := toGaussianInt_injective (by rw [toGaussianInt_square, toGaussianInt_mul])

/-- The power `zⁿ`, by sliding-window exponentiation. -/
def pow (z : AzGaussianInt) (n : ℕ) : AzGaussianInt := slidingWindowPow z n

end Azurite.AzGaussianInt
