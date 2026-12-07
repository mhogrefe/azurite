/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianInt.Basic
public import Azurite.AzNat.Gcd

@[expose] public section

/-!
# `AzGaussianRat`: computable Gaussian rationals

A Gaussian rational `(a + bi)/d`, an element of `ℚ(i)`, stored over a common denominator: a
Gaussian-integer numerator `num = a + bi` and an `AzNat` denominator `d`, with

* `d ≠ 0` (`den_nz`), and
* `gcd(|a|, |b|, d) = 1` (`reduced`): no common factor can be cancelled,

so that every Gaussian rational has exactly one representation and equality is structural.
The Gaussian integers are the values with `d = 1`.

The constants and the normalizing constructor `ofNumDen` are in `AzGaussianRat/Construct.lean`, and
the bridge to Mathlib's `ℚ(i)` (`QuadraticAlgebra ℚ (-1) 0`) in `AzGaussianRat/Equiv/Basic.lean`.
-/

namespace Azurite

/-- A computable Gaussian rational `(a + bi)/d` over a common denominator, in lowest terms. -/
structure AzGaussianRat where
  /-- The numerator `a + bi`. -/
  num : AzGaussianInt
  /-- The denominator `d`. -/
  den : AzNat
  /-- The denominator is nonzero. -/
  den_nz : den ≠ 0
  /-- `gcd(|a|, |b|, d) = 1`: the fraction is reduced. -/
  reduced : AzNat.coprime (AzNat.gcd num.re.abs num.im.abs) den = true
  deriving DecidableEq

/-- Malachite's `Named`. -/
instance : Named AzGaussianRat := ⟨"AzGaussianRat"⟩

namespace AzGaussianRat

/-- Two `AzGaussianRat`s are equal when their numerators and denominators agree (the remaining
fields are propositions). -/
@[ext] theorem ext {z w : AzGaussianRat} (hn : z.num = w.num) (hd : z.den = w.den) : z = w := by
  cases z; cases w
  cases hn; cases hd
  rfl

end AzGaussianRat

end Azurite
