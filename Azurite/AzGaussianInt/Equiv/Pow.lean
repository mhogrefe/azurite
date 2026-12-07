/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianInt.Pow

@[expose] public section

/-!
# Exponentiation agrees with Mathlib

`toGaussianInt_pow : (pow z n).toGaussianInt = z.toGaussianInt ^ n`, by transporting the
sliding-window algorithm along the multiplicative map `toGaussianInt`
(`map_slidingWindowPow`).
-/

namespace Azurite.AzGaussianInt

theorem toGaussianInt_pow (z : AzGaussianInt) (n : ℕ) :
    (pow z n).toGaussianInt = z.toGaussianInt ^ n :=
  map_slidingWindowPow toGaussianInt toGaussianInt_one toGaussianInt_mul z n

theorem pow_zero' (z : AzGaussianInt) : pow z 0 = 1 :=
  toGaussianInt_injective (by rw [toGaussianInt_pow, pow_zero, toGaussianInt_one])

theorem pow_succ' (z : AzGaussianInt) (n : ℕ) : pow z (n + 1) = pow z n * z :=
  toGaussianInt_injective (by
    rw [toGaussianInt_pow, toGaussianInt_mul, toGaussianInt_pow, pow_succ])

end Azurite.AzGaussianInt
