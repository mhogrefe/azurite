/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzGaussianRat.Arith
public import Azurite.AzGaussianInt.Pow
public import Azurite.AzNat.Pow

@[expose] public section

/-!
# Powers of Gaussian rationals

For `z = n/d`:

* `pow z k = nᵏ/dᵏ` for `k : ℕ`: the numerator by `AzGaussianInt.pow` and the denominator by
  `AzNat.pow` (both sliding-window exponentiation), then **one** reduction by `ofNumDen`. (Raising
  a reduced fraction to a power can leave a common factor, as `((1 + i)/2)² = 2i/4 = i/2`, so the
  reduction is needed, but once rather than at every multiplication.)
* `powNeg z k = z⁻ᵏ = (conj n)ᵏ·dᵏ/(|n|²)ᵏ`, again with one reduction; `0⁻ᵏ = 0` for `k > 0`, as
  in Mathlib.
* `zpow z k` for `k : ℤ`, by the sign of `k`.

They are the `npow` and `zpow` of the `Field` instance (`AzGaussianRat/Instances.lean`), so
`z ^ (k : ℕ)` and `z ^ (k : ℤ)` run them. The specifications are in
`AzGaussianRat/Equiv/Pow.lean`.
-/

namespace Azurite.AzGaussianRat

/-- `zᵏ = nᵏ/dᵏ`, reduced once. -/
def pow (z : AzGaussianRat) (k : ℕ) : AzGaussianRat := ofNumDen (z.num.pow k) (z.den.pow k)

/-- `z⁻ᵏ = (conj n)ᵏ·dᵏ/(|n|²)ᵏ`, reduced once (`0` for `z = 0` and `k > 0`). -/
def powNeg (z : AzGaussianRat) (k : ℕ) : AzGaussianRat :=
  ofNumDen (scaleNum (z.num.conj.pow k) (z.den.pow k)) ((AbsSquared.absSquared z.num).pow k)

/-- `zᵏ` for an integer exponent: `pow` for `k ≥ 0`, `powNeg` for `k < 0`. -/
def zpow (z : AzGaussianRat) : ℤ → AzGaussianRat
  | .ofNat k => pow z k
  | .negSucc k => powNeg z (k + 1)

end Azurite.AzGaussianRat
