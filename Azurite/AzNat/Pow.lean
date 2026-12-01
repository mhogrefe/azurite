/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Algorithm.SlidingWindowPow
public import Azurite.AzNat.Instances
public import Azurite.AzNat.ToStringBase

@[expose] public section

/-!
# Exponentiation for AzNat

Computable exponentiation `a ^ n` for multi-limb naturals, in `O(log n)` `AzNat`
multiplications. Two named variants are provided so they can be benchmarked against each other:

- `AzNat.pow` — **sliding-window** exponentiation (`Azurite.slidingWindowPow`). This is also the
  `npow` of the `CommSemiring` instance (`Instances.lean`), so `a.pow n = a ^ n` definitionally
  and `(a : AzNat) ^ n` runs the sliding-window algorithm.
- `AzNat.powBinary` — **right-to-left binary** exponentiation (`Azurite.fastPow`), the older
  algorithm, kept as a benchmarking baseline.

Both route their squarings through AzNat's dedicated three-way `square` (schoolbook / Karatsuba /
Toom-Cook 3) via the `instSquareAzNat` instance (`Instances.lean`), so a squaring costs a single
subquadratic squaring rather than a general multiplication.

## Main definitions

- `Azurite.AzNat.pow a n`, `Azurite.AzNat.powBinary a n`.

The `ℕ`-equivalence proofs live in `Azurite.AzNat.Equiv.Pow` (`toNat_pow`, `toNat_powBinary`,
`pow_eq_powBinary`, `ofNat_pow`, `ofNat_powBinary`).
-/

namespace Azurite.AzNat

/-- Exponentiation for `AzNat` via **sliding-window** exponentiation, in `O(log n)`
multiplications (with a small precomputed table of odd powers). Definitionally equal to
`a ^ n`, since it is the `CommSemiring`'s `npow`. -/
def pow (a : AzNat) (n : ℕ) : AzNat :=
  Azurite.slidingWindowPow a n

/-- Exponentiation for `AzNat` via **right-to-left binary** exponentiation (exponentiation by
squaring) — the older algorithm, kept for benchmarking against `pow`. -/
def powBinary (a : AzNat) (n : ℕ) : AzNat :=
  Azurite.fastPow a n

end Azurite.AzNat
