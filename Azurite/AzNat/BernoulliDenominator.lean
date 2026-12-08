/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Prime.IsPrime

@[expose] public section

namespace Azurite.AzNat

/-!
The denominator of the Bernoulli number `B_n` in lowest terms (Malachite's
`bernoulli_number_denominator`).  By the von Staudt–Clausen theorem it is, for even `n`, the
product of the primes `p` with `(p − 1) ∣ n` (all of them are at most `n + 1`); `B_1 = −1/2` has
denominator `2` and `B_n = 0` for odd `n ≥ 3` has denominator `1`.

The loop runs over `p < n + 2`, tests the cheap condition `(p − 1) ∣ n` first and the
primality of `p` (`isPrime`) only for the divisors, and multiplies the primes found into an
`AzNat`.  `Equiv/BernoulliDenominator.lean` proves the result equals `(bernoulli n).den`, from
Mathlib's `Bernoulli.vonStaudt_clausen`.
-/

/-- One factor of the product: `p` if `(p − 1) ∣ n` (with `p ≥ 2`) and `p` is prime, else `1`. -/
def bernoulliDenFactor (n p : Nat) : Bool :=
  decide (2 ≤ p) && decide (n % (p - 1) = 0) && isPrime (ofNat p)

/-- The loop: multiply `acc` by `p` for each `p ∈ [p, p + fuel)` that passes
`bernoulliDenFactor n`. -/
def bernoulliDenLoop (n : Nat) : Nat → Nat → AzNat → AzNat
  | 0, _, acc => acc
  | fuel + 1, p, acc =>
    bernoulliDenLoop n fuel (p + 1) (if bernoulliDenFactor n p then acc * ofNat p else acc)

/-- **The denominator of the Bernoulli number `B_n`** in lowest terms: for even `n`, the
product of the primes `p` with `(p − 1) ∣ n` (von Staudt–Clausen); `2` for `n = 1`, `1` for odd
`n ≥ 3`. -/
def bernoulliNumberDenominator (n : Nat) : AzNat :=
  if n % 2 = 1 then (if n = 1 then ofNat 2 else ofNat 1)
  else bernoulliDenLoop n (n + 2) 0 (ofNat 1)

end Azurite.AzNat
