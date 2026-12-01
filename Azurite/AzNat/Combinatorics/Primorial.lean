/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Algorithm.PrimeSieve
public import Azurite.AzNat.SumProduct
public import Azurite.AzNat.Conversion
public import Azurite.AzNat.ToStringBase
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
## Primorials

`primorial n = n# = ∏_{p ≤ n prime} p` and `productOfFirstNPrimes n = p₁ p₂ ⋯ pₙ`, both as
balanced product trees (`product`) over the primes from the sieve.

For the first `n` primes the sieve needs a bound on `pₙ`.  `firstPrimes n` sieves up to
`n (⌊log₂ n⌋ + 2)` — already enough for every `n` in practice, since
`pₙ < n (ln n + ln ln n)` — and doubles the bound while fewer than `n` primes are found; `n + 1`
doublings from a bound of at least `2` reach `2^(n+1)`, below which Bertrand's postulate
guarantees at least `n + 1` primes, so the loop always ends with enough primes
(`firstPrimes_spec`, proven with Mathlib's `Nat.exists_prime_lt_and_le_two_mul`).  The result is
the array of the first `n` primes, `(firstPrimes n)[i] = Nat.nth Nat.Prime i`.
-/

namespace Azurite.AzNat

/-- **Primorial** `n# = ∏_{p ≤ n prime} p`. -/
def primorial (n : Nat) : AzNat := product ((primesUpTo n).toList.map ofNat)

/-- Sieve up to `B`, doubling `B` while fewer than `n` primes are found (`fuel` doublings). -/
def firstPrimes.go (n : Nat) : Nat → Nat → Array Nat
  | 0, B => primesUpTo B
  | fuel + 1, B =>
    let ps := primesUpTo B
    if n ≤ ps.size then ps else firstPrimes.go n fuel (2 * B)

/-- **The first `n` primes**, `#[2, 3, 5, …]`. -/
def firstPrimes (n : Nat) : Array Nat :=
  (firstPrimes.go n (n + 1) (max 2 (n * (Nat.log 2 n + 2)))).extract 0 n

/-- **The product of the first `n` primes** `p₁ p₂ ⋯ pₙ`. -/
def productOfFirstNPrimes (n : Nat) : AzNat := product ((firstPrimes n).toList.map ofNat)

end Azurite.AzNat

/-! ### Tests -/
