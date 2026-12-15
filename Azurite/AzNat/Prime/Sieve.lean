/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Basic
public import Azurite.AzNat.Conversion
public import Azurite.Algorithm.PrimeSieve

@[expose] public section

/-!
# Prime enumeration

* `primesBelowNat N`: the primes `< N`, increasing, from the bitpacked sieve of Eratosthenes
  `primesUpTo` (`Algorithm/PrimeSieve.lean`). `AzNat.primesLessThan n`,
  `AzNat.primesLessThanOrEqualTo n` (Malachite's `primes_less_than`,
  `primes_less_than_or_equal_to`).
* `PrimeStream`, `exhaustivePrimes`, `PrimeStream.next`, `PrimeStream.take` (Malachite's
  `primes()`): a stream whose buffer holds the primes of `[lo, hi)`; it is refilled by a sieve up
  to `2hi + 2`.
* `firstOddPrimes k`: the first `k` odd primes (for trial division), by a sieve whose bound is
  doubled until it holds `k` odd primes.

Correctness: `Equiv/Prime/Sieve.lean`.
-/

namespace Azurite.AzNat

/-- The primes `< N`, in increasing order (from the bitpacked sieve `primesUpTo`). -/
def primesBelowNat (N : Nat) : List Nat := if N = 0 then [] else (primesUpTo (N - 1)).toList

/-- **The primes `< n`**, in increasing order (Malachite's `primes_less_than`). -/
def primesLessThan (n : AzNat) : List AzNat := (primesBelowNat n.toNat).map ofNat

/-- **The primes `≤ n`**, in increasing order (Malachite's `primes_less_than_or_equal_to`). -/
def primesLessThanOrEqualTo (n : AzNat) : List AzNat := (primesBelowNat (n.toNat + 1)).map ofNat

/-! ### The stream of primes -/

/-- The stream state: the primes of `[lo, hi)` not yet emitted (`buf`), and `hi`. -/
structure PrimeStream where
  /-- The buffered primes, increasing. -/
  buf : List Nat
  /-- The end of the buffered range. -/
  hi : Nat

/-- The stream `2, 3, 5, …` (Malachite's `primes()`). -/
def exhaustivePrimes : PrimeStream := ⟨[], 1⟩

/-- The next prime and the advanced stream: the buffer's head, or, if it is empty, the first prime
of `[hi, 2hi + 2)` after a sieve up to `2hi + 2` (there is one, by Bertrand's postulate). -/
def PrimeStream.next (s : PrimeStream) : AzNat × PrimeStream :=
  match s.buf with
  | p :: rest => (ofNat p, ⟨rest, s.hi⟩)
  | [] =>
    let hi' := 2 * s.hi + 2
    match (primesBelowNat hi').filter (fun p => decide (s.hi ≤ p)) with
    | p :: rest => (ofNat p, ⟨rest, hi'⟩)
    | [] => (0, ⟨[], hi'⟩)

instance : Std.Stream PrimeStream AzNat where
  next? s := some s.next

/-- The first `k` outputs. -/
def PrimeStream.take : Nat → PrimeStream → List AzNat
  | 0, _ => []
  | k + 1, s => s.next.1 :: PrimeStream.take k s.next.2

/-! ### The first `k` odd primes -/

/-- The odd primes `< B`, increasing. -/
def oddPrimesBelow (B : Nat) : List Nat := (primesBelowNat B).filter fun p => p != 2

/-- Double `B` until there are `k` odd primes below it (at most `fuel` times). -/
def firstOddPrimes.go (k : Nat) : Nat → Nat → List Nat
  | 0, B => (oddPrimesBelow B).take k
  | fuel + 1, B =>
    let l := oddPrimesBelow B
    if k ≤ l.length then l.take k else firstOddPrimes.go k fuel (2 * B)

/-- **The first `k` odd primes**, increasing. -/
def firstOddPrimes (k : Nat) : List Nat := firstOddPrimes.go k (k + 1) 64

end Azurite.AzNat
