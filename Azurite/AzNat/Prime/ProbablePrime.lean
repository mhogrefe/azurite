/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Prime.LucasProbablePrime
public import Azurite.AzNat.Prime.IsPrime
public import Azurite.AzNat.Prime.Sieve

@[expose] public section

/-!
# Baillie–PSW probable primes, and the next (probable) prime

`AzNat.isProbablePrime` is Malachite's `is_probable_prime`:

* `n < 2^64`: `isPrime n`.
* `2^64 ≤ n < 2^128`:
  * below the Sorenson–Webster bound `3317044064679887385961981`, `isPrime n` (Malachite decides
    these by trial division and strong probable prime tests to the bases `2, 3, …, 41`, which
    are exact there by Sorenson and Webster);
  * above it, `false` for even `n` or `n` divisible by an odd prime `≤ 137`, and, from
    `357913941 · 2^64` on, by an odd prime `≤ 313`; otherwise a strong probable prime test to base
    `2` and the Lucas test with Selfridge's parameters.
* `n ≥ 2^128`, with `b` significant bits: `n` odd, not divisible by any of the first `b + 63` odd
  primes, not a square, a strong probable prime to base `2` and a Lucas probable prime.

`nextProbablePrime n` and `nextPrime n` (Malachite's `next_probable_prime`, `next_prime`): the
least probable prime, resp. prime, `> n`, by search (Bertrand's postulate bounds it).
Correctness: `Equiv/Prime/ProbablePrime.lean`.
-/

namespace Azurite.AzNat

/-- The Sorenson–Webster bound: an odd `n` below it that is a strong probable prime to the bases
`2, 3, 5, …, 41` is prime. -/
def sorensonWebsterBound : AzNat := ofNat 3317044064679887385961981

/-- Malachite's `LL_SMALL_LIMIT_HIGH · 2^64`. -/
def llSmallLimit : AzNat := ofNat (357913941 * 2 ^ 64)

/-- Does an odd prime from the list divide `n`? -/
def anyDivides (n : AzNat) (ps : List Nat) : Bool := ps.any fun p => (n % ofNat p).limbs.size == 0

/-- The odd primes `≤ 137`. -/
def oddPrimesTo137 : List Nat := (oddPrimesBelow 138)

/-- The odd primes from `139` to `313`. -/
def oddPrimes139To313 : List Nat := (oddPrimesBelow 314).filter fun p => 139 ≤ p

/-- The base-`2` strong probable prime test and the Lucas test. -/
def bpswCore (n : AzNat) : Bool := isStrongProbablePrime n 2 && isLucasProbablePrime n

/-- **Baillie–PSW probable primality** (Malachite's `is_probable_prime`). -/
def isProbablePrime (n : AzNat) : Bool :=
  if n.size ≤ 64 then isPrime n
  else if n.size ≤ 128 then
    if n < sorensonWebsterBound then isPrime n
    else if n.testBit 0 = false || anyDivides n oddPrimesTo137 then false
    else if n < llSmallLimit then bpswCore n
    else if anyDivides n oddPrimes139To313 then false
    else bpswCore n
  else
    n.testBit 0 && !anyDivides n (firstOddPrimes (n.size + 63)) && !isSquare n && bpswCore n

/-- Search `m, m + 1, …` for the first `m` with `test m` (at most `fuel` steps). -/
def searchFrom (test : AzNat → Bool) : Nat → AzNat → AzNat
  | 0, m => m
  | fuel + 1, m => if test m then m else searchFrom test fuel (m + 1)

/-- **The least probable prime `> n`** (Malachite's `next_probable_prime`). -/
def nextProbablePrime (n : AzNat) : AzNat :=
  searchFrom isProbablePrime ((1 : Nat) <<< (n.size + 1) + 2) (n + 1)

/-- **The least prime `> n`** (Malachite's `next_prime`): probable primes are confirmed by
`isPrime`. -/
def nextPrime (n : AzNat) : AzNat :=
  searchFrom (fun m => isProbablePrime m && isPrime m) ((1 : Nat) <<< (n.size + 1) + 2) (n + 1)

end Azurite.AzNat
