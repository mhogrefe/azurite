/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

import Azurite.AzNat.Conversion
import Azurite.AzNat.Div
import Azurite.AzNat.FactorWord
import Azurite.AzNat.IsPrimeWord
import Azurite.AzNat.MillerRabin
import Azurite.AzNat.PollardRho
import Azurite.AzNat.QuadraticSieve
import Azurite.AzNat.Size
import Azurite.AzNat.Sub
import Azurite.AzZMod.Instances
import Mathlib.Data.List.Dedup

/-!
# Primality of a number of up to 128 bits by the factorization of `n − 1`

Lucas's test: `n` is prime if some `a` has `a^(n−1) ≡ 1` and `a^((n−1)/q) ≢ 1 (mod n)` for
every prime `q` dividing `n − 1`.  For `n < 2^63` the factorization of `n − 1` is at hand
(`Word.factorWord`), so primes of 33 to 63 bits are proven in a few modular powers instead
of by the general tests.  From 64 to 128 bits `n − 1` is factored by the unverified searches
(`lucasFactors`: small primes, a short run of Pollard's rho method, the quadratic sieve,
which takes a few milliseconds at this size), and the witness is looked for by the check
itself.  (`isPrime` uses this up to `lucasBits` bits.)

* `lucasHint n` (machine words, not verified): the prime factors of `n − 1` with
  multiplicity and a witness `a`, found by trying small primes.
* `lucasCheck n a l` (on `AzZMod n`, the arithmetic that is proven): `l` multiplies to
  `n − 1`, and `a` passes the conditions for every `q` in `l`.
* `lucasFactors m` (not verified): the prime factors of an `m` of more than one word.
* `lucasCertified fuel n`: the check, with every `q` of `l` certified in turn — by
  `isPrimeWord` up to 32 bits, by this test above.  `true` proves that `n` is prime
  (`lucasCertified_prime`, `Azurite/AzNat/Equiv/IsPrimeLucas.lean`); `false` says nothing.
-/

namespace Azurite.AzNat

/-- The product of a list. -/
def listProd (l : List AzNat) : AzNat := l.foldl (· * ·) 1

/-- **A proposal for Lucas's test** for an odd `n` with `4 < n < 2^63`: a witness `a` and the
prime factors of `n − 1` with multiplicity.  Not verified: `lucasCheck` checks it. -/
def lucasHint (n : UInt64) : Option (UInt64 × List UInt64) := Id.run do
  if n ≥ 9223372036854775808 || n < 5 || n % 2 = 0 then return none
  match Word.factorWord ((n - 1) / 2) with
  | none => return none
  | some l =>
    let fs := 2 :: l
    let qs := fs.eraseDups
    let ninv := montNegInv n
    let one := Word.montOne n
    let r2 := Word.montR2 n
    for a in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71] do
      let am := Word.mulMont n ninv a r2
      if qs.all fun q => Word.powMont n ninv one am ((n - 1) / q) != one then
        return some (a, fs)
    return none

/-- **The conditions of Lucas's test**: `l` has product `n − 1`, `a^(n−1) = 1` in `ℤ/n`, and
`a^((n−1)/q) ≠ 1` for every `q` of `l`. -/
def lucasCheck (n : AzNat) [NeZero n.toNat] (a : AzNat) (l : List AzNat) : Bool :=
  let x := AzZMod.ofAzNat n a
  decide (listProd l = n - 1) && decide (x.powAzNat (n - 1) = 1)
    && l.dedup.all fun q => decide (x.powAzNat ((n - 1) / q) ≠ 1)

/-- Divide `c` by the prime `p` as often as it goes (at most `fuel` times), adding `p` to the
list each time. -/
def lucasStrip (p : UInt64) : Nat → AzNat × List AzNat → AzNat × List AzNat
  | 0, r => r
  | fuel + 1, (c, acc) =>
    if hp : p ≠ 0 then
      let (q, r) := divModUInt64 c p hp
      if r = 0 then lucasStrip p fuel (q, p.toAzNat :: acc) else (c, acc)
    else (c, acc)

/-- The bases of the probable-prime test of `lucasSplit`.  (Base 2 alone is not enough:
the cofactor `2089 · 4177 · 9857737155463` of `221060721300960763374843610` passes it, and
the prime above that number was then left without a certificate.) -/
def lucasBases : List AzNat := [2, 3, 5, 7].map ofNat

/-- The prime factors of a `c` without prime factor up to 1024, added to `acc`; `none` if
some composite is not split.  One word goes to `Word.factorWord`; above, a probable prime
is taken to be prime, and a composite is split by a short run of Pollard's rho method or by
the quadratic sieve.  Not verified. -/
def lucasSplit : Nat → AzNat → List AzNat → Option (List AzNat)
  | 0, _, _ => none
  | fuel + 1, c, acc =>
    if c.size ≤ 63 then
      if c.toUInt64 < 2 then some acc
      else (Word.factorWord c.toUInt64).map fun l => l.map UInt64.toAzNat ++ acc
    else if millerRabinBases c lucasBases then some (c :: acc)
    else
      match (pollardRho c 1 (1 <<< 13)).orElse fun _ => QS.qs c with
      | none => none
      | some d =>
        if ofNat 1 < d ∧ d < c ∧ c % d = 0 then
          (lucasSplit fuel d acc).bind fun acc' => lucasSplit fuel (c / d) acc'
        else none

/-- **A proposal for the prime factors of `m`** with multiplicity (in no particular order),
for an `m ≥ 2` of up to some 128 bits; `none` if there is none.  Not verified. -/
def lucasFactors (m : AzNat) : Option (List AzNat) :=
  let r := Word.smallPrimes.get.foldl (fun r p => lucasStrip p 128 r) (m, [])
  lucasSplit 128 r.1 r.2

/-- The witnesses tried for a number of more than one word. -/
def lucasWitnesses : List AzNat :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71].map ofNat

/-- One level of `lucasCertified`: `cert` is the test applied to the prime factors of
`n − 1`.  (Kept apart from the recursion, whose unfolding lemma is then immediate.) -/
def lucasStep (cert : AzNat → Bool) (n : AzNat) : Bool :=
  if n.size ≤ 32 then isPrimeWord n.toUInt64 == some true
  else if n.size ≤ 63 then
    if h : n.toNat = 0 then false
    else
      haveI : NeZero n.toNat := ⟨h⟩
      match lucasHint n.toUInt64 with
      | none => false
      | some (a, l) =>
        let l' := l.map UInt64.toAzNat
        lucasCheck n a.toAzNat l' && l'.dedup.all cert
  else if n.size ≤ 128 then
    if h : n.toNat = 0 then false
    else
      haveI : NeZero n.toNat := ⟨h⟩
      match lucasFactors (n - 1) with
      | none => false
      | some l => lucasWitnesses.any (fun a => lucasCheck n a l) && l.dedup.all cert
  else false

/-- **Primality by Lucas's test**, for `n` of at most 128 bits: `true` proves that `n` is
prime; `false` means only that no certificate was produced. -/
def lucasCertified : Nat → AzNat → Bool
  | 0, _ => false
  | fuel + 1, n => lucasStep (lucasCertified fuel) n

end Azurite.AzNat

section Tests

open Azurite Azurite.AzNat

private def N (k : Nat) : AzNat := ofNat k

private def chk (n a : AzNat) (l : List AzNat) : Bool :=
  if h : n.toNat = 0 then false
  else
    haveI : NeZero n.toNat := ⟨h⟩
    lucasCheck n a l

#guard lucasCertified 40 (N 97) && lucasCertified 40 (N 4294967311)
#guard lucasCertified 40 (N (2 ^ 61 - 1)) && lucasCertified 40 (N 9223372036854775783)
#guard lucasCertified 40 (N 67280421310721) && lucasCertified 40 (N 1000000007)
-- a chain: 2 q + 1 with q = 2 r + 1, all above 2^32
#guard lucasCertified 40 (N 8589935801) && lucasCertified 40 (N 17179871603)
#guard lucasCertified 40 (N 34359743207) && !lucasCertified 1 (N 34359743207)
-- composites, and numbers out of range, are not certified
#guard !lucasCertified 40 (N (4294967311 * 4294967357 / 4294967311 * 3))
#guard !lucasCertified 40 (N 4294967297) && !lucasCertified 40 (N (2 ^ 61 + 1))
#guard !lucasCertified 40 (N (2 ^ 129 + 1113)) && !lucasCertified 0 (N 97)
#guard lucasCertified 40 (N (2 ^ 81 + 17)) && lucasCertified 40 (N (2 ^ 127 - 1))
-- `n − 1` has a cofactor that is a strong pseudoprime to the base 2
#guard lucasCertified 40 (N 221060721300960763374843611)
-- more than one word: primes of 64 to 128 bits, and composites
#guard lucasCertified 40 (N (2 ^ 64 + 13)) && lucasCertified 40 (N (10 ^ 20 + 39))
#guard lucasCertified 40 (N (2 ^ 80 - 65)) && lucasCertified 40 (N (10 ^ 23 + 117))
#guard !lucasCertified 40 (N (2 ^ 70 - 1)) && !lucasCertified 40 (N (2 ^ 64 + 15))
#guard !lucasCertified 40 (N ((2 ^ 35 + 53) * (2 ^ 36 + 31)))
#guard (lucasFactors (N (2 ^ 64 + 12))).map (fun l => (l.map toNat).mergeSort) ==
  some (Nat.primeFactorsList (2 ^ 64 + 12))
#guard (lucasFactors (N (2 ^ 80 - 66))).map (fun l => (l.map toNat).foldl (· * ·) 1) ==
  some (2 ^ 80 - 66)
#guard (lucasHint 1000000007).map (·.2.map UInt64.toNat) == some [2, 500000003]
#guard lucasHint 1000000008 == none && lucasHint 4 == none
-- the check itself: 5 is a primitive root modulo 1000000007, 4 is a square
#guard chk (N 1000000007) (N 5) [N 2, N 500000003]
#guard !chk (N 1000000007) (N 4) [N 2, N 500000003]
#guard !chk (N 1000000007) (N 5) [N 2, N 2, N 250000001]

end Tests
