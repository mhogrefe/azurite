/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.SqrtRem
public import Azurite.AzNat.Div
public import Azurite.AzNat.Compare
public import Azurite.AzNat.Parity
public import Azurite.AzNat.Add
public import Azurite.AzNat.Conversion
public import Azurite.AzNat.ParseBase
public import Azurite.AzNat.Equiv.Basic
public import Azurite.AzNat.Equiv.Add
public import Azurite.AzNat.Equiv.Compare
public import Azurite.AzNat.Equiv.Conversion
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

namespace Azurite.AzNat

/-!
## Naive primality test (trial division)

A deliberately simple trial-division test for `AzNat`, intended as a building block to be
replaced by a real primality test later: handle `< 2`, `2`, and even numbers
directly, then trial-divide by every odd `d` with `3 ≤ d ≤ ⌊√n⌋` (the integer
square root `AzNat.sqrt`).  `n` is prime iff none of those `d` divides it.

Trial division performs up to `~√n` iterations (exponential in the bit length),
so there is no small fuel bound; termination is by well-founded recursion on the
`toNat`-measure `(⌊√n⌋ + 1) − d` (used only in the termination proof — the function
itself runs entirely at the limb level).
-/

/-- Trial-divide `n` by the odd numbers `d, d+2, d+4, …` up to `s = ⌊√n⌋`.
Returns `true` (no divisor found) once `d > s`, `false` as soon as some `d ∣ n`.
Intended to be called with `s = sqrt n` and `d = 3`. -/
def trialDivideOdd (n s d : AzNat) : Bool :=
  if _hgt : compare d s = Ordering.gt then
    true
  else if n % d == 0 then
    false
  else
    trialDivideOdd n s (d + (2 : UInt64).toAzNat)
  termination_by (s.toNat + 1) - d.toNat
  decreasing_by
    have hle : d.toNat ≤ s.toNat := by
      rw [compare_eq_compare_toNat] at _hgt
      exact Nat.le_of_not_lt (fun h => _hgt (Nat.compare_eq_gt.mpr h))
    have htwo : ((2 : UInt64).toAzNat).toNat = 2 := by
      rw [UInt64.toNat_toAzNat]; decide
    have h2 : (d + (2 : UInt64).toAzNat).toNat = d.toNat + 2 := by
      rw [toNat_add, htwo]
    omega

/-- **Naive primality test** (trial division).  `n` is prime iff `n ≥ 2`, and
(when odd and `> 2`) no odd `d` with `3 ≤ d ≤ ⌊√n⌋` divides `n`.  Exponential in
the bit size — the production test is `isPrime` (`Azurite/AzNat/Prime/IsPrime.lean`),
which uses Miller–Rabin for fast rejection and falls back to this for the
deterministic confirmation. -/
def isPrimeNaive (n : AzNat) : Bool :=
  if compare n (2 : UInt64).toAzNat = Ordering.lt then
    false                                         -- n < 2: not prime
  else if n == (2 : UInt64).toAzNat then
    true                                          -- n = 2: prime
  else if n.isEven then
    false                                         -- even and > 2: composite
  else
    trialDivideOdd n (sqrt n) (3 : UInt64).toAzNat

end Azurite.AzNat

/-! ### Tests -/
