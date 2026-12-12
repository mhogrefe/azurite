/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.SqrtRem
public import Azurite.AzNat.Div
public import Azurite.AzNat.Mul
public import Azurite.AzNat.Add
public import Azurite.AzNat.Compare
public import Azurite.AzNat.Factor

@[expose] public section

/-!
# Divisors

* `divisors n`: every positive divisor of `n`, in increasing order, each once (`[]` for
  `n = 0`), from the factorization `factor n`. The cost is that of factoring `n` plus one
  multiplication per divisor and the sort.
* `divisorsOfFactor f`: the same from a factorization `f` already in hand (such as
  `factor n`), with no factoring: the divisors of `∏ p ^ e` for distinct primes `p`.
  `divisorsOfFactors f` is the unsorted list of the products `∏ p ^ a` with `a ≤ e`.
* `divisorsTrial n`: every positive divisor of `n` in no particular order, by trial division
  to `√n`, emitting `d` and `n / d` for each divisor `d ≤ √n` (so the root of a perfect
  square is listed twice); `divisorsTrial 0 = []`. The loop is fueled by `√n + 1` as a
  unary recursion, so this is only for moderate `n`.

Correctness (`divisors_eq`, `divisorsOfFactor_eq`: the list is Mathlib's `Nat.divisors`, sorted;
`divisorsTrial_complete`, `mem_divisorsTrial_dvd`): `Azurite/AzNat/Equiv/Factor/Divisors.lean`.
-/

namespace Azurite

namespace AzNat

/-- The trial-division loop: emit `d` and `n / d` for each divisor
`d ≥ start` with `d² ≤ n`. -/
def divisorsTrialAux (n : AzNat) : ℕ → AzNat → List AzNat
  | 0, _ => []
  | fuel + 1, d =>
    if compare (d * d) n == .gt then []
    else if n % d = 0 then
      d :: n / d :: divisorsTrialAux n fuel (d + 1)
    else divisorsTrialAux n fuel (d + 1)

/-- **All positive divisors of `n`** (each at least once; `d` and `n / d`
coincide at `d = √n`, so perfect squares list their root twice), by trial
division to `√n`.  `divisorsTrial 0 = []`. -/
def divisorsTrial (n : AzNat) : List AzNat :=
  divisorsTrialAux n (n.sqrt.toNat + 1) 1

/-- **All the divisors** of `∏ p ^ e`, from the list of the `(p, e)` (the `p` distinct
primes): the products `∏ p ^ a` with `a ≤ e`, in no particular order. -/
def divisorsOfFactors : List (AzNat × Nat) → List AzNat
  | [] => [1]
  | (p, e) :: L =>
    (divisorsOfFactors L).flatMap fun d => (List.range (e + 1)).map fun a => d * pow p a

/-- **The divisors from a factorization**, in increasing order: for `f = factor n` with
`n ≠ 0`, the divisors of `n` (`factor 0 = []` gives `[1]`). -/
def divisorsOfFactor (f : List (AzNat × Nat)) : List AzNat :=
  (divisorsOfFactors f).mergeSort (· ≤ ·)

/-- **All positive divisors of `n`**, in increasing order, each once; `[]` for `n = 0`. -/
def divisors (n : AzNat) : List AzNat :=
  if n.size = 0 then [] else divisorsOfFactor (factor n)

end AzNat

end Azurite
