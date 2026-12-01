/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Factor.Totient
public import Mathlib.Data.List.Sort

@[expose] public section

/-!
# The inverse of Euler's totient function

`inverseTotient n` lists every `m` with `φ(m) = n`, in increasing order.  The method is that
of S. Contini, E. Croot and I. E. Shparlinski, *Complexity of inverting the Euler function*
(2004), Theorem 1: a solution is `m = ∏ ℓⱼ ^ (γⱼ + 1)` for primes `ℓ₁ < ⋯ < ℓₖ` with
`n = ∏ ℓⱼ ^ γⱼ (ℓⱼ − 1)`, so every `ℓⱼ − 1` is a divisor of `n`.

* From `factor n`, all the divisors `d` of `n` (`divisorsOfFactors`), and the primes among
  the `d + 1` (`totientPrimes`).
* Over these primes, the largest first, each is left out or used: a prime `ℓ` that is used
  takes `ℓ − 1` and then any power of `ℓ` out of what is left of `n` (`invTotientGo`,
  `invTotientPowers`); a solution is reached when `1` is left.  After a prime is used, the
  primes `q` with `q − 1` not a divisor of what is left are dropped from the list, which
  with the large primes first leaves few of them.

The time is that of factoring `n`, a primality test for every divisor of `n`, and the search,
which follows the solutions of `φ(m) = d` for the divisors `d` of `n` (the paper's
`#Ψ*(n)`); the number of solutions itself can be large.

Correctness is in `Azurite/AzNat/Equiv/Factor/InverseTotient.lean`: `mem_inverseTotient` and
`inverseTotient_sorted`.
-/

namespace Azurite.AzNat

/-- **All the divisors** of `∏ p ^ e`, from the list of the `(p, e)` (the `p` distinct
primes): the products `∏ p ^ a` with `a ≤ e`. -/
def divisorsOfFactors : List (AzNat × Nat) → List AzNat
  | [] => [1]
  | (p, e) :: L =>
    (divisorsOfFactors L).flatMap fun d => (List.range (e + 1)).map fun a => d * pow p a

/-- A list in increasing order, every element once. -/
def sortDedup (l : List AzNat) : List AzNat := (groupRuns (l.mergeSort (· ≤ ·))).map (·.1)

/-- **The primes `ℓ` with `ℓ − 1` a divisor of `n`**, in decreasing order, from the
factorization of `n ≠ 0`: the only primes that can divide an `m` with `φ(m) = n`. -/
def totientPrimes (n : AzNat) : List AzNat :=
  (sortDedup (((divisorsOfFactors (factor n)).map (· + 1)).filter isPrime)).reverse

/-- The prime `ℓ` to every power: with `r` left and the product `m` so far (which has `ℓ`
at least once), what `rec` finds, and the same after one more factor `ℓ` while `ℓ`
divides `r` (at most `fuel` times). -/
def invTotientPowers (rec : AzNat → AzNat → List AzNat) (ℓ : AzNat) :
    Nat → AzNat → AzNat → List AzNat
  | 0, _, _ => []
  | fuel + 1, r, m =>
    rec r m ++ (if r % ℓ = 0 then invTotientPowers rec ℓ fuel (r / ℓ) (m * ℓ) else [])

/-- **The search**: the `m · k` for the `k` made of primes of the list (distinct primes, at
most `len` of them) with `φ(k) = r`.  The first prime `ℓ` of the list is left out, or, if
`ℓ − 1` divides `r`, used; once it is used, only the primes `q` with `q − 1` a divisor of
what is left of `r` are kept. -/
def invTotientGo (fuel : Nat) : Nat → List AzNat → AzNat → AzNat → List AzNat
  | _, [], r, m => if r = 1 then [m] else []
  | 0, _ :: _, _, _ => []
  | len + 1, ℓ :: ps, r, m =>
    invTotientGo fuel len ps r m ++
      (if r % (ℓ - 1) = 0 then
        invTotientPowers
          (fun r m => invTotientGo fuel len (ps.filter fun q => r % (q - 1) = 0) r m)
          ℓ fuel (r / (ℓ - 1)) (m * ℓ)
      else [])

/-- **The inverse of the totient function**: all `m` with `φ(m) = n`, in increasing order
(`[0]` for `n = 0`, `[1, 2]` for `n = 1`, and none for odd `n > 1`). -/
def inverseTotient (n : AzNat) : List AzNat :=
  if n = 0 then [0]
  else
    let ps := totientPrimes n
    sortDedup (invTotientGo n.size ps.length ps n 1)

end Azurite.AzNat
