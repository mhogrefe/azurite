/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Algorithm.PrimeSieve
public import Azurite.AzNat.Mul
public import Azurite.AzNat.SumProduct
public import Azurite.AzNat.Square
public import Azurite.AzNat.ShiftLeft
public import Azurite.AzNat.Conversion
public import Azurite.AzNat.ToStringBase
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
## Factorial

`factorial n = n!` from the prime factorization of `n!`:

`n! = 2^{e₂} · ∏_{p odd prime ≤ n} p^{e_p}`, `e_p = Σ_{i ≥ 1} ⌊n / p^i⌋` (Legendre's formula).

The odd part is assembled from the binary digits of the exponents.  With `P_j` the product of the
odd primes whose exponent has bit `j` set and `B` a bit length bounding every exponent,
`∏ p^{e_p} = (((P_{B−1})² · P_{B−2})² ⋯)² · P_0` — Horner's rule on the binary digits, one
squaring and one multiplication per bit (`hornerPow`).  Each `P_j` is a product of small
numbers of similar size, computed by pairing adjacent factors until one remains (`product`, a
balanced product tree).  The factor `2^{e₂}` is a shift.  Since the primes come from a sieve and
the exponents from `O(log n)` divisions each, the cost is dominated by the big multiplications:
`O(M(n log n))` for the Horner squarings (the sizes halve going up the bits) plus the product
trees, against `O(M(n log n) log n)` for a plain product tree over `1, …, n`.

The method is Borwein's (grouping prime factors by the binary digits of their exponents),
refined by Schönhage et al. (multiply before exponentiating); see the references below.  No
library code was consulted.

### References

* P. B. Borwein, *On the complexity of calculating factorials*, Journal of Algorithms 6 (1985),
  376–380, <https://doi.org/10.1016/0196-6774(85)90006-9> — `n!` from its prime factorization
  with the exponents' binary digits, `O(M(n log n) log log n)` given the prime table.
* A. Schönhage, A. F. W. Grotefeld and E. Vetter, *Fast Algorithms: A Multitape Turing Machine
  Implementation*, BI Wissenschaftsverlag (1994), §3.3 — the nested products-then-powers form
  reaching `O(M(n log n))`.
* *Factorial*, Wikipedia, §Computation, <https://en.wikipedia.org/wiki/Factorial> — the
  complexity comparison (`O(n log³ n)` for binary splitting against `O(n log² n)` for the
  prime-factorization method with fast multiplication).
* P. Luschny, *Fast Factorial Functions*, <http://www.luschny.de/math/factorial/description.html>
  — the survey and benchmark of the prime-based variants (Borwein, Schönhage, prime swing).
-/

namespace Azurite.AzNat

/-! ### Legendre's exponent -/

/-- `Σ_{i ≥ 1} ⌊m / p^i⌋` by repeated division, stopping at the first zero quotient (`fuel`
bounds the number of divisions; `m` itself is enough for `p ≥ 2`). -/
def legendreExp (p : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, m =>
    let q := m / p
    if q = 0 then 0 else q + legendreExp p fuel q

/-! ### Horner's rule on the exponent bits -/

/-- The primes (given with their exponents) whose exponent has bit `j` set. -/
def primesWithBit (pes : List (Nat × Nat)) (j : Nat) : List AzNat :=
  pes.filterMap fun pe => if pe.2.testBit j then some (ofNat pe.1) else none

/-- `acc ↦ acc² · P j` for `j = B − 1, …, 0`. -/
def hornerPow (P : Nat → AzNat) : Nat → AzNat → AzNat
  | 0, acc => acc
  | j + 1, acc => hornerPow P j (square acc * P j)

/-- `∏ p^e` over a list of `(p, e)` pairs by Horner's rule on the exponent bits, `B` a bit length
bounding every exponent. -/
def prodPrimePowers (pes : List (Nat × Nat)) (B : Nat) : AzNat :=
  hornerPow (fun j => product (primesWithBit pes j)) B 1

/-! ### Factorial -/

/-- The odd primes up to `n` with their exponents in `n!`. -/
def oddPrimeExps (n : Nat) : List (Nat × Nat) :=
  ((primesUpTo n).toList.filter (· ≠ 2)).map fun p => (p, legendreExp p n n)

/-- The odd part of `n!`: `∏_{p odd prime ≤ n} p^{e_p}` by Horner's rule on the exponent bits. -/
def factorialOdd (n : Nat) : AzNat := prodPrimePowers (oddPrimeExps n) (Nat.log 2 n + 1)

/-- **Factorial** `n!`, from its prime factorization (Borwein / Schönhage). -/
def factorial (n : Nat) : AzNat := factorialOdd n <<< legendreExp 2 n n

end Azurite.AzNat

/-! ### Tests -/
