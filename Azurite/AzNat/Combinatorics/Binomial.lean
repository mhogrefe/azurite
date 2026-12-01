/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Combinatorics.RisingFallingFactorial
public import Azurite.AzNat.Div

@[expose] public section

/-!
## Binomial coefficients

`binomial n k = C(n, k) = n! / (k! (n − k)!)`, zero when `k > n`.  After the symmetry
`C(n, k) = C(n, n − k)` reduces `k` to at most `n / 2`, two regimes:

* **Dense** (`n ≤ 64 k`, the factors `n − k + 1, …, n` fill a good part of the range): the
  prime factorization.  By Legendre's formula `v_p(C(n, k)) = v_p(n!) − v_p(k!) − v_p((n−k)!)`
  for every prime `p ≤ n` (equivalently, by Kummer's theorem, the number of carries when
  adding `k` and `n − k` in base `p`); the primes come from the sieve, the exponents from three
  Legendre sums each, and the prime powers are assembled by Horner's rule on the exponent bits
  (`prodPrimePowers`) with the power of two as a shift.  No division is performed.  This is
  Goetgheluck's method; his refinement for the primes above `√n`, whose exponent is `0` or `1`
  and given by one comparison of residues, is not needed separately, since the Legendre sums for
  such primes are one or two divisions anyway.
* **Thin** (`k` small against `n`, or `n` beyond one limb): `C(n, k) = n_(k) / k!` — the
  falling factorial by its balanced product tree, the factorial from its prime factorization,
  and one exact division.  The sieve up to `n` would cost far more than the `k` factors.

The ratio `64` between the regimes (`binomialDenseRatio`) is a placeholder, not tuned.

### References

* P. Goetgheluck, *Computing binomial coefficients*, American Mathematical Monthly 94 (1987),
  360–365, <https://doi.org/10.2307/2323099> — `C(n, k)` from its prime factorization, with the
  exponent of each prime from the base-`p` digits of `n` and `k`.
* *Kummer's theorem*, Wikipedia, <https://en.wikipedia.org/wiki/Kummer%27s_theorem> — the
  exponent of `p` in `C(n, k)` is the number of carries when adding `k` and `n − k` in base `p`.
* *Binomial coefficient*, Wikipedia, §Computing the value of binomial coefficients,
  <https://en.wikipedia.org/wiki/Binomial_coefficient> — the multiplicative formula, the
  symmetry, and the prime-factorization method.
* P. Luschny, *Fast Binomial Function*,
  <http://www.luschny.de/math/factorial/FastBinomialFunction.html> — the survey of the
  prime-based variants.  No library code was consulted.
-/

namespace Azurite.AzNat

/-! ### The dense regime: prime factorization -/

/-- The odd primes up to `n` with their exponents in `C(n, k)`,
`v_p(n!) − v_p(k!) − v_p((n − k)!)`. -/
def binomialExps (n k : Nat) : List (Nat × Nat) :=
  ((primesUpTo n).toList.filter (· ≠ 2)).map fun p =>
    (p, legendreExp p n n - legendreExp p k k - legendreExp p (n - k) (n - k))

/-- `C(n, k)` for `k ≤ n` from its prime factorization. -/
def binomialPrime (n k : Nat) : AzNat :=
  prodPrimePowers (binomialExps n k) (Nat.log 2 n + 1)
    <<< (legendreExp 2 n n - legendreExp 2 k k - legendreExp 2 (n - k) (n - k))

/-! ### The thin regime: a falling factorial and one division -/

/-- `C(n, k) = n_(k) / k!`. -/
def binomialProduct (n : AzNat) (k : Nat) : AzNat := fallingFactorial n k / factorial k

/-- The prime factorization is used when `n ≤ binomialDenseRatio · k` (after the symmetry);
not tuned. -/
def binomialDenseRatio : Nat := 64

/-- **Binomial coefficient** `C(n, k)`, zero when `k > n`. -/
def binomial (n : AzNat) (k : Nat) : AzNat :=
  if n.limbs.size ≤ 1 then
    let m := n.toUInt64.toNat
    if m < k then 0
    else
      let j := min k (m - k)
      if j = 0 then 1
      else if m ≤ binomialDenseRatio * j then binomialPrime m j
      else binomialProduct n j
  else binomialProduct n k

end Azurite.AzNat

/-! ### Tests -/
