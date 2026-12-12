/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Factor
public import Azurite.AzNat.DivExact
public import Azurite.AzNat.Pow

@[expose] public section

/-!
# The divisor function `σ_k`

`divisorSigma n k` is `σ_k(n) = ∑_{d ∣ n} d^k`, the sum of the `k`th powers of the positive
divisors of `n`; `σ_0(n)` is the number of divisors and `σ_1(n)` their sum, and
`σ_k(0) = 0`. `σ_k` is multiplicative, so from the factorization `n = ∏ p^e` (`factor n`),
`σ_k(n) = ∏ (1 + q + ⋯ + q^e)` with `q = p^k`. Each geometric sum is
`(q^(e+1) − 1) / (q − 1)`, an exact division (`e + 1` when `k = 0`). The cost is that of
factoring `n`, then one power and one exact division per prime.

`divisorSigmaOfFactor f k` is the same product for a factorization `f` already in hand (such
as `factor n`), with no factoring.

Correctness (`toNat_divisorSigma`, `toNat_divisorSigmaOfFactor`, against Mathlib's
`ArithmeticFunction.sigma`): `Azurite/AzNat/Equiv/Factor/DivisorSigma.lean`.
-/

namespace Azurite.AzNat

/-- `σ_k(p^e) = 1 + q + ⋯ + q^e` with `q = p^k`: `(q^(e+1) − 1) / (q − 1)`, or `e + 1` when
`q = 1`. -/
def sigmaPrimePow (p : AzNat) (e k : Nat) : AzNat :=
  let q := pow p k
  if q.size ≤ 1 then ofNat (e + 1)
  else divExact (pow q (e + 1) - 1) (q - 1)

/-- **The divisor function from a factorization**: `∏ σ_k(p^e)` over the pairs `(p, e)` of
`f`. For `f = factor n` with `n ≠ 0` this is `σ_k(n)`; `factor 0 = []` gives `1`. -/
def divisorSigmaOfFactor (f : List (AzNat × Nat)) (k : Nat) : AzNat :=
  f.foldl (fun acc pe => acc * sigmaPrimePow pe.1 pe.2 k) 1

/-- **The divisor function** `σ_k(n) = ∑_{d ∣ n} d^k`; `0` for `n = 0`. -/
def divisorSigma (n : AzNat) (k : Nat) : AzNat :=
  if n.size = 0 then 0 else divisorSigmaOfFactor (factor n) k

end Azurite.AzNat
