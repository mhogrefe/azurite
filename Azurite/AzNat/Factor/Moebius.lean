/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Factor

@[expose] public section

/-!
# The Möbius function

`moebius n` is `μ(n)`: `0` if `n = 0` or `n` has a square factor `> 1`, and `(-1)^k` if `n` is
the product of `k` distinct primes (so `μ(1) = 1`).  It reads the exponents of the prime
factorization `factor n`, so the cost is that of factoring `n`.  `moebiusOfFactor f` does the
same for a factorization `f` already in hand, with no factoring.

Correctness, against Mathlib's `ArithmeticFunction.moebius` (`moebius_eq`,
`moebiusOfFactor_eq`): `Azurite/AzNat/Equiv/Factor/Moebius.lean`.
-/

namespace Azurite.AzNat

/-- **The Möbius function from a factorization**: `(-1)^k` if all `k` exponents of `f` are `1`,
and `0` otherwise.  For `f = factor n` with `n ≠ 0` this is `μ(n)`; `factor 0 = []` gives
`1`. -/
def moebiusOfFactor (f : List (AzNat × Nat)) : ℤ :=
  if f.all (·.2 == 1) then (-1) ^ f.length else 0

/-- **The Möbius function** `μ(n)`: `0` when `n = 0` or `p² ∣ n` for a prime `p`, and otherwise
`(-1)^k` for the number `k` of prime factors of `n`. -/
def moebius (n : AzNat) : ℤ :=
  if n.size = 0 then 0 else moebiusOfFactor (factor n)

end Azurite.AzNat
