/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Factor
public import Azurite.AzNat.SumProduct

@[expose] public section

/-!
# The radical and the squarefree part

For `n = ∏ pᵢ^eᵢ` (`factor n`):

* `radical n` is `∏ pᵢ`, the largest squarefree divisor of `n` (Mathlib's
  `UniqueFactorizationMonoid.radical`, with `radical 0 = 1`);
* `squarefreePart n` is `∏_{eᵢ odd} pᵢ`, the unique squarefree `s` with `n = s m²` for some `m`
  (`squarefreePart 0 = 0`).

Both read the factorization, so the cost is that of factoring `n`; the products are balanced
(`AzNat.product`).  `radicalOfFactor f` and `squarefreePartOfFactor f` do the same for a
factorization `f` already in hand, with no factoring.

Correctness (`toNat_radical`, `toNat_squarefreePart_eq_iff`, and the `OfFactor` forms):
`Azurite/AzNat/Equiv/Factor/Radical.lean`.
-/

namespace Azurite.AzNat

/-- **The radical from a factorization**: the product of the primes of `f`.  For
`f = factor n` with `n ≠ 0` this is the radical of `n`. -/
def radicalOfFactor (f : List (AzNat × Nat)) : AzNat :=
  product (f.map (·.1))

/-- **The radical** of `n`: the product of its distinct prime factors; `1` for `n = 0`. -/
def radical (n : AzNat) : AzNat :=
  if n.size = 0 then 1 else radicalOfFactor (factor n)

/-- **The squarefree part from a factorization**: the product of the primes of `f` with odd
exponents.  For `f = factor n` with `n ≠ 0` this is the squarefree part of `n`. -/
def squarefreePartOfFactor (f : List (AzNat × Nat)) : AzNat :=
  product ((f.filter (·.2 % 2 == 1)).map (·.1))

/-- **The squarefree part** of `n`: the squarefree `s` with `n = s m²`; `0` for `n = 0`. -/
def squarefreePart (n : AzNat) : AzNat :=
  if n.size = 0 then 0 else squarefreePartOfFactor (factor n)

end Azurite.AzNat
