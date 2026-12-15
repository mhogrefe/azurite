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
# Squarefree numbers

`isSquarefree n` decides whether no square of a prime divides `n`: `false` for `n = 0`, `true`
for `n = 1`. It reads the exponents of the prime factorization `factor n`, so the cost is that
of factoring `n`. `isSquarefreeOfFactor f` does the same for a factorization `f` already in
hand, with no factoring.

Correctness, against Mathlib's `Squarefree` (`isSquarefree_iff`) and the Möbius function
(`isSquarefree_eq_moebius_ne_zero`): `Azurite/AzNat/Equiv/Factor/Squarefree.lean`.
-/

namespace Azurite.AzNat

/-- **Squarefreeness from a factorization**: every exponent of `f` is at most `1`. The empty
list gives `true` (`1` is squarefree). -/
def isSquarefreeOfFactor (f : List (AzNat × Nat)) : Bool :=
  f.all (·.2 ≤ 1)

/-- **Squarefreeness** of `n`: `false` for `n = 0`, and otherwise whether every exponent of the
prime factorization of `n` is `1`. -/
def isSquarefree (n : AzNat) : Bool :=
  if n.size = 0 then false else isSquarefreeOfFactor (factor n)

end Azurite.AzNat
