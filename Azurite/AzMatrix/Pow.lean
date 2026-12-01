/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Algorithm.SlidingWindowPow
public import Azurite.AzMatrix.Equiv.Algebra
public import Azurite.AzMatrix.Parse
public import Azurite.AzZMod.Instances
public import Azurite.AzZMod.Pow
public import Azurite.AzZMod.ParsableElement

@[expose] public section

/-!
# Sliding-Window Exponentiation for AzMatrix

Computable matrix exponentiation for square matrices using the generic `slidingWindowPow` algorithm.

The `^` operator on `AzMatrix R n n` (from the `Semiring` instance in `Equiv/Algebra.lean`)
already uses `slidingWindowPow` internally, so `A.pow k = A ^ k`. This file provides the explicit
`pow` function for direct use.

## Main Definition

- `Azurite.AzMatrix.pow A k`: computes `A ^ k` in O(log k) matrix multiplications.
-/

namespace Azurite

variable {R : Type _} [CommSemiring R] {n : Nat}

/-- Computable exponentiation for square `AzMatrix R n n` via sliding-window exponentiation.
    Uses the `Mul` and `One` instances for square matrices (basecase multiplication
    and identity matrix). Agrees with `A ^ k` (the `Semiring`'s `Pow` instance). -/
def AzMatrix.pow (A : AzMatrix R n n) (k : ℕ) : AzMatrix R n n :=
  Azurite.slidingWindowPow A k

end Azurite
