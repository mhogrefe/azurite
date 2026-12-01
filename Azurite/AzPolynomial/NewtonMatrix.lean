/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzMatrix.Basic
public import Azurite.AzMatrix.Parse
public import Azurite.AzPolynomial.NewtonSum

@[expose] public section

/-!
# Newton matrix (computable, over a `CommRing`)

For a monic polynomial `P` over a commutative ring `R` and `k : ℕ`,
`P.newtMatMonic k : AzMatrix R k k` is the `k × k` Hankel matrix whose
`(i, j)` entry is the Newton sum `N_{i + j}`. The Newton sums are
computed via the Newton recurrence (`newtonSumStep`), exactly once each,
rather than via the spec function `newtonSumMonic` (which re-explores
the recursion tree at each call).

This is the computable analog of the BPR matrix `Newt_{p-k}(P)` defined
noncomputably as `Azurite.BPR.Chapter4.newtMat` over an algebraically
closed field.
-/

namespace Azurite.AzPolynomial

variable {R : Type _} [CommRing R]

/-- **Computable Newton matrix.** For a monic polynomial `P : AzPolynomial R`
    of degree `p` and `k : ℕ`, `P.newtMatMonic k` is the `k × k` Hankel
    matrix with entry `N_{i + j} = newtonSumMonic P (i + j)` at row `i`,
    column `j`.

    The implementation precomputes the first `2 · k − 1` Newton sums via
    `newtonSumsMonicIter` (linear-time iterative recurrence) and indexes
    into the resulting array to fill the matrix, so each Newton sum is
    computed exactly once per call regardless of `k²` matrix entries. -/
def newtMatMonic (P : AzPolynomial R) (k : ℕ) : AzMatrix R k k :=
  let sums := newtonSumsMonicIter P (2 * k - 1)
  AzMatrix.ofFn fun i j => sums.getD (i.val + j.val) 0

-- Sanity checks.

end Azurite.AzPolynomial
