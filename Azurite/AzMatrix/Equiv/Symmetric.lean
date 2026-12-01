/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzMatrix.Operations
public import Azurite.AzMatrix.Equiv.Algebra
public import Azurite.AzMatrix.Parse
public import Mathlib.LinearAlgebra.Matrix.Symmetric

@[expose] public section

/-!
# Correctness of `AzMatrix.isSymmetricB`

The computable symmetry test `AzMatrix.isSymmetricB` agrees with Mathlib's
`Matrix.IsSymm` of the underlying matrix `toMat M`. This bridges the decidable
`Bool` check to the `Matrix.IsSymm` hypotheses used throughout the BPR
symmetric-matrix / quadratic-form theory (Chapter 4, §8.2.4).
-/

namespace Azurite.AzMatrix

variable {R : Type _} {n : ℕ}

/-- **Correctness of `isSymmetricB`.** The computable test returns `true` exactly
when the underlying Mathlib matrix is symmetric. -/
theorem isSymmetricB_iff [DecidableEq R] (M : AzMatrix R n n) :
    M.isSymmetricB = true ↔ (toMat M).IsSymm := by
  rw [isSymmetricB, decide_eq_true_iff, Matrix.IsSymm.ext_iff]
  exact ⟨fun h i j => (h i j).symm, fun h i j => (h i j).symm⟩

/-- Convenience: `isSymmetricB M = true` gives `(toMat M).IsSymm`. -/
theorem isSymm_toMat_of_isSymmetricB [DecidableEq R] {M : AzMatrix R n n}
    (h : M.isSymmetricB = true) : (toMat M).IsSymm :=
  (isSymmetricB_iff M).mp h

/-! ## Worked examples -/

end Azurite.AzMatrix
