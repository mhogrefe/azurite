/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Shared/MatOp.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Data.Matrix.Composition

set_option linter.all false -- as in the upstream build

/-!
## Estimates for the ℓ∞ operator norm on rectangular matrices

The norm here is Mathlib's `Matrix.Norms.Operator`: supremum over rows of
the sum of entrywise norms. The row or column type may be empty.

See also `Matrix.linfty_opNorm_mul` for the rectangular product estimate.
-/

@[expose] public section

noncomputable section

open scoped Matrix Matrix.Norms.Operator Kronecker
open Finset

namespace Matrix

variable {m n p q r s R S : Type*}

section Block

/-- View a rectangular matrix as blocks (first factor is block index
on both sides). Convenient spelling of `Matrix.comp.symm`. -/
def prodBlock (A : Matrix (m × p) (n × q) R) : Matrix m n (Matrix p q R) :=
  (comp ..).symm A

variable (A B : Matrix (m × p) (n × q) R) (i : m) (j : n)

@[simp]
theorem prodBlock_apply (k l) : A.prodBlock i j k l = A (i, k) (j, l) := rfl

end Block

variable [Fintype m] [Fintype n] [Fintype p] [Fintype q] {c : ℝ}

namespace Norms.Operator

/-- Help instance search match the uniform space underlying the operator norm. -/
scoped instance opCompleteSpace [SeminormedAddCommGroup R] [CompleteSpace R] :
    @CompleteSpace (Matrix m n R) Matrix.linftyOpSeminormedAddCommGroup.toUniformSpace :=
  (inferInstance : CompleteSpace (m → n → R))

end Norms.Operator

section Analytic

variable {K E : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup E] [NormedSpace K E] {x : E}

theorem analyticAt_op_iff [NormedAddCommGroup R] [NormedSpace K R] {f : E → Matrix m n R} :
    AnalyticAt K f x ↔ ∀ i j, AnalyticAt K (fun z => f z i j) x := by
  have ha : AnalyticAt K f x ↔ AnalyticAt K (fun z i j => f z i j) x := by
    let e : Matrix m n R ≃L[K] (m → n → R) := ContinuousLinearEquiv.refl K _
    constructor
    · exact fun h => (e.analyticAt _).comp h
    · exact fun h => (e.symm.analyticAt _).comp (f := fun z i j => f z i j) h
  rw [ha, analyticAt_pi_iff (f := fun i z j => f z i j)]
  exact forall_congr' fun i => analyticAt_pi_iff (f := fun j z => f z i j)

theorem _root_.AnalyticAt.op_apply [NormedAddCommGroup R] [NormedSpace K R]
    {f : E → Matrix m n R} (h : AnalyticAt K f x) (i j) :
    AnalyticAt K (fun z => f z i j) x :=
  analyticAt_op_iff.mp h i j

theorem _root_.AnalyticAt.op_mul [NormedRing R] [NormedAlgebra K R]
    {f : E → Matrix m n R} {g : E → Matrix n p R}
    (h : AnalyticAt K f x) (k : AnalyticAt K g x) :
    AnalyticAt K (fun z => f z * g z) x :=
  analyticAt_op_iff.mpr fun i j =>
    Finset.analyticAt_fun_sum _ fun t _ => (h.op_apply i t).fun_mul (k.op_apply t j)

theorem _root_.AnalyticAt.op_inv [NormedCommRing R] [NormedAlgebra K R] [CompleteSpace R]
    [DecidableEq m] {f : E → Matrix m m R} (h : AnalyticAt K f x) (k : IsUnit (f x)) :
    AnalyticAt K (fun z => (f z)⁻¹) x := by
  simp only [nonsing_inv_eq_ringInverse]
  exact (analyticAt_inverse k.unit).comp (f := f) (x := x) h

end Analytic
end Matrix
