/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Shared/Matrix/Exp.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

set_option linter.all false -- as in the upstream build

/-!
# Calculus of matrix exponentials

Includes analyticity with the elementwise matrix norm, derivative at zero
and along lines, and characterization of a one-parameter subgroup by its
derivative at zero.
-/

public section

namespace OAI.NumberTheory.Transcendence.MExp

open Matrix NormedSpace

variable {ι 𝕜 K : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] [RCLike K]
  [NormedAlgebra 𝕜 K]

theorem hasSum (A : Matrix ι ι K) :
    HasSum (fun n => (n.factorial : K)⁻¹ • A ^ n) (exp A) := by
  open scoped Matrix.Norms.Operator in
  simpa only [expSeries_apply_eq] using! expSeries_hasSum_exp (𝕂 := K) A

end OAI.NumberTheory.Transcendence.MExp
