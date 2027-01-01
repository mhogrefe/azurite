/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Shared/AnalyticMatrix.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Analysis.Analytic.Constructions

set_option linter.all false -- as in the upstream build

/-!
# Analyticity of matrix expressions, entrywise
-/

public section

namespace OAI.NumberTheory.Transcendence

open Matrix

variable {m n p 𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {x : E}
    [Fintype n]

lemma analyticAt_matrix_mul (A : E → Matrix m n 𝕜) (B : E → Matrix n p 𝕜)
    (hA : ∀ i j, AnalyticAt 𝕜 (fun z => A z i j) x)
    (hB : ∀ i j, AnalyticAt 𝕜 (fun z => B z i j) x) (i : m) (j : p) :
    AnalyticAt 𝕜 (fun z => (A z * B z) i j) x := by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (hA i k).mul (hB k j)

variable [DecidableEq n]

end OAI.NumberTheory.Transcendence
