/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Statement.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

set_option linter.all false -- as in the upstream build

/-! # Schanuel's conjecture (statement)

Manuscript on Schanuel, thm:SC. `Fin n` indexes the finite tuple,
`Complex.exp` is Mathlib's complex exponential, and
`IntermediateField.adjoin` forms the field generated over `ℚ`.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Schanuel

def Conjecture : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    (n : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

end OAI.NumberTheory.Transcendence.Schanuel
