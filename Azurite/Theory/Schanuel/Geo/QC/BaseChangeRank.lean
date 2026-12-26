/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Geo/QC/BaseChangeRank.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Geo.QC.BaseChange
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option linter.all false -- as in the upstream build

/-!
# Dimension tests for scalar extension

Two more lemmas in the interface of `BaseChange`, used e.g. in paper 1
(de Rham comparison).
-/

namespace OAI.NumberTheory.Transcendence.IsBC

section Rank
variable {R S : Type*} [CommSemiring R] [CommSemiring S]
    [StrongRankCondition R] [StrongRankCondition S]
variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N]

/-- Scalar extension doesn't change the rank of a free module. -/
public theorem finrank_eq [Module.Free R M] {σ : R →+* S} {f : M → N} (h : IsBC σ f) :
    Module.finrank S N = Module.finrank R M := by
  let := σ.toAlgebra
  obtain ⟨e, _⟩ := h.exists_equiv rfl
  rw [← e.finrank_eq, Module.finrank_baseChange]

end Rank

end OAI.NumberTheory.Transcendence.IsBC
