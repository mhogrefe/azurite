/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Curves/Basic.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Analysis.Complex.Basic

set_option linter.all false -- as in the upstream build

/-! ## Basic naming conventions

The papers work with curves finite étale over punctured lines. Finite punctures are
indexed by a `Finset ℂ`. For path classes recall `.trans` is in chronological order
(not categorical order).
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Curves

/-- A punctured affine line. -/
abbrev U (S : Finset ℂ) : Set ℂ := (S : Set ℂ)ᶜ

lemma isOpen_U (S : Finset ℂ) : IsOpen (U S) := S.finite_toSet.isClosed.isOpen_compl

/-- Alias for path classes. -/
abbrev πpath {X : Type*} [TopologicalSpace X] := (Path.Homotopic.Quotient (X := X))

end OAI.NumberTheory.Transcendence.Curves
