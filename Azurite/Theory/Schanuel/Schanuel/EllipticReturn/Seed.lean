/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/EllipticReturn/Seed.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.EllipticReturn.Quadrilateral
public import Azurite.Theory.Schanuel.Schanuel.Return.Orbits
public import Azurite.Theory.Schanuel.Schanuel.ScalarTest.Basic

set_option linter.all false -- as in the upstream build

/-!
# The elliptic seed return lemma

The pair of activations fits the elliptic return quadrilaterals, in
macro distance at both full width and a high band. This uses a mesh
regime with digit scale N = o(k·√log k), in addition to k = o(N)
already in DigitScale.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn

open Return Filter
open scoped Topology

/-- Compatibility with elliptic return quadrilaterals. -/
def SeedReturn : Prop :=
  ∀ {ι : Type} [StateSpace.Facts] (M : DigitScale ι),
    Tendsto (fun i => (M.N i : ℝ) / (M.k i * √(M.r i))) M.U (𝓝 0) →
    ∀ {L : ι → ℕ}, L ≤ M.N → (∀ᶠ i in M.U, M.k i ≤ 2 ^ L i) →
    ∀ W : ScalarTest M,
      Fits M.U (Eligible M (L + M.N) (Register.pair (W.fullTest false) (W.fullTest true)))
