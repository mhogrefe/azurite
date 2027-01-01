/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Circuit/Interpolation.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.CAT.Interpolation
public import Azurite.Theory.Schanuel.Schanuel.Circuit.Basic

set_option linter.all false -- as in the upstream build

/-! Compatibility of circuits with circle interpolation. -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Schanuel.Circuit
open CAT

/-- Circuits respect W centers. -/
class PreservesInterpolation {R : Type*} [GateSystem R] (X : R → Type*) [Wires X]
    [∀ A, MetricSpace (X A)] [∀ A, WSpace (X A)] : Prop where
  wMap_run {A B : R} (g : A ⇝ B) : WMap (fun x : X A => run g x)
  wMap_pack {A B : R} : WMap₂ (fun (x : X A) (y : X B) => x ⊠ y)

end OAI.NumberTheory.Transcendence.Schanuel.Circuit
