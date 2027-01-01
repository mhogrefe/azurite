/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Cylinder/UniformRule.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Cylinder.Basic
public import Azurite.Theory.Schanuel.Schanuel.Broadcast.TailTransport
public import Azurite.Theory.Schanuel.Schanuel.Leakage.Basic

set_option linter.all false -- as in the upstream build

/-!
# Cylinder-rule population

Assembly interface.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cylinder.UniformRule

open Circuit CAT Presentation Leakage

/-- Cylinder rule, uniform on arenas furnished with sufficiently compatible
RowMaps, Transmission and ThermalSystem. -/
def ExistsRule : Prop :=
  ∃ p, Rule p ∧
    ∀ {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w} {P : Pattern w}
      {B : Broadcast} {A : StateSpace} [E.Buffered] [B.Buffered] [A.Buffered]
      [HasHol E] [TightFix E] (T : Transmission E P B A) [T.Buffered] (pal : RowMaps E.cold),
      pal.Tailed tailNorm → p A P.k

end OAI.NumberTheory.Transcendence.Schanuel.Cylinder.UniformRule
