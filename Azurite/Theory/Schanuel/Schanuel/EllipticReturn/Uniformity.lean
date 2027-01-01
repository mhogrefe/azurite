/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/EllipticReturn/Uniformity.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.EllipticReturn.Calibration
public import Azurite.Theory.Schanuel.Schanuel.Broadcast.TailTransport
public import Azurite.Theory.Schanuel.Schanuel.Leakage.Basic

set_option linter.all false -- as in the upstream build

/-!
# Uniform calibration on replicated registers

A single choice of parameters works for every admissible thermal system.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn
open Presentation CAT Circuit Leakage

/-- Uniform calibration for every compatible choice of parameters. -/
def UniformCalibration : Prop :=
  ∃ R : Rules, ∀ {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w} {P : Pattern w}
    {B : Broadcast} {A : StateSpace} [E.Buffered] [B.Buffered] [A.Buffered]
    [HasHol E] [TightFix E] (T : Transmission E P B A) [T.Buffered] (pal : RowMaps E.cold),
    pal.Tailed tailNorm → HasCalibration R A P.k

end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn
