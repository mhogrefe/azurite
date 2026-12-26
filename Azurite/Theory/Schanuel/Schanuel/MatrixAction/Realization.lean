/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/MatrixAction/Realization.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.ThermalSystem.TemperaturePair
public import Azurite.Theory.Schanuel.Schanuel.Broadcast.Transmission
public import Azurite.Theory.Schanuel.Schanuel.GHZ.Walsh
public import Azurite.Theory.Schanuel.Schanuel.Disk.Gauge
public import Azurite.Theory.Schanuel.Schanuel.Presentation.Drift

set_option linter.all false -- as in the upstream build

/-!
# Realization of matrix actions by transmission

An assembly node for exploiting holomorphic gates on the classical
ancient arena. GradedScaling the ThermalSystem module, four additional properties
of that engine (bit bound with constant C, unitary control on
temperature intervals, diagonal drift law, Gauge), a replication
pattern, and the embeddings of the arena states into a suitable
ultralimit (transmission).

Returns a MatrixAction at the replication parameter k with constant C.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace MatrixAction

open Presentation

class Realization : Prop where
  actionFamily {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w} {P : Pattern w} {C : ℝ}
    {B : Broadcast} {A : StateSpace} :
    w.temp = w.eps → E.TwoTempBound C → E.UnitCtrl → MatrixIso.DiagonalLaw E → Disk.Gauge E →
    Transmission E P B A → Nonempty (MatrixAction A P.k C)

end MatrixAction
end OAI.NumberTheory.Transcendence.Schanuel
