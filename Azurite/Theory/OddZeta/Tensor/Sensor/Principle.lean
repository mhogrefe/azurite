/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Tensor/Sensor/Principle.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Tensor.Sensor.Game
public import Azurite.Theory.OddZeta.Tensor.Sensor.GateAPI

set_option linter.all false -- as in the upstream build

/-! # Sensor principle assembly interface

We derive the sensor from a separated, single-target core obligation. This way the
price/multiplicity argument does not need to know anything about the place transfer
argument; the interface is only the existence of an integral functional satisfying
some identities.
-/

public section
namespace OAI.NumberTheory.ZetaValues.Tensor.Sensor

/-- Core multiplicity obstruction (on the target's compact port sizes only). -/
class SensorCore : Prop where
  core (s : Target) : s.Admissible → Core s

/-- Sensor, also without the catalyst bound. -/
class SensorStrong : Prop where
  defender (s : Target) : s.Admissible → Nonempty (Defender s)

theorem SensorPrinciple.assemblyStep [SensorStrong] : SensorPrinciple :=
  ⟨fun s h => SensorStrong.defender s h.admissible⟩

end OAI.NumberTheory.ZetaValues.Tensor.Sensor
