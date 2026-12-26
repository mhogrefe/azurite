/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Pairing/Index.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Presentation.CellAction

set_option linter.all false -- as in the upstream build

/-!
# Instance indexing convenience for cell spaces

Search for e.g. `Wires (Cell W)` can miss the ordinary instance
when W is a reducible constructor (such as a calibration
environment); avoid indexing on the post type derived from W.
These are low-priority aliases, definitionally the same instances.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing.CellIndex

open Circuit Presentation

variable {ι : Type} (W : Env ι) [Sound] [HasCellAction]

@[reducible] instance (priority := low) wires :
    Wires (R := no_index (ThermalReg W.thermalScale)) (Cell W) := HasCellAction.wires W

@[reducible] instance (priority := low) anchor :
    Anchor (R := no_index (ThermalReg W.thermalScale)) (Cell W) := by infer_instance

instance (priority := low) rig :
    IsometricGates (R := no_index (ThermalReg W.thermalScale)) (Cell W) := by infer_instance

instance (priority := low) market :
    LatticeAction (R := no_index (ThermalReg W.thermalScale)) (Cell W) := by infer_instance

end OAI.NumberTheory.Transcendence.Schanuel.Pairing.CellIndex
