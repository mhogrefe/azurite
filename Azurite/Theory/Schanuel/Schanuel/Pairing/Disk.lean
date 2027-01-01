/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Pairing/Disk.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Disk.System
public import Azurite.Theory.Schanuel.Schanuel.Calibration.Selection

set_option linter.all false -- as in the upstream build

/-!
# Disk instances in calibration clouds

`atHeat` applies to the environment at each selected calibration scale.
As in `CellIndex`, also supply low-priority instance aliases for
environments made with reducible constructors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing
open Presentation Circuit ShiftedLattice Calibration CAT

instance (priority := low) atHeat {p : Plan} (f : SelectedScales p) (i : f.I) (s : p.P) :
    Disk.AtHeat (f.env i s) :=
  ⟨rfl⟩

namespace CellIndex
variable [Sound] [HasCellAction] [Stabilize.{1, 1}] [Disk.HasSystem]
variable {ι : Type} {W : Env ι} [Disk.AtHeat W] {A : ThermalReg W.thermalScale}

@[reducible] instance (priority := low) wSpace :
    WSpace (Stable (R := no_index (ThermalReg W.thermalScale)) (Cell W) A) := by infer_instance

instance (priority := low) wOrder :
    WOrder (Stable (R := no_index (ThermalReg W.thermalScale)) (Cell W) A) := by infer_instance

instance (priority := low) diskSpace :
    DiskSpace (Stable (R := no_index (ThermalReg W.thermalScale)) (Cell W) A) := by infer_instance

end CellIndex
