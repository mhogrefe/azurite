/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Presentation/CellGeometry.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Presentation.Cell
public import Azurite.Theory.Schanuel.Schanuel.ShiftedLattice.Geodesic

set_option linter.all false -- as in the upstream build

/-!
# CAT instances for presentations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace Presentation

variable [Sound] {ι : Type} {W : Env ι}

instance {X : Reg ι} : CAT.Space (Space W X) := ShiftedLattice.isCAT

variable {X : ThermalReg W.thermalScale}

instance : CAT.Space (Cell W X) := ShiftedLattice.isCAT

@[simp]
theorem Cell.point_chord (x y : Cell W X) (t) :
    (CAT.chord x y t).point = CAT.chord x.point y.point t :=
  Cell.isometry_point.map_chord x y t
