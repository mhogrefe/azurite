/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Presentation/CellPush.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Presentation.CellAction
public import Azurite.Theory.Schanuel.Schanuel.Presentation.CellRelations

set_option linter.all false -- as in the upstream build

/-!
# Gates as pushes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Circuit

variable {ι : Type}

lemma MatrixIso.peer {w : ThermalScale ι} {A B : ThermalReg w} (g : A ⇝ B) :
    ComparableDims w A B :=
  ⟨Pace.fits_of_eq g.bulk_eq, Pace.fits_of_eq g.bulk_eq.symm⟩

variable {W : Env ι} [Sound] [HasCellAction] {A B : ThermalReg W.thermalScale}

lemma Cell.pushes_run (g : A ⇝ B) (x : Cell W A) :
    Pushes x (run g x) g.mat where
  peer := g.peer
  surj := g.surj
  push := (Cell.run_val g x).symm
