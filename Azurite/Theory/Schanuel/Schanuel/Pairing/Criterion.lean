/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Pairing/Criterion.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Pairing.Disk
public import Azurite.Theory.Schanuel.Schanuel.Pairing.DiskCriterion
public import Azurite.Theory.Schanuel.Schanuel.GHZ.CoreStates
public import Azurite.Theory.Schanuel.Schanuel.ModeTests.RowAgreement

set_option linter.all false -- as in the upstream build

/-!
# Detection in calibration

This assertion packages arithmetic detection of disk centers for the calibration
system and engines.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Pairing

open Calibration Presentation Circuit GHZ

/-- Family of thermal systems supplied by the template. -/
abbrev canonical [Sound] [HasCellAction] [Stabilize.{1, 1}] [Disk.HasSystem]
    {p : Plan} (f : SelectedScales p) (T : ∀ i s, System (f.env i s)) : StateFamily f :=
  fun i s => (T i s).motor

def ClosedPairs.Universal : Prop :=
  ∀ [Sound] [HasCellAction] [Stabilize.{1, 1}] [Disk.HasSystem]
    (p : Plan) (f : SelectedScales p), f.Focus → ModeTests.Matched f →
  ∀ (T : ∀ i s, System (f.env i s)) (w : Waist p),
    ∃ H : ClosedPairs f w (canonical f T), H.Detect
