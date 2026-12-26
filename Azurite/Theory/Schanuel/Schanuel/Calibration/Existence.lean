/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Calibration/Existence.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.ThermalSystem.Calibration
public import Azurite.Theory.Schanuel.Schanuel.Pairing.DiskCriterion

set_option linter.all false -- as in the upstream build

/-!
# CalibrationExists Calibration Theorem

We can choose thermal systems in each packet admitting arithmetic
calibration, in the form of detection bounds for W-disk families
whose two-circle samples admit arithmetic constructions.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Schanuel.Calibration

open Places Pairing

def CalibrationExists : Prop :=
  ∃ good : Law → Prop, Adjustable good ∧
  ∀ p : Plan, (∀ n, good (p.μ n)) →
  ∃ (f : SelectedScales p) (E : StateFamily f),
    f.Focus ∧
    (∀ i s, Nonempty (E i s).Kit) ∧
    ∀ w : Waist p, ∃ H : ClosedPairs f w E, H.Detect

end OAI.NumberTheory.Transcendence.Schanuel.Calibration
