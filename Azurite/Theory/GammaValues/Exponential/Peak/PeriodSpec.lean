/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Exponential/Peak/PeriodSpec.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.GammaValues.Exponential.Peak.Defs
public import Azurite.Theory.OddZeta.Curves.PeriodDefs

set_option linter.all false -- as in the upstream build

/-! # All peak periods are curve periods -/

@[expose] public section

namespace OAI.NumberTheory.ZetaValues.Exponential
open Drive

def PeakPeriods : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (ι : Type) [DecidableEq ι] [Fintype ι]
    (P : Peak K ι) (W : Vertex K ι), P.IsLetter W → ∀ i j, W.P i j ∈ Curves.periodField

end OAI.NumberTheory.ZetaValues.Exponential
