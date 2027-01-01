/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Exponential/Peak/One.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Curves.PeriodDefs
public import Azurite.Theory.OddZeta.Groups.RSys.Period
public import Azurite.Theory.GammaValues.MixedTate.AV.Realizes

set_option linter.all false -- as in the upstream build

/-!
# One-motivic periods are curve periods
-/

@[expose] public section
namespace OAI.NumberTheory.ZetaValues.MixedTate
open Groups

def OneMotivicCurvePeriods : Prop :=
  IsOneMotivic.periodField ≤ Curves.periodField

end OAI.NumberTheory.ZetaValues.MixedTate
