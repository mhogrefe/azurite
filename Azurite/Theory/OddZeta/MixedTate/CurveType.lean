/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/MixedTate/CurveType.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Curves.PeriodDefs
public import Azurite.Theory.OddZeta.Arith.Diophantine.Defs

set_option linter.all false -- as in the upstream build

/-!
A common source of the quantitative results over curve periods in papers 2
and 4. The measure here is strong enough for fixed degree (linear dependence
of log-distance bound on height), arbitrary algebraic coefficients and
growing degree.
-/

@[expose] public section

namespace OAI.NumberTheory.ZetaValues.MixedTate

def CurveType : Prop := Arith.LinearHybridDiophantineType Curves.periodField

end OAI.NumberTheory.ZetaValues.MixedTate
