/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/MixedTate/CurveDrive.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Curves.PeriodDefs
public import Azurite.Theory.OddZeta.Drive.Defs
public import Azurite.Theory.OddZeta.Groups.MatrixField

set_option linter.all false -- as in the upstream build

/-!
# Quantitative input on curve periods

Capture any finite list in the field of a single drive comparison matrix
with polynomial gate thresholds.
-/

@[expose] public section

namespace OAI.NumberTheory.ZetaValues.MixedTate

def CurveDriveSpec : Prop :=
  ∀ (α : Type) [Finite α] (x : α → ℂ), (∀ i, x i ∈ Curves.periodField) →
  ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K)
    (ι : Type) (_ : DecidableEq ι) (_ : Fintype ι) (V : Drive.Vertex K ι),
    V.Ready True ∧ Continuous V.gal ∧ ∀ i, x i ∈ Groups.matrixField qbar V.P

end OAI.NumberTheory.ZetaValues.MixedTate
