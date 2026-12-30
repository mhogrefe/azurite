/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Proofs/ZetaAndExponentials.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Curves.Integrals.Frame
public import Azurite.Theory.OddZeta.Drive.Operations
import Azurite.Theory.OddZeta.Drive.Closure
import Azurite.Theory.OddZeta.Drive.Path
import Azurite.Theory.OddZeta.Proofs.CurvePeriodFoundations

set_option linter.all false -- as in the upstream build

/-! # Zeta And Exponentials -/

public section

theorem OAI.NumberTheory.ZetaValues.Drive.Closure.assembled :
    OAI.NumberTheory.ZetaValues.Drive.Closure :=
  @OAI.NumberTheory.ZetaValues.Drive.assemblyStepClosure

theorem OAI.NumberTheory.ZetaValues.Curves.CoverReadyQual.assembled :
    OAI.NumberTheory.ZetaValues.Curves.CoverReadyQual :=
  @OAI.NumberTheory.ZetaValues.Drive.Path.assemblyStepReadyQual
    (@OAI.NumberTheory.ZetaValues.Curves.ProGalois.assembled)
    (@OAI.NumberTheory.ZetaValues.Curves.Perfect.assembled)
    (@OAI.NumberTheory.ZetaValues.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.ZetaValues.Curves.Cover.FrameSheets.assembled)
    (@OAI.NumberTheory.ZetaValues.Curves.Cover.WindowKit.assembled)
    (@OAI.NumberTheory.ZetaValues.Curves.Cover.HasTransferQual.assembled)
    (@OAI.NumberTheory.ZetaValues.Curves.Continuation.ContinuationClaim.assembled)
