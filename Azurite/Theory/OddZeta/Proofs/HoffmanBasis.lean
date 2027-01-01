/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Proofs/HoffmanBasis.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.MixedTate.Hoffman.Actor
public import Azurite.Theory.OddZeta.MixedTate.Hoffman.Defs
public import Azurite.Theory.OddZeta.MixedTate.LoopD.Drive
public import Azurite.Theory.OddZeta.MixedTate.LoopD.Engine
public import Azurite.Theory.OddZeta.MixedTate.LoopD.Qual
import Azurite.Theory.OddZeta.MixedTate.Actor.Proof
import Azurite.Theory.OddZeta.MixedTate.Hoffman.Independence
import Azurite.Theory.OddZeta.MixedTate.LoopD.Scales
import Azurite.Theory.OddZeta.MixedTate.LoopD.Transfer
import Azurite.Theory.OddZeta.PadicLogarithms.Theorems
import Azurite.Theory.OddZeta.Proofs.CurvePeriodFoundations
import Azurite.Theory.OddZeta.Proofs.ZetaAndExponentials

set_option linter.all false -- as in the upstream build

/-! # Hoffman Basis -/

public section

theorem OAI.NumberTheory.ZetaValues.LoopD.Engine.EngineScales.assembled :
    OAI.NumberTheory.ZetaValues.LoopD.Engine.EngineScales :=
  @OAI.NumberTheory.ZetaValues.LoopD.Engine.EngineScales.assemblyStep

theorem OAI.NumberTheory.ZetaValues.LoopD.DRigid.assembled :
    OAI.NumberTheory.ZetaValues.LoopD.DRigid :=
  @OAI.NumberTheory.ZetaValues.LoopD.DRigid.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Drive.Closure.assembled)
    (@OAI.NumberTheory.ZetaValues.LoopD.Engine.EngineScales.assembled)
    (@OAI.NumberTheory.ZetaValues.LoopD.WorldLaw.assembled)
    (@OAI.NumberTheory.ZetaValues.MixedTate.Kalman.ControlLaw.assembled)

theorem OAI.NumberTheory.ZetaValues.LoopD.DQual.assembled :
    OAI.NumberTheory.ZetaValues.LoopD.DQual :=
  @OAI.NumberTheory.ZetaValues.LoopD.DQual.assemblyStep
    (@OAI.NumberTheory.ZetaValues.LoopD.DRigid.assembled)

theorem OAI.NumberTheory.ZetaValues.MixedTate.Hoffman.ActorAssembly.assembled :
    OAI.NumberTheory.ZetaValues.MixedTate.Hoffman.ActorAssembly :=
  @OAI.NumberTheory.ZetaValues.MixedTate.Hoffman.ActorAssembly.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.ZetaValues.Curves.Perfect.assembled)
    (@OAI.NumberTheory.ZetaValues.Curves.FreeLine.assembled)
    (@OAI.NumberTheory.ZetaValues.Curves.ProGalois.assembled)
    (@OAI.NumberTheory.ZetaValues.Drive.Closure.assembled)
    (@OAI.NumberTheory.ZetaValues.Curves.CoverReadyQual.assembled)
    (@OAI.NumberTheory.ZetaValues.LoopD.DQual.assembled)

theorem OAI.NumberTheory.ZetaValues.MixedTate.Hoffman.HoffmanBasis.assembled :
    OAI.NumberTheory.ZetaValues.MixedTate.Hoffman.HoffmanBasis :=
  @OAI.NumberTheory.ZetaValues.MixedTate.Hoffman.HoffmanBasis.assemblyStep
    (@OAI.NumberTheory.ZetaValues.MixedTate.Hoffman.ActorAssembly.assembled)

theorem OAI.NumberTheory.ZetaValues.MixedTate.Hoffman.FreeGenerators.assembled :
    OAI.NumberTheory.ZetaValues.MixedTate.Hoffman.FreeGenerators :=
  @OAI.NumberTheory.ZetaValues.MixedTate.Hoffman.FreeGenerators.assemblyStep
    (@OAI.NumberTheory.ZetaValues.MixedTate.Hoffman.ActorAssembly.assembled)

theorem OAI.NumberTheory.ZetaValues.MixedTate.Hoffman.PiOddIndependent.assembled :
    OAI.NumberTheory.ZetaValues.MixedTate.Hoffman.PiOddIndependent :=
  @OAI.NumberTheory.ZetaValues.MixedTate.Hoffman.PiOddIndependent.assemblyStep
    (@OAI.NumberTheory.ZetaValues.MixedTate.Hoffman.FreeGenerators.assembled)
