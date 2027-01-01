/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

import Azurite.Theory.Schanuel.Tensor.Diagonal.DiskPanel
import Azurite.Theory.Schanuel.Tensor.Diagonal.DiskRouting
public import Azurite.Theory.Schanuel.Tensor.Diagonal.DiskSpec
public import Azurite.Theory.Schanuel.Tensor.Diagonal.Final
import Azurite.Theory.Schanuel.Tensor.Diagonal.GrammarStep
import Azurite.Theory.Schanuel.Tensor.Diagonal.HostSimulate
public import Azurite.Theory.Schanuel.Tensor.Diagonal.MesoSpec
import Azurite.Theory.Schanuel.Tensor.Diagonal.PatchFinish
import Azurite.Theory.Schanuel.Tensor.Diagonal.PhaseA
import Azurite.Theory.Schanuel.Tensor.Diagonal.PhaseBOutput
import Azurite.Theory.Schanuel.Tensor.Diagonal.SeparatorConstruction
import Azurite.Theory.Schanuel.Tensor.Diagonal.SeparatorMeso
import Azurite.Theory.Schanuel.Tensor.Diagonal.SeparatorNumeric
public import Azurite.Theory.Schanuel.Tensor.Robust.BlockSpec
import Azurite.Theory.Schanuel.Tensor.Robust.Final
public import Azurite.Theory.Schanuel.Tensor.Robust.Spec
import Azurite.Theory.Schanuel.Tensor.Tropical.Crossing
import Azurite.Theory.Schanuel.Tensor.WireGeometry.Crossing
import Azurite.Theory.Schanuel.Tensor.WireGeometry.Kirsz
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Norm.Transitivity

set_option linter.all false -- as in the upstream build

/-! # Algebraic independence and regulators of p-adic logarithms -/

public section

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasNames.assemblyStep)

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasPanelCert.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasOpenLift.assemblyStep)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assemblyStep)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasSeparator.assemblyStep)

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Graded.Numeric.assemblyStep)

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA.final
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assemblyStep)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.HasMeso.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assembled :
    OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing :=
  @OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.assemblyStep)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assemblyStep)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assembled)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.assemblyStep)

theorem OAI.NumberTheory.Transcendence.Tensor.BlockObstruction.assembled :
    OAI.NumberTheory.Transcendence.Tensor.BlockObstruction :=
  @OAI.NumberTheory.Transcendence.Tensor.Tropical.assemblyStepBlock
    (@OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry.assemblyStep)
    (@OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assemblyStep)
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.NoCrossing.assembled)

theorem OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assembled :
    OAI.NumberTheory.Transcendence.Tensor.RobustPrice :=
  @OAI.NumberTheory.Transcendence.Tensor.RobustPrice.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.BlockObstruction.assembled)
