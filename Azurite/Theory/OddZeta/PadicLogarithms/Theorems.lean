/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Theorems.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

import Azurite.Theory.OddZeta.Arith.Diophantine.Fixed
public import Azurite.Theory.OddZeta.Arith.Diophantine.Transfer
public import Azurite.Theory.OddZeta.Arith.Geometry.Transfer
import Azurite.Theory.OddZeta.Arith.Geometry.Transference
import Azurite.Theory.OddZeta.Compiler.Core.Pack
public import Azurite.Theory.OddZeta.Compiler.Spec
import Azurite.Theory.OddZeta.PadicLogarithms.Consequences.GrossKuzmin
import Azurite.Theory.OddZeta.PadicLogarithms.Consequences.Leopoldt
public import Azurite.Theory.OddZeta.PadicLogarithms.Consequences.Measure
import Azurite.Theory.OddZeta.PadicLogarithms.Consequences.Reduction
import Azurite.Theory.OddZeta.PadicLogarithms.Consequences.Relations
import Azurite.Theory.OddZeta.PadicLogarithms.Consequences.Specialization
public import Azurite.Theory.OddZeta.PadicLogarithms.LocalLaw
import Azurite.Theory.OddZeta.PadicLogarithms.Proof
public import Azurite.Theory.OddZeta.PadicLogarithms.Spec.GrossKuzmin
public import Azurite.Theory.OddZeta.PadicLogarithms.Spec.Leopoldt
public import Azurite.Theory.OddZeta.PadicLogarithms.Spec.Main
public import Azurite.Theory.OddZeta.PadicLogarithms.Spec.Specialization
import Azurite.Theory.OddZeta.PadicLogarithms.Torus.Proof
public import Azurite.Theory.OddZeta.PadicLogarithms.Torus.Spec
public import Azurite.Theory.OddZeta.Mobile.Spec
import Azurite.Theory.OddZeta.Mobile.Transfer
import Azurite.Theory.OddZeta.Tensor.Diagonal.DiskPanel
import Azurite.Theory.OddZeta.Tensor.Diagonal.DiskRouting
public import Azurite.Theory.OddZeta.Tensor.Diagonal.DiskSpec
public import Azurite.Theory.OddZeta.Tensor.Diagonal.Final
public import Azurite.Theory.OddZeta.Tensor.Diagonal.GrammarSpec
import Azurite.Theory.OddZeta.Tensor.Diagonal.GrammarStep
public import Azurite.Theory.OddZeta.Tensor.Diagonal.Host
import Azurite.Theory.OddZeta.Tensor.Diagonal.HostSimulate
public import Azurite.Theory.OddZeta.Tensor.Diagonal.MesoSpec
public import Azurite.Theory.OddZeta.Tensor.Diagonal.PatchCrossing
import Azurite.Theory.OddZeta.Tensor.Diagonal.PatchFinish
public import Azurite.Theory.OddZeta.Tensor.Diagonal.PatchSpec
import Azurite.Theory.OddZeta.Tensor.Diagonal.PhaseA
import Azurite.Theory.OddZeta.Tensor.Diagonal.PhaseBOutput
import Azurite.Theory.OddZeta.Tensor.Diagonal.SeparatorConstruction
public import Azurite.Theory.OddZeta.Tensor.Diagonal.SeparatorGraded
import Azurite.Theory.OddZeta.Tensor.Diagonal.SeparatorMeso
import Azurite.Theory.OddZeta.Tensor.Diagonal.SeparatorNumeric
public import Azurite.Theory.OddZeta.Tensor.Diagonal.SeparatorSpec
import Azurite.Theory.OddZeta.Tensor.Diagonal.SeparatorTree
public import Azurite.Theory.OddZeta.Tensor.Dual.LaurentSpec
import Azurite.Theory.OddZeta.Tensor.Dual.Multiplicity
public import Azurite.Theory.OddZeta.Tensor.Robust.BlockSpec
import Azurite.Theory.OddZeta.Tensor.Robust.Final
public import Azurite.Theory.OddZeta.Tensor.Robust.Spec
import Azurite.Theory.OddZeta.Tensor.Sensor.Core
public import Azurite.Theory.OddZeta.Tensor.Sensor.Game
public import Azurite.Theory.OddZeta.Tensor.Sensor.Principle
import Azurite.Theory.OddZeta.Tensor.Sensor.Transfer
import Azurite.Theory.OddZeta.Tensor.Tropical.Crossing
import Azurite.Theory.OddZeta.Tensor.WireGeometry.Crossing
public import Azurite.Theory.OddZeta.Tensor.WireGeometry.Defs
import Azurite.Theory.OddZeta.Tensor.WireGeometry.Kirsz
public import Azurite.Theory.OddZeta.Tensor.WireGeometry.LogPrice
public import Azurite.Theory.OddZeta.MixedTate.Kalman
import Azurite.Theory.OddZeta.MixedTate.Kalman.Game
public import Azurite.Theory.OddZeta.MixedTate.Kalman.Reach
import Azurite.Theory.OddZeta.MixedTate.LoopD.Scales
public import Azurite.Theory.OddZeta.MixedTate.LoopD.World
public import Azurite.Theory.OddZeta.MixedTate.LoopD.WorldProof

set_option linter.all false -- as in the upstream build

/-! # Algebraic independence and regulators of p-adic logarithms -/

public section

theorem OAI.NumberTheory.ZetaValues.PadicLogarithms.Torus.Spec.assembled :
    OAI.NumberTheory.ZetaValues.PadicLogarithms.Torus.Spec :=
  @OAI.NumberTheory.ZetaValues.PadicLogarithms.Torus.Spec.assemblyStep

theorem OAI.NumberTheory.ZetaValues.Arith.TransferLaws.assembled :
    OAI.NumberTheory.ZetaValues.Arith.TransferLaws :=
  @OAI.NumberTheory.ZetaValues.Arith.TransferLaws.assemblyStep

theorem OAI.NumberTheory.ZetaValues.Tensor.WireGeometry.PriceGeometry.assembled :
    OAI.NumberTheory.ZetaValues.Tensor.WireGeometry.PriceGeometry :=
  @OAI.NumberTheory.ZetaValues.Tensor.WireGeometry.PriceGeometry.assemblyStep

theorem OAI.NumberTheory.ZetaValues.Tensor.WireGeometry.MetricResults.assembled :
    OAI.NumberTheory.ZetaValues.Tensor.WireGeometry.MetricResults :=
  @OAI.NumberTheory.ZetaValues.Tensor.WireGeometry.MetricResults.assemblyStep

theorem OAI.NumberTheory.ZetaValues.Tensor.Diagonal.HostDiagonal.assembled :
    OAI.NumberTheory.ZetaValues.Tensor.Diagonal.HostDiagonal :=
  @OAI.NumberTheory.ZetaValues.Tensor.Diagonal.Host.assemblyStep

theorem OAI.NumberTheory.ZetaValues.Tensor.Diagonal.CrossingImpliesPatch.assembled :
    OAI.NumberTheory.ZetaValues.Tensor.Diagonal.CrossingImpliesPatch :=
  @OAI.NumberTheory.ZetaValues.Tensor.Diagonal.CrossingImpliesPatch.assemblyStep

theorem OAI.NumberTheory.ZetaValues.Tensor.Diagonal.HasNames.assembled :
    OAI.NumberTheory.ZetaValues.Tensor.Diagonal.HasNames :=
  @OAI.NumberTheory.ZetaValues.Tensor.Diagonal.HasNames.assemblyStep

theorem OAI.NumberTheory.ZetaValues.Tensor.Diagonal.HasPanelCert.assembled :
    OAI.NumberTheory.ZetaValues.Tensor.Diagonal.HasPanelCert :=
  @OAI.NumberTheory.ZetaValues.Tensor.Diagonal.HasPanelCert.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Tensor.Diagonal.HasNames.assembled)

theorem OAI.NumberTheory.ZetaValues.Tensor.Diagonal.HasOpenLift.assembled :
    OAI.NumberTheory.ZetaValues.Tensor.Diagonal.HasOpenLift :=
  @OAI.NumberTheory.ZetaValues.Tensor.Diagonal.HasOpenLift.assemblyStep

theorem OAI.NumberTheory.ZetaValues.Tensor.Diagonal.SparseGenus.assembled :
    OAI.NumberTheory.ZetaValues.Tensor.Diagonal.SparseGenus :=
  @OAI.NumberTheory.ZetaValues.Tensor.Diagonal.SparseGenus.assemblyStep

theorem OAI.NumberTheory.ZetaValues.Tensor.Diagonal.HasSeparator.assembled :
    OAI.NumberTheory.ZetaValues.Tensor.Diagonal.HasSeparator :=
  @OAI.NumberTheory.ZetaValues.Tensor.Diagonal.HasSeparator.assemblyStep

theorem OAI.NumberTheory.ZetaValues.Tensor.Diagonal.PatchImpliesCompression.assembled :
    OAI.NumberTheory.ZetaValues.Tensor.Diagonal.PatchImpliesCompression :=
  @OAI.NumberTheory.ZetaValues.Tensor.Diagonal.PatchImpliesCompression.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Tensor.Diagonal.HasPanelCert.assembled)
    (@OAI.NumberTheory.ZetaValues.Tensor.Diagonal.HasOpenLift.assembled)
    (@OAI.NumberTheory.ZetaValues.Tensor.Diagonal.SparseGenus.assembled)
    (@OAI.NumberTheory.ZetaValues.Tensor.Diagonal.HasSeparator.assembled)

theorem OAI.NumberTheory.ZetaValues.Tensor.Diagonal.Graded.Numeric.assembled :
    OAI.NumberTheory.ZetaValues.Tensor.Diagonal.Graded.Numeric :=
  @OAI.NumberTheory.ZetaValues.Tensor.Diagonal.Graded.Numeric.assemblyStep

theorem OAI.NumberTheory.ZetaValues.Tensor.Diagonal.HasMeso.assembled :
    OAI.NumberTheory.ZetaValues.Tensor.Diagonal.HasMeso :=
  @OAI.NumberTheory.ZetaValues.Tensor.Diagonal.HasMeso.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Tensor.Diagonal.Graded.Numeric.assembled)

theorem OAI.NumberTheory.ZetaValues.Tensor.Diagonal.CompressionImpliesPhaseA.assembled :
    OAI.NumberTheory.ZetaValues.Tensor.Diagonal.CompressionImpliesPhaseA :=
  @OAI.NumberTheory.ZetaValues.Tensor.Diagonal.CompressionImpliesPhaseA.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Tensor.Diagonal.SparseGenus.assembled)
    (@OAI.NumberTheory.ZetaValues.Tensor.Diagonal.HasMeso.assembled)

theorem OAI.NumberTheory.ZetaValues.Tensor.Diagonal.CompressionImpliesPhaseB.assembled :
    OAI.NumberTheory.ZetaValues.Tensor.Diagonal.CompressionImpliesPhaseB :=
  @OAI.NumberTheory.ZetaValues.Tensor.Diagonal.Recut.assemblyStep

theorem OAI.NumberTheory.ZetaValues.Tensor.Diagonal.NoCrossing.assembled :
    OAI.NumberTheory.ZetaValues.Tensor.Diagonal.NoCrossing :=
  @OAI.NumberTheory.ZetaValues.Tensor.Diagonal.NoCrossing.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Tensor.Diagonal.HostDiagonal.assembled)
    (@OAI.NumberTheory.ZetaValues.Tensor.Diagonal.CrossingImpliesPatch.assembled)
    (@OAI.NumberTheory.ZetaValues.Tensor.Diagonal.PatchImpliesCompression.assembled)
    (@OAI.NumberTheory.ZetaValues.Tensor.Diagonal.CompressionImpliesPhaseA.assembled)
    (@OAI.NumberTheory.ZetaValues.Tensor.Diagonal.CompressionImpliesPhaseB.assembled)

theorem OAI.NumberTheory.ZetaValues.Tensor.BlockObstruction.assembled :
    OAI.NumberTheory.ZetaValues.Tensor.BlockObstruction :=
  @OAI.NumberTheory.ZetaValues.Tensor.Tropical.assemblyStepBlock
    (@OAI.NumberTheory.ZetaValues.Tensor.WireGeometry.PriceGeometry.assembled)
    (@OAI.NumberTheory.ZetaValues.Tensor.WireGeometry.MetricResults.assembled)
    (@OAI.NumberTheory.ZetaValues.Tensor.Diagonal.NoCrossing.assembled)

theorem OAI.NumberTheory.ZetaValues.Tensor.RobustPrice.assembled :
    OAI.NumberTheory.ZetaValues.Tensor.RobustPrice :=
  @OAI.NumberTheory.ZetaValues.Tensor.RobustPrice.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Tensor.BlockObstruction.assembled)

theorem OAI.NumberTheory.ZetaValues.Tensor.Dual.LaurentMultiplicity.assembled :
    OAI.NumberTheory.ZetaValues.Tensor.Dual.LaurentMultiplicity :=
  @OAI.NumberTheory.ZetaValues.Tensor.Dual.LaurentMultiplicity.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Arith.TransferLaws.assembled)
    (@OAI.NumberTheory.ZetaValues.Tensor.RobustPrice.assembled)

theorem OAI.NumberTheory.ZetaValues.Tensor.Sensor.SensorCore.assembled :
    OAI.NumberTheory.ZetaValues.Tensor.Sensor.SensorCore :=
  @OAI.NumberTheory.ZetaValues.Tensor.Sensor.SensorCore.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Tensor.Dual.LaurentMultiplicity.assembled)

theorem OAI.NumberTheory.ZetaValues.Tensor.Sensor.SensorStrong.assembled :
    OAI.NumberTheory.ZetaValues.Tensor.Sensor.SensorStrong :=
  @OAI.NumberTheory.ZetaValues.Tensor.Sensor.SensorStrong.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Tensor.Sensor.SensorCore.assembled)

theorem OAI.NumberTheory.ZetaValues.Tensor.Sensor.SensorPrinciple.assembled :
    OAI.NumberTheory.ZetaValues.Tensor.Sensor.SensorPrinciple :=
  @OAI.NumberTheory.ZetaValues.Tensor.Sensor.SensorPrinciple.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Tensor.Sensor.SensorStrong.assembled)

theorem OAI.NumberTheory.ZetaValues.Compiler.Principle.assembled :
    OAI.NumberTheory.ZetaValues.Compiler.Principle :=
  @OAI.NumberTheory.ZetaValues.Compiler.Principle.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Tensor.Sensor.SensorPrinciple.assembled)

theorem OAI.NumberTheory.ZetaValues.Mobile.MobilePrinciple.assembled :
    OAI.NumberTheory.ZetaValues.Mobile.MobilePrinciple :=
  @OAI.NumberTheory.ZetaValues.Mobile.MobilePrinciple.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Compiler.Principle.assembled)

theorem OAI.NumberTheory.ZetaValues.LoopD.WorldScales.assembled :
    OAI.NumberTheory.ZetaValues.LoopD.WorldScales :=
  @OAI.NumberTheory.ZetaValues.LoopD.WorldScales.assemblyStep

theorem OAI.NumberTheory.ZetaValues.LoopD.WorldLaw.assembled :
    OAI.NumberTheory.ZetaValues.LoopD.WorldLaw :=
  @OAI.NumberTheory.ZetaValues.LoopD.WorldLaw.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Mobile.MobilePrinciple.assembled)
    (@OAI.NumberTheory.ZetaValues.LoopD.WorldScales.assembled)

theorem OAI.NumberTheory.ZetaValues.MixedTate.Kalman.ReachLaw.assembled :
    OAI.NumberTheory.ZetaValues.MixedTate.Kalman.ReachLaw :=
  @OAI.NumberTheory.ZetaValues.MixedTate.Kalman.ReachLaw.assemblyStep

theorem OAI.NumberTheory.ZetaValues.MixedTate.Kalman.ControlLaw.assembled :
    OAI.NumberTheory.ZetaValues.MixedTate.Kalman.ControlLaw :=
  @OAI.NumberTheory.ZetaValues.MixedTate.Kalman.ControlLaw.assemblyStep
    (@OAI.NumberTheory.ZetaValues.MixedTate.Kalman.ReachLaw.assembled)

theorem OAI.NumberTheory.ZetaValues.PadicLogarithms.LocalLaw.assembled :
    OAI.NumberTheory.ZetaValues.PadicLogarithms.LocalLaw :=
  @OAI.NumberTheory.ZetaValues.PadicLogarithms.LocalLaw.assemblyStep
    (@OAI.NumberTheory.ZetaValues.PadicLogarithms.Torus.Spec.assembled)
    (@OAI.NumberTheory.ZetaValues.Mobile.MobilePrinciple.assembled)
    (@OAI.NumberTheory.ZetaValues.LoopD.WorldLaw.assembled)
    (@OAI.NumberTheory.ZetaValues.LoopD.WorldScales.assembled)
    (@OAI.NumberTheory.ZetaValues.MixedTate.Kalman.ControlLaw.assembled)

theorem OAI.NumberTheory.ZetaValues.PadicLogarithms.Independence.assembled :
    OAI.NumberTheory.ZetaValues.PadicLogarithms.Independence :=
  @OAI.NumberTheory.ZetaValues.PadicLogarithms.Independence.assemblyStep
    (@OAI.NumberTheory.ZetaValues.PadicLogarithms.LocalLaw.assembled)

theorem OAI.NumberTheory.ZetaValues.PadicLogarithms.Specialization.assembled :
    OAI.NumberTheory.ZetaValues.PadicLogarithms.Specialization :=
  @OAI.NumberTheory.ZetaValues.PadicLogarithms.Specialization.assemblyStep
    (@OAI.NumberTheory.ZetaValues.PadicLogarithms.Independence.assembled)

theorem OAI.NumberTheory.ZetaValues.PadicLogarithms.Relations.assembled :
    OAI.NumberTheory.ZetaValues.PadicLogarithms.Relations :=
  @OAI.NumberTheory.ZetaValues.PadicLogarithms.Relations.assemblyStep
    (@OAI.NumberTheory.ZetaValues.PadicLogarithms.Specialization.assembled)

theorem OAI.NumberTheory.ZetaValues.PadicLogarithms.Leopoldt.assembled :
    OAI.NumberTheory.ZetaValues.PadicLogarithms.Leopoldt :=
  @OAI.NumberTheory.ZetaValues.PadicLogarithms.Leopoldt.assemblyStep
    (@OAI.NumberTheory.ZetaValues.PadicLogarithms.Specialization.assembled)

theorem OAI.NumberTheory.ZetaValues.PadicLogarithms.GrossKuzmin.assembled :
    OAI.NumberTheory.ZetaValues.PadicLogarithms.GrossKuzmin :=
  @OAI.NumberTheory.ZetaValues.PadicLogarithms.GrossKuzmin.assemblyStep
    (@OAI.NumberTheory.ZetaValues.PadicLogarithms.Specialization.assembled)

theorem OAI.NumberTheory.ZetaValues.Arith.FiniteTransfer.assembled :
    OAI.NumberTheory.ZetaValues.Arith.FiniteTransfer :=
  @OAI.NumberTheory.ZetaValues.Arith.Dioph.assemblyStepFixed

theorem OAI.NumberTheory.ZetaValues.PadicLogarithms.LogsFiniteType.assembled :
    OAI.NumberTheory.ZetaValues.PadicLogarithms.LogsFiniteType :=
  @OAI.NumberTheory.ZetaValues.PadicLogarithms.LogsFiniteType.assemblyStep
    (@OAI.NumberTheory.ZetaValues.PadicLogarithms.LocalLaw.assembled)
    (@OAI.NumberTheory.ZetaValues.Arith.FiniteTransfer.assembled)

theorem OAI.NumberTheory.ZetaValues.PadicLogarithms.MeasureBound.assembled :
    OAI.NumberTheory.ZetaValues.PadicLogarithms.MeasureBound :=
  @OAI.NumberTheory.ZetaValues.PadicLogarithms.MeasureBound.assemblyStep
    (@OAI.NumberTheory.ZetaValues.PadicLogarithms.LogsFiniteType.assembled)
    (@OAI.NumberTheory.ZetaValues.PadicLogarithms.Independence.assembled)
    (@OAI.NumberTheory.ZetaValues.Arith.FiniteTransfer.assembled)

theorem OAI.NumberTheory.ZetaValues.PadicLogarithms.FourExponentials.assembled :
    OAI.NumberTheory.ZetaValues.PadicLogarithms.FourExponentials :=
  @OAI.NumberTheory.ZetaValues.PadicLogarithms.FourExponentials.assemblyStep
    (@OAI.NumberTheory.ZetaValues.PadicLogarithms.Specialization.assembled)
