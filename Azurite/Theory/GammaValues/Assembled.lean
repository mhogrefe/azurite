/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Proofs/*.lean`: the theorems that `EP.GammaLabels.assembled` needs),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.GammaValues.Geo.Limit.Approximation
public import Azurite.Theory.GammaValues.Arith.Geometry.Count
public import Azurite.Theory.GammaValues.Curves.Scheme.GenerationStep
public import Azurite.Theory.GammaValues.Exponential.Braid.Obstruction
public import Azurite.Theory.GammaValues.Exponential.CM.Classify
public import Azurite.Theory.GammaValues.Exponential.CM.Conjugation
public import Azurite.Theory.GammaValues.Exponential.CM.Motion
public import Azurite.Theory.GammaValues.Exponential.CM.Realize
public import Azurite.Theory.GammaValues.Exponential.CM.Rectangle
public import Azurite.Theory.GammaValues.Exponential.CM.System
public import Azurite.Theory.GammaValues.Exponential.Displacement.Character
public import Azurite.Theory.GammaValues.Exponential.Displacement.CharacterInputs
public import Azurite.Theory.GammaValues.Exponential.Displacement.Path
public import Azurite.Theory.GammaValues.Exponential.Fields.BetaPeriod
public import Azurite.Theory.GammaValues.Exponential.Fields.EPSpecial
public import Azurite.Theory.GammaValues.Exponential.Instructions.Obstruction
public import Azurite.Theory.GammaValues.Exponential.Lift.Close
public import Azurite.Theory.GammaValues.Exponential.Peak.Geometry
public import Azurite.Theory.GammaValues.Exponential.Peak.PathStep
public import Azurite.Theory.GammaValues.Exponential.Probe.Global
public import Azurite.Theory.GammaValues.Exponential.Probe.Numeric
public import Azurite.Theory.GammaValues.Exponential.Probe.Primes
public import Azurite.Theory.GammaValues.Exponential.Readout.Final
public import Azurite.Theory.GammaValues.Exponential.Siegel.BasisBounds
public import Azurite.Theory.GammaValues.Exponential.Siegel.Observable
public import Azurite.Theory.GammaValues.Exponential.Siegel.Polar
public import Azurite.Theory.GammaValues.Exponential.Siegel.Rational
public import Azurite.Theory.GammaValues.Exponential.Siegel.RectPeriod
public import Azurite.Theory.GammaValues.Exponential.Siegel.Rectangle
public import Azurite.Theory.GammaValues.Geo.An.Algebraize
public import Azurite.Theory.GammaValues.Geo.An.Chow
public import Azurite.Theory.GammaValues.Geo.An.Connectivity
public import Azurite.Theory.GammaValues.Geo.An.CutOut
public import Azurite.Theory.GammaValues.Geo.An.ParamSmooth
public import Azurite.Theory.GammaValues.Geo.An.Propagation
public import Azurite.Theory.GammaValues.Geo.Theta.Arithmetic
public import Azurite.Theory.GammaValues.Geo.Theta.Compare
public import Azurite.Theory.GammaValues.Geo.Theta.Marking
public import Azurite.Theory.GammaValues.Geo.Theta.Realize
public import Azurite.Theory.GammaValues.Geo.Theta.Spread
public import Azurite.Theory.GammaValues.MixedTate.AV.AppellProof
public import Azurite.Theory.GammaValues.MixedTate.AV.Atiyah
public import Azurite.Theory.GammaValues.MixedTate.AV.Division
public import Azurite.Theory.GammaValues.MixedTate.AV.GeomProof
public import Azurite.Theory.GammaValues.MixedTate.AV.HomProof
public import Azurite.Theory.GammaValues.MixedTate.AV.NFProof
public import Azurite.Theory.GammaValues.MixedTate.AV.ThetaWeil
public import Azurite.Theory.GammaValues.MixedTate.AV.UVEProof
public import Azurite.Theory.GammaValues.MixedTate.AV.XConnectivity
public import Azurite.Theory.GammaValues.MixedTate.AV.XExponential
public import Azurite.Theory.GammaValues.Tensor.Dual.Transfer
public import Azurite.Theory.OddZeta.Curves.Paths.Affine
public import Azurite.Theory.OddZeta.Curves.Shrink
public import Azurite.Theory.OddZeta.PadicLogarithms.Theorems
public import Azurite.Theory.OddZeta.Proofs.CurvePeriodFoundations
public import Azurite.Theory.OddZeta.Proofs.ZetaAndExponentials
public import Azurite.Theory.OddZeta.Tensor.Dual.Multiplicity

set_option linter.all false -- as in the upstream build

@[expose] public section

/-!
# The assembly of the Gamma labels

The upstream library proves its results as `assemblyStep` theorems between `Prop`-valued structures and puts them together in
the files of `Proofs/`.  This file holds the part of that assembly below
`OAI.NumberTheory.ZetaValues.Exponential.EP.GammaLabels.assembled`, in the upstream order of dependence; the theorems that the
odd zeta values needed already are in `Theory/OddZeta/Proofs/` and `Theory/OddZeta/PadicLogarithms/Theorems.lean`.
-/

theorem OAI.NumberTheory.ZetaValues.Analytic.Connectivity.assembled :
    OAI.NumberTheory.ZetaValues.Analytic.Connectivity :=
  @OAI.NumberTheory.ZetaValues.Analytic.Connectivity.assemblyStep

theorem OAI.NumberTheory.ZetaValues.AGp.FibreConnectivity.assembled :
    OAI.NumberTheory.ZetaValues.AGp.FibreConnectivity :=
  @OAI.NumberTheory.ZetaValues.AGp.FibreConnectivity.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Analytic.Connectivity.assembled)

theorem OAI.NumberTheory.ZetaValues.AGp.ExpTheory.assembled :
    OAI.NumberTheory.ZetaValues.AGp.ExpTheory :=
  @OAI.NumberTheory.ZetaValues.AGp.ExpTheory.assemblyStep
    (@OAI.NumberTheory.ZetaValues.AGp.FibreConnectivity.assembled)

theorem OAI.NumberTheory.ZetaValues.Exponential.Siegel.RealizeType.assembled :
    OAI.NumberTheory.ZetaValues.Exponential.Siegel.RealizeType :=
  @OAI.NumberTheory.ZetaValues.Exponential.Siegel.RealizeType.assemblyStep

theorem OAI.NumberTheory.ZetaValues.Analytic.SmoothChow.assembled :
    OAI.NumberTheory.ZetaValues.Analytic.SmoothChow :=
  @OAI.NumberTheory.ZetaValues.Analytic.SmoothChow.assemblyStep

theorem OAI.NumberTheory.ZetaValues.Analytic.ParamSmooth.assembled :
    OAI.NumberTheory.ZetaValues.Analytic.ParamSmooth :=
  @OAI.NumberTheory.ZetaValues.Analytic.ParamSmooth.assemblyStep

theorem OAI.NumberTheory.ZetaValues.Analytic.PropagateConnected.assembled :
    OAI.NumberTheory.ZetaValues.Analytic.PropagateConnected :=
  @OAI.NumberTheory.ZetaValues.Analytic.PropagateConnected.assemblyStep

theorem OAI.NumberTheory.ZetaValues.Arith.GonLaws.assembled.{«u»} :
    OAI.NumberTheory.ZetaValues.Arith.GonLaws.{«u»} :=
  @OAI.NumberTheory.ZetaValues.Arith.GonLaws.assemblyStep.{«u»}

theorem OAI.NumberTheory.ZetaValues.Exponential.Siegel.BasisBounds.assembled.{«u»} :
    OAI.NumberTheory.ZetaValues.Exponential.Siegel.BasisBounds.{«u»} :=
  @OAI.NumberTheory.ZetaValues.Exponential.Siegel.BasisBounds.assemblyStep.{«u»}
    (@OAI.NumberTheory.ZetaValues.Arith.GonLaws.assembled.{«u»})

theorem OAI.NumberTheory.ZetaValues.Exponential.Siegel.SliceThetaUniform.assembled :
    OAI.NumberTheory.ZetaValues.Exponential.Siegel.SliceThetaUniform :=
  @OAI.NumberTheory.ZetaValues.Exponential.Siegel.SliceThetaUniform.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Exponential.Siegel.BasisBounds.assembled.{0})

theorem OAI.NumberTheory.ZetaValues.Exponential.Siegel.FullThetaUniform.assembled :
    OAI.NumberTheory.ZetaValues.Exponential.Siegel.FullThetaUniform :=
  @OAI.NumberTheory.ZetaValues.Exponential.Siegel.FullThetaUniform.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Exponential.Siegel.SliceThetaUniform.assembled)

theorem OAI.NumberTheory.ZetaValues.Theta.LiftRatio.assembled :
    OAI.NumberTheory.ZetaValues.Theta.LiftRatio :=
  @OAI.NumberTheory.ZetaValues.Theta.LiftRatio.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Analytic.SmoothChow.assembled)
    (@OAI.NumberTheory.ZetaValues.Analytic.ParamSmooth.assembled)
    (@OAI.NumberTheory.ZetaValues.Analytic.PropagateConnected.assembled)
    (@OAI.NumberTheory.ZetaValues.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.ZetaValues.Exponential.Siegel.FullThetaUniform.assembled)

theorem OAI.NumberTheory.ZetaValues.Analytic.AlgebraizeEmbedding.assembled :
    OAI.NumberTheory.ZetaValues.Analytic.AlgebraizeEmbedding :=
  @OAI.NumberTheory.ZetaValues.Analytic.AlgebraizeEmbedding.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Analytic.SmoothChow.assembled)
    (@OAI.NumberTheory.ZetaValues.Analytic.ParamSmooth.assembled)

theorem OAI.NumberTheory.ZetaValues.Analytic.AlgebraizeMap.assembled :
    OAI.NumberTheory.ZetaValues.Analytic.AlgebraizeMap :=
  @OAI.NumberTheory.ZetaValues.Analytic.AlgebraizeMap.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Analytic.AlgebraizeEmbedding.assembled)

theorem OAI.NumberTheory.ZetaValues.AGp.HomTheory.assembled :
    OAI.NumberTheory.ZetaValues.AGp.HomTheory :=
  @OAI.NumberTheory.ZetaValues.AGp.HomTheory.assemblyStep
    (@OAI.NumberTheory.ZetaValues.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.ZetaValues.Analytic.AlgebraizeMap.assembled)

theorem OAI.NumberTheory.ZetaValues.Exponential.Siegel.CMArithmetic.assembled :
    OAI.NumberTheory.ZetaValues.Exponential.Siegel.CMArithmetic :=
  @OAI.NumberTheory.ZetaValues.Theta.assemblyStepCMArithmetic
    (@OAI.NumberTheory.ZetaValues.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.ZetaValues.Theta.LiftRatio.assembled)
    (@OAI.NumberTheory.ZetaValues.AGp.HomTheory.assembled)

theorem OAI.NumberTheory.ZetaValues.Theta.RealizePoints.assembled :
    OAI.NumberTheory.ZetaValues.Theta.RealizePoints :=
  @OAI.NumberTheory.ZetaValues.Theta.RealizePoints.assemblyStep
    (@OAI.NumberTheory.ZetaValues.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.ZetaValues.Analytic.SmoothChow.assembled)
    (@OAI.NumberTheory.ZetaValues.Analytic.ParamSmooth.assembled)
    (@OAI.NumberTheory.ZetaValues.Analytic.PropagateConnected.assembled)

theorem OAI.NumberTheory.ZetaValues.Theta.Algebraize.assembled :
    OAI.NumberTheory.ZetaValues.Theta.Algebraize :=
  @OAI.NumberTheory.ZetaValues.Theta.Algebraize.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Theta.RealizePoints.assembled)

theorem OAI.NumberTheory.ZetaValues.AGp.AppellTheory.assembled :
    OAI.NumberTheory.ZetaValues.AGp.AppellTheory :=
  @OAI.NumberTheory.ZetaValues.AGp.AppellTheory.assemblyStep
    (@OAI.NumberTheory.ZetaValues.AGp.ExpTheory.assembled)

theorem OAI.NumberTheory.ZetaValues.AGp.AtiyahTheory.assembled :
    OAI.NumberTheory.ZetaValues.AGp.AtiyahTheory :=
  @OAI.NumberTheory.ZetaValues.AGp.AtiyahTheory.assemblyStep
    (@OAI.NumberTheory.ZetaValues.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.ZetaValues.AGp.AppellTheory.assembled)

theorem OAI.NumberTheory.ZetaValues.AGp.AVUVETheory.assembled :
    OAI.NumberTheory.ZetaValues.AGp.AVUVETheory :=
  @OAI.NumberTheory.ZetaValues.AGp.AVUVETheory.assemblyStep
    (@OAI.NumberTheory.ZetaValues.AGp.AtiyahTheory.assembled)
    (@OAI.NumberTheory.ZetaValues.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.ZetaValues.Analytic.AlgebraizeMap.assembled)

theorem OAI.NumberTheory.ZetaValues.UVETheory.assembled :
    OAI.NumberTheory.ZetaValues.UVETheory :=
  @OAI.NumberTheory.ZetaValues.UVETheory.assemblyStep
    (@OAI.NumberTheory.ZetaValues.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.ZetaValues.AGp.AVUVETheory.assembled)

theorem OAI.NumberTheory.ZetaValues.Exponential.CMFacts.assembled :
    OAI.NumberTheory.ZetaValues.Exponential.CMFacts :=
  @OAI.NumberTheory.ZetaValues.Exponential.CMFacts.assemblyStep
    (@OAI.NumberTheory.ZetaValues.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.ZetaValues.Exponential.Siegel.RealizeType.assembled)
    (@OAI.NumberTheory.ZetaValues.Exponential.Siegel.CMArithmetic.assembled)
    (@OAI.NumberTheory.ZetaValues.Theta.Algebraize.assembled)
    (@OAI.NumberTheory.ZetaValues.AGp.HomTheory.assembled)
    (@OAI.NumberTheory.ZetaValues.UVETheory.assembled)

theorem OAI.NumberTheory.ZetaValues.AGp.PairTheory.assembled :
    OAI.NumberTheory.ZetaValues.AGp.PairTheory :=
  @OAI.NumberTheory.ZetaValues.AGp.PairTheory.assemblyStep
    (@OAI.NumberTheory.ZetaValues.AGp.AtiyahTheory.assembled)
    (@OAI.NumberTheory.ZetaValues.AGp.ExpTheory.assembled)

theorem OAI.NumberTheory.ZetaValues.Theta.Derivative.assembled :
    OAI.NumberTheory.ZetaValues.Theta.Derivative :=
  @OAI.NumberTheory.ZetaValues.Theta.Derivative.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Theta.Algebraize.assembled)
    (@OAI.NumberTheory.ZetaValues.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.ZetaValues.AGp.HomTheory.assembled)

theorem OAI.NumberTheory.ZetaValues.Exponential.Siegel.RectFamily.assembled :
    OAI.NumberTheory.ZetaValues.Exponential.Siegel.RectFamily :=
  @OAI.NumberTheory.ZetaValues.Exponential.Siegel.RectFamily.assemblyStep

theorem OAI.NumberTheory.ZetaValues.Exponential.Siegel.RectPeriod.assembled :
    OAI.NumberTheory.ZetaValues.Exponential.Siegel.RectPeriod :=
  @OAI.NumberTheory.ZetaValues.Exponential.Siegel.RectPeriod.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Exponential.Siegel.BasisBounds.assembled.{0})
    (@OAI.NumberTheory.ZetaValues.Exponential.Siegel.RectFamily.assembled)
    (@OAI.NumberTheory.ZetaValues.Exponential.Siegel.CMArithmetic.assembled)

theorem OAI.NumberTheory.ZetaValues.Exponential.CMRelations.assembled :
    OAI.NumberTheory.ZetaValues.Exponential.CMRelations :=
  @OAI.NumberTheory.ZetaValues.Exponential.CMRelations.assemblyStep
    (@OAI.NumberTheory.ZetaValues.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.ZetaValues.AGp.HomTheory.assembled)
    (@OAI.NumberTheory.ZetaValues.UVETheory.assembled)
    (@OAI.NumberTheory.ZetaValues.AGp.PairTheory.assembled)
    (@OAI.NumberTheory.ZetaValues.Theta.Algebraize.assembled)
    (@OAI.NumberTheory.ZetaValues.Theta.Derivative.assembled)
    (@OAI.NumberTheory.ZetaValues.Exponential.Siegel.RectPeriod.assembled)
    (@OAI.NumberTheory.ZetaValues.Exponential.CMFacts.assembled)

theorem OAI.NumberTheory.ZetaValues.AGp.GeometryTheory.assembled :
    OAI.NumberTheory.ZetaValues.AGp.GeometryTheory :=
  @OAI.NumberTheory.ZetaValues.AGp.GeometryTheory.assemblyStep

theorem OAI.NumberTheory.ZetaValues.Exponential.PeakGeometry.assembled :
    OAI.NumberTheory.ZetaValues.Exponential.PeakGeometry :=
  @OAI.NumberTheory.ZetaValues.Exponential.PeakGeometry.assemblyStep
    (@OAI.NumberTheory.ZetaValues.AGp.ExpTheory.assembled)

theorem OAI.NumberTheory.ZetaValues.AGp.DivisionTheory.assembled :
    OAI.NumberTheory.ZetaValues.AGp.DivisionTheory :=
  @OAI.NumberTheory.ZetaValues.AGp.DivisionTheory.assemblyStep

theorem OAI.NumberTheory.ZetaValues.Curves.Shrinking.assembled :
    OAI.NumberTheory.ZetaValues.Curves.Shrinking :=
  @OAI.NumberTheory.ZetaValues.Curves.Shrinking.assemblyStep

theorem OAI.NumberTheory.ZetaValues.Curves.FreeCurve.assembled :
    OAI.NumberTheory.ZetaValues.Curves.FreeCurve :=
  @OAI.NumberTheory.ZetaValues.Curves.FreeCurve.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.ZetaValues.Curves.Shrinking.assembled)

theorem OAI.NumberTheory.ZetaValues.Curves.CurvePathGeneration.assembled :
    OAI.NumberTheory.ZetaValues.Curves.CurvePathGeneration :=
  @OAI.NumberTheory.ZetaValues.Curves.CurvePathGeneration.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Curves.CurveComponents.assembled)
    (@OAI.NumberTheory.ZetaValues.Analytic.Connectivity.assembled)

theorem OAI.NumberTheory.ZetaValues.Spread.BasicFacts.assembled.{«u»} :
    OAI.NumberTheory.ZetaValues.Spread.BasicFacts.{«u»} :=
  @OAI.NumberTheory.ZetaValues.Spread.BasicFacts.assemblyStep.{«u»}

theorem OAI.NumberTheory.ZetaValues.Exponential.PeakPath.assembled :
    OAI.NumberTheory.ZetaValues.Exponential.PeakPath :=
  @OAI.NumberTheory.ZetaValues.Exponential.PeakPath.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Exponential.PeakGeometry.assembled)
    (@OAI.NumberTheory.ZetaValues.AGp.DivisionTheory.assembled)
    (@OAI.NumberTheory.ZetaValues.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.ZetaValues.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.ZetaValues.Curves.FreeLine.assembled)
    (@OAI.NumberTheory.ZetaValues.Curves.FreeCurve.assembled)
    (@OAI.NumberTheory.ZetaValues.Curves.Perfect.assembled)
    (@OAI.NumberTheory.ZetaValues.Curves.ProGalois.assembled)
    (@OAI.NumberTheory.ZetaValues.Curves.CurvePathGeneration.assembled)
    (@OAI.NumberTheory.ZetaValues.Spread.BasicFacts.assembled.{0})

theorem OAI.NumberTheory.ZetaValues.AGp.NFTheory.assembled :
    OAI.NumberTheory.ZetaValues.AGp.NFTheory :=
  @OAI.NumberTheory.ZetaValues.AGp.NFTheory.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Spread.BasicFacts.assembled.{0})
    (@OAI.NumberTheory.ZetaValues.AGp.ExpTheory.assembled)

theorem OAI.NumberTheory.ZetaValues.Exponential.Displacement.CharacterInputs.assembled :
    OAI.NumberTheory.ZetaValues.Exponential.Displacement.CharacterInputs :=
  @OAI.NumberTheory.ZetaValues.Exponential.Displacement.CharacterInputs.assemblyStep

theorem OAI.NumberTheory.ZetaValues.Exponential.Displacement.CancelToChar.assembled :
    OAI.NumberTheory.ZetaValues.Exponential.Displacement.CancelToChar :=
  @OAI.NumberTheory.ZetaValues.Exponential.Displacement.CancelToChar.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Exponential.Displacement.CharacterInputs.assembled)

theorem OAI.NumberTheory.ZetaValues.Exponential.Probe.Windows.assembled :
    OAI.NumberTheory.ZetaValues.Exponential.Probe.Windows :=
  @OAI.NumberTheory.ZetaValues.Exponential.Probe.Windows.assemblyStep

theorem OAI.NumberTheory.ZetaValues.Exponential.Probe.Supply.assembled :
    OAI.NumberTheory.ZetaValues.Exponential.Probe.Supply :=
  @OAI.NumberTheory.ZetaValues.Exponential.Probe.Supply.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Exponential.Probe.Windows.assembled)

theorem OAI.NumberTheory.ZetaValues.Tensor.Dual.Multiplicity.assembled :
    OAI.NumberTheory.ZetaValues.Tensor.Dual.Multiplicity :=
  @OAI.NumberTheory.ZetaValues.Tensor.Dual.Multiplicity.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Arith.TransferLaws.assembled)
    (@OAI.NumberTheory.ZetaValues.Tensor.RobustPrice.assembled)

theorem OAI.NumberTheory.ZetaValues.Tensor.Dual.Transfer.assembled :
    OAI.NumberTheory.ZetaValues.Tensor.Dual.Transfer :=
  @OAI.NumberTheory.ZetaValues.Tensor.Dual.Transfer.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Tensor.Dual.Multiplicity.assembled)

theorem OAI.NumberTheory.ZetaValues.Exponential.Braid.NoBraid.assembled :
    OAI.NumberTheory.ZetaValues.Exponential.Braid.NoBraid :=
  @OAI.NumberTheory.ZetaValues.Exponential.Braid.NoBraid.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Tensor.Dual.Transfer.assembled)

theorem OAI.NumberTheory.ZetaValues.Exponential.Readout.NoApprox.assembled :
    OAI.NumberTheory.ZetaValues.Exponential.Readout.NoApprox :=
  @OAI.NumberTheory.ZetaValues.Exponential.Readout.assemblyStepReadout
    (@OAI.NumberTheory.ZetaValues.Exponential.Braid.NoBraid.assembled)

theorem OAI.NumberTheory.ZetaValues.Exponential.Instructions.NoColumn.assembled :
    OAI.NumberTheory.ZetaValues.Exponential.Instructions.NoColumn :=
  @OAI.NumberTheory.ZetaValues.Exponential.Instructions.NoColumn.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Exponential.Readout.NoApprox.assembled)

theorem OAI.NumberTheory.ZetaValues.Exponential.Lift.NoLift.assembled :
    OAI.NumberTheory.ZetaValues.Exponential.Lift.NoLift :=
  @OAI.NumberTheory.ZetaValues.Exponential.Lift.NoLift.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Exponential.Instructions.NoColumn.assembled)

theorem OAI.NumberTheory.ZetaValues.Exponential.Probe.NoPacket.assembled :
    OAI.NumberTheory.ZetaValues.Exponential.Probe.NoPacket :=
  @OAI.NumberTheory.ZetaValues.Exponential.Probe.NoPacket.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Exponential.Probe.Supply.assembled)
    (@OAI.NumberTheory.ZetaValues.Exponential.Lift.NoLift.assembled)

theorem OAI.NumberTheory.ZetaValues.Exponential.PathCharacterObstruction.assembled :
    OAI.NumberTheory.ZetaValues.Exponential.PathCharacterObstruction :=
  @OAI.NumberTheory.ZetaValues.Exponential.PathCharacterObstruction.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.ZetaValues.Curves.Perfect.assembled)
    (@OAI.NumberTheory.ZetaValues.Curves.ProGalois.assembled)
    (@OAI.NumberTheory.ZetaValues.Curves.Shrinking.assembled)
    (@OAI.NumberTheory.ZetaValues.Curves.FreeCurve.assembled)
    (@OAI.NumberTheory.ZetaValues.Drive.Closure.assembled)
    (@OAI.NumberTheory.ZetaValues.Curves.CoverReadyQual.assembled)
    (@OAI.NumberTheory.ZetaValues.Exponential.Displacement.CancelToChar.assembled)
    (@OAI.NumberTheory.ZetaValues.Exponential.Probe.NoPacket.assembled)

theorem OAI.NumberTheory.ZetaValues.AGp.WeilTheory.assembled :
    OAI.NumberTheory.ZetaValues.AGp.WeilTheory :=
  @OAI.NumberTheory.ZetaValues.AGp.WeilTheory.assemblyStep
    (@OAI.NumberTheory.ZetaValues.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.ZetaValues.AGp.AppellTheory.assembled)
    (@OAI.NumberTheory.ZetaValues.Analytic.AlgebraizeMap.assembled)

theorem OAI.NumberTheory.ZetaValues.Exponential.GiantMotion.assembled :
    OAI.NumberTheory.ZetaValues.Exponential.GiantMotion :=
  @OAI.NumberTheory.ZetaValues.Exponential.GiantMotion.assemblyStep
    (@OAI.NumberTheory.ZetaValues.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.ZetaValues.AGp.WeilTheory.assembled)
    (@OAI.NumberTheory.ZetaValues.Spread.BasicFacts.assembled.{0})

theorem OAI.NumberTheory.ZetaValues.Exponential.GiantObstruction.assembled :
    OAI.NumberTheory.ZetaValues.Exponential.GiantObstruction :=
  @OAI.NumberTheory.ZetaValues.Exponential.GiantObstruction.assemblyStep
    (@OAI.NumberTheory.ZetaValues.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.ZetaValues.UVETheory.assembled)
    (@OAI.NumberTheory.ZetaValues.AGp.GeometryTheory.assembled)
    (@OAI.NumberTheory.ZetaValues.Exponential.PeakPath.assembled)
    (@OAI.NumberTheory.ZetaValues.Exponential.PeakGeometry.assembled)
    (@OAI.NumberTheory.ZetaValues.AGp.NFTheory.assembled)
    (@OAI.NumberTheory.ZetaValues.Exponential.PathCharacterObstruction.assembled)
    (@OAI.NumberTheory.ZetaValues.Exponential.GiantMotion.assembled)

theorem OAI.NumberTheory.ZetaValues.Exponential.CMConjugation.assembled :
    OAI.NumberTheory.ZetaValues.Exponential.CMConjugation :=
  @OAI.NumberTheory.ZetaValues.Exponential.CMConjugation.assemblyStep
    (@OAI.NumberTheory.ZetaValues.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.ZetaValues.AGp.HomTheory.assembled)
    (@OAI.NumberTheory.ZetaValues.UVETheory.assembled)
    (@OAI.NumberTheory.ZetaValues.AGp.PairTheory.assembled)

theorem OAI.NumberTheory.ZetaValues.Exponential.CMTheory.assembled :
    OAI.NumberTheory.ZetaValues.Exponential.CMTheory :=
  @OAI.NumberTheory.ZetaValues.Exponential.CMTheory.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Exponential.CMFacts.assembled)
    (@OAI.NumberTheory.ZetaValues.Exponential.CMRelations.assembled)
    (@OAI.NumberTheory.ZetaValues.Exponential.GiantObstruction.assembled)
    (@OAI.NumberTheory.ZetaValues.Exponential.CMConjugation.assembled)

theorem OAI.NumberTheory.ZetaValues.Exponential.CMModel.assembled :
    OAI.NumberTheory.ZetaValues.Exponential.CMModel :=
  @OAI.NumberTheory.ZetaValues.Exponential.CMModel.assemblyStep
    (@OAI.NumberTheory.ZetaValues.AGp.ExpTheory.assembled)
    (@OAI.NumberTheory.ZetaValues.Exponential.Siegel.RealizeType.assembled)
    (@OAI.NumberTheory.ZetaValues.Exponential.Siegel.CMArithmetic.assembled)
    (@OAI.NumberTheory.ZetaValues.Theta.Algebraize.assembled)
    (@OAI.NumberTheory.ZetaValues.AGp.HomTheory.assembled)
    (@OAI.NumberTheory.ZetaValues.UVETheory.assembled)

theorem OAI.NumberTheory.ZetaValues.Exponential.EP.BetaPeriod.assembled :
    OAI.NumberTheory.ZetaValues.Exponential.EP.BetaPeriod :=
  @OAI.NumberTheory.ZetaValues.Exponential.EP.BetaPeriod.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Exponential.CMModel.assembled)
    (@OAI.NumberTheory.ZetaValues.AGp.ExpTheory.assembled)

theorem OAI.NumberTheory.ZetaValues.Exponential.EP.GammaLabels.assembled :
    OAI.NumberTheory.ZetaValues.Exponential.EP.GammaLabels :=
  @OAI.NumberTheory.ZetaValues.Exponential.EP.GammaLabels.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Exponential.CMTheory.assembled)
    (@OAI.NumberTheory.ZetaValues.Exponential.EP.BetaPeriod.assembled)
