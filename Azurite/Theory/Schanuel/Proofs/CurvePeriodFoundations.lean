/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Curves.Integrals.Piecewise
public import Azurite.Theory.Schanuel.Curves.Paths.BasisSpec
public import Azurite.Theory.Schanuel.Curves.Paths.Sheets
public import Azurite.Theory.Schanuel.Curves.Scheme.ComponentSpec
import Azurite.Theory.Schanuel.Curves.Connectivity
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded
import Azurite.Theory.Schanuel.Curves.Punctured
import Azurite.Theory.Schanuel.MatrixApprox.Defs
import Azurite.Theory.Schanuel.Curves.Localization.Defs
import Azurite.Theory.Schanuel.Shared.JetMat
import Azurite.Theory.Schanuel.Shared.TaylorSeries
import Azurite.Theory.Schanuel.Shared.MatOp
import Azurite.Theory.Schanuel.Curves.Localization.Poly
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Azurite.Theory.Schanuel.Curves.Cover.Defs
import Mathlib.Analysis.Normed.Ring.Ultra
import Azurite.Theory.Schanuel.MatrixApprox.Basic
import Azurite.Theory.Schanuel.Shared.TaylorShift
import Azurite.Theory.Schanuel.Curves.Continuation.Accuracy
import Azurite.Theory.Schanuel.MumfordTate.L.MatSeries
import Azurite.Theory.Schanuel.Curves.Cover.Descent
import Azurite.Theory.Schanuel.Curves.Cover.Tame
import Azurite.Theory.Schanuel.Curves.Localization.Geometry
import Mathlib.Topology.Subpath
import Mathlib.Data.Set.Card
import Azurite.Theory.Schanuel.Curves.Localization.Packet
import Azurite.Theory.Schanuel.Curves.Paths.Cuts
import Azurite.Theory.Schanuel.Curves.Cover.Analytic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.AlgebraicTopology.TopologicalSimplex
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Algebra.Monoid.FunOnFinite
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.UnitInterval
import Azurite.Theory.Schanuel.Geo.Point.SFT
import Azurite.Theory.Schanuel.Geo.Point.Local
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Module.RingHom
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.FiveLemma
import Azurite.Theory.Schanuel.Curves.Paths.Riemann
import Azurite.Theory.Schanuel.Curves.Paths.SheetBounds
import Azurite.Theory.Schanuel.Curves.ComparisonSpec
import Azurite.Theory.Schanuel.Arith.Gauge.Exact
import Azurite.Theory.Schanuel.Curves.Cover.Different
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Azurite.Theory.Schanuel.Curves.Taylor.SpectralProof
import Azurite.Theory.Schanuel.Curves.Taylor.Analytic
import Azurite.Theory.Schanuel.Curves.RCost.Split
import Azurite.Theory.Schanuel.Arith.AlgHeight.Defs
import Azurite.Theory.Schanuel.Curves.Taylor.FiberMap
import Azurite.Theory.Schanuel.Arith.Adelic.Defs
import Azurite.Theory.Schanuel.Arith.Gauge.Defs
import Azurite.Theory.Schanuel.Curves.Taylor.Basic
import Azurite.Theory.Schanuel.Curves.Cover.FrameDefs
import Azurite.Theory.Schanuel.Curves.Taylor.SpectralKit
import Azurite.Theory.Schanuel.Curves.Cover.Branch
import Azurite.Theory.Schanuel.Arith.AlgHeight.Operations
import Azurite.Theory.Schanuel.Basic

set_option linter.all false -- as in the upstream build

/-! # Curve Period Foundations -/

public section

theorem OAI.NumberTheory.Transcendence.Curves.Cover.RET.assembled :
    OAI.NumberTheory.Transcendence.Curves.Cover.RET :=
  @OAI.NumberTheory.Transcendence.Curves.Cover.RET.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Bipartite.assemblyStepFreeLine)
    (@OAI.NumberTheory.Transcendence.Curves.Kernel.SeparatorClaim.assemblyStep.{0})

theorem OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled :
    OAI.NumberTheory.Transcendence.Curves.CurveTopo :=
  @OAI.NumberTheory.Transcendence.Curves.CurveTopo.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveCoord.assemblyStep)

theorem OAI.NumberTheory.Transcendence.Curves.CurveComponents.assembled :
    OAI.NumberTheory.Transcendence.Curves.CurveComponents :=
  @OAI.NumberTheory.Transcendence.Curves.CurveComponents.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.Clopen.assemblyStep)
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)

theorem OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled :
    OAI.NumberTheory.Transcendence.Curves.ProGalois :=
  @OAI.NumberTheory.Transcendence.Curves.ProGalois.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.Cover.RET.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.CurveComponents.assembled)
