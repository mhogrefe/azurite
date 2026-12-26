/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Proofs/ExponentialPi.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Curves.Paths.Sheets
import Azurite.Theory.Schanuel.Curves.Paths.SheetBounds
import Azurite.Theory.Schanuel.Proofs.CurvePeriodFoundations
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Order.Filter.Curry
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Matrix.Block
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.SeparatedMap
import Azurite.Theory.Schanuel.Arith.Galois
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Algebra.Rat
import Azurite.Theory.Schanuel.Shared.Matrix.BlockUnitriangular
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Azurite.Theory.Schanuel.Basic

set_option linter.all false -- as in the upstream build

/-! # Exponential Pi -/

public section

theorem OAI.NumberTheory.Transcendence.Curves.Line.PathSheets.assembled :
    OAI.NumberTheory.Transcendence.Curves.Line.PathSheets :=
  @OAI.NumberTheory.Transcendence.Curves.Line.PathSheets.assemblyStep
    (@OAI.NumberTheory.Transcendence.Curves.CurveComponents.assembled)
    (@OAI.NumberTheory.Transcendence.Curves.ProGalois.assembled)
