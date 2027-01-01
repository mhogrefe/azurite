/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/ExteriorCost/Sphere.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

/-
Modified and combined from openai/math, Apache-2.0 (see LICENSE).
Sources 231fff3d84657fd4e36282e32c099d048bbe6b68,
OAI/LinearAlgebra/SpectralBooks, basenames
TriangleDensity IntervalMoments SphereProjections HemisphereMoments
TriangleMeasure RieszSplit TriangleSpan.
Module port; using the simpler triangle family at the end.
-/
module

import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Topology.ContinuousMap.Ordered
public import Azurite.Theory.Schanuel.OAI.LinearAlgebra.SpectralBooks.RieszSplit
public import Azurite.Theory.Schanuel.OAI.LinearAlgebra.SpectralBooks.TriangleMeasure

set_option linter.all false -- as in the upstream build

noncomputable section

/-!
# Density of triangle support functions

On the unit sphere of a finite-dimensional real inner product space, the support functions of
triangles with one vertex at the origin span a dense subspace of the continuous real
functions. Gaussian smoothing recovers even moments on hemispheres and shows that the triangle
integrals determine a finite measure.
-/

/-! # Moment determinacy for measures concentrated on a bounded interval -/

/-! # Determining a sphere measure from half-line projections -/

/-! # Recovery of a sphere measure from even moments on hemispheres

On the negative hemisphere for a given projection, the squared projection determines
the projection by the negative square root. Its law is compactly supported, so
its moments determine its law. The scalar projections then determine the measure.
-/

/-! # Hemisphere projections determined by triangle supports -/

/-! # Decomposition of a real continuous functional into positive functionals -/

/-! # Uniform density from separation of finite Borel measures -/

namespace OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments

open Set MeasureTheory
open scoped CompactlySupported

section
open scoped RealInnerProductSpace

/-- On a Euclidean sphere, triangular support functions (max of two linear forms and zero)
span densely for the uniform norm. -/
public theorem dense_triangles (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    Dense (Submodule.span ℝ
      {f | ∃ v w : E, ∀ x : Metric.sphere (0:E) 1,
        (f : C(_, ℝ)) x = max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫}
        : Set C(Metric.sphere (0:E) 1, ℝ)) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  apply LinearAlgebra.SpectralBooks.dense_span_of_separates_measures
  intro μ ν _ _ h
  apply LinearAlgebra.SpectralBooks.eq_of_triangle_integrals μ ν
  intro v w
  exact h ⟨fun x => max (max 0 ⟪(x:E), v⟫) ⟪(x:E), w⟫, by fun_prop⟩
    ⟨v,w,fun _ => rfl⟩

end

end OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.SphereMoments
