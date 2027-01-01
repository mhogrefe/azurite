/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Arith/Geometry/Minima.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

set_option linter.all false -- as in the upstream build

/-!
# Successive minima

The same definitions are used for real lattices, for height costs
over number fields, and for their variants with integrality conditions.
In all cases it will suffice that the admissible set spans and that the
possible costs are discrete.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ZetaValues.Arith

open Module (Basis finrank)
open scoped Classical

variable (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Span of the points from `S` of cost at most `t`. -/
def lowSpan (S : Set V) (h : V → ℝ) (t : ℝ) : Submodule K V :=
  Submodule.span K {x ∈ S | h x ≤ t}

/-- Successive minimum (starting at index zero). -/
def minimum (S : Set V) (h : V → ℝ) (i : ℕ) : ℝ :=
  sInf {t | i < finrank K (lowSpan K S h t)}

/-- A hypothesis for attainment. -/
structure DiscreteCost (S : Set V) (h : V → ℝ) : Prop where
  span : Submodule.span K S = ⊤
  finite (t : ℝ) : (h '' {x ∈ S | h x ≤ t}).Finite

end OAI.NumberTheory.ZetaValues.Arith
