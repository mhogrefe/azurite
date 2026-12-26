/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/PeriodRelations/TensorCost/Basic.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Tensor.Price
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Tactic.DeriveFintype
public import Azurite.Theory.Schanuel.Arith.Adelic.Defs
public import Azurite.Theory.Schanuel.Arith.Place.Defs

set_option linter.all false -- as in the upstream build

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost

open Tensor
open scoped Classical

open Filter

/-! ### Rules of the price -/

def det (x y : Plane) : ℝ := x 0 * y 1 - x 1 * y 0

/-- A directed side of a convex polygon: nontrivial maximal edge, polygon
on the left. A segment as polygon gives both directions. -/
def Side (K : Set Plane) (a b : Plane) : Prop :=
  a ≠ b ∧ a ∈ K ∧ b ∈ K ∧ ∀ x ∈ K,
    0 ≤ det (b - a) (x - a) ∧ (det (b - a) (x - a) = 0 → x ∈ segment ℝ a b)

def halfPerimeter (K : Set Plane) : ℝ :=
  (∑ᶠ e : {e : Plane × Plane // Side K e.1 e.2}, dist e.val.1 e.val.2) / 2

def Δ (S : Finset Plane) : ℝ :=
  halfPerimeter (convexHull ℝ (S : Set Plane))

def readable {X A : Type} (L : Layout Plane X) (t : X → ℂ) (f : X → A)
    (S : Finset Plane) : Prop :=
  ∀ s ∈ S, ∀ x y, t x ≠ 0 → t y ≠ 0 → L.rel s x y → f x = f y

def extended {X A : Type} (t : X → ℂ) (f : X → A) (S : Finset Plane) :
    X × (S → A) → ℂ :=
  fun (x, y) => if y = (fun _ => f x) then t x else 0

end OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost
