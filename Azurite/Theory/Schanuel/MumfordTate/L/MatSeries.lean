/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/MumfordTate/L/MatSeries.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Shared.TaylorSeries
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import Azurite.Theory.Schanuel.Curves.Cover.Defs
public import Azurite.Theory.Schanuel.Curves.Punctured
public import Azurite.Theory.Schanuel.MatrixApprox.Defs
public import Mathlib.Analysis.Normed.Ring.Ultra
public import Azurite.Theory.Schanuel.Shared.MatOp
public import Azurite.Theory.Schanuel.MatrixApprox.Basic
public import Azurite.Theory.Schanuel.Shared.TaylorShift

set_option linter.all false -- as in the upstream build

section

/-!
# Jets in a payload (§§L.2–9 of paper 1, analytic part)

This file states the complex-analytic jet programming theorem we need
(`JetTheorem`). It combines:

* uniform continuation for the good operation;
* localization (extraction of paths) for the terminal operation;
* the generic-rank mechanism for bridging two payloads.

Think of a payload as the same operator script in two languages:
a raw one over the ring of power series and a model one in flat coordinates.
It also specifies the changes of coordinates. With regularity and quantitative
bounds on this data, `JetTheorem` guarantees approximations of **single gates**,
each comprising many jet shortenings and station calls.

We allow bad conditioning in the raw coordinates, useful for working in
algebraic bundle frames with uniformity in the number of sheets (see the
application in §B). Analytic bounds can instead be expressed via
auxiliary physical coordinates. This setting handles even the *good* operation,
asked only to work modulo low rank. When bridging, raw coordinates suffice.

Norm bounds are mostly logarithmic; logs natural throughout. Inputs use
operator norms (on sup-norm spaces); results use `MatrixApprox.Near`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open Curves MatrixApprox
open Matrix
open scoped Kronecker Matrix.Norms.Operator

/-! ## Coordinate conventions -/

variable {K X X' Y Y' : Type}

/-- Taylor expansion of a function into matrices. -/
def matSeries (x : ℂ) (f : ℂ → Matrix Y X ℂ) :
    Matrix Y X (PowerSeries ℂ) :=
  of fun i j => taylorSeries x (fun z => f z i j)

end OAI.NumberTheory.Transcendence.MumfordTate.L
end
end

end

section

/-!
# Cost of jet programs

For the norm bounds here we use the supremum entry norm in ultrametric
spaces, and otherwise the ℓ∞ operator norm (max absolute row sum).
This convention makes rectangular multiplication always submultiplicative.
(The former is also an ℓ∞ operator norm, though not the one given by row
sums.)

`Paid b A` indicates the norm bound exp b in this convention.
There is no rank/dimension factor in the resulting tape bounds.

Logs natural throughout.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L

open Matrix MatrixApprox
open Real (exp)
open scoped Matrix.Norms.Operator Kronecker

variable {K U V W X Y : Type} [NormedField K]
  [Fintype U] [Fintype V] [Fintype W] [Fintype X] [Fintype Y]
  {a b : ℝ} {A B : Matrix U V K}

namespace Paid

public theorem two_le_exp : 2 ≤ exp 1 := by
  simpa [one_add_one_eq_two] using Real.add_one_le_exp 1

end Paid

end OAI.NumberTheory.Transcendence.MumfordTate.L
end
end

end

/-!
# Matrix series in the jet theory

Taylor expansion API, norm estimates in the sup operator norm, inverse
coordinate change formulas.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open Curves Matrix
open scoped Kronecker Matrix.Norms.Operator Polynomial PowerSeries Topology
open Filter Metric

section
variable {I J S T : Type} {f f' : ℂ → Matrix I J ℂ} {g : ℂ → Matrix J S ℂ}
  {x : ℂ} {r : ℝ}

theorem matSeries_apply (x : ℂ) (f : ℂ → Matrix I J ℂ) (i j) :
    matSeries x f i j = taylorSeries x (fun z => f z i j) := rfl

variable [Fintype I] [Fintype J] [Fintype S] [Fintype T]

open Real

/-! ## Action on finite jets -/

variable (m : ℕ)

end
end OAI.NumberTheory.Transcendence.MumfordTate.L
