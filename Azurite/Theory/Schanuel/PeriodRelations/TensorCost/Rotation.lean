/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/PeriodRelations/TensorCost/Rotation.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Azurite.Theory.Schanuel.Tensor.Flat.Upgrade
public import Azurite.Theory.Schanuel.Tensor.Robust.AmplifierSpec
public import Azurite.Theory.Schanuel.Tensor.Robust.BlockSpec

set_option linter.all false -- as in the upstream build

/-!
# Integer twirl

Variant of Tensor.Robust.Twirl. The group exponent M is fixed.
We still mask by a random character, but to keep the result integral
apply an integer-part projection to the mask. Use cyclotomic
interpolation: there is such a projection given by fixed weights on a
set of powers prime to M, so all terms are masks with the original
distribution.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost

open Tensor Tensor.Flat
open scoped Classical

open Tensor.Robust
open scoped BigOperators

namespace Spin

variable {X : Type} [AddCommGroup X] {L : Layout Plane X}

structure Shift (L : Layout Plane X) : Prop where
  translate (a : X) : L.Local L (· + a)

end Spin

end OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost
