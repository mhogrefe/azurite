/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/MumfordTate/L/Space.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Curves.Cover.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.Matrix.Block
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.FieldTheory.Separable
public import Azurite.Theory.Schanuel.Curves.Punctured

set_option linter.all false -- as in the upstream build

/-!
# Measurement core interface (paper 1, §§M and L)

We isolate the linear data for the archimedean stations and raw cusp germs.
It will be accompanied by markings on finite covers, separately specified.
This data is for proving the headlines of paper 1; not intended to state a
measurement characterization or to be a full notion of measured space.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L

open Curves
open Matrix
open Path.Homotopic.Quotient

open Polynomial in
/-- Punctured line with a small positive rational anchor `a` near the cusp 0.
The choice of scale in `shape` anticipates uniform denominator bounds at every
finite place; `sep` has its ordinary algebraic meaning, not a metric bound. -/
structure Base where
  line : Line ℚ
  sep : line.d.Separable
  shape : ∃ Q : ℤ[X], Q.coeff 0 = 1 ∧ line.d = X * Q.map (algebraMap ℤ ℚ)
  card : 2 ≤ (line.poles (algebraMap ℚ ℂ)).card
  a : ℚ
  pos : 0 < a
  small : 10 * a ≤ 1
  clear : ∀ z ∈ line.poles (algebraMap ℚ ℂ), z ≠ 0 → 10 * (a:ℝ) < ‖z‖

end OAI.NumberTheory.Transcendence.MumfordTate.L
