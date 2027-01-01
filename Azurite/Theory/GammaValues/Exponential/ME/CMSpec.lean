/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Exponential/ME/CMSpec.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.GammaValues.Exponential.ME.Spec
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic

set_option linter.all false -- as in the upstream build

/-! # CM binomial exclusion input (paper 3)

This is a prerequisite from the multiplicative-independence argument.
We phrase the period hypothesis purely analytically, in terms of scaled
Eisenstein series. `Ω` corresponds to a holomorphic period on a CM elliptic
curve. The statement gives fixed-degree separation for both twists by
periods `Ω` and `2πi/Ω`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ZetaValues.Exponential.ME

open Complex ModularForm
open UpperHalfPlane hiding I
open scoped Real

def CMSeparation : Prop :=
  ∀ (τ : ℍ) (Ω : ℂ), Ω ≠ 0 → (minpoly ℚ (τ : ℂ)).natDegree = 2 →
    E₄ τ / (Ω / (2 * π * I)) ^ 4 ∈ qbar →
    E₆ τ / (Ω / (2 * π * I)) ^ 6 ∈ qbar →
    ∀ α : qbar, Separated (Ω * exp α) ∧ Separated ((2 * π * I) / Ω * exp α)

end OAI.NumberTheory.ZetaValues.Exponential.ME
