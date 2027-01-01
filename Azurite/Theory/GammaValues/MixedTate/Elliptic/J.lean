/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/MixedTate/Elliptic/J.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic

set_option linter.all false -- as in the upstream build

/-!
# The modular j function

The normalization used here is the modular invariant with Fourier expansion
`q⁻¹ + 744 + ...`, not `j/1728`. Derivatives use the upper half-plane coordinate:
ordinary `d/dτ`, not divided by `2πi`.

`JTheory` exposes the basic uniformizing properties, for use e.g. in
constructing modular curves.
-/

open UpperHalfPlane ModularForm MatrixGroups

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ZetaValues.MixedTate.Elliptic

/-- Klein's modular invariant. -/
def j (τ : ℍ) : ℂ :=
  E₄ τ ^ 3 / ModularForm.discriminant τ

def j' (τ : ℍ) : ℂ := deriv (j ∘ ofComplex) τ
def j'' (τ : ℍ) : ℂ := deriv (j' ∘ ofComplex) τ

open scoped Manifold in
/-- Basic uniformization properties. -/
class JTheory : Prop where
  holomorphic : MDiff j
  eq_iff {τ τ' : ℍ} : j τ = j τ' ↔ ∃ γ : SL(2, ℤ), γ • τ = τ'
  surjective : Function.Surjective j

end OAI.NumberTheory.ZetaValues.MixedTate.Elliptic
