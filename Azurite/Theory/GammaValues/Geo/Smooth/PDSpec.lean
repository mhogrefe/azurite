/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Geo/Smooth/PDSpec.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension

set_option linter.all false -- as in the upstream build

/-! # Assembly statement: finite projective dimension over smooth algebras -/

@[expose] public section

universe u

namespace OAI.NumberTheory.ZetaValues

/-- Finite modules over smooth algebras over fields have finite projective dimension. -/
def SmoothPD : Prop :=
  ∀ (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R] [Algebra.Smooth k R]
    (M : ModuleCat.{u} R) [Module.Finite R M],
    ∃ n : ℕ, CategoryTheory.HasProjectiveDimensionLE M n

end OAI.NumberTheory.ZetaValues
