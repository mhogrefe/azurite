/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Spec/Leopoldt.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module
public import Azurite.Theory.OddZeta.PadicLogarithms.Log.Def
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.LinearAlgebra.Matrix.Rank

set_option linter.all false -- as in the upstream build

/-! Leopoldt specification. -/

@[expose] public section

namespace OAI.NumberTheory.ZetaValues.PadicLogarithms
-- Prefer group projections for the additive commutative monoid in Z-modules.
attribute [local instance 2000] AddCommGroup.toAddCommMonoid
open NumberField PadicComplex

/-- `thm:reg`(i), Leopoldt for any fundamental units.

The convention on "fundamental": units giving a basis of the unit group modulo torsion.
Mathlib's `NumberField.Units.fundSystem` constructs such a system by Dirichlet's theorem.
`Units.rank` is the number of infinite places minus one. -/
def Leopoldt : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
    (ι : Type) [Fintype ι] (ε : ι → (𝓞 F)ˣ)
    (B : Module.Basis ι ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F))),
    (∀ i, Additive.ofMul (QuotientGroup.mk (ε i)) = B i) →
    (Matrix.of fun (σ : F →ₐ[ℚ] ℂ_[p]) i => log (σ (ε i))).rank = Units.rank F

end OAI.NumberTheory.ZetaValues.PadicLogarithms
