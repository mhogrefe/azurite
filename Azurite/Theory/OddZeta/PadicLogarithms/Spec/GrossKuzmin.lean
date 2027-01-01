/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Spec/GrossKuzmin.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module
public import Azurite.Theory.OddZeta.PadicLogarithms.Log.Def
public import Azurite.Theory.OddZeta.Arith.Place.Padic

set_option linter.all false -- as in the upstream build

/-! Gross–Kuz'min specification. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.ZetaValues.PadicLogarithms

open NumberField Arith

/-- The vector of local norm logarithms at all places over p. -/
def normLog {F : Type*} [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (u : F) (v : PPlace F p) : ℚ_[p] :=
  Padic.log (Algebra.norm ℚ_[p] (algebraMap F v.place.Completion u))

/-- `thm:reg`(ii), Gross–Kuz'min in its p-unit formulation.

The vectors of norm logarithms for p-units span the sum-zero hyperplane. -/
def GrossKuzmin : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
    (x : PPlace F p → ℚ_[p]),
    x ∈ Submodule.span ℚ_[p] (Set.range
      (fun u : (Algebra.adjoin (𝓞 F) {(p : F)⁻¹})ˣ => normLog p (u.val : F))) ↔
    ∑ v, x v = 0

end OAI.NumberTheory.ZetaValues.PadicLogarithms
