/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/MixedTate/Modular/Slash.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

import Mathlib.NumberTheory.ModularForms.NormTrace
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.QExpansion

set_option linter.all false -- as in the upstream build

/-!
# Variable-level cusp forms and slash

We give conveniences for re-leveling and slashing cusp forms; congruence level
always, but otherwise no newform or weight restriction. `Global k f` will mean
cuspidal of weight k at some congruence level, and `InvAt k Γ f` will separately
record slash invariance. This makes it easy to use arbitrary rational slashes
(the `SlashAction` on `G` here is scoped).
-/

@[expose] public section
noncomputable section

open CongruenceSubgroup ModularForm UpperHalfPlane
open scoped MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

variable {N M : ℕ}

/-! ### Level -/

/-- Testing congruence modulo N. -/
abbrev red (N : ℕ) : SL(2, ℤ) →* SL(2, ZMod N) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom _)

theorem red_apply (N : ℕ) (γ : SL(2, ℤ)) (i j : Fin 2) :
    red N γ i j = (γ i j : ZMod N) := rfl

end OAI.NumberTheory.Transcendence.MixedTate.Modular
