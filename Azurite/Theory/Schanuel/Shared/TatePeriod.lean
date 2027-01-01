/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Shared/TatePeriod.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.all false -- as in the upstream build

/-! # Notation for the Tate period -/

@[expose] public section
noncomputable section

open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence

/-- The Tate period (comparison direction Betti homology to de Rham homology). -/
def tatePeriod : ℂ := 2 * (Real.pi : ℂ) * Complex.I

@[simp]
lemma tatePeriod_ne_zero : tatePeriod ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

def tatePeriodUnit : ℂˣ := Units.mk0 _ tatePeriod_ne_zero

@[simp]
lemma val_tatePeriodUnit : (tatePeriodUnit : ℂ) = tatePeriod := rfl

@[simp]
lemma exp_tatePeriod : Complex.exp tatePeriod = 1 := Complex.exp_two_pi_mul_I

end OAI.NumberTheory.Transcendence
