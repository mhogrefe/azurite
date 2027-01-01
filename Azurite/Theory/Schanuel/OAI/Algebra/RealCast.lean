/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/Algebra/RealCast.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Basic.Real.Basic

set_option linter.all false -- as in the upstream build

/-! # Casts from `ℕ` to `ℝ` and order on `ℝ`, as named lemmas for proof-producing tactics -/

@[expose] public section

namespace OAI.Algebra.RealCast

theorem natLe (a b : ℕ) (h : a ≤ b) : (a : ℝ) ≤ b := by exact_mod_cast h
theorem natEq (a b : ℕ) (h : a = b) : (a : ℝ) = b := by rw [h]
theorem natOfLe (a b : ℕ) (h : (a : ℝ) ≤ b) : a ≤ b := by exact_mod_cast h
theorem natOfLt (a b : ℕ) (h : (a : ℝ) < b) : a < b := by exact_mod_cast h
theorem weaken (a b : ℝ) (h : a < b) : a ≤ b := le_of_lt h
theorem eqLe (a b : ℝ) (h : a = b) : a ≤ b := h.le
theorem eqGe (a b : ℝ) (h : a = b) : b ≤ a := h.ge
theorem antisymm (a b : ℝ) (h : a ≤ b) (g : b ≤ a) : a = b := le_antisymm h g

end OAI.Algebra.RealCast
