/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/DigitPhase/Width.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Register.Digits
public import Azurite.Theory.Schanuel.OAI.Analysis.RealBounds

set_option linter.all false -- as in the upstream build

/-!
The number of whole bits tested at a given target length.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.DigitPhase

def slots (r : ℝ) : ℕ := ⌊r / Real.log 2⌋₊

variable {r r' k : ℝ}

theorem slots_mono (h : r ≤ r') : slots r ≤ slots r' :=
  Nat.floor_mono (div_le_div_of_nonneg_right h OAI.Analysis.zero_lt_log_two.le)

theorem slots_le {n : ℕ} (hk : 0 < k) (h : k ≤ 2^n) : slots (Real.log k) ≤ n := by
  unfold slots
  have h' := Real.log_le_log hk h
  rw [Real.log_pow] at h'
  exact (Nat.floor_mono ((div_le_iff₀ OAI.Analysis.zero_lt_log_two).mpr h')).trans_eq (Nat.floor_natCast n)

theorem width_slots_le (hr : 0 ≤ r) : width (Bits (slots r)) ≤ r := by
  rw [Bits.width_eq]
  exact (le_div_iff₀ OAI.Analysis.zero_lt_log_two).mp (Nat.floor_le (div_nonneg hr OAI.Analysis.zero_lt_log_two.le))

theorem slots_residue (r : ℝ) : r ≤ width (Bits (slots r)) + 1 := by
  rw [Bits.width_eq]
  have h : r < ((slots r:ℝ)+1) * Real.log 2 :=
    (div_lt_iff₀ OAI.Analysis.zero_lt_log_two).mp (Nat.lt_floor_add_one _)
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

theorem mesh_le (hr : 0 ≤ r) : (2 : ℝ) ^ slots r ≤ Real.exp r := by
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow, ← Bits.width_eq]
  exact width_slots_le hr

end OAI.NumberTheory.Transcendence.Schanuel.DigitPhase
