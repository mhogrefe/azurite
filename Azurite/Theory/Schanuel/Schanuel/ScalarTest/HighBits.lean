/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/ScalarTest/HighBits.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.ScalarTest.IntegerBand
import Azurite.Theory.Schanuel.Schanuel.ScalarTest.Permutation

set_option linter.all false -- as in the upstream build

/-!
# Recovering high bits and losing none
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter Register
open scoped Alphabet

namespace ScalarTest

variable {ι : Type} {M : DigitScale ι}
  (W : ScalarTest M) (s : Bool) {L : ι → ℕ}

variable [StateSpace.Facts] [DigitScale.Facts] [DigitPhase.DecodingBounds]

open Growth.LimitState

local notation "boundary" => step M.toScaledFamily (L + M.N) Unit L

omit [DigitPhase.DecodingBounds] in
private theorem boundary_length :
    (boundary).length = (step M.toScaledFamily (M.N + M.N) Unit M.N).length := by
  rw [length_step, length_step]
  simp

variable (h : L ≤ M.N) (hL : Broad M L)
include h hL

private theorem sunrise_le :
    W.day s L ≤ highBits (L + M.N) (W.day s M.N) := by
  have ha : L + M.N ≤ M.N + M.N := add_le_add h le_rfl
  have hb := (W.day_band s (broad_N M)).highBits ha
  have hk := highBits_mono ha (W.day_above s (broad_N M))
  rw [highBits_step ha,
    show M.N - (M.N + M.N - (L + M.N)) = L by ext i; have : L i ≤ M.N i := h i; simp; omega] at hk
  rw [W.day_le s hb hk,
    ← W.map_high_bandTest s (broad_N M) h hL (hb.lowBits le_self_add),
    ← W.day_low s (broad_N M)]
  exact (map_high ha _).lowBits le_self_add le_self_add
    (.of_eventually (.of_forall fun i => ComplexDigits.low_high_cross (h i)))

theorem sunrise : highBits (L + M.N) (W.day s M.N) = W.day s L := by
  symm
  apply eq_of_length_le (W.sunrise_le s h hL)
  rw [W.day_length s hL, boundary_length, ← W.day_length s (broad_N M)]
  have e := eq_sub_add_bits (show L + M.N ≤ M.N + M.N from add_le_add h le_rfl)
  rw [← length_bits e]
  refine le_add_of_nonneg_left ?_
  have t := length_mono ((W.day_band s (broad_N M)).lowBits (le_self_add.trans e.ge)).lower
  rwa [length_anchor, map_zero, zero_mul] at t

theorem low_dark :
    lowBits (M.N - L) (W.day true M.N ⊔ W.day false M.N) = anchor _ _ 0 := by
  have e : M.N + M.N = (M.N - L) + (L + M.N) := by
    rw [← add_assoc, show M.N - L + L = M.N from funext fun i => Nat.sub_add_cancel (h i)]
  symm
  apply eq_of_length_le (((W.day_band true (broad_N M)).sup (W.day_band false (broad_N M))).lowBits
    (le_self_add.trans e.ge)).lower
  rw [length_anchor, map_zero, zero_mul]
  have t := length_bits e (W.day true M.N ⊔ W.day false M.N)
  rw [highBits_sup (le_add_self.trans e.ge), W.sunrise _ h hL, W.sunrise _ h hL,
    W.day_sup_length hL, boundary_length, W.day_sup_length (broad_N M)] at t
  exact le_of_eq ((add_eq_right).mp t)

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel
