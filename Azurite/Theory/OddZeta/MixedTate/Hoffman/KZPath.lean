/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/MixedTate/Hoffman/KZPath.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Curves.Integrals.Straight
public import Azurite.Theory.OddZeta.MixedTate.Hoffman.KZ

set_option linter.all false -- as in the upstream build

/-!
# The straight path in the thrice punctured line
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ZetaValues.MixedTate.Hoffman

open Curves Curves.Tangent

def associator : Words ℂ Bool :=
  straight (liPole 1)

theorem clear_one : Clear (liPole 1) := liPole_clear _ (by simp)

theorem associator_traverse : IsTraverse (liPole 1) (0, 1) (1, -1) associator :=
  traverse_straight clear_one

theorem associator_kz : IsKZ associator := by
  let p := liPole (1 : ℂˣ)
  refine ⟨associator_traverse.shuffle,
    fun b => straight_letter clear_one b (by cases b <;> simp), ?_,
    ?_⟩
  · intro w
    change straight p w = (-1)^_ * straight p _
    have h : ∀ i, p i = 1 - p (!i) := by intro i; cases i <;> simp [p]
    calc
      _ = (Series.antipode (Series.relabel Bool.not (straight p))) w := by rw [← straight_dual clear_one _ h]
      _ = _ := by simp [dual]
  · refine ⟨fun w t => forward p t w,
      (fun ht => (traverse_forward clear_one ht).aug), ?_, ?_, forward_reg clear_one⟩
    · intro b w t ht
      have : p b = if b then 1 else 0 := by cases b <;> simp [p]
      rw [← this]
      exact forward_deriv_cons clear_one ht b w
    · intro w hw
      exact forward_tendsto_zero p w true (by grind) (by simp [p])

end OAI.NumberTheory.ZetaValues.MixedTate.Hoffman
