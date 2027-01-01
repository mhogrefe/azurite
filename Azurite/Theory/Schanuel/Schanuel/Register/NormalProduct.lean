/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Register/NormalProduct.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module
public import Azurite.Theory.Schanuel.Schanuel.Register.ProductLaws
public import Azurite.Theory.Schanuel.Schanuel.Growth.Recurrence
import Azurite.Theory.Schanuel.Schanuel.Growth.NormalRegister

set_option linter.all false -- as in the upstream build

/-!
# Normality of products
-/

public section
namespace OAI.NumberTheory.Transcendence.Schanuel.Register

open Growth LimitState
open scoped Alphabet

variable {ι : Type} [StateSpace.Facts] {B : ScaledFamily ι} {n : ι → ℕ}

theorem normal_lineup {α : Type} [Finite α] {x y : α → Register B n Unit} :
    Normal (lineup x) (lineup y) ↔ ∀ i, Normal (x i) (y i) := by
  refine Finite.induction_empty_option
    (P := fun α => ∀ [Finite α] (x y : α → Register B n Unit),
      Normal (lineup x) (lineup y) ↔ ∀ i, Normal (x i) (y i)) ?_ ?_ ?_ α x y
  · intro α β e ih _ x y
    have := Finite.of_equiv β e.symm
    rw [← normal_reindex e.symm, reindex_lineup, reindex_lineup, ih]
    exact e.forall_congr (fun _ => Iff.rfl)
  · intro _ x y; rw [Subsingleton.elim x y]; simp
  · intro α _ ih _ x y
    rw [← normal_reindex (Equiv.optionEquivSumPUnit.{0} α),
      reindex_lineup, reindex_lineup, lineup_sum, lineup_sum, normal_pair, ih,
      lineup_unit, lineup_unit, Option.forall]
    exact and_comm
