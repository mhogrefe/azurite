/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Specialization/Relabeling.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Register.MatrixAction

set_option linter.all false -- as in the upstream build

/-!
# Returning to the reference coordinates

The inverse of the dual permutation associated to a transport matrix gives an additive
equivalence on labels. If transport respects an integral Betti map, the corresponding square
of label maps commutes.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization

open Matrix ComplexDigits

variable {I J : Type}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (b : ℕ)

def returning (A : GL I ℤ_[2]) : ComplexDigits b I ≃+ ComplexDigits b I where
  toEquiv := (pDual b A)⁻¹
  map_add' := map_add (pAct b A.valᵀ)

lemma returning_apply (A : GL I ℤ_[2]) (x) : returning b A x = pAct b A.valᵀ x := rfl

lemma returning_pAct {A : GL I ℤ_[2]} {B : GL J ℤ_[2]}
    {M N : Matrix J I ℤ_[2]} (h : B.val * M = N * A.val) (x : ComplexDigits b J) :
    returning b A (pAct b Nᵀ x) = pAct b Mᵀ (returning b B x) := by
  rw [returning_apply, returning_apply, ← pAct_mul, ← pAct_mul, ← transpose_mul,
    ← h, transpose_mul]

lemma returning_iAct {A : GL I ℤ_[2]} {B : GL J ℤ_[2]}
    {M N : Matrix J I ℤ}
    (h : B.val * M.map Int.cast = N.map Int.cast * A.val) (x : ComplexDigits b J) :
    returning b A (iAct b Nᵀ x) = iAct b Mᵀ (returning b B x) := by
  rw [← pAct_cast', ← pAct_cast']
  exact returning_pAct b h x

end OAI.NumberTheory.Transcendence.Schanuel.Specialization
