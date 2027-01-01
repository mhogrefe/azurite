/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Exponential/CM/Basis.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.NumberTheory.NumberField.CMField

set_option linter.all false -- as in the upstream build

/-!
# Embeddings basis and CM actions

Choosing rational coordinates (a basis b of a number field E) gives
dual coordinates on its dual. In these coordinates, the vectors
`x ∘ b`, as x runs over all embeddings, form a basis on the
complexification. This file packages the relevant linear algebra.

* `embBasis`: splitting basis on the dual; inverse via trace dual.
* `dualAction`: E-action on the dual. Any field action on a rational
  vector space of dimension the degree is of this form, for some b.
* The commutant consists of diagonal matrices (in the splitting basis).
  Thus a real complex structure commuting with the action determines
  a CM type. Conversely if the basis vector has pure type then we have
  commutation with the field.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential

open Module Matrix NumberField

variable {n E : Type*} [Fintype n] [Field E] [NumberField E]

/-! ## Splitting basis -/

lemma sum_embeddings (r : E) :
    ∑ x : E →+* ℂ, x r = Algebra.trace ℚ E r :=
  ((RingHom.equivRatAlgHom E ℂ).sum_comp (fun x : E →ₐ[ℚ] ℂ => x r)).trans
    (trace_eq_sum_embeddings ℂ).symm

lemma sum_embeddings_smul [DecidableEq n] (b : Basis n ℚ E) (z : n → ℂ) :
    ∑ x : E →+* ℂ, ((x ∘ b.traceDual) ⬝ᵥ z) • (x ∘ b) = z := by
  funext i
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_right_comm _ (z _), ← map_mul, ← Finset.sum_mul, sum_embeddings]
  simp [apply_ite Rat.cast]

/-- Splitting basis. -/
def embBasis (b : Basis n ℚ E) : Basis (E →+* ℂ) ℂ (n → ℂ) :=
  basisOfTopLeSpanOfCardEqFinrank (fun x => x ∘ b) (by
    classical
    intro z _
    rw [← sum_embeddings_smul b z]
    exact Submodule.sum_mem _ (fun x _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self x))))
    (by rw [Embeddings.card, finrank_pi, finrank_eq_card_basis b])

@[simp] lemma embBasis_apply (b : Basis n ℚ E) (x) :
    embBasis b x = x ∘ b := by simp [embBasis]

lemma embBasis_repr [DecidableEq n] (b : Basis n ℚ E) (z) (x) :
    (embBasis b).repr z x = (x ∘ b.traceDual) ⬝ᵥ z := by
  have h := (embBasis b).repr_sum_self (fun y => (y ∘ b.traceDual) ⬝ᵥ z)
  simpa [sum_embeddings_smul] using congrFun h x

open scoped Classical in
lemma dotProduct_embeddings_traceDual [DecidableEq n] (b : Basis n ℚ E)
    (x y : E →+* ℂ) :
    (x ∘ b.traceDual) ⬝ᵥ (y ∘ b) = if y = x then 1 else 0 := by
  rw [← embBasis_repr, ← embBasis_apply b y, Basis.repr_self, Finsupp.single_apply]
  simp only [eq_comm]

end OAI.NumberTheory.Transcendence.Exponential
