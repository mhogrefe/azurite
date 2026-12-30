/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Shared/MvPolynomial/Support.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Shared.MvPolynomial.Coefficient

public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Data.Finsupp.Weight
public import Azurite.Theory.Schanuel.Shared.MvPolynomial.Coefficient
public import Azurite.Theory.Schanuel.Shared.MvPolynomial.Support

set_option linter.all false -- as in the upstream build

/-!
# Tracking monomials under polynomial substitution

`MvPolynomial.mem_support_bind₁_rel`: Any output monomial lifts to an input monomial to which
it is related, for any relation respecting addition and relating each variable to each
monomial in its image. `mem_support_bind₁_le` and `mem_support_bind₁_eq` specialize to weights.
-/

public section

namespace MvPolynomial

variable {σ τ R S : Type*} [CommSemiring R] [CommSemiring S]

lemma eq_single_of_mem_support_X {i : σ} {e : σ →₀ ℕ}
    (h : e ∈ (X i : MvPolynomial σ R).support) : e = Finsupp.single i 1 :=
  eq_of_mem_support_monomial h

lemma mem_support_add {p q : MvPolynomial σ R} {e}
    (h : e ∈ (p + q).support) : e ∈ p.support ∨ e ∈ q.support := by
  classical
  exact Finset.mem_union.mp (support_add h)

open scoped Pointwise in
lemma mem_support_prod {ι : Type*} {s : Finset ι} {p : ι → MvPolynomial σ R} {e}
    (h : e ∈ (∏ i ∈ s, p i).support) :
    ∃ d : ι → σ →₀ ℕ, (∀ i ∈ s, d i ∈ (p i).support) ∧ ∑ i ∈ s, d i = e := by
  classical
  have : e ∈ ∑ i ∈ s, ((p i).support : Set (σ →₀ ℕ)) := by
    induction s using Finset.induction_on generalizing e with
    | empty =>
      rw [Finset.sum_empty, Set.mem_zero]
      rw [Finset.prod_empty] at h
      exact eq_zero_of_mem_support_C (a := (1 : R)) h
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi] at h
      obtain ⟨d, hd, d', hd', rfl⟩ := mem_support_mul h
      rw [Finset.sum_insert hi]
      exact Set.add_mem_add hd (ih hd')
  obtain ⟨d, hd, hsum⟩ := (Set.mem_finsetSum ..).mp this
  exact ⟨d, fun _ => hd, hsum⟩

lemma mem_support_pow {p : MvPolynomial σ R} {n : ℕ} {e}
    (h : e ∈ (p ^ n).support) :
    ∃ d : Fin n → σ →₀ ℕ, (∀ i, d i ∈ p.support) ∧ ∑ i, d i = e := by
  rw [show p ^ n = ∏ _ : Fin n, p by simp] at h
  simpa using mem_support_prod h

section Weight

variable {M : Type*} [AddCommMonoid M]
    (a : (σ →₀ ℕ) →+ M) (b : (τ →₀ ℕ) →+ M)
    {x : σ → MvPolynomial τ R}
    {p : MvPolynomial σ R} {e : τ →₀ ℕ}

lemma mem_support_bind₁_eq
    (hx : ∀ i, ∀ e ∈ (x i).support, b e = a (Finsupp.single i 1))
    (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, b e = a d :=
  mem_support_bind₁_rel (fun d e => b e = a d) (by simp)
    (fun h h' => by rw [map_add, h, h', map_add]) hx h

lemma mem_support_bind₁_le [Preorder M] [IsOrderedAddMonoid M]
    (hx : ∀ i, ∀ e ∈ (x i).support, b e ≤ a (Finsupp.single i 1))
    (h : e ∈ (bind₁ x p).support) :
    ∃ d ∈ p.support, b e ≤ a d :=
  mem_support_bind₁_rel (fun d e => b e ≤ a d) (by simp)
    (fun h h' => by rw [map_add, map_add]; exact add_le_add h h') hx h

end Weight

lemma as_sum_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) : p = ∑ d ∈ s, monomial d (coeff d p) :=
  p.as_sum.trans <| Finset.sum_subset h fun d _ hd => by simp [notMem_support_iff.mp hd]

end MvPolynomial
