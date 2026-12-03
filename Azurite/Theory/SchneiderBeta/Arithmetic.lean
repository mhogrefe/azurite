/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.RingTheory.Norm.Transitivity

@[expose] public section

/-!
# Number-field arithmetic for the transcendence core

`docs/schneider_beta_plan.md`, part T.  **`one_le_norm_mul_pow`**: for a nonzero integer `α` of
a number field `K` of degree `d` all of whose conjugates have absolute value at most `H ≥ 1`,
`1 ≤ |φ₀ α|·H^d` for every embedding `φ₀` (the norm is a nonzero rational integer).
**`exists_siegel`**: Siegel's lemma for twice as many unknowns as equations, with a linear
bound.
-/

namespace Azurite.SchneiderBeta

open NumberField

variable {K : Type*} [Field K] [NumberField K]

theorem one_le_norm_mul_pow (φ₀ : K →+* ℂ) {α : 𝓞 K} (hα : α ≠ 0) {H : ℝ} (hH1 : 1 ≤ H)
    (hH : ∀ τ : K →+* ℂ, ‖τ (α : K)‖ ≤ H) :
    1 ≤ ‖φ₀ (α : K)‖ * H ^ Module.finrank ℚ K := by
  classical
  have hN : Algebra.norm ℤ α ≠ 0 := Algebra.norm_ne_zero_iff.mpr hα
  have h1 : (1 : ℝ) ≤ |((Algebra.norm ℤ α : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hN
  have h2 : ((Algebra.norm ℤ α : ℤ) : ℂ) = ∏ σ : K →ₐ[ℚ] ℂ, σ (α : K) := by
    rw [← Algebra.norm_eq_prod_embeddings ℚ ℂ (α : K), ← Algebra.coe_norm_int]
    simp
  have h3 : |((Algebra.norm ℤ α : ℤ) : ℝ)| = ∏ σ : K →ₐ[ℚ] ℂ, ‖σ (α : K)‖ := by
    rw [← norm_prod, ← h2, Complex.norm_intCast]
  rw [h3, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ φ₀.toRatAlgHom)] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  calc ∏ σ ∈ Finset.univ.erase φ₀.toRatAlgHom, ‖σ (α : K)‖
      ≤ ∏ _σ ∈ Finset.univ.erase φ₀.toRatAlgHom, H :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun σ _ => hH σ.toRingHom
    _ = H ^ (Finset.univ.erase φ₀.toRatAlgHom).card := Finset.prod_const _
    _ ≤ H ^ Module.finrank ℚ K := by
        refine pow_le_pow_right₀ hH1 ?_
        rw [← AlgHom.card ℚ K ℂ]
        exact Finset.card_le_univ _

/-- **Siegel's lemma** over a number field, for a system with twice as many unknowns as
equations (Mathlib's `NumberField.house.exists_ne_zero_int_vec_house_le`, padded with zero
equations so that the exponent is exactly `1`). -/
theorem exists_siegel (K : Type*) [Field K] [NumberField K] :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {ρ β : Type} [Fintype ρ] [Fintype β] (a : Matrix ρ β (𝓞 K)) {P : ℕ}
      {A : ℝ}, a ≠ 0 → 0 < P → Fintype.card β = 2 * P → Fintype.card ρ ≤ P →
      (∀ k l, house (a k l : K) ≤ A) →
      ∃ ξ : β → 𝓞 K, ξ ≠ 0 ∧ a.mulVec ξ = 0 ∧ ∀ l, house (ξ l : K) ≤ c * (2 * P) * A := by
  classical
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, ∀ (α β : Type) [Fintype α] [Fintype β] (a : Matrix α β (𝓞 K)),
      a ≠ 0 → ∀ {p q : ℕ}, 0 < p → p < q → Fintype.card β = q → ∀ {A : ℝ},
      (∀ k l, house (algebraMap (𝓞 K) K (a k l)) ≤ A) → Fintype.card α = p →
      ∃ ξ : β → 𝓞 K, ξ ≠ 0 ∧ a.mulVec ξ = 0 ∧
        ∀ l, house (ξ l : K) ≤ c₀ * (c₀ * q * A) ^ ((p : ℝ) / (q - p)) :=
    ⟨_, fun α β _ _ a ha p q h0p hpq cb A habs ca =>
      NumberField.house.exists_ne_zero_int_vec_house_le K a ha h0p hpq cb habs ca⟩
  refine ⟨c₀ ^ 2, sq_nonneg _, ?_⟩
  intro ρ β _ _ a P A ha hP hβ hρ habs
  let a' : Matrix (ρ ⊕ Fin (P - Fintype.card ρ)) β (𝓞 K) :=
    Matrix.of (Sum.elim a fun _ _ => 0)
  have hl : ∀ k l, a' (Sum.inl k) l = a k l := fun _ _ => rfl
  have hr : ∀ k l, a' (Sum.inr k) l = 0 := fun _ _ => rfl
  have ha' : a' ≠ 0 := by
    intro h0
    apply ha
    funext k l
    exact (hl k l).symm.trans (congrFun (congrFun h0 (Sum.inl k)) l)
  have hcard : Fintype.card (ρ ⊕ Fin (P - Fintype.card ρ)) = P := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  have hA0 : 0 ≤ A := by
    by_contra hneg
    push Not at hneg
    apply ha
    funext k l
    exfalso
    have h1 := habs k l
    have h2 : (0 : ℝ) ≤ house (a k l : K) := norm_nonneg _
    linarith
  obtain ⟨ξ, hξ0, hξ, hbound⟩ := hc₀ _ β a' ha' (p := P) (q := 2 * P) hP (by omega) hβ
    (A := A) (fun k l => by
      rcases k with k | k
      · exact habs k l
      · rw [hr]; simpa [house] using hA0) hcard
  refine ⟨ξ, hξ0, ?_, fun l => ?_⟩
  · funext k
    exact congrFun hξ (Sum.inl k)
  · refine (hbound l).trans (le_of_eq ?_)
    have hP' : (P : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
    have hexp : (P : ℝ) / (((2 * P : ℕ) : ℝ) - P) = 1 := by
      push_cast
      rw [show (2 : ℝ) * P - P = P by ring, div_self hP']
    rw [hexp, Real.rpow_one]
    push_cast
    ring

end Azurite.SchneiderBeta
