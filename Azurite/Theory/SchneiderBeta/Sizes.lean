/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.SchneiderBeta.Data
public import Azurite.Theory.SchneiderBeta.Parameters

@[expose] public section

/-!
# The linear system and the sizes of its entries

`docs/schneider_beta_plan.md`, part T.

* `ent g u ν`: the derivative along `u` at the grid point `g` of the monomial `ν`, an integer of
  `K`; `α_eq`: `α c g u = Σ_ν ent g u ν · c_ν`.
* **`norm_ent_le`**: the size of every conjugate of an entry.
* `norm_conj_α_le`: the size of the conjugates of `α c g u`.
* **`exists_coeffs`**: Siegel's lemma — coefficients `c ≠ 0` with all derivatives of order
  `< r` vanishing at the `m^p` grid points.
-/

namespace Azurite.SchneiderBeta

open scoped ContDiff Topology
open Filter MvPolynomial NumberField

theorem exists_nat_bound {ι : Type*} [Finite ι] (x : ι → ℝ) : ∃ B : ℕ, 1 ≤ B ∧ ∀ i, x i ≤ B := by
  obtain ⟨M, hM⟩ := (Set.finite_range x).bddAbove
  refine ⟨⌈M⌉₊ + 1, by omega, fun i => ?_⟩
  have h1 := hM (Set.mem_range_self i)
  have h2 := Nat.le_ceil M
  push_cast
  linarith

theorem length_canon {p : ℕ} (τ : Fin p → ℕ) : (canon τ).length = ∑ k, τ k := by
  rw [← sum_count_eq_length]
  exact Finset.sum_congr rfl fun k _ => count_canon τ k

namespace SatzData

variable {K : Type} [Field K] [NumberField K] {p N : ℕ} (D : SatzData K p N)

/-- An entry of the linear system. -/
noncomputable def ent {n : ℕ} (g : Fin p → ℕ) (u : List (Fin p))
    (ν : Fin (p + 1) → Fin (n + 1)) : 𝓞 K :=
  eval D.a (Dw D.gen u (D.shift g (monomial (expo ν) 1)))

theorem α_eq {n : ℕ} (c : (Fin (p + 1) → Fin (n + 1)) → 𝓞 K) (g : Fin p → ℕ)
    (u : List (Fin p)) : D.α c g u = ∑ ν, D.ent g u ν * c ν := by
  have h : ∀ ν : Fin (p + 1) → Fin (n + 1),
      monomial (expo ν) (c ν) = c ν • monomial (expo ν) (1 : 𝓞 K) := by
    intro ν
    rw [smul_monomial, smul_eq_mul, mul_one]
  unfold α PC ent
  simp only [h]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [map_smul, map_smul, smul_eval, mul_comm]

theorem shift_monomial {n : ℕ} (g : Fin p → ℕ) (ν : Fin (p + 1) → Fin (n + 1)) :
    D.shift g (monomial (expo ν) 1) = ∏ j, (X (D.idx j) + C (D.β g j)) ^ (ν j : ℕ) := by
  rw [shift, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rfl

/-- **The size of the conjugates of an entry.** -/
theorem norm_ent_le (τ : K →+* ℂ) {Kg Bβ Xa e : ℕ} (hKg1 : 1 ≤ Kg)
    (hgen : ∀ k i, pl1 (intEmb τ) (D.gen k i) ≤ Kg)
    (he : ∀ k i, (D.gen k i).totalDegree ≤ e + 1) (hXa1 : 1 ≤ Xa)
    (ha : ∀ i, ‖intEmb τ (D.a i)‖ ≤ Xa) {g : Fin p → ℕ}
    (hB : ∀ j, 1 + ‖intEmb τ (D.β g j)‖ ≤ Bβ) {n : ℕ} (ν : Fin (p + 1) → Fin (n + 1))
    {u : List (Fin p)} {Lb : ℕ} (hu : u.length ≤ Lb) :
    ‖intEmb τ (D.ent g u ν)‖ ≤ ((Eb Kg Bβ Xa e ((p + 1) * n) Lb : ℕ) : ℝ) := by
  set Q := D.shift g (monomial (expo ν) 1) with hQ
  have hKg1' : (1 : ℝ) ≤ Kg := by exact_mod_cast hKg1
  have hXa1' : (1 : ℝ) ≤ Xa := by exact_mod_cast hXa1
  have hB1 : (1 : ℝ) ≤ Bβ := by
    have := hB 0
    have h0 := norm_nonneg (intEmb τ (D.β g 0))
    linarith
  have hlin : ∀ j, (X (D.idx j) + C (D.β g j) : MvPolynomial (Fin N) (𝓞 K)).totalDegree ≤ 1 :=
    fun j => (totalDegree_add _ _).trans (max_le (by rw [totalDegree_X]) (by simp))
  have hdeg : Q.totalDegree ≤ (p + 1) * n := by
    rw [hQ, shift_monomial]
    refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans
      (sum_expo_le ν))
    refine (totalDegree_pow _ _).trans ?_
    have := hlin j
    nlinarith
  have hpl : pl1 (intEmb τ) Q ≤ (Bβ : ℝ) ^ ((p + 1) * n) := by
    rw [hQ, shift_monomial]
    refine (pl1_prod_le _ _ _).trans ?_
    calc ∏ j, pl1 (intEmb τ) ((X (D.idx j) + C (D.β g j)) ^ (ν j : ℕ))
        ≤ ∏ j : Fin (p + 1), (Bβ : ℝ) ^ (ν j : ℕ) :=
          Finset.prod_le_prod₀ (fun _ _ => pl1_nonneg _ _) fun j _ =>
            pl1_pow_le _ _ ((pl1_add_le _ _ _).trans
              ((add_le_add (pl1_X_le _ _) (pl1_C_le _ _)).trans (hB j))) _
      _ = (Bβ : ℝ) ^ ∑ j, (ν j : ℕ) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ (Bβ : ℝ) ^ ((p + 1) * n) := pow_le_pow_right₀ hB1 (sum_expo_le ν)
  have h1 := pl1_Dw_le (intEmb τ) D.gen (K := Kg) (by linarith) hgen he u Q hdeg
  have h2 : (Dw D.gen u Q).totalDegree ≤ (p + 1) * n + e * Lb :=
    (totalDegree_Dw_le D.gen he u Q).trans
      (add_le_add hdeg (Nat.mul_le_mul_left e hu))
  have h3 := norm_eval_le (intEmb τ) hXa1' ha (Dw D.gen u Q) h2
  have hbase : (Kg : ℝ) * (((p + 1) * n + e * u.length : ℕ) : ℝ)
      ≤ (Kg : ℝ) * (((p + 1) * n + e * Lb + 1 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left
      (by
        have := Nat.mul_le_mul_left e hu
        exact_mod_cast (by omega : (p + 1) * n + e * u.length ≤ (p + 1) * n + e * Lb + 1))
      (by linarith)
  have hbase1 : (1 : ℝ) ≤ (Kg : ℝ) * (((p + 1) * n + e * Lb + 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ (((p + 1) * n + e * Lb + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    nlinarith
  have h4 : ((Kg : ℝ) * (((p + 1) * n + e * u.length : ℕ) : ℝ)) ^ u.length
      ≤ ((Kg : ℝ) * (((p + 1) * n + e * Lb + 1 : ℕ) : ℝ)) ^ Lb :=
    (pow_le_pow_left₀ (by positivity) hbase _).trans (pow_le_pow_right₀ hbase1 hu)
  have hcast : ((Eb Kg Bβ Xa e ((p + 1) * n) Lb : ℕ) : ℝ)
      = ((Kg : ℝ) * (((p + 1) * n + e * Lb + 1 : ℕ) : ℝ)) ^ Lb * (Bβ : ℝ) ^ ((p + 1) * n)
        * (Xa : ℝ) ^ ((p + 1) * n + e * Lb) := by
    unfold Eb
    push_cast
    ring
  rw [hcast]
  refine h3.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact h1.trans (mul_le_mul h4 hpl (pl1_nonneg _ _) (by positivity))

/-- The size of the conjugates of `α c g u`. -/
theorem norm_conj_α_le (τ : K →+* ℂ) {Kg Bβ Xa e HC : ℕ} (hKg1 : 1 ≤ Kg)
    (hgen : ∀ k i, pl1 (intEmb τ) (D.gen k i) ≤ Kg)
    (he : ∀ k i, (D.gen k i).totalDegree ≤ e + 1) (hXa1 : 1 ≤ Xa)
    (ha : ∀ i, ‖intEmb τ (D.a i)‖ ≤ Xa) {g : Fin p → ℕ}
    (hB : ∀ j, 1 + ‖intEmb τ (D.β g j)‖ ≤ Bβ) {n : ℕ}
    {c : (Fin (p + 1) → Fin (n + 1)) → 𝓞 K} (hc : ∀ ν, ‖intEmb τ (c ν)‖ ≤ HC)
    {u : List (Fin p)} {Lb : ℕ} (hu : u.length ≤ Lb) :
    ‖intEmb τ (D.α c g u)‖
      ≤ (((n + 1) ^ (p + 1) * HC * Eb Kg Bβ Xa e ((p + 1) * n) Lb : ℕ) : ℝ) := by
  rw [α_eq, map_sum]
  have hcard : (Finset.univ : Finset (Fin (p + 1) → Fin (n + 1))).card = (n + 1) ^ (p + 1) := by
    simp
  calc ‖∑ ν, intEmb τ (D.ent g u ν * c ν)‖ ≤ ∑ ν, ‖intEmb τ (D.ent g u ν * c ν)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _ν : Fin (p + 1) → Fin (n + 1),
          ((Eb Kg Bβ Xa e ((p + 1) * n) Lb : ℕ) : ℝ) * HC :=
        Finset.sum_le_sum fun ν _ => by
          rw [map_mul, norm_mul]
          exact mul_le_mul (D.norm_ent_le τ hKg1 hgen he hXa1 ha hB ν hu) (hc ν)
            (norm_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        push_cast
        ring

/-- **Siegel's lemma for the auxiliary function.** -/
theorem exists_coeffs {m x n r Kg Bβ Xa e cS : ℕ} {cS₀ : ℝ} (hm : 1 ≤ m) (hx : 1 ≤ x)
    (hr : r = x ^ (p + 1)) (hn : n + 1 = 2 * m ^ p * x ^ p) (hKg1 : 1 ≤ Kg)
    (hgen : ∀ (τ : K →+* ℂ) k i, pl1 (intEmb τ) (D.gen k i) ≤ Kg)
    (he : ∀ k i, (D.gen k i).totalDegree ≤ e + 1) (hXa1 : 1 ≤ Xa)
    (ha : ∀ (τ : K →+* ℂ) i, ‖intEmb τ (D.a i)‖ ≤ Xa)
    (hB : ∀ (τ : K →+* ℂ) (g : Fin p → ℕ), (∀ l, g l < m) →
      ∀ j, 1 + ‖intEmb τ (D.β g j)‖ ≤ Bβ)
    (hcS : cS₀ ≤ cS)
    (hS : ∀ {ρ β : Type} [Fintype ρ] [Fintype β] (a : Matrix ρ β (𝓞 K)) {P : ℕ} {A : ℝ},
      a ≠ 0 → 0 < P → Fintype.card β = 2 * P → Fintype.card ρ ≤ P →
      (∀ k l, house (a k l : K) ≤ A) →
      ∃ ξ : β → 𝓞 K, ξ ≠ 0 ∧ a.mulVec ξ = 0 ∧ ∀ l, house (ξ l : K) ≤ cS₀ * (2 * P) * A) :
    ∃ c : (Fin (p + 1) → Fin (n + 1)) → 𝓞 K, c ≠ 0 ∧
      (∀ g : Fin p → ℕ, (∀ l, g l < m) → ∀ τ : Fin p → ℕ, (∀ k, τ k < r) →
        D.α c g (canon τ) = 0) ∧
      ∀ (τ : K →+* ℂ) ν, ‖intEmb τ (c ν)‖
        ≤ ((cS * (n + 1) ^ (p + 1) * Eb Kg Bβ Xa e ((p + 1) * n) (p * r) : ℕ) : ℝ) := by
  classical
  have hr1 : 1 ≤ r := by rw [hr]; exact Nat.one_le_pow _ _ hx
  let A : Matrix ((Fin p → Fin m) × (Fin p → Fin r)) (Fin (p + 1) → Fin (n + 1)) (𝓞 K) :=
    fun gτ ν => D.ent (fun l => (gτ.1 l : ℕ)) (canon fun k => (gτ.2 k : ℕ)) ν
  set P := m ^ p * x ^ p * (n + 1) ^ p with hPdef
  have hP : 0 < P := by positivity
  have hcardβ : Fintype.card (Fin (p + 1) → Fin (n + 1)) = 2 * P := by
    have h1 : Fintype.card (Fin (p + 1) → Fin (n + 1)) = (n + 1) ^ p * (n + 1) := by
      simp [pow_succ]
    rw [h1]
    nth_rewrite 2 [hn]
    rw [hPdef]
    ring
  have hcardρ : Fintype.card ((Fin p → Fin m) × (Fin p → Fin r)) ≤ P := by
    have h1 : Fintype.card ((Fin p → Fin m) × (Fin p → Fin r)) = m ^ p * r ^ p := by simp
    have h2 : r ^ p = x ^ p * (x ^ p) ^ p := by
      rw [hr, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      ring
    have h3 : x ^ p ≤ n + 1 := by
      rw [hn]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    rw [h1, h2, hPdef, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 p))
  have hA0 : A ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun h0 (fun _ => ⟨0, by omega⟩, fun _ => ⟨0, by omega⟩))
      (fun _ => 0)
    have hcan : canon (fun _ : Fin p => 0) = [] := by simp [canon]
    have hexp : expo (fun _ : Fin (p + 1) => (0 : Fin (n + 1))) = 0 := Finsupp.ext fun _ => rfl
    have h2 : A (fun _ => ⟨0, by omega⟩, fun _ => ⟨0, by omega⟩) (fun _ => 0) = 1 := by
      show D.ent (fun _ => 0) (canon fun _ => 0) (fun _ => 0) = 1
      rw [ent, hcan, hexp, Dw_nil]
      simp
    rw [h2] at h1
    exact one_ne_zero h1
  have habs : ∀ k l, house (A k l : K) ≤ ((Eb Kg Bβ Xa e ((p + 1) * n) (p * r) : ℕ) : ℝ) := by
    intro k l
    rw [house, NumberField.canonicalEmbedding.norm_le_iff]
    intro τ
    refine D.norm_ent_le τ hKg1 (hgen τ) he hXa1 (ha τ)
      (hB τ _ fun j => (k.1 j).isLt) l ?_
    rw [length_canon]
    calc ∑ j, ((k.2 j : ℕ)) ≤ ∑ _j : Fin p, r := Finset.sum_le_sum fun j _ => (k.2 j).isLt.le
      _ = p * r := by simp
  obtain ⟨c, hc0, hc, hcb⟩ := hS A hA0 hP hcardβ hcardρ habs
  refine ⟨c, hc0, fun g hg τ hτ => ?_, fun τ ν => ?_⟩
  · rw [α_eq]
    exact congrFun hc (fun l => ⟨g l, hg l⟩, fun k => ⟨τ k, hτ k⟩)
  · have h1 := hcb ν
    rw [house, NumberField.canonicalEmbedding.norm_le_iff] at h1
    refine (h1 τ).trans ?_
    have h2 : ((2 * P : ℕ) : ℝ) = ((n + 1) ^ (p + 1) : ℕ) := by
      rw [← hcardβ]
      simp
    push_cast at h2 ⊢
    rw [h2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcS (by positivity))
      (by positivity)

end SatzData

end Azurite.SchneiderBeta
