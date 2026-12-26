/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section17

@[expose] public section

/-!
# DLMF 10.18.17: the coefficients of `M_ν²`

`|H⁽¹⁾_ν(x)|² ∼ (2/(πx)) ∑ c_p x^{−p}` with `c_p = ∑_{j+l=p} i^j(−i)^l a_j(ν)a_l(ν)` (the Cauchy
product of the expansions 10.17.5 and 10.17.6). From `8(k+1)a_{k+1} = (μ − (2k+1)²)a_k` alone
(`μ = 4ν²`), three antidiagonal sums `∑ α_jβ_l`, `∑ (j − l)α_jβ_l`, `∑ (j − l)²α_jβ_l` satisfy
first-order relations. These give `4(p+2)c_{p+2} = (p+1)(μ − (p+1)²)c_p` (`convCoeff_rec`), hence
DLMF's closed form `c_{2k} = (2k−1)!!/((2k)!! 4^k) ∏_{j≤k}(μ − (2j−1)²)` and `c_{2k+1} = 0`.
-/

open Complex Finset

namespace Azurite.DLMF

section conv

variable {μ : ℂ} {α β : ℕ → ℂ}
  (hα : ∀ k : ℕ, 8 * ((k : ℂ) + 1) * α (k + 1) = I * (μ - (2 * k + 1) ^ 2) * α k)
  (hβ : ∀ k : ℕ, 8 * ((k : ℂ) + 1) * β (k + 1) = -I * (μ - (2 * k + 1) ^ 2) * β k)
include hα hβ

omit hβ in
/-- Shifting the first index: `∑_{j+l=p+1} j F(j−1, l) α_jβ_l = ∑_{j+l=p} (iP(j)/8) F(j,l) α_jβ_l`. -/
theorem sum_shift_fst (F : ℕ → ℕ → ℂ) (p : ℕ) :
    8 * ∑ x ∈ antidiagonal (p + 1), (x.1 : ℂ) * F (x.1 - 1) x.2 * α x.1 * β x.2 =
      ∑ x ∈ antidiagonal p, I * (μ - (2 * x.1 + 1) ^ 2) * F x.1 x.2 * α x.1 * β x.2 := by
  rw [Nat.sum_antidiagonal_succ, mul_add, Finset.mul_sum]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun x _ => ?_
  have := hα x.1
  push_cast
  linear_combination F x.1 x.2 * β x.2 * this

omit hα in
/-- Shifting the second index. -/
theorem sum_shift_snd (F : ℕ → ℕ → ℂ) (p : ℕ) :
    8 * ∑ x ∈ antidiagonal (p + 1), (x.2 : ℂ) * F x.1 (x.2 - 1) * α x.1 * β x.2 =
      ∑ x ∈ antidiagonal p, -I * (μ - (2 * x.2 + 1) ^ 2) * F x.1 x.2 * α x.1 * β x.2 := by
  rw [Nat.sum_antidiagonal_succ', mul_add, Finset.mul_sum]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun x _ => ?_
  have := hβ x.2
  push_cast
  linear_combination F x.1 x.2 * α x.1 * this

/-- `c_p = ∑_{j+l=p} α_jβ_l`. -/
noncomputable def convC (α β : ℕ → ℂ) (p : ℕ) : ℂ := ∑ x ∈ antidiagonal p, α x.1 * β x.2
/-- `∑_{j+l=p} (j − l)α_jβ_l`. -/
noncomputable def convV (α β : ℕ → ℂ) (p : ℕ) : ℂ :=
  ∑ x ∈ antidiagonal p, ((x.1 : ℂ) - x.2) * α x.1 * β x.2
/-- `∑_{j+l=p} (j − l)²α_jβ_l`. -/
noncomputable def convW (α β : ℕ → ℂ) (p : ℕ) : ℂ :=
  ∑ x ∈ antidiagonal p, ((x.1 : ℂ) - x.2) ^ 2 * α x.1 * β x.2

omit hα hβ in
theorem natCast_mul_natCast_sub_one (n : ℕ) : (n : ℂ) * ((n - 1 : ℕ) : ℂ) = n * (n - 1) := by
  rcases n with _ | n
  · simp
  · simp

theorem convA (q : ℕ) :
    8 * ((q : ℂ) + 1) * convC α β (q + 1) = -4 * I * ((q : ℂ) + 1) * convV α β q := by
  have e1 := sum_shift_fst (β := β) hα (fun _ _ => 1) q
  have e2 := sum_shift_snd (α := α) hβ (fun _ _ => 1) q
  have h1 : 8 * ((q : ℂ) + 1) * convC α β (q + 1) =
      8 * ∑ x ∈ antidiagonal (q + 1), (x.1 : ℂ) * 1 * α x.1 * β x.2 +
        8 * ∑ x ∈ antidiagonal (q + 1), (x.2 : ℂ) * 1 * α x.1 * β x.2 := by
    rw [← mul_add, ← sum_add_distrib, convC, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    have h := mem_antidiagonal.mp hx
    have h' : (x.1 : ℂ) + x.2 = q + 1 := by exact_mod_cast h
    rw [← h']; ring
  rw [h1, e1, e2, ← sum_add_distrib, convV, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h' : (x.1 : ℂ) + x.2 = q := by exact_mod_cast mem_antidiagonal.mp hx
  rw [← h']; ring

theorem convB (q : ℕ) :
    8 * convV α β (q + 1) =
      I * (2 * μ - 2 * ((q : ℂ) + 1) ^ 2) * convC α β q - 2 * I * convW α β q := by
  have e1 := sum_shift_fst (β := β) hα (fun _ _ => 1) q
  have e2 := sum_shift_snd (α := α) hβ (fun _ _ => 1) q
  have h1 : 8 * convV α β (q + 1) =
      8 * ∑ x ∈ antidiagonal (q + 1), (x.1 : ℂ) * 1 * α x.1 * β x.2 -
        8 * ∑ x ∈ antidiagonal (q + 1), (x.2 : ℂ) * 1 * α x.1 * β x.2 := by
    rw [← mul_sub, ← sum_sub_distrib, convV]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [h1, e1, e2, ← sum_sub_distrib, convC, convW, Finset.mul_sum, Finset.mul_sum,
    ← sum_sub_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h' : (x.1 : ℂ) + x.2 = q := by exact_mod_cast mem_antidiagonal.mp hx
  rw [← h']; ring

theorem convCW (q : ℕ) :
    8 * (q : ℂ) * convV α β (q + 1) = -4 * I * ((q : ℂ) + 1) * convW α β q := by
  have e1 := sum_shift_fst (β := β) hα (fun a b => (a : ℂ) - b) q
  have e2 := sum_shift_snd (α := α) hβ (fun a b => (a : ℂ) - b) q
  have h1 : 8 * (q : ℂ) * convV α β (q + 1) =
      8 * ∑ x ∈ antidiagonal (q + 1),
          (x.1 : ℂ) * (((x.1 - 1 : ℕ) : ℂ) - x.2) * α x.1 * β x.2 +
        8 * ∑ x ∈ antidiagonal (q + 1),
          (x.2 : ℂ) * ((x.1 : ℂ) - ((x.2 - 1 : ℕ) : ℂ)) * α x.1 * β x.2 := by
    rw [← mul_add, ← sum_add_distrib, convV, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    have h' : (x.1 : ℂ) + x.2 = q + 1 := by exact_mod_cast mem_antidiagonal.mp hx
    have a1 := natCast_mul_natCast_sub_one x.1
    have a2 := natCast_mul_natCast_sub_one x.2
    have e : (q : ℂ) = x.1 + x.2 - 1 := by rw [h']; ring
    rw [e]
    linear_combination (-(α x.1 * β x.2)) * a1 + (α x.1 * β x.2) * a2
  rw [h1, e1, e2, ← sum_add_distrib, convW, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h' : (x.1 : ℂ) + x.2 = q := by exact_mod_cast mem_antidiagonal.mp hx
  rw [← h']; ring

/-- **The recurrence** `4(p+2)c_{p+2} = (p+1)(μ − (p+1)²)c_p`. -/
theorem convCoeff_rec (p : ℕ) :
    4 * ((p : ℂ) + 2) * convC α β (p + 2) =
      ((p : ℂ) + 1) * (μ - ((p : ℂ) + 1) ^ 2) * convC α β p := by
  have hA := convA hα hβ (p + 1)
  have hB := convB hα hβ p
  have hC := convCW hα hβ p
  push_cast at hA
  linear_combination (1 / 2 : ℂ) * hA - I / 2 * ((p : ℂ) + 1) * hB + I / 4 * hC +
    (((p : ℂ) + 1) * (((p : ℂ) + 1) ^ 2 - μ) * convC α β p) * I_sq

end conv

/-! ### The Hankel coefficients -/

/-- DLMF's coefficient of `(2x)^{−2k}` in 10.18.17:
`(1·3⋯(2k−1))/(2·4⋯2k) (μ − 1)(μ − 9)⋯(μ − (2k−1)²)`, `μ = 4ν²`. -/
noncomputable def besselM2Coeff (ν : ℂ) (k : ℕ) : ℂ :=
  ∏ j ∈ range k, ((2 * (j : ℂ) + 1) / (2 * j + 2) * (4 * ν ^ 2 - (2 * j + 1) ^ 2))

theorem besselM2Coeff_succ (ν : ℂ) (k : ℕ) : besselM2Coeff ν (k + 1) =
    besselM2Coeff ν k * ((2 * (k : ℂ) + 1) / (2 * k + 2) * (4 * ν ^ 2 - (2 * k + 1) ^ 2)) :=
  prod_range_succ _ _

theorem hankel_alpha_rec (ν : ℂ) (k : ℕ) :
    8 * ((k : ℂ) + 1) * (I ^ (k + 1) * hankelA ν (k + 1)) =
      I * (4 * ν ^ 2 - (2 * k + 1) ^ 2) * (I ^ k * hankelA ν k) := by
  rw [hankelA_succ]
  have : (8 * ((k : ℂ) + 1)) ≠ 0 := by
    have : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    exact mul_ne_zero (by norm_num) this
  field_simp
  ring

theorem hankel_beta_rec (ν : ℂ) (k : ℕ) :
    8 * ((k : ℂ) + 1) * ((-I) ^ (k + 1) * hankelA ν (k + 1)) =
      -I * (4 * ν ^ 2 - (2 * k + 1) ^ 2) * ((-I) ^ k * hankelA ν k) := by
  rw [hankelA_succ]
  have : (8 * ((k : ℂ) + 1)) ≠ 0 := by
    have : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    exact mul_ne_zero (by norm_num) this
  field_simp
  ring

/-- The coefficients of `|∑ iᵏaₖx^{−k}|²`. -/
noncomputable def hankelConv (ν : ℂ) (p : ℕ) : ℂ :=
  convC (fun k => I ^ k * hankelA ν k) (fun k => (-I) ^ k * hankelA ν k) p

/-- `c_{2k} = (DLMF coefficient)/4^k`, `c_{2k+1} = 0`. -/
theorem hankelConv_closed (ν : ℂ) (k : ℕ) :
    hankelConv ν (2 * k) = besselM2Coeff ν k / 4 ^ k ∧ hankelConv ν (2 * k + 1) = 0 := by
  have hrec := convCoeff_rec (μ := 4 * ν ^ 2) (α := fun k => I ^ k * hankelA ν k)
    (β := fun k => (-I) ^ k * hankelA ν k) (hankel_alpha_rec ν) (hankel_beta_rec ν)
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [hankelConv, convC, besselM2Coeff, hankelA_zero]
    · simp only [hankelConv, convC, mul_zero, zero_add]
      rw [Nat.sum_antidiagonal_succ]
      simp [hankelA_zero]
  | succ k ih =>
    obtain ⟨h0, h1⟩ := ih
    have e0 := hrec (2 * k)
    have e1 := hrec (2 * k + 1)
    rw [show 2 * k + 2 = 2 * (k + 1) by ring] at e0
    rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring] at e1
    have hp0 : (4 * ((↑(2 * k) : ℂ) + 2)) ≠ 0 := by
      have : ((↑(2 * k) : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 2 ≠ 0)
      exact mul_ne_zero (by norm_num) this
    have hp1 : (4 * ((↑(2 * k + 1) : ℂ) + 2)) ≠ 0 := by
      have : ((↑(2 * k + 1) : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 + 2 ≠ 0)
      exact mul_ne_zero (by norm_num) this
    unfold hankelConv at h0 h1 ⊢
    refine ⟨?_, ?_⟩
    · rw [besselM2Coeff_succ]
      rw [h0] at e0
      have hx := eq_div_of_mul_eq hp0 ((mul_comm _ _).trans e0)
      rw [hx]
      push_cast
      field_simp
      ring
    · rw [h1, mul_zero] at e1
      exact (mul_eq_zero.mp e1).resolve_left hp1

end Azurite.DLMF
