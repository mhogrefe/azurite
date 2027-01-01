/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section8
public import Azurite.Texts.DLMF.Chapter10.Section22SonineY
public import Azurite.Texts.DLMF.Chapter11.Section9Series
public import Azurite.Texts.DLMF.Chapter11.Section10Series

@[expose] public section

/-!
# DLMF §11.10(viii): 11.10.30, 11.10.31

`½S₁(ν, z) = ∑′ (−1)^kJ_{k−½ν}(½z)J_{k+½ν}(½z)` and `½S₂(ν, z) = ∑ (−1)^kJ_{k−½ν+½}(½z)J_{k+½ν+½}(½z)`: insert 10.8.3 and sum by diagonals with
`∑_{k≤m} (2m+1 choose m−k) = 4^m`, `∑′_{k≤m} (2m choose m−k) = ½·4^m`. With 11.10.8, 11.10.9 these are 11.10.30 and 11.10.31.
-/

open Complex Filter Topology Set
open scoped Real Nat

namespace Azurite.DLMF

/-- `m!/Γ(c + m + 1) = O(2^m)`. -/
theorem exists_inv_Gamma_factorial_le (c : ℂ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, ‖(Gamma (c + m + 1))⁻¹‖ ≤ B * (2 ^ m / m !) := by
  set x : ℕ → ℝ := fun m => ‖(Gamma (c + m + 1))⁻¹‖ * m ! / 2 ^ m with hx
  have hx0 : ∀ m, 0 ≤ x m := fun m => by simp only [hx]; positivity
  set N := ⌈2 * ‖c‖⌉₊ with hN
  have hstep : ∀ m, N ≤ m → x (m + 1) ≤ x m := fun m hm => by
    have h1 : 2 * ‖c‖ ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast hm)
    have h2 : ((m : ℝ) + 1) / 2 ≤ ‖c + m + 1‖ := by
      have h3 : ‖((m + 1 : ℕ) : ℂ)‖ ≤ ‖c + m + 1‖ + ‖c‖ := by
        calc _ = ‖(c + m + 1) - c‖ := by congr 1; push_cast; ring
          _ ≤ _ := norm_sub_le _ _
      rw [Complex.norm_natCast] at h3; push_cast at h3; linarith
    have h4 := congrArg norm (inv_Gamma_eq_mul_inv_Gamma_add_one (c + m + 1))
    rw [norm_mul] at h4
    simp only [hx]
    rw [h4, Nat.factorial_succ, pow_succ, show c + ((m + 1 : ℕ) : ℂ) + 1 = c + m + 1 + 1 by push_cast; ring]
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h5 : 0 ≤ ‖(Gamma (c + m + 1 + 1))⁻¹‖ * (m ! : ℝ) * 2 ^ m := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h2 h5]
  have hle : ∀ m, x m ≤ ∑ i ∈ Finset.range (N + 1), x i := fun m => by
    by_cases hm : m ≤ N
    · exact Finset.single_le_sum (fun i _ => hx0 i) (Finset.mem_range.2 (by omega))
    · push Not at hm
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm.le
      have : ∀ d, x (N + d) ≤ x N := fun d => by
        induction d with
        | zero => exact le_rfl
        | succ d ih => exact (hstep (N + d) (by omega)).trans ih
      exact (this d).trans (Finset.single_le_sum (fun i _ => hx0 i) (Finset.mem_range.2 (by omega)))
  refine ⟨∑ i ∈ Finset.range (N + 1), x i, Finset.sum_nonneg fun i _ => hx0 i, fun m => ?_⟩
  have h := hle m
  have hf : (0 : ℝ) < m ! := by positivity
  simp only [hx] at h ⊢
  rw [div_le_iff₀ (by positivity)] at h
  rw [mul_div_assoc', le_div_iff₀ hf]; exact h

theorem ascPochhammer_div_factorial (n j : ℕ) : (ascPochhammer ℂ j).eval ((n + j + 1 : ℕ) : ℂ) / (j ! : ℂ) = ((n + 2 * j).choose j : ℂ) := by
  have h1 : (j ! : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have h2 := Nat.ascFactorial_eq_factorial_mul_choose (n + j) j
  rw [div_eq_iff h1, ← ascPochhammer_eval_cast, ascPochhammer_nat_eq_ascFactorial, h2, show n + j + j = n + 2 * j by ring]
  push_cast; ring

/-- `J_{k+α}(w)J_{k+β}(w)`, `α + β = e`, by 10.8.3. -/
theorem besselJ_mul_series {α β : ℂ} {e : ℕ} (he : α + β = e) {w : ℂ} (hw : w ≠ 0) (k : ℕ) : besselJ (k + α) w * besselJ (k + β) w =
    ∑' j : ℕ, (1 / 2 * w) ^ e * ((-1) ^ j * ((2 * k + e + 2 * j).choose j : ℂ) * (1 / 4 * w ^ 2) ^ (k + j) *
      ((Gamma (α + (k + j : ℕ) + 1))⁻¹ * (Gamma (β + (k + j : ℕ) + 1))⁻¹)) := by
  have h2 : (k : ℂ) + α + (k + β) = ((2 * k + e : ℕ) : ℂ) := by push_cast; rw [← he]; ring
  rw [dlmf_10_8_3 _ _ hw, h2, cpow_natCast, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [← ascPochhammer_div_factorial, neg_pow, pow_add (1 / 2 * w), pow_mul, show (1 / 2 * w) ^ 2 = 1 / 4 * w ^ 2 by ring, pow_add (1 / 4 * w ^ 2),
    show ((2 * k + e : ℕ) : ℂ) + j + 1 = ((2 * k + e + j + 1 : ℕ) : ℂ) by push_cast; ring, show (k : ℂ) + α + j + 1 = α + (k + j : ℕ) + 1 by push_cast; ring,
    show (k : ℂ) + β + j + 1 = β + (k + j : ℕ) + 1 by push_cast; ring]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- The sum of the products by diagonals, with weights `g_k`. -/
theorem hasSum_besselJ_mul {α β κ : ℂ} {e : ℕ} (he : α + β = e) {w : ℂ} (hw : w ≠ 0) {g : ℕ → ℂ} (hg : ∀ k, ‖g k‖ ≤ 1)
    (hsum : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), g k * ((2 * m + e).choose (m - k) : ℂ) = κ * 4 ^ m) {A : ℂ}
    (hA : HasSum (fun m : ℕ => κ * (1 / 2 * w) ^ e * ((-1) ^ m * w ^ (2 * m) * ((Gamma (α + m + 1))⁻¹ * (Gamma (β + m + 1))⁻¹))) A) :
    HasSum (fun k : ℕ => g k * ((-1) ^ k * besselJ (k + α) w * besselJ (k + β) w)) A := by
  obtain ⟨B1, hB1, b1⟩ := exists_norm_inv_Gamma_le_ball α 0
  obtain ⟨B2, hB2, b2⟩ := exists_inv_Gamma_factorial_le β
  set y := 1 / 4 * w ^ 2 with hy
  set T : ℕ → ℕ → ℂ := fun k j => g k * (-1) ^ k * ((1 / 2 * w) ^ e * ((-1) ^ j * ((2 * k + e + 2 * j).choose j : ℂ) * y ^ (k + j) *
      ((Gamma (α + (k + j : ℕ) + 1))⁻¹ * (Gamma (β + (k + j : ℕ) + 1))⁻¹))) with hT
  set C := ‖1 / 2 * w‖ ^ e * 2 ^ e * B1 * B2 with hC
  have hTb : ∀ k j, ‖T k j‖ ≤ C * ((8 * ‖y‖) ^ k / k !) * ((8 * ‖y‖) ^ j / j !) := fun k j => by
    have h1 : (((2 * k + e + 2 * j).choose j : ℕ) : ℝ) ≤ 2 ^ e * 4 ^ (k + j) := by
      have h2 : (2 * k + e + 2 * j).choose j ≤ 2 ^ (2 * k + e + 2 * j) := Nat.choose_le_two_pow _ _
      have h3 : (2 : ℕ) ^ (2 * k + e + 2 * j) = 2 ^ e * 4 ^ (k + j) := by rw [show 2 * k + e + 2 * j = e + 2 * (k + j) by ring, pow_add, pow_mul]; norm_num
      rw [h3] at h2; exact_mod_cast h2
    have h4 : (1 : ℝ) / (k + j)! ≤ 1 / (k ! * j !) := by
      have : k ! * j ! ≤ (k + j)! := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add k j)
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast this)
    have h5 := b1 α (by simp) (k + j)
    have h6 := b2 (k + j)
    simp only [hT, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, mul_one, Complex.norm_natCast]
    calc _ ≤ 1 * (‖(1 / 2 : ℂ)‖ * ‖w‖) ^ e * (2 ^ e * 4 ^ (k + j) * ‖y‖ ^ (k + j) * (B1 * (B2 * (2 ^ (k + j) / (k + j)!)))) := by
          rw [mul_assoc 1]; gcongr; exact hg k
      _ = ‖1 / 2 * w‖ ^ e * 2 ^ e * B1 * B2 * (4 ^ (k + j) * 2 ^ (k + j)) * ‖y‖ ^ (k + j) * (1 / (k + j)!) := by rw [norm_mul (1 / 2 : ℂ) w]; ring
      _ ≤ ‖1 / 2 * w‖ ^ e * 2 ^ e * B1 * B2 * (4 ^ (k + j) * 2 ^ (k + j)) * ‖y‖ ^ (k + j) * (1 / (k ! * j !)) := by gcongr
      _ = _ := by rw [← mul_pow (4 : ℝ) 2, hC, mul_pow 8, mul_pow 8, show (4 * 2 : ℝ) = 8 by norm_num, pow_add, pow_add]; field_simp
  refine hasSum_of_antidiagonal (T := T) (B := C) (r := 8 * ‖y‖) (by positivity) (by positivity) hTb (fun k => ?_) (fun m => ?_) hA
  · have hs : Summable (T k) := Summable.of_norm_bounded ((Real.summable_pow_div_factorial (8 * ‖y‖)).mul_left _) (hTb k)
    have h := hs.hasSum
    have e1 : ∑' j, T k j = g k * ((-1) ^ k * besselJ (k + α) w * besselJ (k + β) w) := by
      rw [mul_assoc ((-1 : ℂ) ^ k), besselJ_mul_series he hw, ← mul_assoc, ← tsum_mul_left]
    rwa [e1] at h
  · have h1 : ∀ k ∈ Finset.range (m + 1), T k (m - k) = (1 / 2 * w) ^ e * ((-1) ^ m * y ^ m * ((Gamma (α + m + 1))⁻¹ * (Gamma (β + m + 1))⁻¹)) *
        (g k * ((2 * m + e).choose (m - k) : ℂ)) := fun k hk => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by have := Finset.mem_range.1 hk; omega : k ≤ m)
      simp only [hT]
      rw [Nat.add_sub_cancel_left, show 2 * k + e + 2 * j = 2 * (k + j) + e by ring, pow_add (-1 : ℂ)]; ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hsum, show w ^ (2 * m) = 4 ^ m * y ^ m by rw [← mul_pow, pow_mul]; congr 1; rw [hy]; ring]
    ring

/-! ### Binomial sums -/

theorem sum_choose_odd (m : ℕ) : ∑ k ∈ Finset.range (m + 1), (1 : ℂ) * ((2 * m + 1).choose (m - k) : ℂ) = 1 * 4 ^ m := by
  have h := Finset.sum_range_reflect (fun i => ((2 * m + 1).choose i : ℂ)) (m + 1)
  simp only [Nat.add_sub_cancel] at h
  simp_rw [one_mul]
  rw [h]
  exact_mod_cast Nat.sum_range_choose_halfway m

/-- The weights `½, 1, 1, …` of a primed sum. -/
noncomputable def primeWeight (k : ℕ) : ℂ := if k = 0 then 1 / 2 else 1

theorem sum_choose_even (m : ℕ) : ∑ k ∈ Finset.range (m + 1), primeWeight k * ((2 * m + 0).choose (m - k) : ℂ) = 1 / 2 * 4 ^ m := by
  have h := Finset.sum_range_reflect (fun i => ((2 * m).choose i : ℂ)) (m + 1)
  simp only [Nat.add_sub_cancel] at h
  have h1 : ∑ k ∈ Finset.range (m + 1), primeWeight k * ((2 * m + 0).choose (m - k) : ℂ) = (∑ i ∈ Finset.range (m + 1), ((2 * m).choose i : ℂ)) - 1 / 2 * ((2 * m).choose m : ℂ) := by
    rw [← h, Finset.sum_range_succ', Finset.sum_range_succ' _ m]
    simp only [primeWeight, Nat.succ_ne_zero, ↓reduceIte, one_mul, Nat.sub_zero, add_zero]
    ring
  have h2 : (∑ i ∈ Finset.range (m + 1), ((2 * m + 1).choose i : ℂ)) = 2 * (∑ i ∈ Finset.range (m + 1), ((2 * m).choose i : ℂ)) - ((2 * m).choose m : ℂ) := by
    rw [Finset.sum_range_succ', Finset.sum_congr rfl fun i _ => by rw [Nat.choose_succ_succ, Nat.cast_add], Finset.sum_add_distrib]
    have h3 := Finset.sum_range_succ' (fun i => ((2 * m).choose i : ℂ)) m
    have h4 := Finset.sum_range_succ (fun i => ((2 * m).choose i : ℂ)) m
    simp only [Nat.choose_zero_right, Nat.succ_eq_add_one] at h3 ⊢
    linear_combination -h3 - h4
  have h5 : (∑ i ∈ Finset.range (m + 1), ((2 * m + 1).choose i : ℂ)) = 4 ^ m := by exact_mod_cast Nat.sum_range_choose_halfway m
  rw [h1]; linear_combination -(1 / 2) * h2 + (1 / 2) * h5

/-! ### 11.10.30, 11.10.31 -/

/-- `∑′ (−1)^kJ_{k−½ν}(½z)J_{k+½ν}(½z) = ½S₁(ν, z)`, `z ≠ 0`; the term `k = 0` is halved. -/
theorem hasSum_angerS1_prod (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ => primeWeight k * ((-1) ^ k * besselJ (k - 1 / 2 * ν) (1 / 2 * z) * besselJ (k + 1 / 2 * ν) (1 / 2 * z))) (1 / 2 * angerS1 ν z) := by
  have h := hasSum_besselJ_mul (α := -(1 / 2 * ν)) (β := 1 / 2 * ν) (κ := 1 / 2) (e := 0) (by push_cast; ring) (w := 1 / 2 * z) (mul_ne_zero (by norm_num) hz)
    (g := primeWeight) (fun k => by unfold primeWeight; split_ifs <;> norm_num) sum_choose_even (A := 1 / 2 * angerS1 ν z)
    (((dlmf_11_10_10 ν z).2.mul_left (1 / 2)).congr_fun fun m => by
      rw [pow_zero, show -(1 / 2 * ν) + (m : ℂ) + 1 = m - 1 / 2 * ν + 1 by ring, show 1 / 2 * ν + (m : ℂ) + 1 = m + 1 / 2 * ν + 1 by ring]
      simp only [div_eq_mul_inv, mul_inv]; ring)
  simpa only [← sub_eq_add_neg] using h

/-- `∑ (−1)^kJ_{k−½ν+½}(½z)J_{k+½ν+½}(½z) = ½S₂(ν, z)`, `z ≠ 0`. -/
theorem hasSum_angerS2_prod (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    HasSum (fun k : ℕ => (-1) ^ k * besselJ (k - 1 / 2 * ν + 1 / 2) (1 / 2 * z) * besselJ (k + 1 / 2 * ν + 1 / 2) (1 / 2 * z)) (1 / 2 * angerS2 ν z) := by
  have h := hasSum_besselJ_mul (α := -(1 / 2 * ν) + 1 / 2) (β := 1 / 2 * ν + 1 / 2) (κ := 1) (e := 1) (by push_cast; ring) (w := 1 / 2 * z) (mul_ne_zero (by norm_num) hz)
    (g := fun _ => 1) (fun k => by simp) sum_choose_odd (A := 1 / 2 * angerS2 ν z)
    (((dlmf_11_10_11 ν z).2.mul_left (1 / 2)).congr_fun fun m => by
      rw [pow_one, show -(1 / 2 * ν) + 1 / 2 + (m : ℂ) + 1 = m - 1 / 2 * ν + 3 / 2 by ring, show 1 / 2 * ν + 1 / 2 + (m : ℂ) + 1 = m + 1 / 2 * ν + 3 / 2 by ring, pow_succ]
      simp only [div_eq_mul_inv, mul_inv]; ring)
  refine h.congr_fun fun k => ?_
  rw [one_mul, show (k : ℂ) + (-(1 / 2 * ν) + 1 / 2) = k - 1 / 2 * ν + 1 / 2 by ring, show (k : ℂ) + (1 / 2 * ν + 1 / 2) = k + 1 / 2 * ν + 1 / 2 by ring]

/-- **DLMF 11.10.30**, `z ≠ 0`; `primeWeight` halves the first term of the second sum. The series converge by `hasSum_angerS1_prod`, `hasSum_angerS2_prod`. -/
theorem dlmf_11_10_30 (ν : ℂ) {z : ℂ} (hz : z ≠ 0) : angerJ ν z =
    2 * sin (1 / 2 * ν * π) * ∑' k : ℕ, (-1) ^ k * besselJ (k - 1 / 2 * ν + 1 / 2) (1 / 2 * z) * besselJ (k + 1 / 2 * ν + 1 / 2) (1 / 2 * z) +
      2 * cos (1 / 2 * ν * π) * ∑' k : ℕ, primeWeight k * ((-1) ^ k * besselJ (k - 1 / 2 * ν) (1 / 2 * z) * besselJ (k + 1 / 2 * ν) (1 / 2 * z)) := by
  rw [(hasSum_angerS1_prod ν hz).tsum_eq, (hasSum_angerS2_prod ν hz).tsum_eq, dlmf_11_10_8, show 1 / 2 * ν * (π : ℂ) = 1 / 2 * π * ν by ring]; ring

/-- **DLMF 11.10.31**, `z ≠ 0`. -/
theorem dlmf_11_10_31 (ν : ℂ) {z : ℂ} (hz : z ≠ 0) : weberEc ν z =
    -2 * cos (1 / 2 * ν * π) * ∑' k : ℕ, (-1) ^ k * besselJ (k - 1 / 2 * ν + 1 / 2) (1 / 2 * z) * besselJ (k + 1 / 2 * ν + 1 / 2) (1 / 2 * z) +
      2 * sin (1 / 2 * ν * π) * ∑' k : ℕ, primeWeight k * ((-1) ^ k * besselJ (k - 1 / 2 * ν) (1 / 2 * z) * besselJ (k + 1 / 2 * ν) (1 / 2 * z)) := by
  rw [(hasSum_angerS1_prod ν hz).tsum_eq, (hasSum_angerS2_prod ν hz).tsum_eq, dlmf_11_10_9, show 1 / 2 * ν * (π : ℂ) = 1 / 2 * π * ν by ring]; ring

end Azurite.DLMF
