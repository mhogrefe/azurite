/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter11.Section10Series

@[expose] public section

/-!
# DLMF §11.11(ii) Anger–Weber functions for large `|ν|`, fixed `z`

11.11.5, 11.11.6 for `ν → ∞` at a distance `≥ d > 0` from the integers, and 11.11.7, from 11.10.17, 11.10.18 and the series of `s_{0,ν}`, `s_{−1,ν}`:
if the factors of `a_k(μ, ν)` stay away from `0`, then `s_{μ,ν}(z) = z^{μ+1}/((μ+1)² − ν²) + O(ν^{−4})` (`exists_lommels_large_order`).
-/

open Complex Filter Topology Set
open scoped Real Nat

namespace Azurite.DLMF

/-- `|(2m + 1 + μ)² − ν²| ≥ d·m` for real `μ ≥ −1` if both factors are at least `d`. -/
theorem lommel_factor_ge {μ : ℝ} (hμ : -1 ≤ μ) {ν : ℂ} {d : ℝ} (hd : 0 ≤ d) (m : ℕ) (h1 : d ≤ ‖((μ + 2 * m + 1 : ℝ) : ℂ) - ν‖) (h2 : d ≤ ‖((μ + 2 * m + 1 : ℝ) : ℂ) + ν‖) :
    d * m ≤ ‖((μ : ℂ) + 2 * m + 1) ^ 2 - ν ^ 2‖ := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h3 : 2 * (μ + 2 * m + 1) ≤ ‖((μ + 2 * m + 1 : ℝ) : ℂ) - ν‖ + ‖((μ + 2 * m + 1 : ℝ) : ℂ) + ν‖ := by
    refine le_trans ?_ (norm_add_le _ _)
    rw [show ((μ + 2 * m + 1 : ℝ) : ℂ) - ν + (((μ + 2 * m + 1 : ℝ) : ℂ) + ν) = ((2 * (μ + 2 * m + 1) : ℝ) : ℂ) by push_cast; ring, norm_real]
    exact le_abs_self _
  have e : ((μ : ℂ) + 2 * m + 1) ^ 2 - ν ^ 2 = (((μ + 2 * m + 1 : ℝ) : ℂ) - ν) * (((μ + 2 * m + 1 : ℝ) : ℂ) + ν) := by push_cast; ring
  rw [e, norm_mul]
  rcases le_total ‖((μ + 2 * m + 1 : ℝ) : ℂ) - ν‖ ‖((μ + 2 * m + 1 : ℝ) : ℂ) + ν‖ with h | h
  · exact mul_le_mul h1 (by linarith) hm (norm_nonneg _)
  · rw [mul_comm]; exact mul_le_mul (by linarith) h2 hd (norm_nonneg _)

/-- For large `|ν|` the factor with index `m ≤ 1` is at least `½|ν|²`. -/
theorem lommel_factor_large {μ : ℝ} (hμ : -1 ≤ μ) (hμ0 : μ ≤ 0) {ν : ℂ} (hν : 5 ≤ ‖ν‖) {m : ℕ} (hm : m ≤ 1) :
    1 / 2 * ‖ν‖ ^ 2 ≤ ‖((μ : ℂ) + 2 * m + 1) ^ 2 - ν ^ 2‖ := by
  have hm' : (m : ℝ) ≤ 1 := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : ‖ν ^ 2‖ - ‖((μ : ℂ) + 2 * m + 1) ^ 2‖ ≤ ‖((μ : ℂ) + 2 * m + 1) ^ 2 - ν ^ 2‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
  have h2 : ‖((μ : ℂ) + 2 * m + 1) ^ 2‖ ≤ 9 := by
    rw [norm_pow, show (μ : ℂ) + 2 * m + 1 = ((μ + 2 * m + 1 : ℝ) : ℂ) by push_cast; ring, norm_real, Real.norm_of_nonneg (by linarith)]
    nlinarith
  rw [norm_pow] at h1
  nlinarith

/-- `s_{μ,ν}(z) = z^{μ+1}/((μ+1)² − ν²) + O(ν^{−4})` as `ν → ∞` at a distance `≥ d` from `±(μ + 1 + 2m)`, for real `μ ∈ [−1, 0]`. -/
theorem exists_lommels_large_order {μ : ℝ} (hμ : -1 ≤ μ) (hμ0 : μ ≤ 0) (z : ℂ) {d : ℝ} (hd : 0 < d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ν : ℂ, 5 ≤ ‖ν‖ →
    (∀ m : ℕ, d ≤ ‖((μ + 2 * m + 1 : ℝ) : ℂ) - ν‖ ∧ d ≤ ‖((μ + 2 * m + 1 : ℝ) : ℂ) + ν‖) →
    ‖lommels μ ν z - z ^ ((μ : ℂ) + 1) / (((μ : ℂ) + 1) ^ 2 - ν ^ 2)‖ ≤ C / ‖ν‖ ^ 4 := by
  set B := ‖z‖ ^ 2 / d with hB
  have hB0 : 0 ≤ B := by positivity
  have hsum : Summable fun j : ℕ => B ^ j / j ! := Real.summable_pow_div_factorial B
  refine ⟨‖z ^ ((μ : ℂ) + 1)‖ * (4 * ‖z‖ ^ 2 * ∑' j : ℕ, B ^ j / j !), by positivity, fun ν hν hdist => ?_⟩
  have hν0 : 0 < ‖ν‖ := by linarith
  have hA : ∀ j : ℕ, 1 / 4 * ‖ν‖ ^ 4 * (d ^ j * j !) ≤ ‖lommelA μ ν (j + 2)‖ := fun j => by
    induction j with
    | zero =>
      have h0 := lommel_factor_large hμ hμ0 hν (m := 0) (by omega)
      have h1 := lommel_factor_large hμ hμ0 hν (m := 1) (by omega)
      rw [lommelA_succ, lommelA_succ, lommelA_zero, one_mul, norm_mul]
      refine le_trans (le_of_eq ?_) (mul_le_mul h0 h1 (by positivity) (norm_nonneg _))
      rw [pow_zero, Nat.factorial_zero]; push_cast; ring
    | succ j ih =>
      have h2 := lommel_factor_ge hμ hd.le (j + 2) (hdist (j + 2)).1 (hdist (j + 2)).2
      rw [show j + 1 + 2 = j + 2 + 1 by ring, lommelA_succ, norm_mul]
      have hj : d * ((j : ℝ) + 1) ≤ ‖((μ : ℂ) + 2 * ((j + 2 : ℕ) : ℂ) + 1) ^ 2 - ν ^ 2‖ := le_trans (by push_cast; nlinarith) h2
      calc 1 / 4 * ‖ν‖ ^ 4 * (d ^ (j + 1) * ((j + 1)! : ℝ)) = 1 / 4 * ‖ν‖ ^ 4 * (d ^ j * j !) * (d * ((j : ℝ) + 1)) := by rw [Nat.factorial_succ, pow_succ]; push_cast; ring
        _ ≤ _ := mul_le_mul ih hj (by positivity) (norm_nonneg _)
  have hs := (dlmf_11_9_3 μ ν z).1.of_norm
  have h1 : HasSum (fun j : ℕ => (-1) ^ (j + 1) * (z ^ (2 * (j + 1)) / lommelA μ ν (j + 1 + 1)))
      ((∑' k : ℕ, (-1) ^ k * (z ^ (2 * k) / lommelA μ ν (k + 1))) - 1 / (((μ : ℂ) + 1) ^ 2 - ν ^ 2)) := by
    have := (hasSum_nat_add_iff' 1).2 hs.hasSum
    simpa [lommelA_succ, lommelA_zero] using this
  have e : lommels μ ν z - z ^ ((μ : ℂ) + 1) / (((μ : ℂ) + 1) ^ 2 - ν ^ 2) =
      z ^ ((μ : ℂ) + 1) * ((∑' k : ℕ, (-1) ^ k * (z ^ (2 * k) / lommelA μ ν (k + 1))) - 1 / (((μ : ℂ) + 1) ^ 2 - ν ^ 2)) := by rw [lommels]; ring
  rw [e, norm_mul, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (h1.norm_le_of_bounded (hsum.hasSum.mul_left (4 * ‖z‖ ^ 2 / ‖ν‖ ^ 4)) fun j => ?_).trans (le_of_eq (by ring))
  have h3 := hA j
  have hpos : 0 < 1 / 4 * ‖ν‖ ^ 4 * (d ^ j * j !) := by positivity
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_div, norm_pow]
  calc ‖z‖ ^ (2 * (j + 1)) / ‖lommelA μ ν (j + 1 + 1)‖ ≤ ‖z‖ ^ (2 * (j + 1)) / (1 / 4 * ‖ν‖ ^ 4 * (d ^ j * j !)) := by gcongr
    _ = _ := by rw [hB, div_pow, ← pow_mul, show 2 * (j + 1) = 2 * j + 2 by ring, pow_add]; field_simp

/-- `|1 ± cos(πν)| ≤ 2e^{π|ℑν|}`. -/
theorem norm_one_add_cos_le (ν : ℂ) : ‖1 + cos (π * ν)‖ ≤ 2 * Real.exp (π * |ν.im|) ∧ ‖1 - cos (π * ν)‖ ≤ 2 * Real.exp (π * |ν.im|) := by
  have hE : 1 ≤ Real.exp (π * |ν.im|) := Real.one_le_exp (by positivity)
  have hc : ‖cos (π * ν)‖ ≤ Real.exp (π * |ν.im|) := by
    have h1 : ∀ s : ℝ, |s| = 1 → ‖cexp (s * (π * ν) * I)‖ ≤ Real.exp (π * |ν.im|) := fun s hs => by
      rw [Complex.norm_exp, Real.exp_le_exp]
      have e : ((s : ℂ) * (π * ν) * I).re = -(s * (π * ν.im)) := by simp
      rw [e]
      refine (neg_le_abs _).trans (le_of_eq ?_)
      rw [abs_mul, hs, one_mul, abs_mul, abs_of_pos Real.pi_pos]
    have h2 := h1 1 (by simp)
    have h3 := h1 (-1) (by simp)
    rw [Complex.cos, norm_div, Complex.norm_two, div_le_iff₀ two_pos]
    push_cast at h2 h3
    rw [one_mul] at h2
    rw [neg_one_mul] at h3
    linarith [norm_add_le (cexp (π * ν * I)) (cexp (-(π * ν) * I))]
  constructor
  · refine (norm_add_le _ _).trans ?_; rw [norm_one]; linarith
  · refine (norm_sub_le _ _).trans ?_; rw [norm_one]; linarith

/-- `s_{0,ν}` and `s_{−1,ν}` for `ν` at a distance `≥ d` from the integers. -/
theorem exists_lommels_zero_neg_one (z : ℂ) {d : ℝ} (hd : 0 < d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ν : ℂ, 5 ≤ ‖ν‖ → (∀ n : ℤ, d ≤ ‖ν - n‖) →
    ‖lommels 0 ν z - z / (1 - ν ^ 2)‖ ≤ C / ‖ν‖ ^ 4 ∧ ‖lommels (-1) ν z + 1 / ν ^ 2‖ ≤ C / ‖ν‖ ^ 4 := by
  obtain ⟨C₁, h1, b1⟩ := exists_lommels_large_order (μ := 0) (by norm_num) le_rfl z hd
  obtain ⟨C₂, h2, b2⟩ := exists_lommels_large_order (μ := -1) le_rfl (by norm_num) z hd
  refine ⟨max C₁ C₂, le_max_of_le_left h1, fun ν hν hdist => ⟨?_, ?_⟩⟩
  · have h := b1 ν hν fun m => ⟨by
      have := hdist (2 * m + 1); rw [norm_sub_rev] at this; push_cast at this ⊢; rwa [zero_add], by
      have := hdist (-(2 * m + 1)); push_cast at this ⊢; rwa [sub_neg_eq_add, add_comm, ← zero_add (2 * (m : ℂ))] at this⟩
    rw [ofReal_zero, zero_add, cpow_one, one_pow] at h
    exact h.trans (by gcongr; exact le_max_left _ _)
  · have h := b2 ν hν fun m => ⟨by
      have := hdist (2 * m); rw [norm_sub_rev] at this; push_cast at this ⊢; rwa [show (-1 : ℂ) + 2 * m + 1 = 2 * m by ring], by
      have := hdist (-(2 * m)); push_cast at this ⊢; rwa [sub_neg_eq_add, add_comm, show (2 * (m : ℂ)) = -1 + 2 * m + 1 by ring] at this⟩
    rw [ofReal_neg, ofReal_one, neg_add_cancel, cpow_zero, zero_pow two_ne_zero, zero_sub, div_neg, sub_neg_eq_add] at h
    exact h.trans (by gcongr; exact le_max_right _ _)

theorem not_int_of_dist {ν : ℂ} {d : ℝ} (hd : 0 < d) (h : ∀ n : ℤ, d ≤ ‖ν - n‖) (n : ℤ) : ν ≠ n := fun e => by
  have := h n; rw [e, sub_self, norm_zero] at this; linarith

/-- **DLMF 11.11.5**: `𝐉_ν(z) = sin(πν)/(πν)·(1 − νz/(ν² − 1) + O(ν^{−2}))`, `ν → ∞` at a distance `≥ d > 0` from the integers. -/
theorem dlmf_11_11_5 (z : ℂ) {d : ℝ} (hd : 0 < d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ν : ℂ, 5 ≤ ‖ν‖ → (∀ n : ℤ, d ≤ ‖ν - n‖) →
    ∃ ρ : ℂ, ‖ρ‖ ≤ C / ‖ν‖ ^ 2 ∧ angerJ ν z = sin (π * ν) / (π * ν) * (1 - ν * z / (ν ^ 2 - 1) + ρ) := by
  obtain ⟨C, hC, b⟩ := exists_lommels_zero_neg_one z hd
  refine ⟨2 * C, by positivity, fun ν hν hdist => ?_⟩
  have hν0 : ν ≠ 0 := norm_pos_iff.1 (by linarith)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hn := not_int_of_dist hd hdist
  have hν1 : ν ^ 2 - 1 ≠ 0 := by
    rw [show ν ^ 2 - 1 = (ν - 1) * (ν + 1) by ring]
    exact mul_ne_zero (sub_ne_zero.2 (by simpa using hn 1)) fun e => hn (-1) (by push_cast; linear_combination e)
  have hν1' : 1 - ν ^ 2 ≠ 0 := fun e => hν1 (by linear_combination -e)
  obtain ⟨b1, b2⟩ := b ν hν hdist
  refine ⟨ν * (lommels 0 ν z - z / (1 - ν ^ 2)) - ν ^ 2 * (lommels (-1) ν z + 1 / ν ^ 2), ?_, ?_⟩
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h1 : ‖ν‖ ≤ ‖ν‖ ^ 2 := by nlinarith
    calc _ ≤ ‖ν‖ ^ 2 * (C / ‖ν‖ ^ 4) + ‖ν‖ ^ 2 * (C / ‖ν‖ ^ 4) := by gcongr
      _ = _ := by
        have : ‖ν‖ ≠ 0 := by linarith
        field_simp; ring
  · rw [dlmf_11_10_17 hn]; field_simp; ring

/-- **DLMF 11.11.6**: `𝐄_ν(z) = 2/(πν)·(sin²(½πν) + νz/(ν² − 1)·cos²(½πν) + O(e^{π|ℑν|}/ν²))`, `ν → ∞` at a distance `≥ d > 0` from the integers. -/
theorem dlmf_11_11_6 (z : ℂ) {d : ℝ} (hd : 0 < d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ν : ℂ, 5 ≤ ‖ν‖ → (∀ n : ℤ, d ≤ ‖ν - n‖) →
    ∃ ρ : ℂ, ‖ρ‖ ≤ C * Real.exp (π * |ν.im|) / ‖ν‖ ^ 2 ∧
      weberEc ν z = 2 / (π * ν) * (sin (1 / 2 * π * ν) ^ 2 + ν * z / (ν ^ 2 - 1) * cos (1 / 2 * π * ν) ^ 2 + ρ) := by
  obtain ⟨C, hC, b⟩ := exists_lommels_zero_neg_one z hd
  refine ⟨2 * C, by positivity, fun ν hν hdist => ?_⟩
  have hν0 : ν ≠ 0 := norm_pos_iff.1 (by linarith)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hn := not_int_of_dist hd hdist
  have hν1 : ν ^ 2 - 1 ≠ 0 := by
    rw [show ν ^ 2 - 1 = (ν - 1) * (ν + 1) by ring]
    exact mul_ne_zero (sub_ne_zero.2 (by simpa using hn 1)) fun e => hn (-1) (by push_cast; linear_combination e)
  have hν1' : 1 - ν ^ 2 ≠ 0 := fun e => hν1 (by linear_combination -e)
  obtain ⟨b1, b2⟩ := b ν hν hdist
  obtain ⟨c1, c2⟩ := norm_one_add_cos_le ν
  have h4 := Complex.sin_sq_add_cos_sq (1 / 2 * π * ν)
  have e1 : cos (1 / 2 * π * ν) ^ 2 = 1 / 2 * (1 + cos (π * ν)) := by rw [show (π : ℂ) * ν = 2 * (1 / 2 * π * ν) by ring, Complex.cos_two_mul]; ring
  have e2 : sin (1 / 2 * π * ν) ^ 2 = 1 / 2 * (1 - cos (π * ν)) := by linear_combination h4 - e1
  refine ⟨-(1 / 2) * ν * (1 + cos (π * ν)) * (lommels 0 ν z - z / (1 - ν ^ 2)) - 1 / 2 * ν ^ 2 * (1 - cos (π * ν)) * (lommels (-1) ν z + 1 / ν ^ 2), ?_, ?_⟩
  · refine (norm_sub_le _ _).trans ?_
    have hh : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by simp
    have hh' : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
    simp only [norm_mul, norm_pow, hh, hh']
    have h1 : ‖ν‖ ≤ ‖ν‖ ^ 2 := by nlinarith
    set E := Real.exp (π * |ν.im|)
    calc _ ≤ 1 / 2 * ‖ν‖ ^ 2 * (2 * E) * (C / ‖ν‖ ^ 4) + 1 / 2 * ‖ν‖ ^ 2 * (2 * E) * (C / ‖ν‖ ^ 4) := by gcongr
      _ = _ := by
        have : ‖ν‖ ≠ 0 := by linarith
        field_simp; ring
  · rw [dlmf_11_10_18 hn, e1, e2]; field_simp; ring

/-! ### Integer orders -/

theorem lommelReg_zero_two_mul (n : ℤ) : LommelReg 0 (2 * n : ℂ) := fun m => by
  constructor
  · intro e
    have : (0 : ℤ) + 2 * n = -(2 * m + 1) := by exact_mod_cast e
    omega
  · intro e
    have : (0 : ℤ) - 2 * n = -(2 * m + 1) := by exact_mod_cast e
    omega

theorem lommelReg_neg_one_odd (n : ℤ) : LommelReg (-1) (2 * n + 1 : ℂ) := fun m => by
  constructor
  · intro e
    have : (-1 : ℤ) + (2 * n + 1) = -(2 * m + 1) := by exact_mod_cast e
    omega
  · intro e
    have : (-1 : ℤ) - (2 * n + 1) = -(2 * m + 1) := by exact_mod_cast e
    omega

/-- `𝐄_{2n} = −(2/π)s_{0,2n}` and `𝐄_{2n+1} = −(2/π)(2n+1)s_{−1,2n+1}`. -/
theorem weberEc_int_eq (n : ℤ) (z : ℂ) : weberEc (2 * n) z = -(2 / π) * lommels 0 (2 * n) z ∧
    weberEc (2 * n + 1) z = -(2 / π) * ((2 * n + 1) * lommels (-1) (2 * n + 1) z) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hs : sin (n * (π : ℂ)) = 0 := Complex.sin_int_mul_pi n
  have hsq := Complex.sin_sq_add_cos_sq (n * (π : ℂ))
  rw [hs, zero_pow two_ne_zero, zero_add] at hsq
  have hc : cos (n * (π : ℂ)) ≠ 0 := fun h => by rw [h] at hsq; simp at hsq
  constructor
  · rw [lommels_zero_eq (lommelReg_zero_two_mul n), dlmf_11_10_9, show 1 / 2 * (π : ℂ) * (2 * n) = n * π by ring, hs]
    generalize angerS2 (2 * n) z = T
    field_simp
    linear_combination (-T) * hsq
  · have h1 : sin (1 / 2 * (π : ℂ) * (2 * n + 1)) = cos (n * (π : ℂ)) := by rw [← Complex.sin_add_pi_div_two]; congr 1; ring
    have h2 : cos (1 / 2 * (π : ℂ) * (2 * n + 1)) = 0 := by rw [show 1 / 2 * (π : ℂ) * (2 * n + 1) = n * π + π / 2 by ring, Complex.cos_add_pi_div_two, hs, neg_zero]
    rw [lommels_neg_one_eq (lommelReg_neg_one_odd n), dlmf_11_10_9, h1, h2]
    generalize angerS1 (2 * n + 1) z = T
    field_simp
    linear_combination T * hsq

theorem one_le_norm_intCast {a : ℤ} (h : a ≠ 0) : (1 : ℝ) ≤ ‖(a : ℂ)‖ := by rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs h

/-- **DLMF 11.11.7** with remainders: `𝐄_{2n}(z) = 2z/((4n²−1)π) + O(n^{−4})`, `𝐄_{2n+1}(z) = 2/((2n+1)π) + O(n^{−3})`, `n → ±∞`. -/
theorem dlmf_11_11_7_bound (z : ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, 3 ≤ |n| → ‖weberEc (2 * n) z - 2 * z / ((4 * n ^ 2 - 1) * π)‖ ≤ C / (|n| : ℝ) ^ 4 ∧
    ‖weberEc (2 * n + 1) z - 2 / ((2 * n + 1) * π)‖ ≤ C / (|n| : ℝ) ^ 3 := by
  obtain ⟨C₁, h1, b1⟩ := exists_lommels_large_order (μ := 0) (by norm_num) le_rfl z one_pos
  obtain ⟨C₂, h2, b2⟩ := exists_lommels_large_order (μ := -1) le_rfl (by norm_num) z one_pos
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  refine ⟨C₁ + C₂, by positivity, fun n hn => ?_⟩
  have hn' : (3 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast hn
  have hπ2 : ‖(-(2 / π) : ℂ)‖ ≤ 1 := by
    rw [norm_neg, norm_div, Complex.norm_two, norm_real, Real.norm_of_nonneg Real.pi_pos.le, div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
  have hN : ‖(2 * n : ℂ)‖ = 2 * |(n : ℝ)| := by rw [norm_mul, Complex.norm_two, Complex.norm_intCast]
  have hM : |(n : ℝ)| ≤ ‖(2 * n + 1 : ℂ)‖ ∧ 5 ≤ ‖(2 * n + 1 : ℂ)‖ := by
    have h3 := norm_sub_norm_le (2 * n : ℂ) (-1)
    rw [sub_neg_eq_add, norm_neg, norm_one, hN] at h3
    constructor <;> linarith
  constructor
  · have h4 := b1 (2 * n) (by rw [hN]; linarith) fun m => by
      constructor
      · have := one_le_norm_intCast (a := 2 * m + 1 - 2 * n) (by omega); push_cast at this ⊢; rwa [zero_add]
      · have := one_le_norm_intCast (a := 2 * m + 1 + 2 * n) (by omega); push_cast at this ⊢; rwa [zero_add]
    have h5 : (4 * (n : ℂ) ^ 2 - 1) ≠ 0 := by
      have : (4 * n ^ 2 - 1 : ℤ) ≠ 0 := by have := sq_nonneg n; omega
      exact_mod_cast this
    rw [ofReal_zero, zero_add, cpow_one, one_pow, hN] at h4
    have e : weberEc (2 * n) z - 2 * z / ((4 * n ^ 2 - 1) * π) = -(2 / π) * (lommels 0 (2 * n) z - z / (1 - (2 * (n : ℂ)) ^ 2)) := by
      rw [(weberEc_int_eq n z).1, show 1 - (2 * (n : ℂ)) ^ 2 = -(4 * n ^ 2 - 1) by ring, div_neg]
      generalize 4 * (n : ℂ) ^ 2 - 1 = Q at h5
      field_simp; ring
    rw [e, norm_mul]
    calc _ ≤ 1 * (C₁ / (2 * |(n : ℝ)|) ^ 4) := mul_le_mul hπ2 h4 (norm_nonneg _) zero_le_one
      _ ≤ _ := by rw [one_mul]; gcongr <;> linarith [abs_nonneg (n : ℝ)]
  · have h4 := b2 (2 * n + 1) hM.2 fun m => by
      constructor
      · have := one_le_norm_intCast (a := 2 * m - (2 * n + 1)) (by omega); push_cast at this ⊢; rwa [show (-1 : ℂ) + 2 * m + 1 = 2 * m by ring]
      · have := one_le_norm_intCast (a := 2 * m + (2 * n + 1)) (by omega); push_cast at this ⊢; rwa [show (-1 : ℂ) + 2 * m + 1 = 2 * m by ring]
    have h5 : (2 * (n : ℂ) + 1) ≠ 0 := by
      have : (2 * n + 1 : ℤ) ≠ 0 := by omega
      exact_mod_cast this
    rw [ofReal_neg, ofReal_one, neg_add_cancel, cpow_zero, zero_pow two_ne_zero, zero_sub, div_neg, sub_neg_eq_add] at h4
    have e : weberEc (2 * n + 1) z - 2 / ((2 * n + 1) * π) = -(2 / π) * ((2 * n + 1) * (lommels (-1) (2 * n + 1) z + 1 / (2 * (n : ℂ) + 1) ^ 2)) := by
      rw [(weberEc_int_eq n z).2]; field_simp; ring
    have h6 : 0 < ‖(2 * n + 1 : ℂ)‖ := by linarith [hM.2]
    rw [e, norm_mul, norm_mul]
    calc _ ≤ 1 * (‖(2 * n + 1 : ℂ)‖ * (C₂ / ‖(2 * n + 1 : ℂ)‖ ^ 4)) := by gcongr
      _ = C₂ / ‖(2 * n + 1 : ℂ)‖ ^ 3 := by field_simp
      _ ≤ _ := by gcongr <;> linarith [hM.1]

/-- **DLMF 11.11.7**: `𝐄_{2n}(z) ∼ 2z/((4n²−1)π)`, `z ≠ 0`, and `𝐄_{2n+1}(z) ∼ 2/((2n+1)π)`, `n → ±∞`. -/
theorem dlmf_11_11_7 (z : ℂ) : (z ≠ 0 → Tendsto (fun n : ℤ => weberEc (2 * n) z / (2 * z / ((4 * n ^ 2 - 1) * π))) (atBot ⊔ atTop) (𝓝 1)) ∧
    Tendsto (fun n : ℤ => weberEc (2 * n + 1) z / (2 / ((2 * n + 1) * π))) (atBot ⊔ atTop) (𝓝 1) := by
  obtain ⟨C, hC, b⟩ := dlmf_11_11_7_bound z
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have habs : Tendsto (fun n : ℤ => |(n : ℝ)|) (atBot ⊔ atTop) atTop := by
    refine tendsto_sup.2 ⟨tendsto_abs_atBot_atTop.comp ?_, tendsto_abs_atTop_atTop.comp tendsto_intCast_atTop_atTop⟩
    exact tendsto_intCast_atBot_iff.2 tendsto_id
  have h3 : ∀ᶠ n : ℤ in atBot ⊔ atTop, 3 ≤ |n| := by filter_upwards [habs.eventually_ge_atTop 3] with n hn; exact_mod_cast hn
  have hinv : ∀ K : ℝ, Tendsto (fun n : ℤ => K / |(n : ℝ)|) (atBot ⊔ atTop) (𝓝 0) := fun K => habs.const_div_atTop K
  have hNle : ∀ n : ℤ, 3 ≤ |n| → ‖((4 * n ^ 2 - 1) * π : ℂ)‖ ≤ 4 * |(n : ℝ)| ^ 2 * π ∧ ‖((2 * n + 1) * π : ℂ)‖ ≤ 3 * |(n : ℝ)| * π := fun n hn => by
    have hn' : (3 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast hn
    constructor
    · rw [norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      gcongr
      rw [show (4 * (n : ℂ) ^ 2 - 1) = ((4 * |(n : ℝ)| ^ 2 - 1 : ℝ) : ℂ) by rw [sq_abs]; push_cast; ring, norm_real, Real.norm_of_nonneg (by nlinarith)]
      linarith
    · rw [norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      gcongr
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_two, Complex.norm_intCast, norm_one]; linarith
  constructor
  · intro hz
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ (hinv (C * 4 * π / (2 * ‖z‖)))
    filter_upwards [h3] with n hn
    have hn' : (3 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast hn
    have h5 : (4 * (n : ℂ) ^ 2 - 1) ≠ 0 := by
      have : (4 * n ^ 2 - 1 : ℤ) ≠ 0 := by have := sq_nonneg n; omega
      exact_mod_cast this
    have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
    have e : weberEc (2 * n) z / (2 * z / ((4 * n ^ 2 - 1) * π)) - 1 = (weberEc (2 * n) z - 2 * z / ((4 * n ^ 2 - 1) * π)) * ((4 * n ^ 2 - 1) * π) / (2 * z) := by
      generalize 4 * (n : ℂ) ^ 2 - 1 = Q at h5
      field_simp
    rw [e, norm_div, norm_mul, norm_mul (2 : ℂ), Complex.norm_two]
    calc _ ≤ C / |(n : ℝ)| ^ 4 * (4 * |(n : ℝ)| ^ 2 * π) / (2 * ‖z‖) := by gcongr; exacts [(b n hn).1, (hNle n hn).1]
      _ = C * 4 * π / (2 * ‖z‖) / |(n : ℝ)| * (1 / |(n : ℝ)|) := by
        have : |(n : ℝ)| ≠ 0 := by linarith
        field_simp
      _ ≤ C * 4 * π / (2 * ‖z‖) / |(n : ℝ)| * 1 := by gcongr; rw [div_le_one (by linarith)]; linarith
      _ = _ := mul_one _
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ (hinv (C * 3 * π / 2))
    filter_upwards [h3] with n hn
    have hn' : (3 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast hn
    have h5 : (2 * (n : ℂ) + 1) ≠ 0 := by
      have : (2 * n + 1 : ℤ) ≠ 0 := by omega
      exact_mod_cast this
    have e : weberEc (2 * n + 1) z / (2 / ((2 * n + 1) * π)) - 1 = (weberEc (2 * n + 1) z - 2 / ((2 * n + 1) * π)) * ((2 * n + 1) * π) / 2 := by field_simp
    rw [e, norm_div, norm_mul, Complex.norm_two]
    calc _ ≤ C / |(n : ℝ)| ^ 3 * (3 * |(n : ℝ)| * π) / 2 := by gcongr; exacts [(b n hn).2, (hNle n hn).2]
      _ = C * 3 * π / 2 / |(n : ℝ)| * (1 / |(n : ℝ)|) := by
        have : |(n : ℝ)| ≠ 0 := by linarith
        field_simp
      _ ≤ C * 3 * π / 2 / |(n : ℝ)| * 1 := by gcongr; rw [div_le_one (by linarith)]; linarith
      _ = _ := mul_one _

end Azurite.DLMF
