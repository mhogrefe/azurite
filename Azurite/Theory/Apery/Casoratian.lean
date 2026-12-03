/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Apery.Certificate
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Consequences of the recurrence

* `casoratian`: `aN (n+1)·bN n − aN n·bN (n+1) = −6/(n+1)³`, hence `ratio_succ`:
  `bN (n+1)/aN (n+1) − bN n/aN n = 6/((n+1)³·aN n·aN (n+1))`;
* `abs_bN_sub_le`: `|bN n − H_n⁽³⁾·aN n| ≤ aN n/(n+1)` (`c n 0 = H_n⁽³⁾`, and
  `|c n k − c n 0| ≤ 1/(n+1)` because `t n m ≥ n + 1` for `1 ≤ m ≤ n`);
* `aN_mono`, `one_le_aN`, and the growth `25ⁿ ≤ aN (n+5)` (`pow_le_aN`): by the recurrence
  `aN (n+2) ≥ 25·aN (n+1)` from `n = 4` on.
-/

namespace Azurite.Apery

open Finset

theorem aN_zero : aN 0 = 1 := by simp [aN, a]

theorem bN_zero : bN 0 = 0 := by simp [bN, a, c]

theorem aN_one : aN 1 = 5 := by
  simp [aN, a, t, tN, sum_range_succ]
  norm_num

theorem bN_one : bN 1 = 6 := by
  simp [bN, a, c, t, tN, sum_range_succ]
  norm_num

theorem one_le_aN (n : ℕ) : 1 ≤ aN n := by
  unfold aN
  have h : a n 0 ≤ ∑ k ∈ range (n + 1), a n k :=
    single_le_sum (fun k _ => a_nonneg n k) (mem_range.mpr (Nat.succ_pos n))
  simpa [a] using h

theorem aN_pos (n : ℕ) : 0 < aN n := lt_of_lt_of_le one_pos (one_le_aN n)

theorem t_le_succ (n k : ℕ) : t n k ≤ t (n + 1) k := by
  unfold t tN
  exact_mod_cast Nat.mul_le_mul (Nat.choose_le_choose k (Nat.le_succ n))
    (Nat.choose_le_choose k (by omega))

theorem t_nonneg (n k : ℕ) : 0 ≤ t n k := by
  unfold t
  positivity

theorem aN_mono (n : ℕ) : aN n ≤ aN (n + 1) := by
  unfold aN
  calc ∑ k ∈ range (n + 1), a n k ≤ ∑ k ∈ range (n + 1), a (n + 1) k :=
        sum_le_sum fun k _ => pow_le_pow_left₀ (t_nonneg n k) (t_le_succ n k) 2
    _ ≤ ∑ k ∈ range (n + 2), a (n + 1) k := by
        rw [sum_range_succ _ (n + 1)]
        exact le_add_of_nonneg_right (a_nonneg _ _)

/-- **The Casoratian.** -/
theorem casoratian (n : ℕ) :
    aN (n + 1) * bN n - aN n * bN (n + 1) = -6 / ((n : ℚ) + 1) ^ 3 := by
  induction n with
  | zero => simp [aN_zero, aN_one, bN_zero, bN_one]
  | succ n ih =>
    have ha := aN_rec n
    have hb := bN_rec n
    have d1 : ((n : ℚ) + 1) ^ 3 ≠ 0 := by positivity
    have d2 : ((n : ℚ) + 1 + 1) ^ 3 ≠ 0 := by positivity
    have ih2 : ((n : ℚ) + 1) ^ 3 * (aN (n + 1) * bN n - aN n * bN (n + 1)) = -6 := by
      rw [ih]
      field_simp
    push_cast
    rw [eq_div_iff d2]
    linear_combination bN (n + 1) * ha - aN (n + 1) * hb + ih2

/-- **Consecutive approximations.** -/
theorem ratio_succ (n : ℕ) :
    bN (n + 1) / aN (n + 1) - bN n / aN n = 6 / (((n : ℚ) + 1) ^ 3 * aN n * aN (n + 1)) := by
  have h := casoratian n
  have h0 := (aN_pos n).ne'
  have h1 := (aN_pos (n + 1)).ne'
  have d1 : ((n : ℚ) + 1) ^ 3 ≠ 0 := by positivity
  rw [eq_div_iff d1] at h
  field_simp
  linear_combination -h

theorem sum_inv_sq_le (k : ℕ) :
    ∑ m ∈ range (k + 1), 1 / ((m : ℚ) + 1) ^ 2 ≤ 2 - 1 / ((k : ℚ) + 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ]
    have h : 1 / (((k + 1 : ℕ) : ℚ) + 1) ^ 2 ≤ 1 / ((k : ℚ) + 1) - 1 / (((k + 1 : ℕ) : ℚ) + 1) := by
      push_cast
      have d1 : (0 : ℚ) < (k : ℚ) + 1 := by positivity
      have d2 : (0 : ℚ) < (k : ℚ) + 1 + 1 := by positivity
      rw [div_sub_div _ _ d1.ne' d2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- `Σ_{m<k} 1/(m+1)³ ≤ 2`. -/
theorem sum_inv_cube_le_two (k : ℕ) : ∑ m ∈ range k, 1 / ((m : ℚ) + 1) ^ 3 ≤ 2 := by
  have h1 : ∑ m ∈ range k, 1 / ((m : ℚ) + 1) ^ 3 ≤ ∑ m ∈ range (k + 1), 1 / ((m : ℚ) + 1) ^ 2 := by
    calc ∑ m ∈ range k, 1 / ((m : ℚ) + 1) ^ 3 ≤ ∑ m ∈ range k, 1 / ((m : ℚ) + 1) ^ 2 := by
          refine sum_le_sum fun m _ => ?_
          have hm : (1 : ℚ) ≤ (m : ℚ) + 1 := by
            have : (0 : ℚ) ≤ m := Nat.cast_nonneg m
            linarith
          exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hm (by norm_num))
      _ ≤ ∑ m ∈ range (k + 1), 1 / ((m : ℚ) + 1) ^ 2 := by
          rw [sum_range_succ _ k]
          exact le_add_of_nonneg_right (by positivity)
  have h2 := sum_inv_sq_le k
  have h3 : (0 : ℚ) ≤ 1 / ((k : ℚ) + 1) := by positivity
  linarith

/-- `t n m ≥ n + 1` for `1 ≤ m ≤ n`. -/
theorem succ_le_t {n m : ℕ} (hm : m + 1 ≤ n) : (n : ℚ) + 1 ≤ t n (m + 1) := by
  unfold t tN
  have h1 : 1 ≤ n.choose (m + 1) := Nat.choose_pos hm
  have h2 : n + 1 ≤ (n + (m + 1)).choose (m + 1) := by
    rw [← Nat.choose_symm_add]
    have := Nat.choose_le_choose n (by omega : n + 1 ≤ n + (m + 1))
    rwa [Nat.choose_succ_self_right] at this
  have : n + 1 ≤ n.choose (m + 1) * (n + (m + 1)).choose (m + 1) := by
    calc n + 1 ≤ 1 * (n + (m + 1)).choose (m + 1) := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ h1
  exact_mod_cast this

/-- `|c n k − c n 0| ≤ 1/(n+1)` for `k ≤ n`. -/
theorem abs_c_sub_le {n k : ℕ} (hk : k ≤ n) : |c n k - c n 0| ≤ 1 / ((n : ℚ) + 1) := by
  have e : c n k - c n 0 = ∑ m ∈ range k, (-1) ^ m / (2 * ((m : ℚ) + 1) ^ 3 * t n (m + 1)) := by
    unfold c
    simp
  rw [e]
  have hn : (0 : ℚ) < (n : ℚ) + 1 := by positivity
  calc |∑ m ∈ range k, (-1) ^ m / (2 * ((m : ℚ) + 1) ^ 3 * t n (m + 1))|
      ≤ ∑ m ∈ range k, |(-1) ^ m / (2 * ((m : ℚ) + 1) ^ 3 * t n (m + 1))| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ range k, 1 / (2 * ((n : ℚ) + 1)) * (1 / ((m : ℚ) + 1) ^ 3) := by
        refine sum_le_sum fun m hm => ?_
        rw [mem_range] at hm
        have ht := succ_le_t (n := n) (m := m) (by omega)
        have hm0 : (0 : ℚ) < ((m : ℚ) + 1) ^ 3 := by positivity
        have htp : 0 < t n (m + 1) := lt_of_lt_of_le hn ht
        rw [abs_div, abs_pow, abs_neg, abs_one, one_pow,
          abs_of_pos (mul_pos (by positivity) htp), one_div_mul_one_div]
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith [mul_le_mul_of_nonneg_left ht hm0.le]
    _ = 1 / (2 * ((n : ℚ) + 1)) * ∑ m ∈ range k, 1 / ((m : ℚ) + 1) ^ 3 := by rw [mul_sum]
    _ ≤ 1 / (2 * ((n : ℚ) + 1)) * 2 :=
        mul_le_mul_of_nonneg_left (sum_inv_cube_le_two k) (by positivity)
    _ = 1 / ((n : ℚ) + 1) := by field_simp

/-- **`bN n / aN n` is close to the partial sum `H_n⁽³⁾ = c n 0`.** -/
theorem abs_bN_sub_le (n : ℕ) : |bN n - c n 0 * aN n| ≤ aN n / ((n : ℚ) + 1) := by
  have e : bN n - c n 0 * aN n = ∑ k ∈ range (n + 1), a n k * (c n k - c n 0) := by
    unfold bN aN
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [e]
  calc |∑ k ∈ range (n + 1), a n k * (c n k - c n 0)|
      ≤ ∑ k ∈ range (n + 1), |a n k * (c n k - c n 0)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range (n + 1), a n k * (1 / ((n : ℚ) + 1)) := by
        refine sum_le_sum fun k hk => ?_
        rw [mem_range] at hk
        rw [abs_mul, abs_of_nonneg (a_nonneg n k)]
        exact mul_le_mul_of_nonneg_left (abs_c_sub_le (by omega)) (a_nonneg n k)
    _ = aN n / ((n : ℚ) + 1) := by
        rw [← sum_mul, aN]
        ring

/-- `aN (n+2) ≥ 25·aN (n+1)` from `n = 4` on. -/
theorem aN_growth {n : ℕ} (hn : 4 ≤ n) : 25 * aN (n + 1) ≤ aN (n + 2) := by
  have h := aN_rec n
  have h01 := aN_mono n
  have h1 := aN_pos (n + 1)
  have hn' : (4 : ℚ) ≤ n := by exact_mod_cast hn
  have d : (0 : ℚ) < ((n : ℚ) + 2) ^ 3 := by positivity
  have hP : P (n + 1)
      = 34 * ((n : ℚ) + 1) ^ 3 + 51 * ((n : ℚ) + 1) ^ 2 + 27 * ((n : ℚ) + 1) + 5 := by
    unfold P
    push_cast
    ring
  rw [hP] at h
  have key : 25 * ((n : ℚ) + 2) ^ 3 * aN (n + 1) ≤ ((n : ℚ) + 2) ^ 3 * aN (n + 2) := by
    have h2 : ((n : ℚ) + 2) ^ 3 * aN (n + 2)
        = (34 * ((n : ℚ) + 1) ^ 3 + 51 * ((n : ℚ) + 1) ^ 2 + 27 * ((n : ℚ) + 1) + 5) * aN (n + 1)
          - ((n : ℚ) + 1) ^ 3 * aN n := by linarith
    rw [h2]
    have h3 : ((n : ℚ) + 1) ^ 3 * aN n ≤ ((n : ℚ) + 1) ^ 3 * aN (n + 1) :=
      mul_le_mul_of_nonneg_left h01 (by positivity)
    have h4 : 25 * ((n : ℚ) + 2) ^ 3
        ≤ 33 * ((n : ℚ) + 1) ^ 3 + 51 * ((n : ℚ) + 1) ^ 2 + 27 * ((n : ℚ) + 1) + 5 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr hn'),
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr hn')) (sub_nonneg.mpr hn')]
    nlinarith
  have : ((n : ℚ) + 2) ^ 3 * (25 * aN (n + 1)) ≤ ((n : ℚ) + 2) ^ 3 * aN (n + 2) := by linarith
  exact le_of_mul_le_mul_left this d

/-- **The growth of the Apéry numbers**: `25ⁿ ≤ aN (n+5)`. -/
theorem pow_le_aN (n : ℕ) : (25 : ℚ) ^ n ≤ aN (n + 5) := by
  induction n with
  | zero => simpa using one_le_aN 5
  | succ n ih =>
    have := aN_growth (n := n + 4) (by omega)
    rw [pow_succ]
    linarith

end Azurite.Apery
