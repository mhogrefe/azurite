/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Apéry's sequences

`t n k = C(n,k)·C(n+k,k)`, `a n k = t²`, and

  `c n k = Σ_{m=1}^{n} 1/m³ + Σ_{m=1}^{k} (−1)^{m−1} / (2m³·t n m)`;

`aN n = Σ_{k≤n} a n k` are the Apéry numbers `1, 5, 73, 1445, …` and `bN n = Σ_{k≤n} a n k·c n k`
(`0, 6, 351/4, …`) the numerators of his approximations `bN n / aN n → ζ(3)`.

The ratios of `t` at neighbouring indices hold for all natural numbers, with rational
subtraction (`t_ratio_n`, `t_ratio_k`): both sides vanish outside `k ≤ n`.
-/

namespace Azurite.Apery

open Finset

/-- `C(n,k)·C(n+k,k)` as a natural number. -/
def tN (n k : ℕ) : ℕ := n.choose k * (n + k).choose k

/-- `C(n,k)·C(n+k,k)`. -/
def t (n k : ℕ) : ℚ := tN n k

/-- `C(n,k)²·C(n+k,k)²`. -/
def a (n k : ℕ) : ℚ := t n k ^ 2

/-- `Σ_{m=1}^{n} 1/m³ + Σ_{m=1}^{k} (−1)^{m−1} / (2m³·t n m)`. -/
def c (n k : ℕ) : ℚ :=
  ∑ m ∈ range n, 1 / ((m : ℚ) + 1) ^ 3
    + ∑ m ∈ range k, (-1) ^ m / (2 * ((m : ℚ) + 1) ^ 3 * t n (m + 1))

/-- The Apéry numbers `1, 5, 73, 1445, 33001, …`. -/
def aN (n : ℕ) : ℚ := ∑ k ∈ range (n + 1), a n k

/-- The numerators `0, 6, 351/4, 62531/36, …`. -/
def bN (n : ℕ) : ℚ := ∑ k ∈ range (n + 1), a n k * c n k

/-- `34n³ + 51n² + 27n + 5`. -/
def P (n : ℕ) : ℚ := 34 * (n : ℚ) ^ 3 + 51 * (n : ℚ) ^ 2 + 27 * n + 5

theorem t_eq_zero {n k : ℕ} (h : n < k) : t n k = 0 := by
  unfold t tN
  rw [Nat.choose_eq_zero_of_lt h, zero_mul, Nat.cast_zero]

theorem t_pos {n k : ℕ} (h : k ≤ n) : 0 < t n k := by
  unfold t tN
  exact_mod_cast Nat.mul_pos (Nat.choose_pos h) (Nat.choose_pos (Nat.le_add_left k n))

theorem a_eq_zero {n k : ℕ} (h : n < k) : a n k = 0 := by
  rw [a, t_eq_zero h]
  ring

theorem a_nonneg (n k : ℕ) : 0 ≤ a n k := sq_nonneg _

@[simp] theorem t_zero_right (n : ℕ) : t n 0 = 1 := by simp [t, tN]

/-- `t(n+1, k)·(n + 1 − k) = t(n, k)·(n + 1 + k)`. -/
theorem t_ratio_n (n k : ℕ) : t (n + 1) k * ((n : ℚ) + 1 - k) = t n k * ((n : ℚ) + 1 + k) := by
  by_cases hk : k ≤ n + 1
  · have h1 := Nat.choose_mul_succ_eq n k
    have h2 := Nat.choose_mul_succ_eq (n + k) k
    rw [show n + k + 1 - k = n + 1 by omega] at h2
    have h1' : (n.choose k : ℚ) * ((n : ℚ) + 1) = ((n + 1).choose k : ℚ) * ((n : ℚ) + 1 - k) := by
      have := congrArg (Nat.cast : ℕ → ℚ) h1
      push_cast [Nat.cast_sub hk] at this
      exact this
    have h2' : ((n + k).choose k : ℚ) * ((n : ℚ) + k + 1)
        = ((n + k + 1).choose k : ℚ) * ((n : ℚ) + 1) := by exact_mod_cast h2
    unfold t tN
    rw [show n + 1 + k = n + k + 1 by ring]
    push_cast
    have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ hn
    linear_combination (-((n + k + 1).choose k : ℚ) * ((n : ℚ) + 1)) * h1'
      - ((n.choose k : ℚ)) * ((n : ℚ) + 1) * h2'
  · push Not at hk
    rw [t_eq_zero hk, t_eq_zero (by omega : n < k), zero_mul, zero_mul]

/-- `t(n, k+1)·(k + 1)² = t(n, k)·(n − k)(n + k + 1)`. -/
theorem t_ratio_k (n k : ℕ) :
    t n (k + 1) * ((k : ℚ) + 1) ^ 2 = t n k * (((n : ℚ) - k) * ((n : ℚ) + k + 1)) := by
  by_cases hk : k ≤ n
  · have h1 := Nat.choose_succ_right_eq n k
    have h2 := Nat.add_one_mul_choose_eq (n + k) k
    have h1' : (n.choose (k + 1) : ℚ) * ((k : ℚ) + 1) = (n.choose k : ℚ) * ((n : ℚ) - k) := by
      have := congrArg (Nat.cast : ℕ → ℚ) h1
      push_cast [Nat.cast_sub hk] at this
      exact this
    have h2' : ((n : ℚ) + k + 1) * ((n + k).choose k : ℚ)
        = ((n + k + 1).choose (k + 1) : ℚ) * ((k : ℚ) + 1) := by exact_mod_cast h2
    unfold t tN
    rw [show n + (k + 1) = n + k + 1 by ring]
    push_cast
    linear_combination ((n + k + 1).choose (k + 1) : ℚ) * ((k : ℚ) + 1) * h1'
      - (n.choose k : ℚ) * ((n : ℚ) - k) * h2'
  · push Not at hk
    rw [t_eq_zero hk, t_eq_zero (by omega : n < k + 1), zero_mul, zero_mul]

theorem c_succ_right (n k : ℕ) :
    c n (k + 1) = c n k + (-1) ^ k / (2 * ((k : ℚ) + 1) ^ 3 * t n (k + 1)) := by
  unfold c
  rw [sum_range_succ]
  ring

theorem c_zero_right_succ (n : ℕ) : c (n + 1) 0 = c n 0 + 1 / ((n : ℚ) + 1) ^ 3 := by
  unfold c
  rw [sum_range_succ]
  simp

end Azurite.Apery
