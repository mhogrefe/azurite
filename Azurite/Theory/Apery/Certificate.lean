/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Apery.Defs

@[expose] public section

/-!
# Apéry's recurrence

**`aN_rec`**, **`bN_rec`**: both sequences satisfy

  `(n+2)³ u_{n+2} − P(n+1) u_{n+1} + (n+1)³ u_n = 0`,   `P(n) = 34n³ + 51n² + 27n + 5`.

Proof by creative telescoping: with `Bc n k = 4(2n+1)(k(2k+1) − (2n+1)²)·a n k` and
`Ac n k = Bc n k·c n k + 5(2n+1)(−1)^(k−1) k/(n(n+1))·t n k`, the three-term expression of the
summands is `Bc (n+1) k − Bc (n+1) (k−1)` (`a_cert_zero`, `a_cert_succ`, `a_cert_last`), resp.
the same with `Ac` (`b_cert_zero`, `b_cert_succ`, `b_cert_last`), and the certificates vanish
beyond `k = n + 1`.  The identities are rational-function identities after the ratios of `t`
(`t_ratio_n`, `t_ratio_k`) and `c_sub` (`c (n+1) k − c n k = (−1)^k/((n+1)²(n+1−k)·t (n+1) k)`).
-/

namespace Azurite.Apery

open Finset

/-- The certificate of the recurrence of `aN`. -/
def Bc (n k : ℕ) : ℚ :=
  4 * (2 * (n : ℚ) + 1) * ((k : ℚ) * (2 * k + 1) - (2 * (n : ℚ) + 1) ^ 2) * a n k

/-- The certificate of the recurrence of `bN`. -/
def Ac (n k : ℕ) : ℚ :=
  Bc n k * c n k
    + 5 * (2 * (n : ℚ) + 1) * (-1) ^ (k + 1) * k / ((n : ℚ) * ((n : ℚ) + 1)) * t n k

/-- **`c (n+1) k − c n k = (−1)^k / ((n+1)²(n+1−k)·t (n+1) k)`** for `k ≤ n`. -/
theorem c_sub (n k : ℕ) (hk : k ≤ n) :
    c (n + 1) k - c n k = (-1) ^ k / (((n : ℚ) + 1) ^ 2 * ((n : ℚ) + 1 - k) * t (n + 1) k) := by
  induction k with
  | zero =>
    rw [c_zero_right_succ, t_zero_right]
    have : ((n : ℚ) + 1) ≠ 0 := by positivity
    simp only [pow_zero, Nat.cast_zero, sub_zero, mul_one]
    field_simp
    ring
  | succ k ih =>
    have hkn : (k : ℚ) + 1 ≤ n := by exact_mod_cast hk
    have hT : t (n + 1) (k + 1) ≠ 0 := (t_pos (by omega)).ne'
    have h1 := t_ratio_n n (k + 1)
    have h2 := t_ratio_k (n + 1) k
    push_cast at h1 h2
    have d1 : (n : ℚ) - k ≠ 0 := by linarith
    have d2 : (n : ℚ) + 1 - k ≠ 0 := by linarith
    have d3 : (n : ℚ) + k + 2 ≠ 0 := by positivity
    have d4 : (k : ℚ) + 1 ≠ 0 := by positivity
    have d5 : (n : ℚ) + 1 ≠ 0 := by positivity
    have e1 : t n (k + 1) = t (n + 1) (k + 1) * ((n : ℚ) - k) / ((n : ℚ) + k + 2) := by
      rw [eq_div_iff d3]
      linear_combination -h1
    have e2 : t (n + 1) k
        = t (n + 1) (k + 1) * ((k : ℚ) + 1) ^ 2 / (((n : ℚ) + 1 - k) * ((n : ℚ) + k + 2)) := by
      rw [eq_div_iff (mul_ne_zero d2 d3)]
      linear_combination -h2
    have ih' := ih (by omega)
    rw [e2] at ih'
    rw [c_succ_right, c_succ_right, e1]
    push_cast
    have d6 : (n : ℚ) + 1 - (k + 1) ≠ 0 := by linarith
    have key : c (n + 1) k - c n k = _ := ih'
    have : c (n + 1) k = c n k + (-1) ^ k / (((n : ℚ) + 1) ^ 2 * ((n : ℚ) + 1 - k)
        * (t (n + 1) (k + 1) * ((k : ℚ) + 1) ^ 2 / (((n : ℚ) + 1 - k) * ((n : ℚ) + k + 2)))) := by
      linarith
    rw [this]
    field_simp
    ring

/-- `a n k·c n k` in terms of `c (n+1) k`. -/
theorem a_mul_c_down (n k : ℕ) :
    a n k * c n k = a n k * c (n + 1) k
      - (-1) ^ k * t n k / (((n : ℚ) + 1) ^ 2 * ((n : ℚ) + 1 + k)) := by
  by_cases hk : k ≤ n
  · have hkn : (k : ℚ) ≤ n := by exact_mod_cast hk
    have h := c_sub n k hk
    have h1 := t_ratio_n n k
    have hT : t n k ≠ 0 := (t_pos hk).ne'
    have d2 : (n : ℚ) + 1 - k ≠ 0 := by linarith
    have d3 : (n : ℚ) + 1 + k ≠ 0 := by positivity
    have d5 : (n : ℚ) + 1 ≠ 0 := by positivity
    have e1 : t (n + 1) k = t n k * ((n : ℚ) + 1 + k) / ((n : ℚ) + 1 - k) := by
      rw [eq_div_iff d2]
      exact h1
    rw [e1] at h
    have : c (n + 1) k = c n k + (-1) ^ k / (((n : ℚ) + 1) ^ 2 * ((n : ℚ) + 1 - k)
        * (t n k * ((n : ℚ) + 1 + k) / ((n : ℚ) + 1 - k))) := by linarith
    rw [this, a]
    field_simp
    ring
  · push Not at hk
    rw [a_eq_zero hk, t_eq_zero hk]
    ring

/-! ### The certificate of `aN` -/

theorem a_cert_zero (n : ℕ) :
    ((n : ℚ) + 2) ^ 3 * a (n + 2) 0 - P (n + 1) * a (n + 1) 0 + ((n : ℚ) + 1) ^ 3 * a n 0
      = Bc (n + 1) 0 := by
  simp only [a, Bc, P, t_zero_right]
  push_cast
  ring

/-- The solved ratios around `T = t (n+1) (k+1)`, `k ≤ n`. -/
theorem t_solved (n k : ℕ) (hk : k ≤ n) :
    t (n + 2) (k + 1) = t (n + 1) (k + 1) * ((n : ℚ) + k + 3) / ((n : ℚ) + 1 - k) ∧
    t n (k + 1) = t (n + 1) (k + 1) * ((n : ℚ) - k) / ((n : ℚ) + k + 2) ∧
    t (n + 1) k
      = t (n + 1) (k + 1) * ((k : ℚ) + 1) ^ 2 / (((n : ℚ) + 1 - k) * ((n : ℚ) + k + 2)) := by
  have hkn : (k : ℚ) ≤ n := by exact_mod_cast hk
  have h0 := t_ratio_n (n + 1) (k + 1)
  have h1 := t_ratio_n n (k + 1)
  have h2 := t_ratio_k (n + 1) k
  push_cast at h0 h1 h2
  have d2 : (n : ℚ) + 1 - k ≠ 0 := by linarith
  have d3 : (n : ℚ) + k + 2 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_div_iff d2]
    linear_combination h0
  · rw [eq_div_iff d3]
    linear_combination -h1
  · rw [eq_div_iff (mul_ne_zero d2 d3)]
    linear_combination -h2

theorem a_cert_succ (n k : ℕ) (hk : k ≤ n) :
    ((n : ℚ) + 2) ^ 3 * a (n + 2) (k + 1) - P (n + 1) * a (n + 1) (k + 1)
        + ((n : ℚ) + 1) ^ 3 * a n (k + 1)
      = Bc (n + 1) (k + 1) - Bc (n + 1) k := by
  have hkn : (k : ℚ) ≤ n := by exact_mod_cast hk
  obtain ⟨e0, e1, e2⟩ := t_solved n k hk
  have d2 : (n : ℚ) + 1 - k ≠ 0 := by linarith
  have d3 : (n : ℚ) + k + 2 ≠ 0 := by positivity
  simp only [a, Bc, P]
  rw [e0, e1, e2]
  push_cast
  field_simp
  ring

/-- The ratios at the diagonal: `t (n+2) (n+1)` and `t (n+2) (n+2)` from `t (n+1) (n+1)`. -/
theorem t_diag (n : ℕ) :
    t (n + 2) (n + 1) = t (n + 1) (n + 1) * (2 * (n : ℚ) + 3) ∧
    t (n + 2) (n + 2)
      = t (n + 1) (n + 1) * (2 * (n : ℚ) + 3) * (2 * (n : ℚ) + 4) / ((n : ℚ) + 2) ^ 2 := by
  have h0 := t_ratio_n (n + 1) (n + 1)
  have h1 := t_ratio_k (n + 2) (n + 1)
  push_cast at h0 h1
  have e0 : t (n + 2) (n + 1) = t (n + 1) (n + 1) * (2 * (n : ℚ) + 3) := by
    linear_combination h0
  refine ⟨e0, ?_⟩
  rw [eq_div_iff (by positivity)]
  rw [e0] at h1
  linear_combination h1

theorem a_cert_last (n : ℕ) :
    ((n : ℚ) + 2) ^ 3 * a (n + 2) (n + 2) - P (n + 1) * a (n + 1) (n + 2)
        + ((n : ℚ) + 1) ^ 3 * a n (n + 2)
      = Bc (n + 1) (n + 2) - Bc (n + 1) (n + 1) := by
  obtain ⟨-, e1⟩ := t_diag n
  have d : (n : ℚ) + 2 ≠ 0 := by positivity
  simp only [Bc, a_eq_zero (by omega : n + 1 < n + 2), a_eq_zero (by omega : n < n + 2)]
  simp only [a]
  rw [e1]
  push_cast
  field_simp
  ring

/-- **Apéry's recurrence for `aN`.** -/
theorem aN_rec (n : ℕ) :
    ((n : ℚ) + 2) ^ 3 * aN (n + 2) - P (n + 1) * aN (n + 1) + ((n : ℚ) + 1) ^ 3 * aN n = 0 := by
  have hsum : ∑ k ∈ range (n + 3), (((n : ℚ) + 2) ^ 3 * a (n + 2) k - P (n + 1) * a (n + 1) k
      + ((n : ℚ) + 1) ^ 3 * a n k) = 0 := by
    rw [sum_range_succ', a_cert_zero]
    have h : ∀ k ∈ range (n + 2), ((n : ℚ) + 2) ^ 3 * a (n + 2) (k + 1)
        - P (n + 1) * a (n + 1) (k + 1) + ((n : ℚ) + 1) ^ 3 * a n (k + 1)
        = Bc (n + 1) (k + 1) - Bc (n + 1) k := by
      intro k hk
      rw [mem_range] at hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
      · exact a_cert_succ n k (by omega)
      · exact a_cert_last n
    rw [sum_congr rfl h, sum_range_sub (fun k => Bc (n + 1) k)]
    simp [Bc, a_eq_zero (by omega : n + 1 < n + 2)]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hsum
  have h1 : ∑ k ∈ range (n + 3), a (n + 1) k = aN (n + 1) := by
    rw [sum_range_succ, a_eq_zero (by omega : n + 1 < n + 2), add_zero, aN]
  have h2 : ∑ k ∈ range (n + 3), a n k = aN n := by
    rw [sum_range_succ, sum_range_succ, a_eq_zero (by omega : n < n + 2),
      a_eq_zero (by omega : n < n + 1), add_zero, add_zero, aN]
  rw [h1, h2] at hsum
  exact hsum

/-! ### The certificate of `bN` -/

theorem b_cert_zero (n : ℕ) :
    ((n : ℚ) + 2) ^ 3 * (a (n + 2) 0 * c (n + 2) 0) - P (n + 1) * (a (n + 1) 0 * c (n + 1) 0)
        + ((n : ℚ) + 1) ^ 3 * (a n 0 * c n 0)
      = Ac (n + 1) 0 := by
  have d1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have d2 : (n : ℚ) + 2 ≠ 0 := by positivity
  have h1 := c_zero_right_succ n
  have h2 := c_zero_right_succ (n + 1)
  push_cast at h2
  simp only [a, Ac, Bc, P, t_zero_right]
  rw [h2, h1]
  push_cast
  field_simp
  ring

theorem b_cert_succ (n k : ℕ) (hk : k ≤ n) :
    ((n : ℚ) + 2) ^ 3 * (a (n + 2) (k + 1) * c (n + 2) (k + 1))
        - P (n + 1) * (a (n + 1) (k + 1) * c (n + 1) (k + 1))
        + ((n : ℚ) + 1) ^ 3 * (a n (k + 1) * c n (k + 1))
      = Ac (n + 1) (k + 1) - Ac (n + 1) k := by
  have hkn : (k : ℚ) ≤ n := by exact_mod_cast hk
  obtain ⟨e0, e1, e2⟩ := t_solved n k hk
  have hT : t (n + 1) (k + 1) ≠ 0 := (t_pos (by omega)).ne'
  have d1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have d2 : (n : ℚ) + 1 - k ≠ 0 := by linarith
  have d3 : (n : ℚ) + k + 2 ≠ 0 := by positivity
  have d4 : (n : ℚ) + 2 ≠ 0 := by positivity
  have d5 : (k : ℚ) + 1 ≠ 0 := by positivity
  have d6 : (n : ℚ) + k + 3 ≠ 0 := by positivity
  have hup := c_sub (n + 1) (k + 1) (by omega)
  have hdown := a_mul_c_down n (k + 1)
  have hleft := c_succ_right (n + 1) k
  push_cast at hup hdown
  have hup' : c (n + 2) (k + 1) = c (n + 1) (k + 1) + (-1) ^ (k + 1)
      / (((n : ℚ) + 1 + 1) ^ 2 * ((n : ℚ) + 1 + 1 - (k + 1)) * t (n + 2) (k + 1)) := by
    linarith
  have hleft' : c (n + 1) k = c (n + 1) (k + 1)
      - (-1) ^ k / (2 * ((k : ℚ) + 1) ^ 3 * t (n + 1) (k + 1)) := by linarith
  rw [hdown, hup']
  simp only [Ac, Bc, P, a]
  rw [hleft', e0, e1, e2]
  push_cast
  have d7 : (n : ℚ) + 1 + 1 - (k + 1) ≠ 0 := by linarith
  field_simp
  ring

theorem b_cert_last (n : ℕ) :
    ((n : ℚ) + 2) ^ 3 * (a (n + 2) (n + 2) * c (n + 2) (n + 2))
        - P (n + 1) * (a (n + 1) (n + 2) * c (n + 1) (n + 2))
        + ((n : ℚ) + 1) ^ 3 * (a n (n + 2) * c n (n + 2))
      = Ac (n + 1) (n + 2) - Ac (n + 1) (n + 1) := by
  obtain ⟨e0, e1⟩ := t_diag n
  have hT : t (n + 1) (n + 1) ≠ 0 := (t_pos le_rfl).ne'
  have d1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have d4 : (n : ℚ) + 2 ≠ 0 := by positivity
  have d5 : 2 * (n : ℚ) + 3 ≠ 0 := by positivity
  have hup := c_sub (n + 1) (n + 1) le_rfl
  have hright := c_succ_right (n + 2) (n + 1)
  push_cast at hup hright
  have hup' : c (n + 2) (n + 1) = c (n + 1) (n + 1) + (-1) ^ (n + 1)
      / (((n : ℚ) + 1 + 1) ^ 2 * ((n : ℚ) + 1 + 1 - (n + 1)) * t (n + 2) (n + 1)) := by
    linarith
  rw [hright, hup']
  simp only [Ac, Bc, a_eq_zero (by omega : n + 1 < n + 2), a_eq_zero (by omega : n < n + 2),
    t_eq_zero (by omega : n + 1 < n + 2)]
  simp only [a, P]
  rw [e0, e1]
  push_cast
  have d7 : (n : ℚ) + 1 + 1 - (n + 1) ≠ 0 := by
    have : (n : ℚ) + 1 + 1 - (n + 1) = 1 := by ring
    rw [this]
    exact one_ne_zero
  field_simp
  ring

/-- **Apéry's recurrence for `bN`.** -/
theorem bN_rec (n : ℕ) :
    ((n : ℚ) + 2) ^ 3 * bN (n + 2) - P (n + 1) * bN (n + 1) + ((n : ℚ) + 1) ^ 3 * bN n = 0 := by
  have hsum : ∑ k ∈ range (n + 3), (((n : ℚ) + 2) ^ 3 * (a (n + 2) k * c (n + 2) k)
      - P (n + 1) * (a (n + 1) k * c (n + 1) k) + ((n : ℚ) + 1) ^ 3 * (a n k * c n k)) = 0 := by
    rw [sum_range_succ', b_cert_zero]
    have h : ∀ k ∈ range (n + 2), ((n : ℚ) + 2) ^ 3 * (a (n + 2) (k + 1) * c (n + 2) (k + 1))
        - P (n + 1) * (a (n + 1) (k + 1) * c (n + 1) (k + 1))
        + ((n : ℚ) + 1) ^ 3 * (a n (k + 1) * c n (k + 1))
        = Ac (n + 1) (k + 1) - Ac (n + 1) k := by
      intro k hk
      rw [mem_range] at hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
      · exact b_cert_succ n k (by omega)
      · exact b_cert_last n
    rw [sum_congr rfl h, sum_range_sub (fun k => Ac (n + 1) k)]
    simp [Ac, Bc, a_eq_zero (by omega : n + 1 < n + 2), t_eq_zero (by omega : n + 1 < n + 2)]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hsum
  have h1 : ∑ k ∈ range (n + 3), a (n + 1) k * c (n + 1) k = bN (n + 1) := by
    rw [sum_range_succ, a_eq_zero (by omega : n + 1 < n + 2), zero_mul, add_zero, bN]
  have h2 : ∑ k ∈ range (n + 3), a n k * c n k = bN n := by
    rw [sum_range_succ, sum_range_succ, a_eq_zero (by omega : n < n + 2),
      a_eq_zero (by omega : n < n + 1), zero_mul, zero_mul, add_zero, add_zero, bN]
  rw [h1, h2] at hsum
  exact hsum

end Azurite.Apery
