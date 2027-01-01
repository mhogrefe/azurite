/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-!
# The remainder of the binomial series

`norm_one_add_cpow_sub_sum_le`: for `(1 + x) ^ w` and its series `∑ w(w−1)⋯(w−n+1)/n! xⁿ` up to degree `N ≥ 1`, the
remainder is at most `|w| |w − 1| |x|² (W|x|)^(N−1)`, where `W ≥ max(1, |w|)` and `W|x| ≤ 1/2`.  The factors
`|w|` and `|w − 1|` make the bound small when the series almost terminates.
-/

namespace Azurite

open Finset

/-- `w (w − 1) ⋯ (w − n + 1)`. -/
noncomputable def fallC (w : ℂ) (n : ℕ) : ℂ := ∏ j ∈ range n, (w - j)

theorem fallC_succ (w : ℂ) (n : ℕ) : fallC w (n + 1) = fallC w n * (w - n) := prod_range_succ _ _

theorem ring_choose_eq (w : ℂ) (n : ℕ) : Ring.choose w n = fallC w n / n.factorial := by
  have h : (descPochhammer ℤ n).smeval w = fallC w n := by
    induction n with
    | zero => simp [fallC]
    | succ n ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, fallC_succ]
      simp [Polynomial.smeval_sub, Polynomial.smeval_natCast]
  rw [Ring.choose_eq_smul, h, smul_eq_mul, div_eq_inv_mul]

theorem hasSum_one_add_cpow (w : ℂ) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n => fallC w n / n.factorial * x ^ n) ((1 + x) ^ w) := by
  have h := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := w)).hasSum (y := x)
    (by rw [← ENNReal.ofReal_one, Metric.eball_ofReal]; simpa using hx)
  rw [zero_add] at h
  convert h using 2 with n
  rw [binomialSeries_apply, ring_choose_eq]
  simp

/-- `|w(w−1)⋯(w−n−1)| / (n+2)! ≤ |w||w−1| Wⁿ`. -/
theorem norm_fallC_le {w : ℂ} {W : ℝ} (h1 : 1 ≤ W) (hw : ‖w‖ ≤ W) (n : ℕ) :
    ‖fallC w (n + 2)‖ / (n + 2).factorial ≤ ‖w‖ * ‖w - 1‖ * W ^ n / 2 := by
  induction n with
  | zero =>
    have : fallC w 2 = w * (w - 1) := by simp [fallC, prod_range_succ]
    simp [this, Nat.factorial]
  | succ n ih =>
    have hf : ((n + 1 + 2).factorial : ℝ) = (n + 3) * (n + 2).factorial := by
      rw [show n + 1 + 2 = (n + 2) + 1 by ring, Nat.factorial_succ]; push_cast; ring
    rw [show n + 1 + 2 = (n + 2) + 1 by ring, fallC_succ, norm_mul, ← show n + 1 + 2 = (n + 2) + 1 by ring, hf]
    have h2 : ‖w - ((n + 2 : ℕ) : ℂ)‖ ≤ W * (n + 3) := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_natCast]; push_cast
      nlinarith
    have hp : (0 : ℝ) < n + 3 := by positivity
    have hq : (0 : ℝ) < (n + 2).factorial := by positivity
    calc ‖fallC w (n + 2)‖ * ‖w - ((n + 2 : ℕ) : ℂ)‖ / ((n + 3) * (n + 2).factorial)
        = ‖fallC w (n + 2)‖ / (n + 2).factorial * (‖w - ((n + 2 : ℕ) : ℂ)‖ / (n + 3)) := by field_simp
      _ ≤ ‖w‖ * ‖w - 1‖ * W ^ n / 2 * W := by
          refine mul_le_mul ih ?_ (by positivity) (by positivity)
          rw [div_le_iff₀ hp]; exact h2
      _ = ‖w‖ * ‖w - 1‖ * W ^ (n + 1) / 2 := by ring

theorem norm_one_add_cpow_sub_sum_le {w x : ℂ} {W : ℝ} (h1 : 1 ≤ W) (hw : ‖w‖ ≤ W) (hx : W * ‖x‖ ≤ 1 / 2)
    (N : ℕ) : ‖(1 + x) ^ w - ∑ n ∈ range (N + 2), fallC w n / n.factorial * x ^ n‖
      ≤ ‖w‖ * ‖w - 1‖ * ‖x‖ ^ 2 * (W * ‖x‖) ^ N := by
  have hx1 : ‖x‖ < 1 := by nlinarith [norm_nonneg x]
  have hs := hasSum_one_add_cpow w hx1
  have ht := (hasSum_nat_add_iff' (N + 2)).mpr hs
  set q := W * ‖x‖ with hq
  have hq0 : 0 ≤ q := by positivity
  have hg : HasSum (fun n => ‖w‖ * ‖w - 1‖ * ‖x‖ ^ 2 / 2 * q ^ N * q ^ n)
      (‖w‖ * ‖w - 1‖ * ‖x‖ ^ 2 / 2 * q ^ N * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 (by linarith)).mul_left _
  have hb : ∀ n, ‖fallC w (n + (N + 2)) / ((n + (N + 2)).factorial : ℂ) * x ^ (n + (N + 2))‖
      ≤ ‖w‖ * ‖w - 1‖ * ‖x‖ ^ 2 / 2 * q ^ N * q ^ n := fun n => by
    have h := norm_fallC_le h1 hw (n + N)
    rw [norm_mul, norm_div, Complex.norm_natCast, norm_pow, show n + (N + 2) = n + N + 2 by ring]
    calc _ ≤ ‖w‖ * ‖w - 1‖ * W ^ (n + N) / 2 * ‖x‖ ^ (n + N + 2) :=
          mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by rw [hq]; ring
  rw [← ht.tsum_eq]
  refine (tsum_of_norm_bounded hg hb).trans ?_
  have hinv : (1 - q)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hc : 0 ≤ ‖w‖ * ‖w - 1‖ * ‖x‖ ^ 2 / 2 * q ^ N := by positivity
  calc _ ≤ ‖w‖ * ‖w - 1‖ * ‖x‖ ^ 2 / 2 * q ^ N * 2 := mul_le_mul_of_nonneg_left hinv hc
    _ = _ := by ring

end Azurite
