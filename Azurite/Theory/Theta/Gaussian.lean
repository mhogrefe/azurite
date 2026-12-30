/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

/-!
# Gaussian sums over `ℤ^g`

`docs/schneider_beta_plan.md`, R1.  **`summable_gaussian`**: for `a > 0` and any `b`,
`Σ_{n ∈ ℤ^g} exp(−a·Σ n_j² + b·Σ |n_j|)` converges.
-/

namespace Azurite.Theta

open Real

theorem summable_exp_neg_abs : Summable fun k : ℤ => exp (-|(k : ℝ)|) := by
  have hnat : Summable fun n : ℕ => exp (-(n : ℝ)) := by
    have : (fun n : ℕ => exp (-(n : ℝ))) = fun n : ℕ => exp (-1) ^ n := by
      funext n
      rw [← exp_natCast_mul]
      ring_nf
    rw [this]
    exact summable_geometric_of_lt_one (exp_pos _).le (by
      have := exp_lt_exp.mpr (by norm_num : (-1 : ℝ) < 0)
      rwa [exp_zero] at this)
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using hnat
  · simpa using hnat

theorem gaussian_exponent_le {a : ℝ} (ha : 0 < a) (b t : ℝ) :
    -a * t ^ 2 + b * t ≤ (b + 1) ^ 2 / (4 * a) - t := by
  rw [le_sub_iff_add_le, ← sub_nonneg]
  have h : (b + 1) ^ 2 / (4 * a) - (-a * t ^ 2 + b * t + t)
      = (2 * a * t - (b + 1)) ^ 2 / (4 * a) := by
    field_simp
    ring
  rw [h]
  positivity

theorem summable_gaussian_int {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Summable fun k : ℤ => exp (-a * (k : ℝ) ^ 2 + b * |(k : ℝ)|) := by
  refine Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) (fun k => ?_)
    (summable_exp_neg_abs.mul_left (exp ((b + 1) ^ 2 / (4 * a))))
  rw [← exp_add, exp_le_exp]
  have := gaussian_exponent_le ha b |(k : ℝ)|
  rw [sq_abs] at this
  linarith

theorem summable_pi_prod {h : ℤ → ℝ} (h0 : ∀ k, 0 ≤ h k) (hs : Summable h) :
    ∀ g : ℕ, Summable fun n : Fin g → ℤ => ∏ j, h (n j) := by
  intro g
  induction g with
  | zero => exact (hasSum_fintype _).summable
  | succ g ih =>
    rw [← (Fin.consEquiv fun _ : Fin (g + 1) => ℤ).summable_iff]
    have : ((fun n : Fin (g + 1) → ℤ => ∏ j, h (n j)) ∘ (Fin.consEquiv fun _ => ℤ))
        = fun x : ℤ × (Fin g → ℤ) => h x.1 * ∏ j, h (x.2 j) := by
      funext x
      simp [Fin.prod_univ_succ, Fin.consEquiv]
    rw [this]
    exact hs.mul_of_nonneg ih h0 fun n => Finset.prod_nonneg fun j _ => h0 _

/-- **Gaussian sums over `ℤ^g` converge.** -/
theorem summable_gaussian {a : ℝ} (ha : 0 < a) (b : ℝ) (g : ℕ) :
    Summable fun n : Fin g → ℤ =>
      exp (-a * ∑ j, (n j : ℝ) ^ 2 + b * ∑ j, |(n j : ℝ)|) := by
  have := summable_pi_prod (fun k => (exp_pos _).le) (summable_gaussian_int ha b) g
  refine this.congr fun n => ?_
  rw [← exp_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

end Azurite.Theta
