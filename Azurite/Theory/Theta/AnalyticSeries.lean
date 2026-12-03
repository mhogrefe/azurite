/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Series of analytic functions of several variables

`docs/schneider_beta_plan.md`, R1.  Mathlib has the analyticity of a locally uniform limit of
holomorphic functions only on `ℂ`.  Here, on any complex normed space:
**`hasFPowerSeriesOnBall_tsum`** — if the `f i` have power series `p i` on one ball of radius
`r` and `‖p i n‖·rⁿ ≤ u i` with `u` summable, then `Σ' i, f i` has the power series
`Σ' i, p i n` on that ball.
-/

namespace Azurite.Theta

open scoped NNReal

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **A normally convergent series of analytic functions is analytic.** -/
theorem hasFPowerSeriesOnBall_tsum {f : ι → E → ℂ} {p : ι → FormalMultilinearSeries ℂ E ℂ}
    {x : E} {r : ℝ≥0} (hr : 0 < r) (h : ∀ i, HasFPowerSeriesOnBall (f i) (p i) x r)
    {u : ι → ℝ} (hu : Summable u) (hb : ∀ i n, ‖p i n‖ * (r : ℝ) ^ n ≤ u i) :
    HasFPowerSeriesOnBall (fun y => ∑' i, f i y) (fun n => ∑' i, p i n) x r := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hu0 : ∀ i, 0 ≤ u i := fun i => (by positivity : (0 : ℝ) ≤ ‖p i 0‖ * (r : ℝ) ^ 0).trans
    (hb i 0)
  have hnorm : ∀ i n, ‖p i n‖ ≤ u i / (r : ℝ) ^ n := fun i n => by
    rw [le_div_iff₀ (pow_pos hr' n)]
    exact hb i n
  have hsumn : ∀ n, Summable fun i => ‖p i n‖ := fun n =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hnorm i n) (hu.div_const _)
  have hsum : ∀ n, Summable fun i => p i n := fun n => (hsumn n).of_norm
  refine ⟨?_, by exact_mod_cast hr, ?_⟩
  · refine FormalMultilinearSeries.le_radius_of_bound _ (∑' i, u i) fun n => ?_
    calc ‖∑' i, p i n‖ * (r : ℝ) ^ n ≤ (∑' i, ‖p i n‖) * (r : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (hsumn n)) (by positivity)
      _ = ∑' i, ‖p i n‖ * (r : ℝ) ^ n := (tsum_mul_right).symm
      _ ≤ ∑' i, u i := ((hsumn n).mul_right _).tsum_le_tsum (fun i => hb i n) hu
  · intro y hy
    have hy' : ‖y‖ < r := by
      have : ‖y‖₊ < r := by simpa [Metric.eball, edist_zero_right] using hy
      exact_mod_cast this
    set q := ‖y‖ / (r : ℝ) with hq
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q < 1 := (div_lt_one hr').mpr hy'
    let a : ι × ℕ → ℂ := fun z => p z.1 z.2 fun _ => y
    have habound : ∀ z : ι × ℕ, ‖a z‖ ≤ u z.1 * q ^ z.2 := by
      rintro ⟨i, n⟩
      calc ‖p i n fun _ => y‖ ≤ ‖p i n‖ * ∏ _j : Fin n, ‖y‖ := (p i n).le_opNorm _
        _ = ‖p i n‖ * (r : ℝ) ^ n * q ^ n := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hq, div_pow]
            field_simp
        _ ≤ u i * q ^ n := mul_le_mul_of_nonneg_right (hb i n) (by positivity)
    have ha : Summable a := Summable.of_norm_bounded
      (hu.mul_of_nonneg (summable_geometric_of_lt_one hq0 hq1) hu0 fun n => pow_nonneg hq0 n)
      habound
    have h1 : HasSum (fun i => f i (x + y)) (∑' z, a z) :=
      ha.hasSum.prod_fiberwise fun i => (h i).hasSum hy
    have hswap : HasSum (fun z : ℕ × ι => a (z.2, z.1)) (∑' z, a z) :=
      (Equiv.prodComm ℕ ι).hasSum_iff.mpr ha.hasSum
    have h2 : HasSum (fun n => (∑' i, p i n) fun _ => y) (∑' z, a z) :=
      hswap.prod_fiberwise fun n =>
        ContinuousMultilinearMap.hasSum_eval (hsum n).hasSum _
    show HasSum (fun n => (∑' i, p i n) fun _ => y) (∑' i, f i (x + y))
    rw [h1.tsum_eq]
    exact h2

end Azurite.Theta
