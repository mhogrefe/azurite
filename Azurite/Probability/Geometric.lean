/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.Moments
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-!
# Geometric distributions, parametrized by their mean

Two variants of the geometric distribution, both on `ℕ` with `X` the identity (as a real):

* `geometricZero μ` on `0, 1, 2, …` with mean `μ ≥ 0`: `P(n) = (1/(1 + μ)) (μ/(1 + μ))^n`, Mathlib's
  `geometricMeasure` with success probability `1/(1 + μ)`;
* `geometricPos μ` on `1, 2, 3, …` with mean `μ ≥ 1`: `P(n) = (1/μ) (1 − 1/μ)^(n − 1)`, the
  distribution of `X + 1` with `X ∼ geometricZero (μ − 1)`.

These are the limits, as the width of the type grows, of the truncated distributions of
Malachite's `geometric_random_unsigneds` and `geometric_random_positive_unsigneds`.

For `geometricZero μ`, with `ρ = μ/(1 + μ)`:

* `P(n) = ρ^n/(1 + μ)` (`measure_singleton`), `P(X ≥ j) = ρ^j` (`measureReal_ge`);
* the only mode is `0` (`isMode_iff`);
* for `μ > 0`, with `t = log 2 / log(1 + 1/μ)`, the medians are exactly the reals in
  `[⌈t⌉ − 1, ⌊t⌋]` (`isMedian_iff`): the single point `⌊t⌋` unless `t` is an integer;
* the raw moments are `E[X] = μ`, `E[X²] = μ(1 + 2μ)`, `E[X³] = μ(1 + 6μ + 6μ²)`,
  `E[X⁴] = μ(1 + 14μ + 36μ² + 24μ³)` (`moment_one` … `moment_four`, from the recursion
  `E[X^k] = μ ∑_{j<k} C(k, j) E[X^j]`, `moment_rec`);
* the mean is `μ` (`mean_eq`), the variance `μ(1 + μ)` (`variance_eq`);
* the third central moment is `μ(1 + μ)(1 + 2μ)` and the skewness `(1 + 2μ)/√(μ(1 + μ))`
  for `μ > 0` (`skewness_eq`);
* the fourth central moment is `μ(1 + μ)(1 + 9μ + 9μ²)` and the excess kurtosis
  `6 + 1/(μ(1 + μ))` for `μ > 0` (`excessKurtosis_eq`).

For `geometricPos μ`, shifting by one keeps the central moments (`centralMoment_eq`):

* `P(n + 1) = P₀(n)`, `P(0) = 0`; the only mode is `1`;
* for `μ > 1`, with `t = log 2 / log(μ/(μ − 1))`, the medians are exactly the reals in
  `[⌈t⌉, ⌊t⌋ + 1]`;
* the mean is `μ`, the variance `μ(μ − 1)`, the skewness `(2μ − 1)/√(μ(μ − 1))` and the excess
  kurtosis `6 + 1/(μ(μ − 1))` (the last two for `μ > 1`).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Azurite.Probability

/-- The value of a natural number, as a real random variable. -/
def natVal (n : ℕ) : ℝ := n

/-- The success probability `1/(1 + μ)` of the geometric distribution on `0, 1, …` with mean
`μ`. -/
noncomputable def geometricSuccessProb (μ : ℝ≥0) : unitInterval :=
  ⟨(1 + (μ : ℝ))⁻¹, by positivity,
    inv_le_one_of_one_le₀ (by have := NNReal.coe_nonneg μ; linarith)⟩

/-- The geometric distribution on `0, 1, 2, …` with mean `μ`. -/
noncomputable def geometricZero (μ : ℝ≥0) : Measure ℕ := geometricMeasure (geometricSuccessProb μ)

/-- The geometric distribution on `1, 2, 3, …` with mean `μ` (meant for `μ ≥ 1`). -/
noncomputable def geometricPos (μ : ℝ≥0) : Measure ℕ := (geometricZero (μ - 1)).map (· + 1)

namespace GeometricZero

variable {μ : ℝ≥0}

/-- The ratio `ρ = μ/(1 + μ)` of consecutive probabilities. -/
noncomputable def ratio (μ : ℝ≥0) : ℝ := μ / (1 + μ)

theorem one_add_pos (μ : ℝ≥0) : (0 : ℝ) < 1 + μ := by have := (NNReal.coe_nonneg μ); linarith

theorem ratio_nonneg (μ : ℝ≥0) : 0 ≤ ratio μ := div_nonneg (NNReal.coe_nonneg μ) (one_add_pos μ).le

theorem ratio_lt_one (μ : ℝ≥0) : ratio μ < 1 := by
  rw [ratio, div_lt_one (one_add_pos μ)]; linarith

theorem successProb_ne_zero (μ : ℝ≥0) : geometricSuccessProb μ ≠ 0 := by
  intro h
  have := congrArg Subtype.val h
  simp only [geometricSuccessProb, Set.Icc.coe_zero] at this
  exact (inv_pos.mpr (one_add_pos μ)).ne' this

theorem one_sub_successProb (μ : ℝ≥0) :
    1 - ((geometricSuccessProb μ : unitInterval) : ℝ) = ratio μ := by
  have := one_add_pos μ
  simp only [geometricSuccessProb, ratio]
  field_simp
  ring

instance : IsProbabilityMeasure (geometricZero μ) := by
  unfold geometricZero; infer_instance

/-- Integrals are the sums weighted by `ρ^n/(1 + μ)`. -/
theorem integral_eq (f : ℕ → ℝ) :
    ∫ n, f n ∂(geometricZero μ) = ∑' n, ratio μ ^ n / (1 + μ) * f n := by
  rw [geometricZero, integral_geometricMeasure (successProb_ne_zero μ), one_sub_successProb]
  congr 1

/-- **The point probabilities** are `ρ^n/(1 + μ)`. -/
theorem measure_singleton (n : ℕ) :
    geometricZero μ {n} = ENNReal.ofReal (ratio μ ^ n / (1 + μ)) := by
  rw [geometricZero, geometricMeasure_singleton (successProb_ne_zero μ), one_sub_successProb]
  simp [geometricSuccessProb, div_eq_mul_inv]

/-- **The only mode** is `0`. -/
theorem isMode_iff (n : ℕ) : IsMode (geometricZero μ) n ↔ n = 0 := by
  have h0 := ratio_nonneg μ
  have h1 := ratio_lt_one μ
  have hp := one_add_pos μ
  simp only [IsMode, measure_singleton]
  constructor
  · intro h
    by_contra hn
    have := h 0
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity), pow_zero, div_le_div_iff_of_pos_right hp]
      at this
    exact absurd (pow_lt_one₀ h0 h1 hn) (not_lt.mpr this)
  · rintro rfl y
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity), pow_zero, div_le_div_iff_of_pos_right hp]
    exact pow_le_one₀ h0 h1.le

/-! ### Raw moments -/

theorem summable_pow (μ : ℝ≥0) (k : ℕ) :
    Summable fun n : ℕ => (n : ℝ) ^ k * (ratio μ ^ n / (1 + μ)) := by
  have hr : ‖ratio μ‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (ratio_nonneg μ)]; exact ratio_lt_one μ
  refine ((summable_pow_mul_geometric_of_norm_lt_one k hr).mul_right (1 + (μ : ℝ))⁻¹).congr ?_
  intro n; ring

/-- The `k`-th raw moment `∑ n^k ρ^n/(1 + μ)`. -/
noncomputable def moment (μ : ℝ≥0) (k : ℕ) : ℝ := ∑' n : ℕ, (n : ℝ) ^ k * (ratio μ ^ n / (1 + μ))

/-- Shifting the sum by one: `E[X^k] = 0^k/(1 + μ) + ρ ∑_{j ≤ k} C(k, j) E[X^j]`. -/
theorem moment_shift (k : ℕ) :
    moment μ k = 0 ^ k / (1 + μ)
      + ratio μ * ∑ j ∈ range (k + 1), (k.choose j : ℝ) * moment μ j := by
  unfold moment
  rw [(summable_pow μ k).tsum_eq_zero_add]
  congr 1
  · push_cast; ring
  · rw [Finset.mul_sum]
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun j _ => ((summable_pow μ j).mul_left _).mul_left _)]
    congr 1
    funext n
    push_cast
    rw [add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, pow_succ]
    ring

/-- **The moment recursion** `E[X^k] = μ ∑_{j<k} C(k, j) E[X^j]` for `k ≥ 1`. -/
theorem moment_rec {k : ℕ} (hk : k ≠ 0) :
    moment μ k = μ * ∑ j ∈ range k, (k.choose j : ℝ) * moment μ j := by
  have e := moment_shift (μ := μ) k
  rw [sum_range_succ, Nat.choose_self, zero_pow hk] at e
  have hp := one_add_pos μ
  simp only [ratio] at e
  field_simp at e
  push_cast at e
  linear_combination e

theorem moment_zero : moment μ 0 = 1 := by
  have e := moment_shift (μ := μ) 0
  rw [zero_add, sum_range_one, Nat.choose_self, Nat.cast_one, one_mul, pow_zero] at e
  simp only [ratio] at e
  have hp := one_add_pos μ
  field_simp at e
  linear_combination e

theorem moment_one : moment μ 1 = μ := by
  rw [moment_rec one_ne_zero, sum_range_one, Nat.choose_zero_right, Nat.cast_one, one_mul,
    moment_zero, mul_one]

theorem moment_two : moment μ 2 = μ * (1 + 2 * μ) := by
  rw [moment_rec two_ne_zero, show ∑ j ∈ range 2, (Nat.choose 2 j : ℝ) * moment μ j
      = moment μ 0 + 2 * moment μ 1 by simp only [sum_range_succ, sum_range_zero]; norm_num,
    moment_zero, moment_one]

theorem moment_three : moment μ 3 = μ * (1 + 6 * μ + 6 * μ ^ 2) := by
  rw [moment_rec (by norm_num), show ∑ j ∈ range 3, (Nat.choose 3 j : ℝ) * moment μ j
      = moment μ 0 + 3 * moment μ 1 + 3 * moment μ 2 by
        simp only [sum_range_succ, sum_range_zero]; norm_num [Nat.choose],
    moment_zero, moment_one, moment_two]
  ring

theorem moment_four : moment μ 4 = μ * (1 + 14 * μ + 36 * μ ^ 2 + 24 * μ ^ 3) := by
  rw [moment_rec (by norm_num), show ∑ j ∈ range 4, (Nat.choose 4 j : ℝ) * moment μ j
      = moment μ 0 + 4 * moment μ 1 + 6 * moment μ 2 + 4 * moment μ 3 by
        simp only [sum_range_succ, sum_range_zero]; norm_num [Nat.choose],
    moment_zero, moment_one, moment_two, moment_three]
  ring

/-! ### Mean and central moments -/

/-- **The mean** is `μ`. -/
theorem mean_eq : ∫ n, natVal n ∂(geometricZero μ) = μ := by
  have h1 := moment_one (μ := μ)
  rw [moment] at h1
  rw [integral_eq]
  refine Eq.trans ?_ h1
  congr 1; funext n; rw [natVal, pow_one, mul_comm]

/-- Central sums: `E[(X − c)^p] = ∑_{j ≤ p} C(p, j) (−c)^(p − j) E[X^j]`. -/
theorem integral_sub_pow (c : ℝ) (p : ℕ) :
    ∫ n, (natVal n - c) ^ p ∂(geometricZero μ)
      = ∑ j ∈ range (p + 1), (p.choose j : ℝ) * (-c) ^ (p - j) * moment μ j := by
  rw [integral_eq]
  unfold moment
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun j _ => (summable_pow μ j).mul_left _)]
  congr 1
  funext n
  rw [natVal, sub_eq_add_neg, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem centralMoment_eq (p : ℕ) :
    centralMoment natVal p (geometricZero μ)
      = ∑ j ∈ range (p + 1), (p.choose j : ℝ) * (-(μ : ℝ)) ^ (p - j) * moment μ j := by
  unfold centralMoment
  rw [← integral_sub_pow]
  congr 1; funext n; simp [mean_eq]

theorem aemeasurable_natVal (ν : Measure ℕ) : AEMeasurable natVal ν :=
  (measurable_of_countable _).aemeasurable

/-- **The variance** is `μ(1 + μ)`. -/
theorem variance_eq : variance natVal (geometricZero μ) = μ * (1 + μ) := by
  rw [← centralMoment_two_eq_variance (aemeasurable_natVal _), centralMoment_eq]
  simp [sum_range_succ, moment_zero, moment_one, moment_two]; ring

/-- **The standard deviation** is `√(μ(1 + μ))`. -/
theorem stdDev_eq : stdDev natVal (geometricZero μ) = Real.sqrt (μ * (1 + μ)) := by
  rw [stdDev, variance_eq]

/-- The third central moment is `μ(1 + μ)(1 + 2μ)`. -/
theorem centralMoment_three_eq :
    centralMoment natVal 3 (geometricZero μ) = μ * (1 + μ) * (1 + 2 * μ) := by
  rw [centralMoment_eq]
  simp [sum_range_succ, moment_zero, moment_one, moment_two, moment_three, Nat.choose]; ring

/-- The fourth central moment is `μ(1 + μ)(1 + 9μ + 9μ²)`. -/
theorem centralMoment_four_eq :
    centralMoment natVal 4 (geometricZero μ) = μ * (1 + μ) * (1 + 9 * μ + 9 * μ ^ 2) := by
  rw [centralMoment_eq]
  simp [sum_range_succ, moment_zero, moment_one, moment_two, moment_three, moment_four,
    Nat.choose]
  ring

/-- **The skewness** is `(1 + 2μ)/√(μ(1 + μ))` for `μ > 0`. -/
theorem skewness_eq (hμ : 0 < μ) :
    skewness natVal (geometricZero μ) = (1 + 2 * μ) / Real.sqrt (μ * (1 + μ)) := by
  have hμ' : (0 : ℝ) < μ := hμ
  have hv : (0 : ℝ) < μ * (1 + μ) := by positivity
  have hs : 0 < Real.sqrt (μ * (1 + μ)) := Real.sqrt_pos.mpr hv
  rw [skewness, centralMoment_three_eq, stdDev_eq, pow_succ, Real.sq_sqrt hv.le]
  field_simp

/-- **The excess kurtosis** is `6 + 1/(μ(1 + μ))` for `μ > 0`. -/
theorem excessKurtosis_eq (hμ : 0 < μ) :
    excessKurtosis natVal (geometricZero μ) = 6 + 1 / (μ * (1 + μ)) := by
  have hμ' : (0 : ℝ) < μ := hμ
  have hv : (0 : ℝ) < μ * (1 + μ) := by positivity
  have hσ : Real.sqrt (μ * (1 + μ)) ^ 4 = ((μ : ℝ) * (1 + μ)) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hv.le]
  rw [excessKurtosis, centralMoment_four_eq, stdDev_eq, hσ]
  field_simp
  ring

/-! ### Tail probabilities and medians -/

/-- **The tail** `P(X ≥ j)` is `ρ^j`. -/
theorem measureReal_ge (j : ℕ) : (geometricZero μ).real {n | j ≤ n} = ratio μ ^ j := by
  have h0 := ratio_nonneg μ
  have h1 := ratio_lt_one μ
  have hp := one_add_pos μ
  rw [← integral_indicator_one MeasurableSet.of_discrete, integral_eq]
  refine HasSum.tsum_eq ?_
  set F : ℕ → ℝ := fun n => ratio μ ^ n / (1 + μ) * ({n | j ≤ n} : Set ℕ).indicator 1 n
  have hz : ∑ i ∈ range j, F i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp only [F]
      rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq, not_le]; exact mem_range.mp hi),
        mul_zero]
  have hg := (hasSum_geometric_of_lt_one h0 h1).mul_left (ratio μ ^ j / (1 + μ))
  have hshift : HasSum (fun n => F (n + j)) (ratio μ ^ j) := by
    convert hg using 1
    · funext n
      simp only [F]
      rw [Set.indicator_of_mem (by simp), Pi.one_apply, pow_add]; ring
    · simp only [ratio] at *
      field_simp
      ring
  have := (hasSum_nat_add_iff j).mp hshift
  rwa [hz, add_zero] at this

theorem measureReal_le (j : ℕ) :
    (geometricZero μ).real {n | n ≤ j} = 1 - ratio μ ^ (j + 1) := by
  rw [← measureReal_ge (j + 1), ← probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  congr 1; ext n; simp

theorem two_inv_le_iff (s : Set ℕ) :
    (2⁻¹ : ℝ≥0∞) ≤ geometricZero μ s ↔ 1 / 2 ≤ (geometricZero μ).real s := by
  rw [← ofReal_measureReal, show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp,
    ENNReal.ofReal_le_ofReal_iff measureReal_nonneg]

/-- The threshold `t = log 2 / log(1 + 1/μ)`: `ρ^n ≤ 1/2` exactly when `t ≤ n`. -/
noncomputable def threshold (μ : ℝ≥0) : ℝ := Real.log 2 / Real.log (1 + (μ : ℝ)⁻¹)

theorem log_pos' (hμ : 0 < μ) : 0 < Real.log (1 + (μ : ℝ)⁻¹) :=
  Real.log_pos (by have : (0 : ℝ) < (μ : ℝ)⁻¹ := inv_pos.mpr hμ; linarith)

theorem threshold_pos (hμ : 0 < μ) : 0 < threshold μ :=
  div_pos (Real.log_pos (by norm_num)) (log_pos' hμ)

theorem ratio_pow_eq (hμ : 0 < μ) (n : ℕ) : ratio μ ^ n = ((1 + (μ : ℝ)⁻¹) ^ n)⁻¹ := by
  have hμ' : (0 : ℝ) < μ := hμ
  rw [ratio, ← inv_pow]
  congr 1
  field_simp
  ring

theorem two_le_pow_iff (hμ : 0 < μ) (n : ℕ) :
    2 ≤ (1 + (μ : ℝ)⁻¹) ^ n ↔ threshold μ ≤ n := by
  have hB : (0 : ℝ) < 1 + (μ : ℝ)⁻¹ := by have : (0 : ℝ) < (μ : ℝ)⁻¹ := inv_pos.mpr hμ; linarith
  rw [← Real.log_le_log_iff (by norm_num) (pow_pos hB n), Real.log_pow, threshold,
    div_le_iff₀ (log_pos' hμ)]

theorem ratio_pow_le_half_iff (hμ : 0 < μ) (n : ℕ) :
    ratio μ ^ n ≤ 1 / 2 ↔ threshold μ ≤ n := by
  have hB : (0 : ℝ) < 1 + (μ : ℝ)⁻¹ := by have : (0 : ℝ) < (μ : ℝ)⁻¹ := inv_pos.mpr hμ; linarith
  rw [ratio_pow_eq hμ, ← two_le_pow_iff hμ, one_div, inv_le_inv₀ (pow_pos hB n) (by norm_num)]

theorem half_le_ratio_pow_iff (hμ : 0 < μ) (n : ℕ) :
    1 / 2 ≤ ratio μ ^ n ↔ (n : ℝ) ≤ threshold μ := by
  have hB : (0 : ℝ) < 1 + (μ : ℝ)⁻¹ := by have : (0 : ℝ) < (μ : ℝ)⁻¹ := inv_pos.mpr hμ; linarith
  rw [ratio_pow_eq hμ, one_div, inv_le_inv₀ (by norm_num) (pow_pos hB n), threshold,
    le_div_iff₀ (log_pos' hμ), ← Real.log_pow, Real.log_le_log_iff (pow_pos hB n) (by norm_num)]

/-- **The medians** for `μ > 0` are exactly the reals in `[⌈t⌉ − 1, ⌊t⌋]` with
`t = log 2 / log(1 + 1/μ)`: the single point `⌊t⌋` unless `t` is an integer, when they fill
`[t − 1, t]`. -/
theorem isMedian_iff (hμ : 0 < μ) (m : ℝ) :
    IsMedian natVal (geometricZero μ) m ↔
      (⌈threshold μ⌉₊ : ℝ) - 1 ≤ m ∧ m ≤ ⌊threshold μ⌋₊ := by
  have ht := threshold_pos hμ
  have hc : 1 ≤ ⌈threshold μ⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ht).ne'
  rw [IsMedian, two_inv_le_iff, two_inv_le_iff]
  have hge : {n | m ≤ natVal n} = {n | ⌈m⌉₊ ≤ n} := by
    ext n; simp [natVal, Nat.ceil_le]
  rw [hge, measureReal_ge, half_le_ratio_pow_iff hμ, ← Nat.le_floor_iff ht.le, Nat.ceil_le]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rcases lt_or_ge m 0 with hm | hm
    · exfalso
      have : {n | natVal n ≤ m} = (∅ : Set ℕ) := by
        ext n; simp only [natVal, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact hm.trans_le (Nat.cast_nonneg n)
      rw [this, measureReal_empty] at h1; norm_num at h1
    · have hle : {n | natVal n ≤ m} = {n | n ≤ ⌊m⌋₊} := by
        ext n; simp [natVal, Nat.le_floor_iff hm]
      rw [hle, measureReal_le] at h1
      have h1' : ratio μ ^ (⌊m⌋₊ + 1) ≤ 1 / 2 := by linarith
      rw [ratio_pow_le_half_iff hμ, ← Nat.ceil_le] at h1'
      have : ⌈threshold μ⌉₊ - 1 ≤ ⌊m⌋₊ := by omega
      have h3 := (Nat.le_floor_iff hm).mp this
      push_cast [Nat.cast_sub hc] at h3
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have hm : 0 ≤ m := by
      have : (1 : ℝ) ≤ ⌈threshold μ⌉₊ := by exact_mod_cast hc
      linarith
    have hle : {n | natVal n ≤ m} = {n | n ≤ ⌊m⌋₊} := by
      ext n; simp [natVal, Nat.le_floor_iff hm]
    rw [hle, measureReal_le]
    have : ⌈threshold μ⌉₊ - 1 ≤ ⌊m⌋₊ := by
      apply Nat.le_floor
      push_cast [Nat.cast_sub hc]
      linarith
    have h3 : ratio μ ^ (⌊m⌋₊ + 1) ≤ 1 / 2 := by
      rw [ratio_pow_le_half_iff hμ, ← Nat.ceil_le]; omega
    linarith

end GeometricZero

namespace GeometricPos

open GeometricZero

variable {μ : ℝ≥0}

instance : IsProbabilityMeasure (geometricPos μ) := by
  unfold geometricPos; infer_instance

theorem coe_sub_one (hμ : 1 ≤ μ) : ((μ - 1 : ℝ≥0) : ℝ) = μ - 1 := by
  rw [NNReal.coe_sub hμ, NNReal.coe_one]

/-- Integrals are integrals of the shifted function against `geometricZero (μ − 1)`. -/
theorem integral_eq (f : ℕ → ℝ) :
    ∫ n, f n ∂(geometricPos μ) = ∫ n, f (n + 1) ∂(geometricZero (μ - 1)) :=
  integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable

theorem measure_apply (s : Set ℕ) :
    geometricPos μ s = geometricZero (μ - 1) ((· + 1) ⁻¹' s) :=
  Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete

/-- **The point probabilities**: `P(n + 1) = P₀(n)` and `P(0) = 0`. -/
theorem measure_singleton_succ (n : ℕ) : geometricPos μ {n + 1} = geometricZero (μ - 1) {n} := by
  rw [measure_apply]; congr 1; ext k; simp

theorem measure_singleton_zero : geometricPos μ {0} = 0 := by
  rw [measure_apply]
  convert measure_empty (μ := geometricZero (μ - 1))
  ext k; simp

/-- **The only mode** is `1`. -/
theorem isMode_iff (n : ℕ) : IsMode (geometricPos μ) n ↔ n = 1 := by
  have key : ∀ m, IsMode (geometricPos μ) (m + 1) ↔ IsMode (geometricZero (μ - 1)) m := by
    intro m
    simp only [IsMode]
    constructor
    · intro h y; rw [← measure_singleton_succ, ← measure_singleton_succ]; exact h (y + 1)
    · intro h y
      rcases y with _ | y
      · rw [measure_singleton_zero]; exact zero_le
      · rw [measure_singleton_succ, measure_singleton_succ]; exact h y
  rcases n with _ | m
  · simp only [zero_ne_one, iff_false]
    intro h
    have h1 := h 1
    rw [measure_singleton_zero, measure_singleton_succ, GeometricZero.measure_singleton,
      nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero, pow_zero] at h1
    have := one_add_pos (μ - 1)
    have : 0 < 1 / (1 + ((μ - 1 : ℝ≥0) : ℝ)) := by positivity
    linarith
  · rw [key, GeometricZero.isMode_iff]; omega

/-- **The mean** is `μ` for `μ ≥ 1`. -/
theorem mean_eq (hμ : 1 ≤ μ) : ∫ n, natVal n ∂(geometricPos μ) = μ := by
  rw [integral_eq]
  have : (fun n : ℕ => natVal (n + 1)) = fun n => (natVal n - (-1)) ^ 1 := by
    funext n; simp [natVal]
  rw [this, integral_sub_pow]
  simp only [sum_range_succ, sum_range_zero]
  norm_num
  rw [GeometricZero.moment_zero, GeometricZero.moment_one, coe_sub_one hμ]
  ring

/-- **Shift invariance**: every central moment equals that of `geometricZero (μ − 1)`. -/
theorem centralMoment_eq (hμ : 1 ≤ μ) (p : ℕ) :
    centralMoment natVal p (geometricPos μ) = centralMoment natVal p (geometricZero (μ - 1)) := by
  unfold centralMoment
  simp only [Pi.pow_apply, Pi.sub_apply]
  rw [mean_eq hμ, GeometricZero.mean_eq, integral_eq, coe_sub_one hμ]
  congr 1; funext n; simp only [natVal]; push_cast; ring

/-- **The variance** is `μ(μ − 1)` for `μ ≥ 1`. -/
theorem variance_eq (hμ : 1 ≤ μ) : variance natVal (geometricPos μ) = μ * (μ - 1) := by
  rw [← centralMoment_two_eq_variance (aemeasurable_natVal _), centralMoment_eq hμ,
    centralMoment_two_eq_variance (aemeasurable_natVal _), GeometricZero.variance_eq,
    coe_sub_one hμ]
  ring

/-- **The standard deviation** is `√(μ(μ − 1))` for `μ ≥ 1`. -/
theorem stdDev_eq (hμ : 1 ≤ μ) : stdDev natVal (geometricPos μ) = Real.sqrt (μ * (μ - 1)) := by
  rw [stdDev, variance_eq hμ]

/-- The third central moment is `μ(μ − 1)(2μ − 1)` for `μ ≥ 1`. -/
theorem centralMoment_three_eq (hμ : 1 ≤ μ) :
    centralMoment natVal 3 (geometricPos μ) = μ * (μ - 1) * (2 * μ - 1) := by
  rw [centralMoment_eq hμ, GeometricZero.centralMoment_three_eq, coe_sub_one hμ]; ring

/-- The fourth central moment is `μ(μ − 1)(1 − 9μ + 9μ²)` for `μ ≥ 1`. -/
theorem centralMoment_four_eq (hμ : 1 ≤ μ) :
    centralMoment natVal 4 (geometricPos μ) = μ * (μ - 1) * (1 - 9 * μ + 9 * μ ^ 2) := by
  rw [centralMoment_eq hμ, GeometricZero.centralMoment_four_eq, coe_sub_one hμ]; ring

/-- **The skewness** is `(2μ − 1)/√(μ(μ − 1))` for `μ > 1`. -/
theorem skewness_eq (hμ : 1 < μ) :
    skewness natVal (geometricPos μ) = (2 * μ - 1) / Real.sqrt (μ * (μ - 1)) := by
  have hμ' : (1 : ℝ) < μ := by exact_mod_cast hμ
  have hv : (0 : ℝ) < μ * (μ - 1) := by nlinarith
  have hs : 0 < Real.sqrt (μ * (μ - 1)) := Real.sqrt_pos.mpr hv
  rw [skewness, centralMoment_three_eq hμ.le, stdDev_eq hμ.le, pow_succ, Real.sq_sqrt hv.le]
  field_simp

/-- **The excess kurtosis** is `6 + 1/(μ(μ − 1))` for `μ > 1`. -/
theorem excessKurtosis_eq (hμ : 1 < μ) :
    excessKurtosis natVal (geometricPos μ) = 6 + 1 / (μ * (μ - 1)) := by
  have hμ' : (1 : ℝ) < μ := by exact_mod_cast hμ
  have hv : (0 : ℝ) < μ * (μ - 1) := by nlinarith
  have hσ : Real.sqrt (μ * (μ - 1)) ^ 4 = ((μ : ℝ) * (μ - 1)) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hv.le]
  rw [excessKurtosis, centralMoment_four_eq hμ.le, stdDev_eq hμ.le, hσ]
  field_simp
  ring

/-- Shifting the medians: `m` is a median of `geometricPos μ` exactly when `m − 1` is one of
`geometricZero (μ − 1)`. -/
theorem isMedian_iff_sub_one (m : ℝ) :
    IsMedian natVal (geometricPos μ) m ↔ IsMedian natVal (geometricZero (μ - 1)) (m - 1) := by
  have e1 : (· + 1) ⁻¹' {n | natVal n ≤ m} = {n | natVal n ≤ m - 1} := by
    ext n; simp only [Set.mem_preimage, Set.mem_ofPred_eq, natVal]; push_cast
    constructor <;> intro h <;> linarith
  have e2 : (· + 1) ⁻¹' {n | m ≤ natVal n} = {n | m - 1 ≤ natVal n} := by
    ext n; simp only [Set.mem_preimage, Set.mem_ofPred_eq, natVal]; push_cast
    constructor <;> intro h <;> linarith
  rw [IsMedian, IsMedian, measure_apply, measure_apply, e1, e2]

/-- The threshold for `geometricPos μ` is `log 2 / log(μ/(μ − 1))`. -/
theorem threshold_eq (hμ : 1 < μ) :
    threshold (μ - 1) = Real.log 2 / Real.log (μ / (μ - 1)) := by
  have hμ' : (1 : ℝ) < μ := by exact_mod_cast hμ
  have h0 : (0 : ℝ) < μ - 1 := by linarith
  rw [threshold, coe_sub_one hμ.le]
  congr 2
  field_simp
  ring

/-- **The medians** for `μ > 1` are exactly the reals in `[⌈t⌉, ⌊t⌋ + 1]` with
`t = log 2 / log(μ/(μ − 1))`. -/
theorem isMedian_iff (hμ : 1 < μ) (m : ℝ) :
    IsMedian natVal (geometricPos μ) m ↔
      (⌈Real.log 2 / Real.log (μ / (μ - 1))⌉₊ : ℝ) ≤ m
        ∧ m ≤ ⌊Real.log 2 / Real.log (μ / (μ - 1))⌋₊ + 1 := by
  rw [isMedian_iff_sub_one, GeometricZero.isMedian_iff (tsub_pos_of_lt hμ), threshold_eq hμ]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

end GeometricPos

end Azurite.Probability
