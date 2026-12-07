/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.Geometric

@[expose] public section

/-!
# The truncated geometric distribution on `[a, b)`

`geometricUnsignedRange a b m` is the distribution of Malachite's
`geometric_random_unsigned_range(a, b, m)` (unadjusted mean `m > a`, `a < b`; with `b + 1` for
`b`, of `geometric_random_unsigned_inclusive_range(a, b, m)`): with `μ = m − a`,
`ρ = μ/(1 + μ)`, `L = b − a` and `Q = ρ^L`,

  `P(a + j) = ρ^j / ((1 + μ)(1 − Q))` for `0 ≤ j < L`.

The generator counts failures of a coin with `P(true) = 1/(1 + μ)` from `a` up, wrapping from
`b − 1` back to `a`, so the value is `a + (G mod L)` with `G ∼ geometricZero μ`.

Writing `ν = Q/(1 − Q)` (the mean of `G div L`, a geometric variable with ratio `Q`, independent of
`G mod L`), the cumulants of the distribution are those of `G` minus `L^k` times those of
`G div L`. With `X` the identity (as a real):

* `P(a + j) = ρ^j/((1 + μ)(1 − Q))` (`measureReal_singleton`), probabilities summing to `1`;
* the only mode is `a` (`isMode_iff`);
* the mean is `a + μ − Lν`, i.e. `m − Lν` (`mean_eq`);
* the variance is `μ(1 + μ) − L²ν(1 + ν)` (`variance_eq`);
* the third central moment is `μ(1 + μ)(1 + 2μ) − L³ν(1 + ν)(1 + 2ν)` (`centralMoment_three_eq`),
  which gives the skewness (`skewness_eq`);
* the fourth cumulant `E[(X − EX)⁴] − 3σ⁴` is `μ(1 + μ)(1 + 6μ + 6μ²) − L⁴ν(1 + ν)(1 + 6ν + 6ν²)`
  (`centralMoment_four_eq`), and the excess kurtosis is it divided by `σ⁴`
  (`excessKurtosis_eq`).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Azurite.Probability

open GeometricZero

/-- The offset `μ = m − a` of the unadjusted mean above the lower end. -/
noncomputable def rangeOffset (a : ℕ) (m : ℝ≥0) : ℝ≥0 := m - a

/-- `Q = ρ^(b − a)`, `ρ = μ/(1 + μ)`: the probability of passing the whole range once. -/
noncomputable def wrapRatio (a b : ℕ) (m : ℝ≥0) : ℝ := ratio (rangeOffset a m) ^ (b - a)

/-- `ν = Q/(1 − Q)`, the mean number of wraps. -/
noncomputable def wrapMean (a b : ℕ) (m : ℝ≥0) : ℝ := wrapRatio a b m / (1 - wrapRatio a b m)

/-- The probability `ρ^j/((1 + μ)(1 − Q))` of the value `a + j`. -/
noncomputable def truncProb (a b : ℕ) (m : ℝ≥0) (j : ℕ) : ℝ :=
  ratio (rangeOffset a m) ^ j / ((1 + (rangeOffset a m : ℝ)) * (1 - wrapRatio a b m))

/-- The truncated geometric distribution of Malachite's `geometric_random_unsigned_range(a, b, m)`
on `a, a + 1, …, b − 1`. -/
noncomputable def geometricUnsignedRange (a b : ℕ) (m : ℝ≥0) : Measure ℕ :=
  ∑ j ∈ range (b - a), ENNReal.ofReal (truncProb a b m j) • Measure.dirac (a + j)

namespace GeometricUnsignedRange

variable {a b : ℕ} {m : ℝ≥0}

theorem rangeOffset_coe (h : (a : ℝ≥0) ≤ m) : (rangeOffset a m : ℝ) = m - a := by
  rw [rangeOffset, NNReal.coe_sub h, NNReal.coe_natCast]

theorem wrapRatio_nonneg : 0 ≤ wrapRatio a b m := pow_nonneg (ratio_nonneg _) _

theorem wrapRatio_le_one : wrapRatio a b m ≤ 1 :=
  pow_le_one₀ (ratio_nonneg _) (ratio_lt_one _).le

theorem wrapRatio_lt_one (h : a < b) : wrapRatio a b m < 1 :=
  pow_lt_one₀ (ratio_nonneg _) (ratio_lt_one _) (by omega)

theorem truncProb_nonneg (j : ℕ) : 0 ≤ truncProb a b m j :=
  div_nonneg (pow_nonneg (ratio_nonneg _) _)
    (mul_nonneg (one_add_pos _).le (sub_nonneg.mpr wrapRatio_le_one))

/-- `1 − ρ = 1/(1 + μ)`. -/
theorem one_sub_ratio (μ : ℝ≥0) : 1 - ratio μ = 1 / (1 + μ) := by
  have := one_add_pos μ
  rw [ratio]; field_simp; ring

/-- **The probabilities sum to `1`.** -/
theorem sum_truncProb (h : a < b) : ∑ j ∈ range (b - a), truncProb a b m j = 1 := by
  have h1 := one_add_pos (rangeOffset a m)
  have hQ := wrapRatio_lt_one (m := m) h
  have hρ := ratio_lt_one (rangeOffset a m)
  have hne : ratio (rangeOffset a m) - 1 ≠ 0 := by linarith
  have hD : (1 + (rangeOffset a m : ℝ)) * (1 - wrapRatio a b m) ≠ 0 := by
    have : 0 < 1 - wrapRatio a b m := by linarith
    positivity
  have e : (1 + (rangeOffset a m : ℝ)) * (1 - ratio (rangeOffset a m)) = 1 := by
    rw [one_sub_ratio]; field_simp
  simp only [truncProb]
  rw [← Finset.sum_div, geom_sum_eq hρ.ne, div_eq_one_iff_eq hD, div_eq_iff hne, wrapRatio]
  linear_combination (1 - ratio (rangeOffset a m) ^ (b - a)) * e

/-- Integrals are the finite sums `∑_{j<L} P(a + j) f(a + j)`. -/
theorem integral_eq (f : ℕ → ℝ) :
    ∫ n, f n ∂(geometricUnsignedRange a b m)
      = ∑ j ∈ range (b - a), truncProb a b m j * f (a + j) := by
  unfold geometricUnsignedRange
  rw [integral_finsetSum_measure (fun j _ => (integrable_dirac (by simp)).smul_measure
    ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (truncProb_nonneg j),
    smul_eq_mul]

instance (x : ℝ) (y : ℕ) : IsFiniteMeasure (ENNReal.ofReal x • Measure.dirac y) :=
  ⟨by simp [ENNReal.ofReal_lt_top]⟩

instance : IsFiniteMeasure (geometricUnsignedRange a b m) := by
  unfold geometricUnsignedRange; infer_instance

theorem isProbabilityMeasure (h : a < b) : IsProbabilityMeasure (geometricUnsignedRange a b m) := by
  constructor
  rw [← ofReal_measureReal, ← integral_indicator_one MeasurableSet.univ, integral_eq]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [sum_truncProb h, ENNReal.ofReal_one]

/-- **The point probabilities** `P(a + j) = ρ^j/((1 + μ)(1 − Q))` for `j < L`, `0` elsewhere. -/
theorem measureReal_singleton (n : ℕ) :
    (geometricUnsignedRange a b m).real {n}
      = if a ≤ n ∧ n < b then truncProb a b m (n - a) else 0 := by
  rw [← integral_indicator_one (measurableSet_singleton n), integral_eq]
  have : ∀ j ∈ range (b - a), truncProb a b m j * ({n} : Set ℕ).indicator 1 (a + j)
      = if j = n - a ∧ a ≤ n then truncProb a b m j else 0 := by
    intro j _
    by_cases hj : a + j = n
    · rw [Set.indicator_of_mem (by simp [hj]), Pi.one_apply, mul_one, ite_eq_left (by omega)]
    · rw [Set.indicator_of_notMem (by simpa using hj), mul_zero, ite_eq_right (by omega)]
  rw [Finset.sum_congr rfl this]
  by_cases hn : a ≤ n
  · simp only [hn, and_true, true_and]
    rw [Finset.sum_ite_eq']
    have hmem : n - a ∈ range (b - a) ↔ n < b := by rw [mem_range]; omega
    by_cases hb : n < b
    · rw [ite_eq_left (hmem.mpr hb), ite_eq_left hb]
    · rw [ite_eq_right (mt hmem.mp hb), ite_eq_right hb]
  · simp [hn]

theorem truncProb_lt_zero_iff (h : a < b) (j : ℕ) :
    truncProb a b m j < truncProb a b m 0 ↔ j ≠ 0 := by
  have h1 := one_add_pos (rangeOffset a m)
  have hQ := wrapRatio_lt_one (m := m) h
  have hD : 0 < (1 + (rangeOffset a m : ℝ)) * (1 - wrapRatio a b m) := by
    have : 0 < 1 - wrapRatio a b m := by linarith
    positivity
  simp only [truncProb, pow_zero]
  rw [div_lt_div_iff_of_pos_right hD]
  constructor
  · rintro hlt rfl; simp at hlt
  · intro hj; exact pow_lt_one₀ (ratio_nonneg _) (ratio_lt_one _) hj

/-- **The only mode** is `a`. -/
theorem isMode_iff (h : a < b) (n : ℕ) : IsMode (geometricUnsignedRange a b m) n ↔ n = a := by
  have key : ∀ y, (geometricUnsignedRange a b m).real {y}
      ≤ (geometricUnsignedRange a b m).real {a} := by
    intro y
    rw [measureReal_singleton y, measureReal_singleton a,
      ite_eq_left (show a ≤ a ∧ a < b from ⟨le_rfl, h⟩), Nat.sub_self]
    split_ifs
    · by_cases hy : y - a = 0
      · rw [hy]
      · exact ((truncProb_lt_zero_iff h _).mpr hy).le
    · exact truncProb_nonneg 0
  simp only [IsMode]
  constructor
  · intro hn
    by_contra hne
    have := hn a
    rw [← ofReal_measureReal, ← ofReal_measureReal, ENNReal.ofReal_le_ofReal_iff measureReal_nonneg,
      measureReal_singleton n, measureReal_singleton a,
      ite_eq_left (show a ≤ a ∧ a < b from ⟨le_rfl, h⟩), Nat.sub_self] at this
    split_ifs at this with hy
    · exact absurd this (not_le.mpr ((truncProb_lt_zero_iff h _).mpr (by omega)))
    · have h0 : 0 < truncProb a b m 0 := by
        have h1 := one_add_pos (rangeOffset a m)
        have hQ := wrapRatio_lt_one (m := m) h
        have : 0 < 1 - wrapRatio a b m := by linarith
        simp only [truncProb, pow_zero]; positivity
      linarith
  · rintro rfl y
    rw [← ofReal_measureReal, ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (key y)

/-! ### Moments -/

/-- The truncated power sums `S_k = ∑_{j<L} j^k ρ^j/(1 + μ)`. -/
noncomputable def powSum (a b : ℕ) (m : ℝ≥0) (k : ℕ) : ℝ :=
  ∑ j ∈ range (b - a), (j : ℝ) ^ k * (ratio (rangeOffset a m) ^ j / (1 + rangeOffset a m))

/-- `S_k = E[G^k] − Q ∑_{i ≤ k} C(k, i) L^(k − i) E[G^i]`, `G ∼ geometricZero μ`: the full sum
minus its tail from `L` on. -/
theorem powSum_eq (k : ℕ) :
    powSum a b m k = GeometricZero.moment (rangeOffset a m) k
      - wrapRatio a b m * ∑ i ∈ range (k + 1),
          (k.choose i : ℝ) * ((b - a : ℕ) : ℝ) ^ (k - i)
            * GeometricZero.moment (rangeOffset a m) i := by
  unfold powSum
  set μ := rangeOffset a m
  set L := b - a
  have hs := summable_pow μ k
  have e := hs.sum_add_tsum_nat_add L
  have htail : ∑' i : ℕ, ((i + L : ℕ) : ℝ) ^ k * (ratio μ ^ (i + L) / (1 + μ))
      = wrapRatio a b m * ∑ i ∈ range (k + 1),
          (k.choose i : ℝ) * (L : ℝ) ^ (k - i) * moment μ i := by
    unfold GeometricZero.moment
    rw [Finset.mul_sum]
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun i _ => ((summable_pow μ i).mul_left _).mul_left _]
    congr 1
    funext n
    push_cast
    rw [add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [wrapRatio, pow_add]
    ring
  have e' : GeometricZero.moment μ k
      = ∑ i ∈ range L, (i : ℝ) ^ k * (ratio μ ^ i / (1 + μ))
        + ∑' i : ℕ, ((i + L : ℕ) : ℝ) ^ k * (ratio μ ^ (i + L) / (1 + μ)) := by
    unfold GeometricZero.moment; exact e.symm
  rw [e', htail]
  ring

theorem moment_zero' : GeometricZero.moment (rangeOffset a m) 0 = 1 := GeometricZero.moment_zero

/-- Central sums: `E[(X − c)^p] = ∑_{i ≤ p} C(p, i) (a − c)^(p − i) S_i / (1 − Q)`. -/
theorem integral_sub_pow (c : ℝ) (p : ℕ) :
    ∫ n, (natVal n - c) ^ p ∂(geometricUnsignedRange a b m)
      = (∑ i ∈ range (p + 1), (p.choose i : ℝ) * ((a : ℝ) - c) ^ (p - i) * powSum a b m i)
        / (1 - wrapRatio a b m) := by
  rw [integral_eq, Finset.sum_div]
  have : ∀ j ∈ range (b - a), truncProb a b m j * (natVal (a + j) - c) ^ p
      = ∑ i ∈ range (p + 1), (p.choose i : ℝ) * ((a : ℝ) - c) ^ (p - i)
          * ((j : ℝ) ^ i * (ratio (rangeOffset a m) ^ j / (1 + rangeOffset a m)))
          / (1 - wrapRatio a b m) := by
    intro j _
    rw [natVal, show ((a + j : ℕ) : ℝ) - c = j + (a - c) by push_cast; ring, add_pow,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold truncProb
    rw [← div_div]
    ring
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_div, ← Finset.mul_sum, powSum]

/-- The closed forms of the first truncated power sums. -/
theorem powSum_zero : powSum a b m 0 = 1 - wrapRatio a b m := by
  rw [powSum_eq]; simp [GeometricZero.moment_zero]

theorem powSum_one :
    powSum a b m 1 = rangeOffset a m
      - wrapRatio a b m * ((b - a : ℕ) + (rangeOffset a m : ℝ)) := by
  rw [powSum_eq]
  simp [sum_range_succ, GeometricZero.moment_zero, GeometricZero.moment_one]

/-- **The mean** is `a + μ − Lν`. -/
theorem mean_eq (h : a < b) :
    ∫ n, natVal n ∂(geometricUnsignedRange a b m)
      = a + rangeOffset a m - (b - a : ℕ) * wrapMean a b m := by
  have hQ := wrapRatio_lt_one (m := m) h
  have hQ' : 1 - wrapRatio a b m ≠ 0 := by linarith
  have := integral_sub_pow (a := a) (b := b) (m := m) 0 1
  simp only [sub_zero, pow_one] at this
  rw [this]
  simp only [sum_range_succ, sum_range_zero, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.cast_one, one_mul, zero_add, Nat.sub_zero, pow_one, Nat.sub_self, pow_zero, mul_one,
    powSum_zero, powSum_one, wrapMean]
  field_simp
  ring

theorem powSum_two :
    powSum a b m 2 = rangeOffset a m * (1 + 2 * rangeOffset a m)
      - wrapRatio a b m * (((b - a : ℕ) : ℝ) ^ 2 + 2 * (b - a : ℕ) * (rangeOffset a m : ℝ)
        + rangeOffset a m * (1 + 2 * rangeOffset a m)) := by
  rw [powSum_eq]
  have hs : ∑ i ∈ range (2 + 1), ((Nat.choose 2 i : ℕ) : ℝ) * ((b - a : ℕ) : ℝ) ^ (2 - i)
      * GeometricZero.moment (rangeOffset a m) i
      = ((b - a : ℕ) : ℝ) ^ 2 + 2 * (b - a : ℕ) * GeometricZero.moment (rangeOffset a m) 1
        + GeometricZero.moment (rangeOffset a m) 2 := by
    simp only [sum_range_succ, sum_range_zero, GeometricZero.moment_zero]
    norm_num [Nat.choose]
  rw [hs, GeometricZero.moment_one, GeometricZero.moment_two]

theorem powSum_three :
    powSum a b m 3 = rangeOffset a m * (1 + 6 * rangeOffset a m + 6 * rangeOffset a m ^ 2)
      - wrapRatio a b m * (((b - a : ℕ) : ℝ) ^ 3 + 3 * ((b - a : ℕ) : ℝ) ^ 2 * rangeOffset a m
        + 3 * (b - a : ℕ) * (rangeOffset a m * (1 + 2 * rangeOffset a m))
        + rangeOffset a m * (1 + 6 * rangeOffset a m + 6 * rangeOffset a m ^ 2)) := by
  rw [powSum_eq]
  have hs : ∑ i ∈ range (3 + 1), ((Nat.choose 3 i : ℕ) : ℝ) * ((b - a : ℕ) : ℝ) ^ (3 - i)
      * GeometricZero.moment (rangeOffset a m) i
      = ((b - a : ℕ) : ℝ) ^ 3 + 3 * ((b - a : ℕ) : ℝ) ^ 2 * GeometricZero.moment (rangeOffset a m) 1
        + 3 * (b - a : ℕ) * GeometricZero.moment (rangeOffset a m) 2
        + GeometricZero.moment (rangeOffset a m) 3 := by
    simp only [sum_range_succ, sum_range_zero, GeometricZero.moment_zero]
    norm_num [Nat.choose]
  rw [hs, GeometricZero.moment_one, GeometricZero.moment_two, GeometricZero.moment_three]

theorem powSum_four :
    powSum a b m 4 = rangeOffset a m * (1 + 14 * rangeOffset a m + 36 * rangeOffset a m ^ 2
        + 24 * rangeOffset a m ^ 3)
      - wrapRatio a b m * (((b - a : ℕ) : ℝ) ^ 4 + 4 * ((b - a : ℕ) : ℝ) ^ 3 * rangeOffset a m
        + 6 * ((b - a : ℕ) : ℝ) ^ 2 * (rangeOffset a m * (1 + 2 * rangeOffset a m))
        + 4 * (b - a : ℕ) * (rangeOffset a m * (1 + 6 * rangeOffset a m
          + 6 * rangeOffset a m ^ 2))
        + rangeOffset a m * (1 + 14 * rangeOffset a m + 36 * rangeOffset a m ^ 2
          + 24 * rangeOffset a m ^ 3)) := by
  rw [powSum_eq]
  have hs : ∑ i ∈ range (4 + 1), ((Nat.choose 4 i : ℕ) : ℝ) * ((b - a : ℕ) : ℝ) ^ (4 - i)
      * GeometricZero.moment (rangeOffset a m) i
      = ((b - a : ℕ) : ℝ) ^ 4 + 4 * ((b - a : ℕ) : ℝ) ^ 3 * GeometricZero.moment (rangeOffset a m) 1
        + 6 * ((b - a : ℕ) : ℝ) ^ 2 * GeometricZero.moment (rangeOffset a m) 2
        + 4 * (b - a : ℕ) * GeometricZero.moment (rangeOffset a m) 3
        + GeometricZero.moment (rangeOffset a m) 4 := by
    simp only [sum_range_succ, sum_range_zero, GeometricZero.moment_zero]
    norm_num [Nat.choose]
  rw [hs, GeometricZero.moment_one, GeometricZero.moment_two, GeometricZero.moment_three,
    GeometricZero.moment_four]

/-- The central moments as truncated power sums. -/
theorem centralMoment_eq (h : a < b) (p : ℕ) :
    centralMoment natVal p (geometricUnsignedRange a b m)
      = (∑ i ∈ range (p + 1), (p.choose i : ℝ)
          * (-((rangeOffset a m : ℝ) - (b - a : ℕ) * wrapMean a b m)) ^ (p - i) * powSum a b m i)
        / (1 - wrapRatio a b m) := by
  unfold centralMoment
  simp only [Pi.pow_apply, Pi.sub_apply]
  rw [mean_eq h, integral_sub_pow,
    show (a : ℝ) - (a + rangeOffset a m - (b - a : ℕ) * wrapMean a b m)
    = -((rangeOffset a m : ℝ) - (b - a : ℕ) * wrapMean a b m) by ring]

/-- **The variance** is `μ(1 + μ) − L²ν(1 + ν)`. -/
theorem variance_eq (h : a < b) :
    variance natVal (geometricUnsignedRange a b m)
      = rangeOffset a m * (1 + rangeOffset a m)
        - ((b - a : ℕ) : ℝ) ^ 2 * wrapMean a b m * (1 + wrapMean a b m) := by
  have hQ := wrapRatio_lt_one (m := m) h
  rw [← centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable,
    centralMoment_eq h]
  simp only [sum_range_succ, sum_range_zero]
  norm_num [Nat.choose]
  rw [powSum_zero, powSum_one, powSum_two, wrapMean]
  generalize wrapRatio a b m = Q at *
  generalize (rangeOffset a m : ℝ) = μ
  generalize ((b - a : ℕ) : ℝ) = L
  have : 1 - Q ≠ 0 := by linarith
  field_simp
  ring

/-- **The standard deviation** is `√(μ(1 + μ) − L²ν(1 + ν))`. -/
theorem stdDev_eq (h : a < b) :
    stdDev natVal (geometricUnsignedRange a b m)
      = Real.sqrt (rangeOffset a m * (1 + rangeOffset a m)
        - ((b - a : ℕ) : ℝ) ^ 2 * wrapMean a b m * (1 + wrapMean a b m)) := by
  rw [stdDev, variance_eq h]

/-- The third central moment (the third cumulant) is
`μ(1 + μ)(1 + 2μ) − L³ν(1 + ν)(1 + 2ν)`. -/
theorem centralMoment_three_eq (h : a < b) :
    centralMoment natVal 3 (geometricUnsignedRange a b m)
      = rangeOffset a m * (1 + rangeOffset a m) * (1 + 2 * rangeOffset a m)
        - ((b - a : ℕ) : ℝ) ^ 3 * wrapMean a b m * (1 + wrapMean a b m)
          * (1 + 2 * wrapMean a b m) := by
  have hQ := wrapRatio_lt_one (m := m) h
  rw [centralMoment_eq h]
  simp only [sum_range_succ, sum_range_zero]
  norm_num [Nat.choose]
  rw [powSum_zero, powSum_one, powSum_two, powSum_three, wrapMean]
  generalize wrapRatio a b m = Q at *
  generalize (rangeOffset a m : ℝ) = μ
  generalize ((b - a : ℕ) : ℝ) = L
  have : 1 - Q ≠ 0 := by linarith
  field_simp
  ring

/-- The fourth central moment is `κ₄ + 3σ⁴`, with the fourth cumulant
`κ₄ = μ(1 + μ)(1 + 6μ + 6μ²) − L⁴ν(1 + ν)(1 + 6ν + 6ν²)`. -/
theorem centralMoment_four_eq (h : a < b) :
    centralMoment natVal 4 (geometricUnsignedRange a b m)
      = rangeOffset a m * (1 + rangeOffset a m)
          * (1 + 6 * rangeOffset a m + 6 * rangeOffset a m ^ 2)
        - ((b - a : ℕ) : ℝ) ^ 4 * wrapMean a b m * (1 + wrapMean a b m)
          * (1 + 6 * wrapMean a b m + 6 * wrapMean a b m ^ 2)
        + 3 * variance natVal (geometricUnsignedRange a b m) ^ 2 := by
  have hQ := wrapRatio_lt_one (m := m) h
  rw [variance_eq h, centralMoment_eq h]
  simp only [sum_range_succ, sum_range_zero]
  norm_num [Nat.choose]
  rw [powSum_zero, powSum_one, powSum_two, powSum_three, powSum_four, wrapMean]
  generalize wrapRatio a b m = Q at *
  generalize (rangeOffset a m : ℝ) = μ
  generalize ((b - a : ℕ) : ℝ) = L
  have : 1 - Q ≠ 0 := by linarith
  field_simp
  ring

/-- **The skewness** is the third cumulant over `σ³`. -/
theorem skewness_eq (h : a < b) :
    skewness natVal (geometricUnsignedRange a b m)
      = (rangeOffset a m * (1 + rangeOffset a m) * (1 + 2 * rangeOffset a m)
          - ((b - a : ℕ) : ℝ) ^ 3 * wrapMean a b m * (1 + wrapMean a b m)
            * (1 + 2 * wrapMean a b m))
        / Real.sqrt (rangeOffset a m * (1 + rangeOffset a m)
          - ((b - a : ℕ) : ℝ) ^ 2 * wrapMean a b m * (1 + wrapMean a b m)) ^ 3 := by
  rw [skewness, centralMoment_three_eq h, stdDev_eq h]

/-- **The excess kurtosis** is the fourth cumulant over `σ⁴`, when the variance is nonzero. -/
theorem excessKurtosis_eq (h : a < b) (hv : variance natVal (geometricUnsignedRange a b m) ≠ 0) :
    excessKurtosis natVal (geometricUnsignedRange a b m)
      = (rangeOffset a m * (1 + rangeOffset a m)
            * (1 + 6 * rangeOffset a m + 6 * rangeOffset a m ^ 2)
          - ((b - a : ℕ) : ℝ) ^ 4 * wrapMean a b m * (1 + wrapMean a b m)
            * (1 + 6 * wrapMean a b m + 6 * wrapMean a b m ^ 2))
        / variance natVal (geometricUnsignedRange a b m) ^ 2 := by
  have hσ : stdDev natVal (geometricUnsignedRange a b m) ^ 4
      = variance natVal (geometricUnsignedRange a b m) ^ 2 := by
    rw [stdDev, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (variance_nonneg _ _)]
  rw [excessKurtosis, hσ, centralMoment_four_eq h]
  field_simp
  ring

/-! ### Distribution function and medians -/

/-- `P(X < a + k) = (1 − ρ^min(k, L))/(1 − Q)`. -/
theorem measureReal_lt (h : a < b) (k : ℕ) :
    (geometricUnsignedRange a b m).real {n | n < a + k}
      = (1 - ratio (rangeOffset a m) ^ min k (b - a)) / (1 - wrapRatio a b m) := by
  have h1 := one_add_pos (rangeOffset a m)
  have hQ := wrapRatio_lt_one (m := m) h
  have hρ := ratio_lt_one (rangeOffset a m)
  rw [← integral_indicator_one MeasurableSet.of_discrete, integral_eq]
  have hc : ∀ j ∈ range (b - a), truncProb a b m j * ({n | n < a + k} : Set ℕ).indicator 1 (a + j)
      = if j < k then truncProb a b m j else 0 := by
    intro j _
    by_cases hj : j < k
    · rw [Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq]; omega), Pi.one_apply, mul_one,
        ite_eq_left hj]
    · rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq]; omega), mul_zero,
        ite_eq_right hj]
  rw [Finset.sum_congr rfl hc, ← Finset.sum_filter,
    show (range (b - a)).filter (· < k) = range (min k (b - a)) by ext j; simp; omega]
  have e : (1 + (rangeOffset a m : ℝ)) * (1 - ratio (rangeOffset a m)) = 1 := by
    rw [one_sub_ratio]; field_simp
  have hne : ratio (rangeOffset a m) - 1 ≠ 0 := by linarith
  have hQ' : 1 - wrapRatio a b m ≠ 0 := by linarith
  simp only [truncProb]
  rw [← Finset.sum_div, geom_sum_eq hρ.ne, div_div, div_eq_div_iff (by positivity) hQ']
  linear_combination (1 - ratio (rangeOffset a m) ^ min k (b - a)) * (1 - wrapRatio a b m) * e

/-- `P(X ≥ a + k) = (ρ^min(k, L) − Q)/(1 − Q)`. -/
theorem measureReal_ge (h : a < b) (k : ℕ) :
    (geometricUnsignedRange a b m).real {n | a + k ≤ n}
      = (ratio (rangeOffset a m) ^ min k (b - a) - wrapRatio a b m) / (1 - wrapRatio a b m) := by
  have hQ := wrapRatio_lt_one (m := m) h
  have hQ' : 1 - wrapRatio a b m ≠ 0 := by linarith
  have hlt := measureReal_lt (m := m) h k
  rw [← integral_indicator_one MeasurableSet.of_discrete, integral_eq] at hlt ⊢
  have hsum : ∑ j ∈ range (b - a), truncProb a b m j * ({n | a + k ≤ n} : Set ℕ).indicator 1 (a + j)
      = ∑ j ∈ range (b - a), truncProb a b m j
        - ∑ j ∈ range (b - a),
            truncProb a b m j * ({n | n < a + k} : Set ℕ).indicator 1 (a + j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j < k
    · rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq]; omega),
        Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq]; omega)]
      simp
    · rw [Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq]; omega),
        Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq]; omega)]
      simp
  rw [hsum, sum_truncProb h, hlt]
  field_simp
  ring

theorem two_inv_le_iff (s : Set ℕ) :
    (2⁻¹ : ℝ≥0∞) ≤ geometricUnsignedRange a b m s
      ↔ 1 / 2 ≤ (geometricUnsignedRange a b m).real s := by
  rw [← ofReal_measureReal, show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp,
    ENNReal.ofReal_le_ofReal_iff measureReal_nonneg]

theorem ratio_pow_le_iff {μ : ℝ≥0} (hμ : 0 < μ) {c : ℝ} (hc : 0 < c) (K : ℕ) :
    ratio μ ^ K ≤ c ↔ Real.log c⁻¹ / Real.log (1 + (μ : ℝ)⁻¹) ≤ K := by
  have hB : (0 : ℝ) < 1 + (μ : ℝ)⁻¹ := by
    have : (0 : ℝ) < (μ : ℝ)⁻¹ := inv_pos.mpr hμ; linarith
  rw [ratio_pow_eq hμ, inv_le_comm₀ (pow_pos hB K) hc,
    ← Real.log_le_log_iff (inv_pos.mpr hc) (pow_pos hB K), Real.log_pow,
    div_le_iff₀ (log_pos' hμ)]

theorem le_ratio_pow_iff {μ : ℝ≥0} (hμ : 0 < μ) {c : ℝ} (hc : 0 < c) (K : ℕ) :
    c ≤ ratio μ ^ K ↔ (K : ℝ) ≤ Real.log c⁻¹ / Real.log (1 + (μ : ℝ)⁻¹) := by
  have hB : (0 : ℝ) < 1 + (μ : ℝ)⁻¹ := by
    have : (0 : ℝ) < (μ : ℝ)⁻¹ := inv_pos.mpr hμ; linarith
  rw [ratio_pow_eq hμ, le_inv_comm₀ hc (pow_pos hB K),
    ← Real.log_le_log_iff (pow_pos hB K) (inv_pos.mpr hc), Real.log_pow,
    le_div_iff₀ (log_pos' hμ)]

/-- The median threshold `t = log(2/(1 + Q))/log(1 + 1/μ)`. -/
noncomputable def medianThreshold (a b : ℕ) (m : ℝ≥0) : ℝ :=
  Real.log ((1 + wrapRatio a b m) / 2)⁻¹ / Real.log (1 + (rangeOffset a m : ℝ)⁻¹)

/-- **The medians** for `a < m` are exactly the reals in `[a + ⌈t⌉ − 1, a + ⌊t⌋]` with
`t = log(2/(1 + Q))/log(1 + 1/μ)`: the single point `a + ⌊t⌋` unless `t` is an integer. -/
theorem isMedian_iff (h : a < b) (hm : (a : ℝ≥0) < m) (t : ℝ) :
    IsMedian natVal (geometricUnsignedRange a b m) t ↔
      (a : ℝ) + ⌈medianThreshold a b m⌉₊ - 1 ≤ t ∧ t ≤ (a : ℝ) + ⌊medianThreshold a b m⌋₊ := by
  have hμ : 0 < rangeOffset a m := tsub_pos_of_lt hm
  have hQ := wrapRatio_lt_one (m := m) h
  have hQ0 := wrapRatio_nonneg (a := a) (b := b) (m := m)
  have hQ' : 0 < 1 - wrapRatio a b m := by linarith
  set c := (1 + wrapRatio a b m) / 2 with hcdef
  have hc0 : 0 < c := by rw [hcdef]; linarith
  have hcQ : wrapRatio a b m < c := by rw [hcdef]; linarith
  have hth : 0 < medianThreshold a b m := by
    unfold medianThreshold
    refine div_pos (Real.log_pos ?_) (log_pos' hμ)
    rw [← hcdef]
    exact one_lt_inv₀ hc0 |>.mpr (by rw [hcdef]; linarith)
  have hceil : 1 ≤ ⌈medianThreshold a b m⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hth).ne'
  have hle_iff : ∀ K : ℕ, ratio (rangeOffset a m) ^ min K (b - a) ≤ c
      ↔ ⌈medianThreshold a b m⌉₊ ≤ K := by
    intro K
    rw [Nat.ceil_le, medianThreshold, ← hcdef, ← ratio_pow_le_iff hμ hc0]
    constructor
    · intro hK
      rcases le_total K (b - a) with hKL | hKL
      · rwa [min_eq_left hKL] at hK
      · exact (pow_le_pow_of_le_one (ratio_nonneg _) (ratio_lt_one _).le hKL).trans
          (by rw [wrapRatio] at hcQ; exact hcQ.le)
    · intro hK
      rcases le_total K (b - a) with hKL | hKL
      · rwa [min_eq_left hKL]
      · rw [min_eq_right hKL]; exact hcQ.le
  have hge_iff : ∀ K : ℕ, c ≤ ratio (rangeOffset a m) ^ min K (b - a)
      ↔ K ≤ ⌊medianThreshold a b m⌋₊ := by
    intro K
    rw [Nat.le_floor_iff hth.le, medianThreshold, ← hcdef, ← le_ratio_pow_iff hμ hc0]
    constructor
    · intro hK
      rcases le_total K (b - a) with hKL | hKL
      · rwa [min_eq_left hKL] at hK
      · rw [min_eq_right hKL] at hK; rw [wrapRatio] at hcQ; linarith
    · intro hK
      have hKL : K < b - a := by
        by_contra hKL; push Not at hKL
        have := (pow_le_pow_of_le_one (ratio_nonneg _) (ratio_lt_one _).le hKL).trans_lt
          (by rw [wrapRatio] at hcQ; exact hcQ)
        linarith
      rwa [min_eq_left hKL.le]
  rw [IsMedian, two_inv_le_iff, two_inv_le_iff]
  have hA : 1 / 2 ≤ (geometricUnsignedRange a b m).real {n | natVal n ≤ t}
      ↔ (a : ℝ) + ⌈medianThreshold a b m⌉₊ - 1 ≤ t := by
    rcases lt_or_ge t a with hta | hta
    · have hsub : (geometricUnsignedRange a b m).real {n | natVal n ≤ t}
          ≤ (geometricUnsignedRange a b m).real {n | n < a + 0} :=
        measureReal_mono fun n hn => by
          simp only [Set.mem_ofPred_eq, natVal] at hn ⊢
          have : (n : ℝ) < a := hn.trans_lt hta
          exact_mod_cast this
      rw [measureReal_lt h, Nat.zero_min, pow_zero, sub_self, zero_div] at hsub
      constructor
      · intro h1; linarith
      · intro h1
        have : (1 : ℝ) ≤ ⌈medianThreshold a b m⌉₊ := by exact_mod_cast hceil
        linarith
    · have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg a) hta
      have haf : a ≤ ⌊t⌋₊ := Nat.le_floor hta
      rw [show {n | natVal n ≤ t} = {n | n < a + (⌊t⌋₊ + 1 - a)} by
          ext n; simp only [Set.mem_ofPred_eq, natVal]
          rw [← Nat.le_floor_iff ht0]; omega,
        measureReal_lt h, le_div_iff₀ hQ',
        show 1 / 2 * (1 - wrapRatio a b m)
            ≤ 1 - ratio (rangeOffset a m) ^ min (⌊t⌋₊ + 1 - a) (b - a)
          ↔ ratio (rangeOffset a m) ^ min (⌊t⌋₊ + 1 - a) (b - a) ≤ c by
          rw [hcdef]; constructor <;> intro <;> linarith,
        hle_iff]
      constructor
      · intro hK
        have : a + ⌈medianThreshold a b m⌉₊ - 1 ≤ ⌊t⌋₊ := by omega
        have h3 := (Nat.le_floor_iff ht0).mp this
        push_cast [Nat.cast_sub (by omega : 1 ≤ a + ⌈medianThreshold a b m⌉₊)] at h3
        linarith
      · intro hK
        have : a + ⌈medianThreshold a b m⌉₊ - 1 ≤ ⌊t⌋₊ := by
          apply Nat.le_floor
          push_cast [Nat.cast_sub (by omega : 1 ≤ a + ⌈medianThreshold a b m⌉₊)]
          linarith
        omega
  have hB : 1 / 2 ≤ (geometricUnsignedRange a b m).real {n | t ≤ natVal n}
      ↔ t ≤ (a : ℝ) + ⌊medianThreshold a b m⌋₊ := by
    rcases le_or_gt ⌈t⌉₊ a with hta | hta
    · have hsup : (geometricUnsignedRange a b m).real {n | a + 0 ≤ n}
          ≤ (geometricUnsignedRange a b m).real {n | t ≤ natVal n} :=
        measureReal_mono fun n hn => by
          simp only [Set.mem_ofPred_eq, natVal, add_zero] at hn ⊢
          exact (Nat.le_ceil t).trans (by exact_mod_cast hta.trans hn)
      rw [measureReal_ge h, Nat.zero_min, pow_zero, div_self hQ'.ne'] at hsup
      have : t ≤ a := (Nat.le_ceil t).trans (by exact_mod_cast hta)
      constructor
      · intro _; have : (0 : ℝ) ≤ ⌊medianThreshold a b m⌋₊ := Nat.cast_nonneg _; linarith
      · intro _; linarith
    · rw [show {n | t ≤ natVal n} = {n | a + (⌈t⌉₊ - a) ≤ n} by
          ext n; simp only [Set.mem_ofPred_eq, natVal]
          rw [← Nat.ceil_le]; omega,
        measureReal_ge h, le_div_iff₀ hQ',
        show 1 / 2 * (1 - wrapRatio a b m)
            ≤ ratio (rangeOffset a m) ^ min (⌈t⌉₊ - a) (b - a) - wrapRatio a b m
          ↔ c ≤ ratio (rangeOffset a m) ^ min (⌈t⌉₊ - a) (b - a) by
          rw [hcdef]; constructor <;> intro <;> linarith,
        hge_iff]
      constructor
      · intro hK
        have : ⌈t⌉₊ ≤ a + ⌊medianThreshold a b m⌋₊ := by omega
        have := (Nat.ceil_le).mp this
        push_cast at this
        exact this
      · intro hK
        have : ⌈t⌉₊ ≤ a + ⌊medianThreshold a b m⌋₊ := Nat.ceil_le.mpr (by push_cast; exact hK)
        omega
  rw [hA, hB]

end GeometricUnsignedRange

end Azurite.Probability
