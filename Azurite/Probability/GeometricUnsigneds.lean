/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.GeometricUnsignedRange

@[expose] public section

/-!
# Truncated geometric distributions on `W`-bit unsigned integers

Two special cases of `geometricUnsignedRange`:

* `geometricUnsigneds W m = geometricUnsignedRange 0 (2^W) m`, the distribution of Malachite's
  `geometric_random_unsigneds` on a type of width `W` (unadjusted mean `m > 0`);
* `geometricPositiveUnsigneds W m = geometricUnsignedRange 1 (2^W) m`, the distribution of
  `geometric_random_positive_unsigneds` (`m > 1`, `W ≥ 1`).

For `geometricUnsigneds W m`, with `ρ = m/(1 + m)`, `Q = ρ^(2^W)` and `ν = Q/(1 − Q)`:

* `P(n) = ρ^n/((1 + m)(1 − Q))` for `n < 2^W` (`measureReal_singleton`); the only mode is `0`;
* the mean is `m − 2^W ν`, the variance `m(1 + m) − 4^W ν(1 + ν)`, the third central moment
  `m(1 + m)(1 + 2m) − 8^W ν(1 + ν)(1 + 2ν)`, and the fourth cumulant
  `m(1 + m)(1 + 6m + 6m²) − 16^W ν(1 + ν)(1 + 6ν + 6ν²)`.

For `geometricPositiveUnsigneds W m`, with `ρ = 1 − 1/m`, `L = 2^W − 1`, `Q = ρ^L` and
`ν = Q/(1 − Q)`:

* `P(n) = ρ^(n − 1)/(m(1 − Q))` for `1 ≤ n < 2^W`; the only mode is `1`;
* the mean is `m − Lν`, the variance `m(m − 1) − L²ν(1 + ν)`, the third central moment
  `m(m − 1)(2m − 1) − L³ν(1 + ν)(1 + 2ν)`, and the fourth cumulant
  `m(m − 1)(6m² − 6m + 1) − L⁴ν(1 + ν)(1 + 6ν + 6ν²)`.

The medians, skewness and excess kurtosis are those of `geometricUnsignedRange` (`isMedian_iff`,
`skewness_eq`, `excessKurtosis_eq` below).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Azurite.Probability

open GeometricZero GeometricUnsignedRange

/-- Malachite's `geometric_random_unsigneds` on a type of width `W`: `0, 1, …, 2^W − 1`. -/
noncomputable def geometricUnsigneds (W : ℕ) (m : ℝ≥0) : Measure ℕ :=
  geometricUnsignedRange 0 (2 ^ W) m

/-- Malachite's `geometric_random_positive_unsigneds` on a type of width `W`:
`1, 2, …, 2^W − 1`. -/
noncomputable def geometricPositiveUnsigneds (W : ℕ) (m : ℝ≥0) : Measure ℕ :=
  geometricUnsignedRange 1 (2 ^ W) m

namespace GeometricUnsigneds

variable {W : ℕ} {m : ℝ≥0}

theorem lt : 0 < 2 ^ W := Nat.two_pow_pos W

theorem rangeOffset_eq : (rangeOffset 0 m : ℝ) = m := by
  rw [rangeOffset_coe (by simp)]; simp

theorem rangeOffset_eq' : rangeOffset 0 m = m := by simp [rangeOffset]

theorem length_eq : ((2 ^ W - 0 : ℕ) : ℝ) = 2 ^ W := by simp

/-- `Q = ρ^(2^W)` with `ρ = m/(1 + m)`. -/
theorem wrapRatio_eq : wrapRatio 0 (2 ^ W) m = ratio m ^ 2 ^ W := by
  rw [wrapRatio, rangeOffset_eq', Nat.sub_zero]

instance : IsProbabilityMeasure (geometricUnsigneds W m) := isProbabilityMeasure lt

/-- **The point probabilities** `ρ^n/((1 + m)(1 − Q))` for `n < 2^W`. -/
theorem measureReal_singleton (n : ℕ) :
    (geometricUnsigneds W m).real {n}
      = if n < 2 ^ W then ratio m ^ n / ((1 + (m : ℝ)) * (1 - wrapRatio 0 (2 ^ W) m)) else 0 := by
  rw [geometricUnsigneds, GeometricUnsignedRange.measureReal_singleton]
  simp [truncProb, rangeOffset_eq']

/-- **The only mode** is `0`. -/
theorem isMode_iff (n : ℕ) : IsMode (geometricUnsigneds W m) n ↔ n = 0 :=
  GeometricUnsignedRange.isMode_iff lt n

/-- **The medians** for `m > 0` are exactly the reals in `[⌈t⌉ − 1, ⌊t⌋]`,
`t = log(2/(1 + Q))/log(1 + 1/m)` (`medianThreshold`). -/
theorem isMedian_iff (hm : 0 < m) (t : ℝ) :
    IsMedian natVal (geometricUnsigneds W m) t ↔
      (⌈medianThreshold 0 (2 ^ W) m⌉₊ : ℝ) - 1 ≤ t ∧ t ≤ ⌊medianThreshold 0 (2 ^ W) m⌋₊ := by
  rw [geometricUnsigneds, GeometricUnsignedRange.isMedian_iff lt (by simpa using hm)]
  simp

/-- **The mean** is `m − 2^W ν`. -/
theorem mean_eq :
    ∫ n, natVal n ∂(geometricUnsigneds W m) = m - 2 ^ W * wrapMean 0 (2 ^ W) m := by
  rw [geometricUnsigneds, GeometricUnsignedRange.mean_eq lt, rangeOffset_eq, length_eq]
  simp

/-- **The variance** is `m(1 + m) − 4^W ν(1 + ν)`. -/
theorem variance_eq :
    variance natVal (geometricUnsigneds W m)
      = m * (1 + m) - 4 ^ W * wrapMean 0 (2 ^ W) m * (1 + wrapMean 0 (2 ^ W) m) := by
  rw [geometricUnsigneds, GeometricUnsignedRange.variance_eq lt, rangeOffset_eq, length_eq,
    ← pow_mul, mul_comm W 2, pow_mul]
  norm_num

/-- The third central moment is `m(1 + m)(1 + 2m) − 8^W ν(1 + ν)(1 + 2ν)`. -/
theorem centralMoment_three_eq :
    centralMoment natVal 3 (geometricUnsigneds W m)
      = m * (1 + m) * (1 + 2 * m)
        - 8 ^ W * wrapMean 0 (2 ^ W) m * (1 + wrapMean 0 (2 ^ W) m)
          * (1 + 2 * wrapMean 0 (2 ^ W) m) := by
  rw [geometricUnsigneds, GeometricUnsignedRange.centralMoment_three_eq lt, rangeOffset_eq,
    length_eq, ← pow_mul, mul_comm W 3, pow_mul]
  norm_num

/-- The fourth central moment is `κ₄ + 3σ⁴` with
`κ₄ = m(1 + m)(1 + 6m + 6m²) − 16^W ν(1 + ν)(1 + 6ν + 6ν²)`. -/
theorem centralMoment_four_eq :
    centralMoment natVal 4 (geometricUnsigneds W m)
      = m * (1 + m) * (1 + 6 * m + 6 * m ^ 2)
        - 16 ^ W * wrapMean 0 (2 ^ W) m * (1 + wrapMean 0 (2 ^ W) m)
          * (1 + 6 * wrapMean 0 (2 ^ W) m + 6 * wrapMean 0 (2 ^ W) m ^ 2)
        + 3 * variance natVal (geometricUnsigneds W m) ^ 2 := by
  rw [geometricUnsigneds, GeometricUnsignedRange.centralMoment_four_eq lt, rangeOffset_eq,
    length_eq, ← pow_mul, mul_comm W 4, pow_mul]
  norm_num

/-- **The skewness** is the third central moment over `σ³`. -/
theorem skewness_eq :
    skewness natVal (geometricUnsigneds W m)
      = centralMoment natVal 3 (geometricUnsigneds W m)
        / Real.sqrt (variance natVal (geometricUnsigneds W m)) ^ 3 := rfl

/-- **The excess kurtosis** is the fourth cumulant over `σ⁴`, when the variance is nonzero. -/
theorem excessKurtosis_eq (hv : variance natVal (geometricUnsigneds W m) ≠ 0) :
    excessKurtosis natVal (geometricUnsigneds W m)
      = (m * (1 + m) * (1 + 6 * m + 6 * m ^ 2)
          - 16 ^ W * wrapMean 0 (2 ^ W) m * (1 + wrapMean 0 (2 ^ W) m)
            * (1 + 6 * wrapMean 0 (2 ^ W) m + 6 * wrapMean 0 (2 ^ W) m ^ 2))
        / variance natVal (geometricUnsigneds W m) ^ 2 := by
  have hσ : stdDev natVal (geometricUnsigneds W m) ^ 4
      = variance natVal (geometricUnsigneds W m) ^ 2 := by
    rw [stdDev, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (variance_nonneg _ _)]
  rw [excessKurtosis, hσ, centralMoment_four_eq]
  field_simp
  ring

end GeometricUnsigneds

namespace GeometricPositiveUnsigneds

variable {W : ℕ} {m : ℝ≥0}

theorem lt (hW : 1 ≤ W) : 1 < 2 ^ W := Nat.one_lt_two_pow (by omega)

theorem rangeOffset_eq (hm : 1 ≤ m) : (rangeOffset 1 m : ℝ) = m - 1 := by
  rw [rangeOffset_coe (by simpa using hm)]; simp

theorem length_eq : ((2 ^ W - 1 : ℕ) : ℝ) = 2 ^ W - 1 := by
  rw [Nat.cast_sub (Nat.one_le_two_pow)]; simp

theorem isProbabilityMeasure' (hW : 1 ≤ W) :
    IsProbabilityMeasure (geometricPositiveUnsigneds W m) :=
  isProbabilityMeasure (lt hW)

/-- **The point probabilities** `ρ^(n − 1)/(m(1 − Q))` for `1 ≤ n < 2^W`, `ρ = 1 − 1/m`. -/
theorem measureReal_singleton (hm : 1 ≤ m) (n : ℕ) :
    (geometricPositiveUnsigneds W m).real {n}
      = if 1 ≤ n ∧ n < 2 ^ W then
          ratio (m - 1) ^ (n - 1) / ((m : ℝ) * (1 - wrapRatio 1 (2 ^ W) m)) else 0 := by
  rw [geometricPositiveUnsigneds, GeometricUnsignedRange.measureReal_singleton]
  simp only [truncProb, rangeOffset_eq hm]
  congr 3
  · simp [rangeOffset]
  · ring

/-- **The only mode** is `1`. -/
theorem isMode_iff (hW : 1 ≤ W) (n : ℕ) : IsMode (geometricPositiveUnsigneds W m) n ↔ n = 1 :=
  GeometricUnsignedRange.isMode_iff (lt hW) n

/-- **The medians** for `m > 1` are exactly the reals in `[⌈t⌉, 1 + ⌊t⌋]`,
`t = log(2/(1 + Q))/log(1 + 1/(m − 1))` (`medianThreshold`). -/
theorem isMedian_iff (hW : 1 ≤ W) (hm : 1 < m) (t : ℝ) :
    IsMedian natVal (geometricPositiveUnsigneds W m) t ↔
      (⌈medianThreshold 1 (2 ^ W) m⌉₊ : ℝ) ≤ t ∧ t ≤ 1 + ⌊medianThreshold 1 (2 ^ W) m⌋₊ := by
  rw [geometricPositiveUnsigneds, GeometricUnsignedRange.isMedian_iff (lt hW) (by simpa using hm)]
  simp

/-- **The mean** is `m − (2^W − 1)ν`. -/
theorem mean_eq (hW : 1 ≤ W) (hm : 1 ≤ m) :
    ∫ n, natVal n ∂(geometricPositiveUnsigneds W m)
      = m - (2 ^ W - 1) * wrapMean 1 (2 ^ W) m := by
  rw [geometricPositiveUnsigneds, GeometricUnsignedRange.mean_eq (lt hW), rangeOffset_eq hm,
    length_eq]
  push_cast; ring

/-- **The variance** is `m(m − 1) − (2^W − 1)²ν(1 + ν)`. -/
theorem variance_eq (hW : 1 ≤ W) (hm : 1 ≤ m) :
    variance natVal (geometricPositiveUnsigneds W m)
      = m * (m - 1)
        - (2 ^ W - 1) ^ 2 * wrapMean 1 (2 ^ W) m * (1 + wrapMean 1 (2 ^ W) m) := by
  rw [geometricPositiveUnsigneds, GeometricUnsignedRange.variance_eq (lt hW), rangeOffset_eq hm,
    length_eq]
  ring

/-- The third central moment is `m(m − 1)(2m − 1) − (2^W − 1)³ν(1 + ν)(1 + 2ν)`. -/
theorem centralMoment_three_eq (hW : 1 ≤ W) (hm : 1 ≤ m) :
    centralMoment natVal 3 (geometricPositiveUnsigneds W m)
      = m * (m - 1) * (2 * m - 1)
        - (2 ^ W - 1) ^ 3 * wrapMean 1 (2 ^ W) m * (1 + wrapMean 1 (2 ^ W) m)
          * (1 + 2 * wrapMean 1 (2 ^ W) m) := by
  rw [geometricPositiveUnsigneds, GeometricUnsignedRange.centralMoment_three_eq (lt hW),
    rangeOffset_eq hm, length_eq]
  ring

/-- The fourth central moment is `κ₄ + 3σ⁴` with
`κ₄ = m(m − 1)(6m² − 6m + 1) − (2^W − 1)⁴ν(1 + ν)(1 + 6ν + 6ν²)`. -/
theorem centralMoment_four_eq (hW : 1 ≤ W) (hm : 1 ≤ m) :
    centralMoment natVal 4 (geometricPositiveUnsigneds W m)
      = m * (m - 1) * (6 * m ^ 2 - 6 * m + 1)
        - (2 ^ W - 1) ^ 4 * wrapMean 1 (2 ^ W) m * (1 + wrapMean 1 (2 ^ W) m)
          * (1 + 6 * wrapMean 1 (2 ^ W) m + 6 * wrapMean 1 (2 ^ W) m ^ 2)
        + 3 * variance natVal (geometricPositiveUnsigneds W m) ^ 2 := by
  rw [geometricPositiveUnsigneds, GeometricUnsignedRange.centralMoment_four_eq (lt hW),
    rangeOffset_eq hm, length_eq]
  ring

/-- **The skewness** is the third central moment over `σ³`. -/
theorem skewness_eq :
    skewness natVal (geometricPositiveUnsigneds W m)
      = centralMoment natVal 3 (geometricPositiveUnsigneds W m)
        / Real.sqrt (variance natVal (geometricPositiveUnsigneds W m)) ^ 3 := rfl

/-- **The excess kurtosis** is the fourth cumulant over `σ⁴`, when the variance is nonzero. -/
theorem excessKurtosis_eq (hW : 1 ≤ W) (hm : 1 ≤ m)
    (hv : variance natVal (geometricPositiveUnsigneds W m) ≠ 0) :
    excessKurtosis natVal (geometricPositiveUnsigneds W m)
      = (m * (m - 1) * (6 * m ^ 2 - 6 * m + 1)
          - (2 ^ W - 1) ^ 4 * wrapMean 1 (2 ^ W) m * (1 + wrapMean 1 (2 ^ W) m)
            * (1 + 6 * wrapMean 1 (2 ^ W) m + 6 * wrapMean 1 (2 ^ W) m ^ 2))
        / variance natVal (geometricPositiveUnsigneds W m) ^ 2 := by
  have hσ : stdDev natVal (geometricPositiveUnsigneds W m) ^ 4
      = variance natVal (geometricPositiveUnsigneds W m) ^ 2 := by
    rw [stdDev, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (variance_nonneg _ _)]
  rw [excessKurtosis, hσ, centralMoment_four_eq hW hm]
  field_simp
  ring

end GeometricPositiveUnsigneds

end Azurite.Probability
