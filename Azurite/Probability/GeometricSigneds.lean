/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.GeometricSignedRange

@[expose] public section

/-!
# The truncated double geometric distribution on `W`-bit signed integers

`geometricSigneds W m = geometricSignedRange (−2^(W−1)) (2^(W−1)) m` is the distribution of
Malachite's `geometric_random_signeds` on a signed type of width `W ≥ 2` (unadjusted mean `m`).
Write `K = 2^(W−1)`, `ρ = m/(1 + m)`, `Q = ρ^K` and `ν = Q/(1 − Q)` (`signedsWrapMean`). The
normalizer is `D = (1 + ρ)(1 − Q)`, so

  `P(n) = ρ^|n| / ((1 + 2m)(1 − Q))` for `−K ≤ n < K` (`measureReal_singleton`).

The range is symmetric except for the extra value `−K`, and the moments are those of the
untruncated `Y ∼ geometricSymm m` minus `ν` times a correction:

* odd raw moments: `E[X] = −Kν/(1 + 2m)` (`mean_eq`) and `E[X³] = −K³ν/(1 + 2m)`
  (`moment_three`), from `−K` alone;
* `E[X²] = 2m(1 + m) − ν(K² + 2K e₁)` (`moment_two`), with `e₁ = E|Y| = 2m(1 + m)/(1 + 2m)`;
* `E[X⁴] = E[Y⁴] − ν(K⁴ + 4K³e₁ + 6K²e₂ + 4K e₃)` (`moment_four`), with `e₂ = E[Y²] = 2m(1 + m)`,
  `e₃ = E|Y|³ = 2m(1 + m)(1 + 6m + 6m²)/(1 + 2m)` and
  `E[Y⁴] = 2m(1 + m)(1 + 14m + 36m² + 24m³)/(1 + 2m)`; in general
  `E[X^(2j)] = E[Y^(2j)] − ν E[(K + |Y|)^(2j) − |Y|^(2j)]`;
* the variance is `E[X²] − E[X]²` (`variance_eq`), and the third and fourth central moments
  follow from the raw moments (`centralMoment_three_eq`, `centralMoment_four_eq`);
* the only mode and the only median are `0` (`isMode_iff`, `isMedian_iff`).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Azurite.Probability

open GeometricZero GeometricUnsignedRange GeometricSignedRange

/-- Malachite's `geometric_random_signeds` on a signed type of width `W`. -/
noncomputable def geometricSigneds (W : ℕ) (m : ℝ≥0) : Measure ℤ :=
  geometricSignedRange (-2 ^ (W - 1)) (2 ^ (W - 1)) m

/-- `ν = Q/(1 − Q)` with `Q = ρ^(2^(W−1))`. -/
noncomputable def signedsWrapMean (W : ℕ) (m : ℝ≥0) : ℝ :=
  ratio m ^ 2 ^ (W - 1) / (1 - ratio m ^ 2 ^ (W - 1))

namespace GeometricSigneds

variable {W : ℕ} {m : ℝ≥0}

theorem two_le (hW : 2 ≤ W) : (2 : ℤ) ≤ 2 ^ (W - 1) :=
  calc (2 : ℤ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (W - 1) := pow_le_pow_right₀ (by norm_num) (by omega)

theorem ha (hW : 2 ≤ W) : -(2 : ℤ) ^ (W - 1) < 0 := by have := two_le hW; omega
theorem hb (hW : 2 ≤ W) : (1 : ℤ) < 2 ^ (W - 1) := by have := two_le hW; omega

theorem toNat_b : ((2 : ℤ) ^ (W - 1)).toNat = 2 ^ (W - 1) := by
  rw [show (2 : ℤ) ^ (W - 1) = ((2 ^ (W - 1) : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]

theorem toNat_a : (1 - -(2 : ℤ) ^ (W - 1)).toNat = 2 ^ (W - 1) + 1 := by
  rw [show 1 - -(2 : ℤ) ^ (W - 1) = ((2 ^ (W - 1) + 1 : ℕ) : ℤ) by push_cast; ring,
    Int.toNat_natCast]

theorem wrap (L : ℕ) : wrapRatio 0 L m = ratio m ^ L := by
  rw [wrapRatio, rangeOffset_zero, Nat.sub_zero]

theorem ratio_lt : ratio m ^ 2 ^ (W - 1) < 1 :=
  pow_lt_one₀ (ratio_nonneg m) (ratio_lt_one m) (by positivity)

/-- The normalizer is `D = (1 + ρ)(1 − Q)`. -/
theorem mixedDen_eq :
    mixedDen (-2 ^ (W - 1)) (2 ^ (W - 1)) m = (1 + ratio m) * (1 - ratio m ^ 2 ^ (W - 1)) := by
  have h1 := one_add_pos m
  have hp : (1 + (m : ℝ))⁻¹ = 1 - ratio m := by rw [one_sub_ratio]; simp
  rw [mixedDen, toNat_a, toNat_b, hp, pow_succ]
  ring

theorem isProbabilityMeasure (hW : 2 ≤ W) : IsProbabilityMeasure (geometricSigneds W m) :=
  isProbabilityMeasure_mixed (ha hW) (hb hW)

/-- **The point probabilities** `ρ^|n|/((1 + 2m)(1 − Q))` for `−2^(W−1) ≤ n < 2^(W−1)`. -/
theorem measureReal_singleton (hW : 2 ≤ W) (n : ℤ) :
    (geometricSigneds W m).real {n}
      = if -2 ^ (W - 1) ≤ n ∧ n < 2 ^ (W - 1) then
          ratio m ^ n.natAbs / ((1 + 2 * (m : ℝ)) * (1 - ratio m ^ 2 ^ (W - 1))) else 0 := by
  rw [geometricSigneds, measureReal_singleton_mixed (ha hW) (hb hW)]
  congr 1
  rw [mixedProb, mixedDen_eq]
  have h1 := one_add_pos m
  congr 1
  simp only [ratio]
  field_simp
  ring

/-- **The only mode** is `0`. -/
theorem isMode_iff (hW : 2 ≤ W) (x : ℤ) : IsMode (geometricSigneds W m) x ↔ x = 0 :=
  isMode_iff_mixed (ha hW) (hb hW) x

/-- The raw moments, with the powers of `ρ` and `K` named. -/
theorem mixedMoment_eq (k : ℕ) :
    mixedMoment (-2 ^ (W - 1)) (2 ^ (W - 1)) m k
      = (powSum 0 (2 ^ (W - 1)) m k
          + (-1) ^ k * (powSum 0 (2 ^ (W - 1) + 1) m k - 0 ^ k / (1 + (m : ℝ))))
        / ((1 + ratio m) * (1 - ratio m ^ 2 ^ (W - 1))) := by
  rw [mixedMoment, toNat_a, toNat_b, mixedDen_eq]

/-- **The mean** is `−Kν/(1 + 2m)`. -/
theorem mean_eq (hW : 2 ≤ W) :
    ∫ x, intVal x ∂(geometricSigneds W m)
      = -(2 : ℝ) ^ (W - 1) * signedsWrapMean W m / (1 + 2 * m) := by
  have h1 := one_add_pos m
  have hQ := ratio_lt (W := W) (m := m)
  rw [geometricSigneds, mean_mixed (ha hW) (hb hW), mixedMoment_eq, powSum_one, powSum_one,
    wrap, wrap, rangeOffset_zero, signedsWrapMean]
  simp only [Nat.sub_zero]
  push_cast
  rw [pow_succ (ratio m) (2 ^ (W - 1))]
  generalize ratio m ^ 2 ^ (W - 1) = Q at *
  generalize (2 : ℝ) ^ (W - 1) = K
  have hQ' : 1 - Q ≠ 0 := by linarith
  simp only [ratio]
  field_simp
  ring

/-- **The second raw moment** is `2m(1 + m) − ν(K² + 4Km(1 + m)/(1 + 2m))`. -/
theorem moment_two (hW : 2 ≤ W) :
    ∫ x, intVal x ^ 2 ∂(geometricSigneds W m)
      = 2 * m * (1 + m) - signedsWrapMean W m
          * (((2 : ℝ) ^ (W - 1)) ^ 2
            + 2 * (2 : ℝ) ^ (W - 1) * (2 * m * (1 + m) / (1 + 2 * m))) := by
  have h1 := one_add_pos m
  have h2 : (0 : ℝ) < 1 + 2 * m := by have := NNReal.coe_nonneg m; linarith
  have hQ := ratio_lt (W := W) (m := m)
  rw [geometricSigneds, integral_pow_mixed (ha hW) (hb hW), ← mixedMoment, mixedMoment_eq,
    powSum_two, powSum_two, wrap, wrap, rangeOffset_zero, signedsWrapMean]
  simp only [Nat.sub_zero]
  push_cast
  rw [pow_succ (ratio m) (2 ^ (W - 1))]
  generalize ratio m ^ 2 ^ (W - 1) = Q at *
  generalize (2 : ℝ) ^ (W - 1) = K
  have hQ' : 1 - Q ≠ 0 := by linarith
  simp only [ratio]
  field_simp
  ring

/-- **The third raw moment** is `−K³ν/(1 + 2m)`. -/
theorem moment_three (hW : 2 ≤ W) :
    ∫ x, intVal x ^ 3 ∂(geometricSigneds W m)
      = -((2 : ℝ) ^ (W - 1)) ^ 3 * signedsWrapMean W m / (1 + 2 * m) := by
  have h1 := one_add_pos m
  have h2 : (0 : ℝ) < 1 + 2 * m := by have := NNReal.coe_nonneg m; linarith
  have hQ := ratio_lt (W := W) (m := m)
  rw [geometricSigneds, integral_pow_mixed (ha hW) (hb hW), ← mixedMoment, mixedMoment_eq,
    powSum_three, powSum_three, wrap, wrap, rangeOffset_zero, signedsWrapMean]
  simp only [Nat.sub_zero]
  push_cast
  rw [pow_succ (ratio m) (2 ^ (W - 1))]
  generalize ratio m ^ 2 ^ (W - 1) = Q at *
  generalize (2 : ℝ) ^ (W - 1) = K
  have hQ' : 1 - Q ≠ 0 := by linarith
  simp only [ratio]
  field_simp
  ring

/-- **The fourth raw moment** is `E[Y⁴] − ν(K⁴ + 4K³e₁ + 6K²e₂ + 4Ke₃)` with the absolute moments
`e₁ = 2m(1 + m)/(1 + 2m)`, `e₂ = 2m(1 + m)`, `e₃ = 2m(1 + m)(1 + 6m + 6m²)/(1 + 2m)` and
`E[Y⁴] = 2m(1 + m)(1 + 14m + 36m² + 24m³)/(1 + 2m)` of the untruncated `geometricSymm m`. -/
theorem moment_four (hW : 2 ≤ W) :
    ∫ x, intVal x ^ 4 ∂(geometricSigneds W m)
      = 2 * m * (1 + m) * (1 + 14 * m + 36 * m ^ 2 + 24 * m ^ 3) / (1 + 2 * m)
        - signedsWrapMean W m * (((2 : ℝ) ^ (W - 1)) ^ 4
          + 4 * ((2 : ℝ) ^ (W - 1)) ^ 3 * (2 * m * (1 + m) / (1 + 2 * m))
          + 6 * ((2 : ℝ) ^ (W - 1)) ^ 2 * (2 * m * (1 + m))
          + 4 * (2 : ℝ) ^ (W - 1)
            * (2 * m * (1 + m) * (1 + 6 * m + 6 * m ^ 2) / (1 + 2 * m))) := by
  have h1 := one_add_pos m
  have h2 : (0 : ℝ) < 1 + 2 * m := by have := NNReal.coe_nonneg m; linarith
  have hQ := ratio_lt (W := W) (m := m)
  rw [geometricSigneds, integral_pow_mixed (ha hW) (hb hW), ← mixedMoment, mixedMoment_eq,
    powSum_four, powSum_four, wrap, wrap, rangeOffset_zero, signedsWrapMean]
  simp only [Nat.sub_zero]
  push_cast
  rw [pow_succ (ratio m) (2 ^ (W - 1))]
  generalize ratio m ^ 2 ^ (W - 1) = Q at *
  generalize (2 : ℝ) ^ (W - 1) = K
  have hQ' : 1 - Q ≠ 0 := by linarith
  simp only [ratio]
  field_simp
  ring

theorem mixedMoment_eq_integral (hW : 2 ≤ W) (k : ℕ) :
    mixedMoment (-2 ^ (W - 1)) (2 ^ (W - 1)) m k = ∫ x, intVal x ^ k ∂(geometricSigneds W m) :=
  (integral_pow_mixed (ha hW) (hb hW) k).symm

/-- **The variance** is `E[X²] − E[X]²` (`moment_two`, `mean_eq`). -/
theorem variance_eq (hW : 2 ≤ W) :
    variance intVal (geometricSigneds W m)
      = 2 * m * (1 + m) - signedsWrapMean W m
          * (((2 : ℝ) ^ (W - 1)) ^ 2
            + 2 * (2 : ℝ) ^ (W - 1) * (2 * m * (1 + m) / (1 + 2 * m)))
        - ((2 : ℝ) ^ (W - 1) * signedsWrapMean W m / (1 + 2 * m)) ^ 2 := by
  rw [show variance intVal (geometricSigneds W m)
      = mixedMoment (-2 ^ (W - 1)) (2 ^ (W - 1)) m 2
        - mixedMoment (-2 ^ (W - 1)) (2 ^ (W - 1)) m 1 ^ 2 from variance_mixed (ha hW) (hb hW),
    mixedMoment_eq_integral hW, mixedMoment_eq_integral hW, moment_two hW]
  simp only [pow_one]
  rw [mean_eq hW]
  ring

/-- The third central moment is `E[X³] − 3E[X]E[X²] + 2E[X]³`. -/
theorem centralMoment_three_eq (hW : 2 ≤ W) :
    centralMoment intVal 3 (geometricSigneds W m)
      = ∫ x, intVal x ^ 3 ∂(geometricSigneds W m)
        - 3 * (∫ x, intVal x ∂(geometricSigneds W m)) * ∫ x, intVal x ^ 2 ∂(geometricSigneds W m)
        + 2 * (∫ x, intVal x ∂(geometricSigneds W m)) ^ 3 := by
  rw [show centralMoment intVal 3 (geometricSigneds W m) = _
      from centralMoment_three_mixed (ha hW) (hb hW),
    mixedMoment_eq_integral hW, mixedMoment_eq_integral hW, mixedMoment_eq_integral hW]
  simp only [pow_one]

/-- The fourth central moment is `E[X⁴] − 4E[X]E[X³] + 6E[X]²E[X²] − 3E[X]⁴`. -/
theorem centralMoment_four_eq (hW : 2 ≤ W) :
    centralMoment intVal 4 (geometricSigneds W m)
      = ∫ x, intVal x ^ 4 ∂(geometricSigneds W m)
        - 4 * (∫ x, intVal x ∂(geometricSigneds W m)) * ∫ x, intVal x ^ 3 ∂(geometricSigneds W m)
        + 6 * (∫ x, intVal x ∂(geometricSigneds W m)) ^ 2
          * ∫ x, intVal x ^ 2 ∂(geometricSigneds W m)
        - 3 * (∫ x, intVal x ∂(geometricSigneds W m)) ^ 4 := by
  rw [show centralMoment intVal 4 (geometricSigneds W m) = _
      from centralMoment_four_mixed (ha hW) (hb hW),
    mixedMoment_eq_integral hW, mixedMoment_eq_integral hW, mixedMoment_eq_integral hW,
    mixedMoment_eq_integral hW]
  simp only [pow_one]

/-- **The only median** is `0`: both tails `P(X ≥ 1) = (ρ − Q)/D` and `P(X ≤ −1) = ρ(1 − Q)/D`
are below `1/2`. -/
theorem isMedian_iff (hW : 2 ≤ W) (x : ℝ) :
    IsMedian intVal (geometricSigneds W m) x ↔ x = 0 := by
  have h1 := one_add_pos m
  have h0 := ratio_nonneg m
  have hρ := ratio_lt_one m
  have hQ := ratio_lt (W := W) (m := m)
  have hQ0 : 0 ≤ ratio m ^ 2 ^ (W - 1) := pow_nonneg h0 _
  have hp : (1 + (m : ℝ))⁻¹ = 1 - ratio m := by rw [one_sub_ratio]; simp
  refine isMedian_iff_mixed_zero (ha hW) (hb hW) ?_ ?_ x
  · rw [posLevel, toNat_b, mixedDen_eq]
    have := mul_lt_mul_of_pos_right hρ (show 0 < 1 + ratio m ^ 2 ^ (W - 1) by linarith)
    nlinarith
  · rw [posLevel, mixedDen, show 1 - (1 - (2 : ℤ) ^ (W - 1)) = 2 ^ (W - 1) by ring, toNat_b,
      toNat_a, hp, pow_succ]
    have := mul_lt_mul_of_pos_right hρ (show 0 < 1 - ratio m ^ 2 ^ (W - 1) by linarith)
    nlinarith

end GeometricSigneds

end Azurite.Probability
