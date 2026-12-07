/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.StripedPositiveUnsigneds
public import Azurite.Probability.CondNonzero
public import Azurite.Probability.UniformSpecialCases

@[expose] public section

/-!
# The striped distributions on the natural, positive and negative values of a signed type

Three of Malachite's generators on a signed type of width `W ≥ 2`, with mean run length
`m > 1`, draw the `W − 1` low bits from the striped distribution and fix the sign bit. With
`K = 2^(W−1)`:

* `striped_random_natural_signeds`: the sign bit is `0`, so the value is striped on `W − 1`
  bits, `stripedNaturalSigneds W m = stripedBits (W − 1) m`, with values in `[0, K − 1]`
  (`StripedNaturalSigneds`: everything of `StripedBits` at `n = W − 1`);
* `striped_random_positive_signeds`: the natural signeds with the zeros dropped,
  `stripedPositiveSigneds W m = stripedPositiveUnsigneds (W − 1) m`
  (`StripedPositiveSigneds.eq_cond`), with values in `[1, K − 1]` (`StripedPositiveSigneds`:
  everything of `StripedPositiveUnsigneds` at `W − 1` bits);
* `striped_random_negative_signeds`: the sign bit is `1`, so the value is `U − K` with
  `U ∼ stripedBits (W − 1) m`, `stripedNegativeSigneds W m`, with values in `[−K, −1]`
  (`StripedNegativeSigneds`). It is the striped distribution shifted by `−K`: the central
  moments are those of `stripedBits (W − 1) m` (`centralMoment_eq`, so the variance, the zero
  skewness and the kurtosis are the same), the mean is `−(K + 1)/2` (`mean_eq`), the medians
  are `[−2^(W−2) − 1, −2^(W−2)]` (`isMedian_iff`), and the modes are `−K` and `−1` for `m > 2`
  and the alternating values for `m < 2` (`isMode_iff_of_two_lt`, `isMode_iff_of_lt_two`).

The shift lemmas `map_sub_singleton`, `isMode_map_sub` and `isMedian_map_sub` are for any
distribution on `ℤ`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Azurite.Probability

/-- Malachite's `striped_random_natural_signeds` on a signed type of width `W`: the `W − 1` low
bits are striped and the sign bit is `0`. -/
noncomputable def stripedNaturalSigneds (W : ℕ) (m : ℝ) : Measure ℤ := stripedBits (W - 1) m

/-- Malachite's `striped_random_positive_signeds` on a signed type of width `W`: the natural
signeds conditioned on a nonzero value. -/
noncomputable def stripedPositiveSigneds (W : ℕ) (m : ℝ) : Measure ℤ :=
  stripedPositiveUnsigneds (W - 1) m

/-- Malachite's `striped_random_negative_signeds` on a signed type of width `W`: the `W − 1` low
bits are striped and the sign bit is `1`, so the value is `U − 2^(W−1)`. -/
noncomputable def stripedNegativeSigneds (W : ℕ) (m : ℝ) : Measure ℤ :=
  (stripedBits (W - 1) m).map fun y => y - 2 ^ (W - 1)

/-! ### Shifts of a distribution on `ℤ` -/

theorem map_sub_apply (μ : Measure ℤ) (c : ℤ) (s : Set ℤ) :
    (μ.map fun y => y - c) s = μ {y | y - c ∈ s} :=
  Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete

theorem map_sub_singleton (μ : Measure ℤ) (c x : ℤ) :
    (μ.map fun y => y - c) {x} = μ {x + c} := by
  rw [map_sub_apply]
  congr 1
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  omega

/-- The modes of a shifted distribution are the shifted modes. -/
theorem isMode_map_sub (μ : Measure ℤ) (c x : ℤ) :
    IsMode (μ.map fun y => y - c) x ↔ IsMode μ (x + c) := by
  unfold IsMode
  simp only [map_sub_singleton]
  constructor
  · intro h y
    have := h (y - c)
    rwa [sub_add_cancel] at this
  · intro h y
    exact h (y + c)

/-- The medians of a shifted distribution are the shifted medians. -/
theorem isMedian_map_sub (μ : Measure ℤ) (c : ℤ) (t : ℝ) :
    IsMedian intVal (μ.map fun y => y - c) t ↔ IsMedian intVal μ (t + c) := by
  unfold IsMedian
  rw [map_sub_apply, map_sub_apply]
  have h1 : {y : ℤ | y - c ∈ {ω : ℤ | intVal ω ≤ t}} = {ω | intVal ω ≤ t + c} := by
    ext y; simp only [Set.mem_ofPred_eq, intVal]; push_cast; constructor <;> intro h <;> linarith
  have h2 : {y : ℤ | y - c ∈ {ω : ℤ | t ≤ intVal ω}} = {ω | t + c ≤ intVal ω} := by
    ext y; simp only [Set.mem_ofPred_eq, intVal]; push_cast; constructor <;> intro h <;> linarith
  rw [h1, h2]

namespace StripedNaturalSigneds

variable {W : ℕ} {m : ℝ}

theorem isProbabilityMeasure (hm : 1 < m) : IsProbabilityMeasure (stripedNaturalSigneds W m) :=
  StripedBits.isProbabilityMeasure hm

/-- **The point probabilities** are the striped weights of the `W − 1` low bits. -/
theorem measureReal_singleton (hm : 1 < m) (x : ℤ) :
    (stripedNaturalSigneds W m).real {x}
      = if 0 ≤ x then stripedWeight m (W - 1) x.toNat else 0 :=
  StripedBits.measureReal_singleton hm x

/-- **`m = 2` is the uniform distribution** on the natural values (`random_natural_signeds`). -/
theorem eq_naturalSigneds (W : ℕ) : stripedNaturalSigneds W 2 = naturalSigneds W :=
  StripedBits.eq_uniformBits (W - 1)

/-- **The modes for `m > 2`** are `0` and the maximum `2^(W−1) − 1`. -/
theorem isMode_iff_of_two_lt (hm : 2 < m) (hW : 2 ≤ W) (x : ℤ) :
    IsMode (stripedNaturalSigneds W m) x ↔ x = 0 ∨ x = 2 ^ (W - 1) - 1 :=
  StripedBits.isMode_iff_of_two_lt hm (by omega) x

/-- **The modes for `1 < m < 2`** are the alternating values `⌊2^(W−1)/3⌋` and `⌊2^W/3⌋`. -/
theorem isMode_iff_of_lt_two (hm1 : 1 < m) (hm2 : m < 2) (hW : 2 ≤ W) (x : ℤ) :
    IsMode (stripedNaturalSigneds W m) x ↔ x = 2 ^ (W - 1) / 3 ∨ x = 2 ^ (W - 1 + 1) / 3 :=
  StripedBits.isMode_iff_of_lt_two hm1 hm2 (by omega) x

/-- **The modes for `m = 2`** are all the values. -/
theorem isMode_iff_of_eq_two (W : ℕ) (x : ℤ) :
    IsMode (stripedNaturalSigneds W 2) x ↔ 0 ≤ x ∧ x < 2 ^ (W - 1) :=
  StripedBits.isMode_iff_of_eq_two (W - 1) x

/-- **The medians** are exactly the reals in `[2^(W−2) − 1, 2^(W−2)]`. -/
theorem isMedian_iff (hm : 1 < m) (hW : 2 ≤ W) (t : ℝ) :
    IsMedian intVal (stripedNaturalSigneds W m) t ↔ 2 ^ (W - 2) - 1 ≤ t ∧ t ≤ 2 ^ (W - 2) := by
  have h := StripedBits.isMedian_iff (n := W - 1) hm (by omega) t
  rwa [show W - 1 - 1 = W - 2 by omega] at h

/-- **The mean** is `(2^(W−1) − 1)/2`, half the maximum. -/
theorem mean_eq (hm : 1 < m) (hW : 2 ≤ W) :
    ∫ x, intVal x ∂(stripedNaturalSigneds W m) = (2 ^ (W - 1) - 1) / 2 :=
  StripedBits.mean_eq hm (by omega)

/-- **The variance**: `((2 + β)(4^(W−1) − 1) − 6β G_{2β})/(12(2 − β))`, `β = 1 − 2/m`. -/
theorem variance_eq (hm : 1 < m) (hW : 2 ≤ W) :
    variance intVal (stripedNaturalSigneds W m)
      = ((2 + stripedCorr m) * (4 ^ (W - 1) - 1)
          - 6 * stripedCorr m * geomSum (2 * stripedCorr m) (W - 1))
        / (12 * (2 - stripedCorr m)) :=
  StripedBits.variance_eq hm (by omega)

/-- **The variance for `m = 4`** is `(5 · 4^(W−1) − 6(W − 1) − 5)/36`. -/
theorem variance_four (hW : 2 ≤ W) :
    variance intVal (stripedNaturalSigneds W 4) = (5 * 4 ^ (W - 1) - 6 * (W - 1 : ℕ) - 5) / 36 :=
  StripedBits.variance_four (by omega)

/-- **The skewness** is `0`. -/
theorem skewness_eq (hm : 1 < m) (hW : 2 ≤ W) :
    skewness intVal (stripedNaturalSigneds W m) = 0 :=
  StripedBits.skewness_eq hm (by omega)

/-- The fourth central moment is `M_4(W − 1)/16`. -/
theorem centralMoment_four_eq_moment (hm : 1 < m) (hW : 2 ≤ W) :
    centralMoment intVal 4 (stripedNaturalSigneds W m)
      = stripedMoment (stripedCorr m) (W - 1) 4 / 16 :=
  StripedBits.centralMoment_four_eq_moment hm (by omega)

/-- **The excess kurtosis** is `M_4(W − 1)/M_2(W − 1)² − 3`. -/
theorem excessKurtosis_eq_moment (hm : 1 < m) (hW : 2 ≤ W) :
    excessKurtosis intVal (stripedNaturalSigneds W m)
      = stripedMoment (stripedCorr m) (W - 1) 4 / stripedMoment (stripedCorr m) (W - 1) 2 ^ 2
        - 3 :=
  StripedBits.excessKurtosis_eq_moment hm (by omega)

end StripedNaturalSigneds

namespace StripedPositiveSigneds

variable {W : ℕ} {m : ℝ}

theorem isProbabilityMeasure (hm : 1 < m) (hW : 2 ≤ W) :
    IsProbabilityMeasure (stripedPositiveSigneds W m) :=
  StripedPositiveUnsigneds.isProbabilityMeasure hm (by omega)

/-- **The distribution is that of the natural signeds conditioned on a nonzero value.** -/
theorem eq_cond (hm : 1 < m) (hW : 2 ≤ W) :
    stripedPositiveSigneds W m = condNonzero (stripedNaturalSigneds W m) :=
  StripedPositiveUnsigneds.eq_cond hm (by omega)

/-- **The point probabilities**: the striped weights of the low bits divided by `q = 1 − p`,
`p = stripedZeroProb m (W − 1)`. -/
theorem measureReal_singleton (hm : 1 < m) (hW : 2 ≤ W) (x : ℤ) :
    (stripedPositiveSigneds W m).real {x}
      = if 1 ≤ x then stripedWeight m (W - 1) x.toNat / (1 - stripedZeroProb m (W - 1))
        else 0 :=
  StripedPositiveUnsigneds.measureReal_singleton hm (by omega) x

/-- **`m = 2` is the uniform distribution** on the positive values (`random_positive_signeds`). -/
theorem eq_positiveSigneds (hW : 2 ≤ W) : stripedPositiveSigneds W 2 = positiveSigneds W :=
  StripedPositiveUnsigneds.eq_positiveUnsigneds (by omega)

/-- **The only mode for `m > 2`** is the maximum `2^(W−1) − 1`. -/
theorem isMode_iff_of_two_lt (hm : 2 < m) (hW : 2 ≤ W) (x : ℤ) :
    IsMode (stripedPositiveSigneds W m) x ↔ x = 2 ^ (W - 1) - 1 :=
  StripedPositiveUnsigneds.isMode_iff_of_two_lt hm (by omega) x

/-- **The modes for `1 < m < 2`** (`W ≥ 3`) are the alternating values `⌊2^(W−1)/3⌋` and
`⌊2^W/3⌋`. -/
theorem isMode_iff_of_lt_two (hm1 : 1 < m) (hm2 : m < 2) (hW : 3 ≤ W) (x : ℤ) :
    IsMode (stripedPositiveSigneds W m) x ↔ x = 2 ^ (W - 1) / 3 ∨ x = 2 ^ (W - 1 + 1) / 3 :=
  StripedPositiveUnsigneds.isMode_iff_of_lt_two hm1 hm2 (by omega) x

/-- **The modes for `m = 2`** are all the values. -/
theorem isMode_iff_of_eq_two (hW : 2 ≤ W) (x : ℤ) :
    IsMode (stripedPositiveSigneds W 2) x ↔ 1 ≤ x ∧ x < 2 ^ (W - 1) :=
  StripedPositiveUnsigneds.isMode_iff_of_eq_two (by omega) x

/-- **The mean** is `(2^(W−1) − 1)/(2(1 − p))`. -/
theorem mean_eq (hm : 1 < m) (hW : 2 ≤ W) :
    ∫ x, intVal x ∂(stripedPositiveSigneds W m)
      = (2 ^ (W - 1) - 1) / (2 * (1 - stripedZeroProb m (W - 1))) :=
  StripedPositiveUnsigneds.mean_eq hm (by omega)

/-- **The variance** is `V/q − μ² p/q²`, with `μ`, `V` the mean and variance of the natural
signeds. -/
theorem variance_eq (hm : 1 < m) (hW : 2 ≤ W) :
    variance intVal (stripedPositiveSigneds W m)
      = variance intVal (stripedNaturalSigneds W m) / (1 - stripedZeroProb m (W - 1))
        - ((2 ^ (W - 1) - 1) / 2) ^ 2 * stripedZeroProb m (W - 1)
          / (1 - stripedZeroProb m (W - 1)) ^ 2 :=
  StripedPositiveUnsigneds.variance_eq hm (by omega)

/-- **The third central moment** is `μ p (μ² (1 + p) − 3 q V)/q³`. -/
theorem centralMoment_three_eq (hm : 1 < m) (hW : 2 ≤ W) :
    centralMoment intVal 3 (stripedPositiveSigneds W m)
      = (2 ^ (W - 1) - 1) / 2 * stripedZeroProb m (W - 1)
        * (((2 ^ (W - 1) - 1) / 2) ^ 2 * (1 + stripedZeroProb m (W - 1))
          - 3 * (1 - stripedZeroProb m (W - 1)) * variance intVal (stripedNaturalSigneds W m))
        / (1 - stripedZeroProb m (W - 1)) ^ 3 :=
  StripedPositiveUnsigneds.centralMoment_three_eq hm (by omega)

/-- **The fourth central moment** is `μ₄/q + 6 μ² p² V/q³ − μ⁴ p (1 + p + p²)/q⁴`. -/
theorem centralMoment_four_eq (hm : 1 < m) (hW : 2 ≤ W) :
    centralMoment intVal 4 (stripedPositiveSigneds W m)
      = centralMoment intVal 4 (stripedNaturalSigneds W m) / (1 - stripedZeroProb m (W - 1))
        + 6 * ((2 ^ (W - 1) - 1) / 2) ^ 2 * stripedZeroProb m (W - 1) ^ 2
          * variance intVal (stripedNaturalSigneds W m) / (1 - stripedZeroProb m (W - 1)) ^ 3
        - ((2 ^ (W - 1) - 1) / 2) ^ 4 * stripedZeroProb m (W - 1)
          * (1 + stripedZeroProb m (W - 1) + stripedZeroProb m (W - 1) ^ 2)
          / (1 - stripedZeroProb m (W - 1)) ^ 4 :=
  StripedPositiveUnsigneds.centralMoment_four_eq hm (by omega)

/-- **The medians, for every `m`**: with `a = stripedPositiveMedian m (W − 1)` the least value
whose cumulative striped probability reaches `(1 + p)/2`, the only median is `a`, or `[a, a + 1]`
when that probability is exactly `(1 + p)/2`. -/
theorem isMedian_iff (hm : 1 < m) (hW : 2 ≤ W) (t : ℝ) :
    IsMedian intVal (stripedPositiveSigneds W m) t ↔
      (stripedPositiveMedian m (W - 1) : ℝ) ≤ t ∧
        t ≤ stripedPositiveMedian m (W - 1)
          + (if stripedCdf m (W - 1) (stripedPositiveMedian m (W - 1))
                = (1 + stripedZeroProb m (W - 1)) / 2
              then 1 else 0) :=
  StripedPositiveUnsigneds.isMedian_iff hm (by omega) t

/-- **For `W = 2`** the only value, and the only median, is `1`. -/
theorem isMedian_iff_two (hm : 1 < m) (t : ℝ) :
    IsMedian intVal (stripedPositiveSigneds 2 m) t ↔ t = 1 :=
  StripedPositiveUnsigneds.isMedian_iff_one hm t

/-- **The only median for `m < 3`** (`W ≥ 3`) is `2^(W−2)`. -/
theorem isMedian_iff_of_lt_three (hm : 1 < m) (hm3 : m < 3) (hW : 3 ≤ W) (t : ℝ) :
    IsMedian intVal (stripedPositiveSigneds W m) t ↔ t = 2 ^ (W - 2) := by
  have h := StripedPositiveUnsigneds.isMedian_iff_of_lt_three (W := W - 1) hm hm3 (by omega) t
  rwa [show W - 1 - 1 = W - 2 by omega] at h

/-- **The medians for `m = 3`** (`W ≥ 3`) are exactly the reals in `[2^(W−2), 2^(W−2) + 1]`. -/
theorem isMedian_iff_of_eq_three (hW : 3 ≤ W) (t : ℝ) :
    IsMedian intVal (stripedPositiveSigneds W 3) t
      ↔ 2 ^ (W - 2) ≤ t ∧ t ≤ 2 ^ (W - 2) + 1 := by
  have h := StripedPositiveUnsigneds.isMedian_iff_of_eq_three (W := W - 1) (by omega) t
  rwa [show W - 1 - 1 = W - 2 by omega] at h

/-- **For `m > 3`** (`W ≥ 3`) every median is at least `2^(W−2) + 1`. -/
theorem le_of_isMedian_of_three_lt (hm3 : 3 < m) (hW : 3 ≤ W) {t : ℝ}
    (ht : IsMedian intVal (stripedPositiveSigneds W m) t) : 2 ^ (W - 2) + 1 ≤ t := by
  have h := StripedPositiveUnsigneds.le_of_isMedian_of_three_lt (W := W - 1) hm3 (by omega) ht
  rwa [show W - 1 - 1 = W - 2 by omega] at h

end StripedPositiveSigneds

namespace StripedNegativeSigneds

open StripedBits

variable {W : ℕ} {m : ℝ}

theorem isProbabilityMeasure (hm : 1 < m) : IsProbabilityMeasure (stripedNegativeSigneds W m) :=
  have := StripedBits.isProbabilityMeasure (n := W - 1) hm
  (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr this

/-- Integrals are striped expectations of the shifted function. -/
theorem integral_eq (hm : 1 < m) (g : ℤ → ℝ) :
    ∫ x, g x ∂(stripedNegativeSigneds W m)
      = StripedBits.expect m (W - 1) fun x => g ((x : ℤ) - 2 ^ (W - 1)) := by
  unfold stripedNegativeSigneds
  rw [integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable, StripedBits.integral_eq hm]

/-- **The point probabilities**: `P(x) = P_striped(x + 2^(W−1))`. -/
theorem measure_singleton (x : ℤ) :
    stripedNegativeSigneds W m {x} = stripedBits (W - 1) m {x + 2 ^ (W - 1)} :=
  map_sub_singleton _ _ x

/-- **The modes for `m > 2`** are the minimum `−2^(W−1)` and `−1`. -/
theorem isMode_iff_of_two_lt (hm : 2 < m) (hW : 2 ≤ W) (x : ℤ) :
    IsMode (stripedNegativeSigneds W m) x ↔ x = -2 ^ (W - 1) ∨ x = -1 := by
  rw [stripedNegativeSigneds, isMode_map_sub,
    StripedBits.isMode_iff_of_two_lt hm (by omega)]
  omega

/-- **The modes for `1 < m < 2`** are the values whose low bits alternate. -/
theorem isMode_iff_of_lt_two (hm1 : 1 < m) (hm2 : m < 2) (hW : 2 ≤ W) (x : ℤ) :
    IsMode (stripedNegativeSigneds W m) x
      ↔ x = 2 ^ (W - 1) / 3 - 2 ^ (W - 1) ∨ x = 2 ^ (W - 1 + 1) / 3 - 2 ^ (W - 1) := by
  rw [stripedNegativeSigneds, isMode_map_sub,
    StripedBits.isMode_iff_of_lt_two hm1 hm2 (by omega)]
  omega

/-- **The modes for `m = 2`** are all the values. -/
theorem isMode_iff_of_eq_two (W : ℕ) (x : ℤ) :
    IsMode (stripedNegativeSigneds W 2) x ↔ -2 ^ (W - 1) ≤ x ∧ x < 0 := by
  rw [stripedNegativeSigneds, isMode_map_sub, StripedBits.isMode_iff_of_eq_two]
  omega

/-- **The medians** are exactly the reals in `[−2^(W−2) − 1, −2^(W−2)]`. -/
theorem isMedian_iff (hm : 1 < m) (hW : 2 ≤ W) (t : ℝ) :
    IsMedian intVal (stripedNegativeSigneds W m) t
      ↔ -2 ^ (W - 2) - 1 ≤ t ∧ t ≤ -2 ^ (W - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, W = k + 2 := ⟨W - 2, by omega⟩
  rw [stripedNegativeSigneds, isMedian_map_sub,
    StripedBits.isMedian_iff hm (by omega)]
  simp only [show k + 2 - 1 = k + 1 from rfl, Nat.add_sub_cancel]
  have h2 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
  push_cast
  rw [h2]
  constructor <;> rintro ⟨h1, h3⟩ <;> constructor <;> linarith

/-- **The mean** is `−(2^(W−1) + 1)/2`. -/
theorem mean_eq (hm : 1 < m) (hW : 2 ≤ W) :
    ∫ x, intVal x ∂(stripedNegativeSigneds W m) = -(2 ^ (W - 1) + 1) / 2 := by
  have hmean := StripedBits.mean_eq (n := W - 1) hm (by omega)
  rw [StripedBits.integral_eq hm] at hmean
  rw [integral_eq hm, show (fun x : ℕ => intVal ((x : ℤ) - 2 ^ (W - 1)))
      = fun x : ℕ => intVal (x : ℤ) + -(2 ^ (W - 1)) * 1 by
    funext x; simp only [intVal]; push_cast; ring,
    expect_add, expect_const_mul, expect_const, hmean]
  ring

/-- **The central moments** are those of the striped low bits: a shift does not change them. -/
theorem centralMoment_eq (hm : 1 < m) (hW : 2 ≤ W) (p : ℕ) :
    centralMoment intVal p (stripedNegativeSigneds W m)
      = centralMoment intVal p (stripedBits (W - 1) m) := by
  unfold centralMoment
  simp only [Pi.pow_apply, Pi.sub_apply]
  rw [mean_eq hm hW, StripedBits.mean_eq hm (by omega), integral_eq hm,
    StripedBits.integral_eq hm]
  unfold StripedBits.expect
  refine sum_congr rfl fun x _ => ?_
  beta_reduce
  congr 2
  simp only [intVal]
  push_cast
  ring

/-- **The variance** is that of the striped low bits:
`((2 + β)(4^(W−1) − 1) − 6β G_{2β})/(12(2 − β))`. -/
theorem variance_eq (hm : 1 < m) (hW : 2 ≤ W) :
    variance intVal (stripedNegativeSigneds W m)
      = ((2 + stripedCorr m) * (4 ^ (W - 1) - 1)
          - 6 * stripedCorr m * geomSum (2 * stripedCorr m) (W - 1))
        / (12 * (2 - stripedCorr m)) := by
  rw [← centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable,
    centralMoment_eq hm hW, centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable,
    StripedBits.variance_eq hm (by omega)]

theorem variance_eq_bits (hm : 1 < m) (hW : 2 ≤ W) :
    variance intVal (stripedNegativeSigneds W m) = variance intVal (stripedBits (W - 1) m) := by
  rw [← centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable,
    centralMoment_eq hm hW, centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable]

/-- **The skewness** is `0`. -/
theorem skewness_eq (hm : 1 < m) (hW : 2 ≤ W) :
    skewness intVal (stripedNegativeSigneds W m) = 0 := by
  rw [skewness, centralMoment_eq hm hW, StripedBits.centralMoment_three_eq hm (by omega),
    zero_div]

/-- The fourth central moment is `M_4(W − 1)/16`. -/
theorem centralMoment_four_eq_moment (hm : 1 < m) (hW : 2 ≤ W) :
    centralMoment intVal 4 (stripedNegativeSigneds W m)
      = stripedMoment (stripedCorr m) (W - 1) 4 / 16 := by
  rw [centralMoment_eq hm hW, StripedBits.centralMoment_four_eq_moment hm (by omega)]

/-- **The excess kurtosis** is `M_4(W − 1)/M_2(W − 1)² − 3`, that of the striped low bits. -/
theorem excessKurtosis_eq_moment (hm : 1 < m) (hW : 2 ≤ W) :
    excessKurtosis intVal (stripedNegativeSigneds W m)
      = stripedMoment (stripedCorr m) (W - 1) 4 / stripedMoment (stripedCorr m) (W - 1) 2 ^ 2
        - 3 := by
  rw [← StripedBits.excessKurtosis_eq_moment hm (by omega), excessKurtosis, excessKurtosis,
    stdDev, stdDev, variance_eq_bits hm hW, centralMoment_eq hm hW]

end StripedNegativeSigneds

end Azurite.Probability
