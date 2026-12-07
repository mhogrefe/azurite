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
  bits, `stripedNaturalSigneds W m`, the distribution `stripedBits (W − 1) m` seen on the
  integers, with values in `[0, K − 1]` (`StripedNaturalSigneds`: everything of `StripedBits`
  at `n = W − 1`);
* `striped_random_positive_signeds`: the natural signeds with the zeros dropped,
  `stripedPositiveSigneds W m`, the distribution `stripedPositiveUnsigneds (W − 1) m` seen on
  the integers (`StripedPositiveSigneds.eq_cond`), with values in `[1, K − 1]`
  (`StripedPositiveSigneds`: everything of `StripedPositiveUnsigneds` at `W − 1` bits);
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
noncomputable def stripedNaturalSigneds (W : ℕ) (m : ℝ) : Measure ℤ :=
  (stripedBits (W - 1) m).map (Nat.cast : ℕ → ℤ)

/-- Malachite's `striped_random_positive_signeds` on a signed type of width `W`: the natural
signeds conditioned on a nonzero value. -/
noncomputable def stripedPositiveSigneds (W : ℕ) (m : ℝ) : Measure ℤ :=
  (stripedPositiveUnsigneds (W - 1) m).map (Nat.cast : ℕ → ℤ)

/-- Malachite's `striped_random_negative_signeds` on a signed type of width `W`: the `W − 1` low
bits are striped and the sign bit is `1`, so the value is `U − 2^(W−1)`. -/
noncomputable def stripedNegativeSigneds (W : ℕ) (m : ℝ) : Measure ℤ :=
  (stripedNaturalSigneds W m).map fun y => y - 2 ^ (W - 1)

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

/-- Conditioning on a nonzero value commutes with the cast `ℕ → ℤ`. -/
theorem map_cond_nonzero (μ : Measure ℕ) :
    (μ[|({0} : Set ℕ)ᶜ]).map (Nat.cast : ℕ → ℤ) = condNonzero (μ.map (Nat.cast : ℕ → ℤ)) := by
  refine Measure.ext fun s _ => ?_
  unfold condNonzero
  rw [NatCast.map_apply, cond_apply MeasurableSet.of_discrete,
    cond_apply MeasurableSet.of_discrete, NatCast.map_apply, NatCast.map_apply]
  have h1 : {n : ℕ | (n : ℤ) ∈ ({0} : Set ℤ)ᶜ} = ({0} : Set ℕ)ᶜ := by ext n; simp
  have h2 : {n : ℕ | (n : ℤ) ∈ ({0} : Set ℤ)ᶜ ∩ s}
      = ({0} : Set ℕ)ᶜ ∩ {n | (n : ℤ) ∈ s} := by ext n; simp
  rw [h1, h2]

theorem toNat_eq_div_three_iff (x : ℤ) (a : ℕ) :
    (0 ≤ x ∧ x.toNat = a / 3) ↔ x = (a : ℤ) / 3 := by omega

namespace StripedNaturalSigneds

variable {W : ℕ} {m : ℝ}

theorem isProbabilityMeasure (hm : 1 < m) : IsProbabilityMeasure (stripedNaturalSigneds W m) :=
  have := StripedBits.isProbabilityMeasure (n := W - 1) hm
  (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr this

/-- Integrals are striped expectations. -/
theorem integral_eq (hm : 1 < m) (g : ℤ → ℝ) :
    ∫ x, g x ∂(stripedNaturalSigneds W m) = StripedBits.expect m (W - 1) fun x => g x := by
  rw [stripedNaturalSigneds, NatCast.integral_map, StripedBits.integral_eq hm]

/-- **The point probabilities** are the striped weights of the `W − 1` low bits. -/
theorem measureReal_singleton (hm : 1 < m) (x : ℤ) :
    (stripedNaturalSigneds W m).real {x}
      = if 0 ≤ x then stripedWeight m (W - 1) x.toNat else 0 := by
  rw [measureReal_def, stripedNaturalSigneds, NatCast.map_singleton_eq]
  split_ifs
  · rw [← measureReal_def, StripedBits.measureReal_singleton hm]
  · rfl

/-- **`m = 2` is the uniform distribution** on the natural values (`random_natural_signeds`). -/
theorem eq_naturalSigneds (W : ℕ) : stripedNaturalSigneds W 2 = naturalSigneds W := by
  rw [stripedNaturalSigneds, StripedBits.eq_uniformBits]; rfl

/-- **The modes for `m > 2`** are `0` and the maximum `2^(W−1) − 1`. -/
theorem isMode_iff_of_two_lt (hm : 2 < m) (hW : 2 ≤ W) (x : ℤ) :
    IsMode (stripedNaturalSigneds W m) x ↔ x = 0 ∨ x = 2 ^ (W - 1) - 1 := by
  have := StripedBits.isProbabilityMeasure (n := W - 1) (m := m) (by linarith)
  have e : ((2 ^ (W - 1) : ℕ) : ℤ) = (2 : ℤ) ^ (W - 1) := by push_cast; rfl
  have h1 : 1 ≤ 2 ^ (W - 1) := Nat.one_le_two_pow
  rw [stripedNaturalSigneds, NatCast.isMode_map,
    StripedBits.isMode_iff_of_two_lt hm (by omega), ← e]
  omega

/-- **The modes for `1 < m < 2`** are the alternating values `⌊2^(W−1)/3⌋` and `⌊2^W/3⌋`. -/
theorem isMode_iff_of_lt_two (hm1 : 1 < m) (hm2 : m < 2) (hW : 2 ≤ W) (x : ℤ) :
    IsMode (stripedNaturalSigneds W m) x ↔ x = 2 ^ (W - 1) / 3 ∨ x = 2 ^ (W - 1 + 1) / 3 := by
  have := StripedBits.isProbabilityMeasure (n := W - 1) hm1
  rw [stripedNaturalSigneds, NatCast.isMode_map,
    StripedBits.isMode_iff_of_lt_two hm1 hm2 (by omega), and_or_left, toNat_eq_div_three_iff,
    toNat_eq_div_three_iff]
  simp only [Nat.cast_pow, Nat.cast_ofNat]

/-- **The modes for `m = 2`** are all the values. -/
theorem isMode_iff_of_eq_two (W : ℕ) (x : ℤ) :
    IsMode (stripedNaturalSigneds W 2) x ↔ 0 ≤ x ∧ x < 2 ^ (W - 1) := by
  have := StripedBits.isProbabilityMeasure (n := W - 1) (m := 2) (by norm_num)
  have e : ((2 ^ (W - 1) : ℕ) : ℤ) = (2 : ℤ) ^ (W - 1) := by push_cast; rfl
  rw [stripedNaturalSigneds, NatCast.isMode_map, StripedBits.isMode_iff_of_eq_two, ← e]
  omega

/-- **The medians** are exactly the reals in `[2^(W−2) − 1, 2^(W−2)]`. -/
theorem isMedian_iff (hm : 1 < m) (hW : 2 ≤ W) (t : ℝ) :
    IsMedian intVal (stripedNaturalSigneds W m) t ↔ 2 ^ (W - 2) - 1 ≤ t ∧ t ≤ 2 ^ (W - 2) := by
  have h := StripedBits.isMedian_iff (n := W - 1) hm (by omega) t
  rw [show W - 1 - 1 = W - 2 by omega] at h
  rw [stripedNaturalSigneds, NatCast.isMedian_map, h]

/-- **The mean** is `(2^(W−1) − 1)/2`, half the maximum. -/
theorem mean_eq (hm : 1 < m) (hW : 2 ≤ W) :
    ∫ x, intVal x ∂(stripedNaturalSigneds W m) = (2 ^ (W - 1) - 1) / 2 := by
  rw [stripedNaturalSigneds, NatCast.mean_map, StripedBits.mean_eq hm (by omega)]

/-- **The variance**: `((2 + β)(4^(W−1) − 1) − 6β G_{2β})/(12(2 − β))`, `β = 1 − 2/m`. -/
theorem variance_eq (hm : 1 < m) (hW : 2 ≤ W) :
    variance intVal (stripedNaturalSigneds W m)
      = ((2 + stripedCorr m) * (4 ^ (W - 1) - 1)
          - 6 * stripedCorr m * geomSum (2 * stripedCorr m) (W - 1))
        / (12 * (2 - stripedCorr m)) := by
  rw [stripedNaturalSigneds, NatCast.variance_map, StripedBits.variance_eq hm (by omega)]

/-- **The variance for `m = 4`** is `(5 · 4^(W−1) − 6(W − 1) − 5)/36`. -/
theorem variance_four (hW : 2 ≤ W) :
    variance intVal (stripedNaturalSigneds W 4)
      = (5 * 4 ^ (W - 1) - 6 * (W - 1 : ℕ) - 5) / 36 := by
  rw [stripedNaturalSigneds, NatCast.variance_map, StripedBits.variance_four (by omega)]

/-- The third central moment vanishes. -/
theorem centralMoment_three_eq (hm : 1 < m) (hW : 2 ≤ W) :
    centralMoment intVal 3 (stripedNaturalSigneds W m) = 0 := by
  rw [stripedNaturalSigneds, NatCast.centralMoment_map,
    StripedBits.centralMoment_three_eq hm (by omega)]

/-- **The skewness** is `0`. -/
theorem skewness_eq (hm : 1 < m) (hW : 2 ≤ W) :
    skewness intVal (stripedNaturalSigneds W m) = 0 := by
  rw [stripedNaturalSigneds, NatCast.skewness_map, StripedBits.skewness_eq hm (by omega)]

/-- The fourth central moment is `M_4(W − 1)/16`. -/
theorem centralMoment_four_eq_moment (hm : 1 < m) (hW : 2 ≤ W) :
    centralMoment intVal 4 (stripedNaturalSigneds W m)
      = stripedMoment (stripedCorr m) (W - 1) 4 / 16 := by
  rw [stripedNaturalSigneds, NatCast.centralMoment_map,
    StripedBits.centralMoment_four_eq_moment hm (by omega)]

/-- **The excess kurtosis** is `M_4(W − 1)/M_2(W − 1)² − 3`. -/
theorem excessKurtosis_eq_moment (hm : 1 < m) (hW : 2 ≤ W) :
    excessKurtosis intVal (stripedNaturalSigneds W m)
      = stripedMoment (stripedCorr m) (W - 1) 4 / stripedMoment (stripedCorr m) (W - 1) 2 ^ 2
        - 3 := by
  rw [stripedNaturalSigneds, NatCast.excessKurtosis_map,
    StripedBits.excessKurtosis_eq_moment hm (by omega)]

end StripedNaturalSigneds

namespace StripedPositiveSigneds

variable {W : ℕ} {m : ℝ}

theorem isProbabilityMeasure (hm : 1 < m) (hW : 2 ≤ W) :
    IsProbabilityMeasure (stripedPositiveSigneds W m) :=
  have := StripedPositiveUnsigneds.isProbabilityMeasure (W := W - 1) hm (by omega)
  (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr this

/-- **The distribution is that of the natural signeds conditioned on a nonzero value.** -/
theorem eq_cond (hm : 1 < m) (hW : 2 ≤ W) :
    stripedPositiveSigneds W m = condNonzero (stripedNaturalSigneds W m) := by
  rw [stripedPositiveSigneds, StripedPositiveUnsigneds.eq_cond hm (by omega), map_cond_nonzero,
    stripedNaturalSigneds]

/-- **The point probabilities**: the striped weights of the low bits divided by `q = 1 − p`,
`p = stripedZeroProb m (W − 1)`. -/
theorem measureReal_singleton (hm : 1 < m) (hW : 2 ≤ W) (x : ℤ) :
    (stripedPositiveSigneds W m).real {x}
      = if 1 ≤ x then stripedWeight m (W - 1) x.toNat / (1 - stripedZeroProb m (W - 1))
        else 0 := by
  rw [measureReal_def, stripedPositiveSigneds, NatCast.map_singleton_eq]
  by_cases h0 : 0 ≤ x
  · rw [ite_eq_left h0, ← measureReal_def,
      StripedPositiveUnsigneds.measureReal_singleton hm (by omega)]
    by_cases h1 : 1 ≤ x
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1, ite_eq_right (by omega)]
  · rw [ite_eq_right h0, ite_eq_right (by omega)]; rfl

/-- **`m = 2` is the uniform distribution** on the positive values (`random_positive_signeds`). -/
theorem eq_positiveSigneds (hW : 2 ≤ W) : stripedPositiveSigneds W 2 = positiveSigneds W := by
  rw [stripedPositiveSigneds, StripedPositiveUnsigneds.eq_positiveUnsigneds (by omega)]; rfl

/-- **The only mode for `m > 2`** is the maximum `2^(W−1) − 1`. -/
theorem isMode_iff_of_two_lt (hm : 2 < m) (hW : 2 ≤ W) (x : ℤ) :
    IsMode (stripedPositiveSigneds W m) x ↔ x = 2 ^ (W - 1) - 1 := by
  have := StripedPositiveUnsigneds.isProbabilityMeasure (W := W - 1) (m := m) (by linarith)
    (by omega)
  have e : ((2 ^ (W - 1) : ℕ) : ℤ) = (2 : ℤ) ^ (W - 1) := by push_cast; rfl
  have h1 : 1 ≤ 2 ^ (W - 1) := Nat.one_le_two_pow
  rw [stripedPositiveSigneds, NatCast.isMode_map,
    StripedPositiveUnsigneds.isMode_iff_of_two_lt hm (by omega), ← e]
  omega

/-- **The modes for `1 < m < 2`** (`W ≥ 3`) are the alternating values `⌊2^(W−1)/3⌋` and
`⌊2^W/3⌋`. -/
theorem isMode_iff_of_lt_two (hm1 : 1 < m) (hm2 : m < 2) (hW : 3 ≤ W) (x : ℤ) :
    IsMode (stripedPositiveSigneds W m) x ↔ x = 2 ^ (W - 1) / 3 ∨ x = 2 ^ (W - 1 + 1) / 3 := by
  have := StripedPositiveUnsigneds.isProbabilityMeasure (W := W - 1) hm1 (by omega)
  rw [stripedPositiveSigneds, NatCast.isMode_map,
    StripedPositiveUnsigneds.isMode_iff_of_lt_two hm1 hm2 (by omega), and_or_left,
    toNat_eq_div_three_iff, toNat_eq_div_three_iff]
  simp only [Nat.cast_pow, Nat.cast_ofNat]

/-- **The modes for `m = 2`** are all the values. -/
theorem isMode_iff_of_eq_two (hW : 2 ≤ W) (x : ℤ) :
    IsMode (stripedPositiveSigneds W 2) x ↔ 1 ≤ x ∧ x < 2 ^ (W - 1) := by
  have := StripedPositiveUnsigneds.isProbabilityMeasure (W := W - 1) (m := 2) (by norm_num)
    (by omega)
  have e : ((2 ^ (W - 1) : ℕ) : ℤ) = (2 : ℤ) ^ (W - 1) := by push_cast; rfl
  rw [stripedPositiveSigneds, NatCast.isMode_map,
    StripedPositiveUnsigneds.isMode_iff_of_eq_two (by omega), ← e]
  omega

/-- **The mean** is `(2^(W−1) − 1)/(2(1 − p))`. -/
theorem mean_eq (hm : 1 < m) (hW : 2 ≤ W) :
    ∫ x, intVal x ∂(stripedPositiveSigneds W m)
      = (2 ^ (W - 1) - 1) / (2 * (1 - stripedZeroProb m (W - 1))) := by
  rw [stripedPositiveSigneds, NatCast.mean_map, StripedPositiveUnsigneds.mean_eq hm (by omega)]

/-- **The variance** is `V/q − μ² p/q²`, with `μ`, `V` the mean and variance of the natural
signeds. -/
theorem variance_eq (hm : 1 < m) (hW : 2 ≤ W) :
    variance intVal (stripedPositiveSigneds W m)
      = variance intVal (stripedNaturalSigneds W m) / (1 - stripedZeroProb m (W - 1))
        - ((2 ^ (W - 1) - 1) / 2) ^ 2 * stripedZeroProb m (W - 1)
          / (1 - stripedZeroProb m (W - 1)) ^ 2 := by
  rw [stripedPositiveSigneds, stripedNaturalSigneds, NatCast.variance_map,
    NatCast.variance_map, StripedPositiveUnsigneds.variance_eq hm (by omega)]

/-- **The third central moment** is `μ p (μ² (1 + p) − 3 q V)/q³`. -/
theorem centralMoment_three_eq (hm : 1 < m) (hW : 2 ≤ W) :
    centralMoment intVal 3 (stripedPositiveSigneds W m)
      = (2 ^ (W - 1) - 1) / 2 * stripedZeroProb m (W - 1)
        * (((2 ^ (W - 1) - 1) / 2) ^ 2 * (1 + stripedZeroProb m (W - 1))
          - 3 * (1 - stripedZeroProb m (W - 1)) * variance intVal (stripedNaturalSigneds W m))
        / (1 - stripedZeroProb m (W - 1)) ^ 3 := by
  rw [stripedPositiveSigneds, stripedNaturalSigneds, NatCast.centralMoment_map,
    NatCast.variance_map, StripedPositiveUnsigneds.centralMoment_three_eq hm (by omega)]

/-- **The fourth central moment** is `μ₄/q + 6 μ² p² V/q³ − μ⁴ p (1 + p + p²)/q⁴`. -/
theorem centralMoment_four_eq (hm : 1 < m) (hW : 2 ≤ W) :
    centralMoment intVal 4 (stripedPositiveSigneds W m)
      = centralMoment intVal 4 (stripedNaturalSigneds W m) / (1 - stripedZeroProb m (W - 1))
        + 6 * ((2 ^ (W - 1) - 1) / 2) ^ 2 * stripedZeroProb m (W - 1) ^ 2
          * variance intVal (stripedNaturalSigneds W m) / (1 - stripedZeroProb m (W - 1)) ^ 3
        - ((2 ^ (W - 1) - 1) / 2) ^ 4 * stripedZeroProb m (W - 1)
          * (1 + stripedZeroProb m (W - 1) + stripedZeroProb m (W - 1) ^ 2)
          / (1 - stripedZeroProb m (W - 1)) ^ 4 := by
  rw [stripedPositiveSigneds, stripedNaturalSigneds, NatCast.centralMoment_map,
    NatCast.centralMoment_map, NatCast.variance_map,
    StripedPositiveUnsigneds.centralMoment_four_eq hm (by omega)]

/-- **The medians, for every `m`**: with `a = stripedPositiveMedian m (W − 1)` the least value
whose cumulative striped probability reaches `(1 + p)/2`, the only median is `a`, or `[a, a + 1]`
when that probability is exactly `(1 + p)/2`. -/
theorem isMedian_iff (hm : 1 < m) (hW : 2 ≤ W) (t : ℝ) :
    IsMedian intVal (stripedPositiveSigneds W m) t ↔
      (stripedPositiveMedian m (W - 1) : ℝ) ≤ t ∧
        t ≤ stripedPositiveMedian m (W - 1)
          + (if stripedCdf m (W - 1) (stripedPositiveMedian m (W - 1))
                = (1 + stripedZeroProb m (W - 1)) / 2
              then 1 else 0) := by
  rw [stripedPositiveSigneds, NatCast.isMedian_map,
    StripedPositiveUnsigneds.isMedian_iff hm (by omega)]

/-- **For `W = 2`** the only value, and the only median, is `1`. -/
theorem isMedian_iff_two (hm : 1 < m) (t : ℝ) :
    IsMedian intVal (stripedPositiveSigneds 2 m) t ↔ t = 1 := by
  rw [stripedPositiveSigneds, NatCast.isMedian_map]
  exact StripedPositiveUnsigneds.isMedian_iff_one hm t

/-- **The only median for `m < 3`** (`W ≥ 3`) is `2^(W−2)`. -/
theorem isMedian_iff_of_lt_three (hm : 1 < m) (hm3 : m < 3) (hW : 3 ≤ W) (t : ℝ) :
    IsMedian intVal (stripedPositiveSigneds W m) t ↔ t = 2 ^ (W - 2) := by
  have h := StripedPositiveUnsigneds.isMedian_iff_of_lt_three (W := W - 1) hm hm3 (by omega) t
  rw [show W - 1 - 1 = W - 2 by omega] at h
  rw [stripedPositiveSigneds, NatCast.isMedian_map, h]

/-- **The medians for `m = 3`** (`W ≥ 3`) are exactly the reals in `[2^(W−2), 2^(W−2) + 1]`. -/
theorem isMedian_iff_of_eq_three (hW : 3 ≤ W) (t : ℝ) :
    IsMedian intVal (stripedPositiveSigneds W 3) t
      ↔ 2 ^ (W - 2) ≤ t ∧ t ≤ 2 ^ (W - 2) + 1 := by
  have h := StripedPositiveUnsigneds.isMedian_iff_of_eq_three (W := W - 1) (by omega) t
  rw [show W - 1 - 1 = W - 2 by omega] at h
  rw [stripedPositiveSigneds, NatCast.isMedian_map, h]

/-- **For `m > 3`** (`W ≥ 3`) every median is at least `2^(W−2) + 1`. -/
theorem le_of_isMedian_of_three_lt (hm3 : 3 < m) (hW : 3 ≤ W) {t : ℝ}
    (ht : IsMedian intVal (stripedPositiveSigneds W m) t) : 2 ^ (W - 2) + 1 ≤ t := by
  rw [stripedPositiveSigneds, NatCast.isMedian_map] at ht
  have h := StripedPositiveUnsigneds.le_of_isMedian_of_three_lt (W := W - 1) hm3 (by omega) ht
  rwa [show W - 1 - 1 = W - 2 by omega] at h

end StripedPositiveSigneds

namespace StripedNegativeSigneds

open StripedBits

variable {W : ℕ} {m : ℝ}

theorem isProbabilityMeasure (hm : 1 < m) : IsProbabilityMeasure (stripedNegativeSigneds W m) :=
  have := StripedNaturalSigneds.isProbabilityMeasure (W := W) hm
  (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr this

/-- Integrals are striped expectations of the shifted function. -/
theorem integral_eq (hm : 1 < m) (g : ℤ → ℝ) :
    ∫ x, g x ∂(stripedNegativeSigneds W m)
      = StripedBits.expect m (W - 1) fun x => g ((x : ℤ) - 2 ^ (W - 1)) := by
  unfold stripedNegativeSigneds
  rw [integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable, StripedNaturalSigneds.integral_eq hm]

/-- **The point probabilities**: `P(x) = P_natural(x + 2^(W−1))`. -/
theorem measure_singleton (x : ℤ) :
    stripedNegativeSigneds W m {x} = stripedNaturalSigneds W m {x + 2 ^ (W - 1)} :=
  map_sub_singleton _ _ x

/-- **The modes for `m > 2`** are the minimum `−2^(W−1)` and `−1`. -/
theorem isMode_iff_of_two_lt (hm : 2 < m) (hW : 2 ≤ W) (x : ℤ) :
    IsMode (stripedNegativeSigneds W m) x ↔ x = -2 ^ (W - 1) ∨ x = -1 := by
  rw [stripedNegativeSigneds, isMode_map_sub,
    StripedNaturalSigneds.isMode_iff_of_two_lt hm hW]
  omega

/-- **The modes for `1 < m < 2`** are the values whose low bits alternate. -/
theorem isMode_iff_of_lt_two (hm1 : 1 < m) (hm2 : m < 2) (hW : 2 ≤ W) (x : ℤ) :
    IsMode (stripedNegativeSigneds W m) x
      ↔ x = 2 ^ (W - 1) / 3 - 2 ^ (W - 1) ∨ x = 2 ^ (W - 1 + 1) / 3 - 2 ^ (W - 1) := by
  rw [stripedNegativeSigneds, isMode_map_sub,
    StripedNaturalSigneds.isMode_iff_of_lt_two hm1 hm2 hW]
  omega

/-- **The modes for `m = 2`** are all the values. -/
theorem isMode_iff_of_eq_two (W : ℕ) (x : ℤ) :
    IsMode (stripedNegativeSigneds W 2) x ↔ -2 ^ (W - 1) ≤ x ∧ x < 0 := by
  rw [stripedNegativeSigneds, isMode_map_sub, StripedNaturalSigneds.isMode_iff_of_eq_two]
  omega

/-- **The medians** are exactly the reals in `[−2^(W−2) − 1, −2^(W−2)]`. -/
theorem isMedian_iff (hm : 1 < m) (hW : 2 ≤ W) (t : ℝ) :
    IsMedian intVal (stripedNegativeSigneds W m) t
      ↔ -2 ^ (W - 2) - 1 ≤ t ∧ t ≤ -2 ^ (W - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, W = k + 2 := ⟨W - 2, by omega⟩
  rw [stripedNegativeSigneds, isMedian_map_sub,
    StripedNaturalSigneds.isMedian_iff hm (by omega)]
  simp only [show k + 2 - 1 = k + 1 from rfl, Nat.add_sub_cancel]
  have h2 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
  push_cast
  rw [h2]
  constructor <;> rintro ⟨h1, h3⟩ <;> constructor <;> linarith

/-- **The mean** is `−(2^(W−1) + 1)/2`. -/
theorem mean_eq (hm : 1 < m) (hW : 2 ≤ W) :
    ∫ x, intVal x ∂(stripedNegativeSigneds W m) = -(2 ^ (W - 1) + 1) / 2 := by
  have hmean := StripedNaturalSigneds.mean_eq (W := W) hm hW
  rw [StripedNaturalSigneds.integral_eq hm] at hmean
  rw [integral_eq hm, show (fun x : ℕ => intVal ((x : ℤ) - 2 ^ (W - 1)))
      = fun x : ℕ => intVal (x : ℤ) + -(2 ^ (W - 1)) * 1 by
    funext x; simp only [intVal]; push_cast; ring,
    expect_add, expect_const_mul, expect_const, hmean]
  ring

/-- The central moments are those of the natural signeds: a shift does not change them. -/
theorem centralMoment_eq_natural (hm : 1 < m) (hW : 2 ≤ W) (p : ℕ) :
    centralMoment intVal p (stripedNegativeSigneds W m)
      = centralMoment intVal p (stripedNaturalSigneds W m) := by
  unfold centralMoment
  simp only [Pi.pow_apply, Pi.sub_apply]
  rw [mean_eq hm hW, StripedNaturalSigneds.mean_eq hm hW, integral_eq hm,
    StripedNaturalSigneds.integral_eq hm]
  unfold StripedBits.expect
  refine sum_congr rfl fun x _ => ?_
  beta_reduce
  congr 2
  simp only [intVal]
  push_cast
  ring

/-- **The central moments** are those of the striped low bits: a shift does not change them. -/
theorem centralMoment_eq (hm : 1 < m) (hW : 2 ≤ W) (p : ℕ) :
    centralMoment intVal p (stripedNegativeSigneds W m)
      = centralMoment natVal p (stripedBits (W - 1) m) := by
  rw [centralMoment_eq_natural hm hW, stripedNaturalSigneds, NatCast.centralMoment_map]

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
    variance intVal (stripedNegativeSigneds W m) = variance natVal (stripedBits (W - 1) m) := by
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
