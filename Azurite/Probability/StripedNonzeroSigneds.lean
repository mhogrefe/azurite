/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.StripedSigneds
public import Azurite.Probability.StripedPositiveUnsigneds
public import Azurite.Probability.CondNonzero
public import Azurite.Probability.UniformNonzeroSigned

@[expose] public section

/-!
# The striped distribution on the nonzero values of a signed type

Malachite's `striped_random_nonzero_signeds` on a signed type of width `W ≥ 1`, with mean run
length `m > 1`, is `striped_random_signeds` with the zeros dropped:
`stripedNonzeroSigneds W m = condNonzero (stripedSigneds W m)`. With
`p = stripedSignedZeroProb m W` the probability of `0` under `stripedSigneds W m` (half the
striped weight of `W − 1` zero bits: `(1/4)(1 − 1/m)^(W−2)` for `W ≥ 2`, `zeroProb_eq`),
`q = 1 − p`, and `V`, `μ₄` the variance and fourth central moment of `stripedSigneds W m`
(`Azurite.Probability.StripedSigneds`), whose mean is `−1/2` and third central moment `0`:

* `P(x) = P_signed(x)/q` for `x ≠ 0` (`measureReal_singleton`);
* `m = 2` gives the uniform distribution on the nonzero values (`eq_uniformNonzeroSigned`);
* the modes are the maximum `2^(W−1) − 1`, the minimum `−2^(W−1)` and `−1` for `m > 2`
  (`isMode_iff_of_two_lt`), the nonzero values with alternating low bits for `m < 2`
  (`isMode_iff_of_lt_two`), and every nonzero value for `m = 2` (`isMode_iff_of_eq_two`);
* the only median is `−1` (`isMedian_iff`): dropping `0` leaves less than half the mass at the
  positive values, and `−1` has the probability that `0` had;
* the mean is `−1/(2q)` (`mean_eq`);
* the variance is `V/q − p/(4q²)` (`variance_eq`);
* the third central moment is `−p ((1 + p)/4 − 3 q V)/(2 q³)` (`centralMoment_three_eq`);
* the fourth central moment is `μ₄/q + 3 p² V/(2 q³) − p (1 + p + p²)/(16 q⁴)`
  (`centralMoment_four_eq`).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Azurite.Probability

/-- The probability of `0` under `stripedSigneds W m`: half the striped weight of `W − 1` zero
bits. -/
noncomputable def stripedSignedZeroProb (m : ℝ) (W : ℕ) : ℝ := stripedWeight m (W - 1) 0 / 2

/-- Malachite's `striped_random_nonzero_signeds` on a signed type of width `W`, with mean run
length `m`: the striped signed distribution conditioned on a nonzero value. -/
noncomputable def stripedNonzeroSigneds (W : ℕ) (m : ℝ) : Measure ℤ :=
  condNonzero (stripedSigneds W m)

namespace StripedNonzeroSigneds

open StripedBits

variable {W : ℕ} {m : ℝ}

/-! ### The probability of zero -/

theorem real_zero (hm : 1 < m) :
    (stripedSigneds W m).real {0} = stripedSignedZeroProb m W := by
  rw [StripedSigneds.measureReal_singleton hm, ite_eq_left le_rfl, Int.toNat_zero,
    stripedSignedZeroProb]

theorem zeroProb_pos (hm : 1 < m) : 0 < stripedSignedZeroProb m W :=
  div_pos (weight_pos hm _ _ (by positivity)) (by norm_num)

theorem zeroProb_le_half (hm : 1 < m) : stripedSignedZeroProb m W ≤ 1 / 2 := by
  unfold stripedSignedZeroProb
  have hle : stripedWeight m (W - 1) 0 ≤ 1 := by
    rcases Nat.eq_zero_or_pos (W - 1) with h | h
    · rw [h, weight_zero, ite_eq_left rfl]
    · have h' := StripedPositiveUnsigneds.zeroProb_le_half (W := W - 1) hm
      rw [StripedPositiveUnsigneds.weight_zero_eq h]
      linarith
  linarith

/-- For `W ≥ 2` the probability of `0` is `(1/4)(1 − 1/m)^(W−2)`. -/
theorem zeroProb_eq (hW : 2 ≤ W) : stripedSignedZeroProb m W = 1 / 4 * (1 - 1 / m) ^ (W - 2) := by
  rw [stripedSignedZeroProb, StripedPositiveUnsigneds.weight_zero_eq (by omega), stripedZeroProb,
    show W - 1 - 1 = W - 2 by omega]
  ring

theorem real_zero_lt_one (hm : 1 < m) : (stripedSigneds W m).real {0} < 1 := by
  have := zeroProb_le_half (W := W) hm
  rw [real_zero hm]; linarith

theorem integrable (g : ℤ → ℝ) : Integrable g (stripedSigneds W m) :=
  StripedSignBits.integrable g

/-! ### Probabilities -/

instance : IsFiniteMeasure (stripedNonzeroSigneds W m) := by
  unfold stripedNonzeroSigneds condNonzero; infer_instance

theorem isProbabilityMeasure (hm : 1 < m) : IsProbabilityMeasure (stripedNonzeroSigneds W m) :=
  have := StripedSigneds.isProbabilityMeasure (W := W) hm
  CondNonzero.isProbabilityMeasure (real_zero_lt_one hm)

/-- **The probability of a set**: its striped signed probability, less that of `0` if it
contains `0`, divided by `q`. -/
theorem measureReal_eq (hm : 1 < m) (s : Set ℤ) :
    (stripedNonzeroSigneds W m).real s
      = ((stripedSigneds W m).real s - stripedSignedZeroProb m W * s.indicator 1 0)
        / (1 - stripedSignedZeroProb m W) := by
  have := StripedSigneds.isProbabilityMeasure (W := W) hm
  rw [stripedNonzeroSigneds, CondNonzero.measureReal_eq, real_zero hm]

/-- **The point probabilities**: `0` at `0`, and `P_signed(x)/q` elsewhere. -/
theorem measureReal_singleton (hm : 1 < m) (x : ℤ) :
    (stripedNonzeroSigneds W m).real {x}
      = if x = 0 then 0 else (stripedSigneds W m).real {x} / (1 - stripedSignedZeroProb m W) := by
  have := StripedSigneds.isProbabilityMeasure (W := W) hm
  rw [stripedNonzeroSigneds, CondNonzero.measureReal_singleton, real_zero hm]

/-- **`m = 2` is the uniform distribution** on the nonzero values (`random_nonzero_signeds`). -/
theorem eq_uniformNonzeroSigned (hW : 2 ≤ W) :
    stripedNonzeroSigneds W 2 = uniformNonzeroSigned W := by
  have hm : (1 : ℝ) < 2 := by norm_num
  have := StripedSigneds.isProbabilityMeasure (W := W) hm
  have h2W : (4 : ℝ) ≤ 2 ^ W :=
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ W := pow_le_pow_right₀ (by norm_num) hW
  have hpt : ∀ x : ℤ, (stripedSigneds W 2).real {x}
      = if -2 ^ (W - 1) ≤ x ∧ x < 2 ^ (W - 1) then ((2 : ℝ) ^ W)⁻¹ else 0 := by
    intro x
    rw [StripedSigneds.eq_uniformSigned (by omega), Measure.real,
      UniformSigned.measure_singleton (by omega)]
    split_ifs
    · rw [ENNReal.toReal_inv, ENNReal.toReal_pow]; rfl
    · rfl
  have hp : stripedSignedZeroProb 2 W = ((2 : ℝ) ^ W)⁻¹ := by
    have hpos : (0 : ℤ) < 2 ^ (W - 1) := by positivity
    rw [← real_zero hm, hpt, ite_eq_left (by omega)]
  have hnat : (0 : ℝ) < ((2 ^ W - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; linarith
  have hval : ((2 : ℝ) ^ W)⁻¹ / (1 - ((2 : ℝ) ^ W)⁻¹) = (((2 ^ W - 1 : ℕ) : ℝ))⁻¹ := by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    have h1 : (2 : ℝ) ^ W ≠ 0 := by positivity
    have h3 : (2 : ℝ) ^ W - 1 ≠ 0 := by linarith
    field_simp
  refine Measure.ext_iff_singleton.mpr fun x => ?_
  rw [UniformNonzeroSigned.measure_singleton hW, ← ofReal_measureReal,
    measureReal_singleton hm, hpt, hp]
  by_cases h0 : x = 0
  · rw [ite_eq_left h0, ite_eq_right (by tauto), ENNReal.ofReal_zero]
  · rw [ite_eq_right h0]
    by_cases hr : -2 ^ (W - 1) ≤ x ∧ x < 2 ^ (W - 1)
    · rw [ite_eq_left hr, ite_eq_left (by tauto), hval, ENNReal.ofReal_inv_of_pos hnat,
        ENNReal.ofReal_natCast]
    · rw [ite_eq_right hr, ite_eq_right (by tauto), zero_div, ENNReal.ofReal_zero]

/-! ### Modes -/

/-- **The modes for `m > 2`** (`W ≥ 2`) are the maximum `2^(W−1) − 1`, the minimum `−2^(W−1)`
and `−1`. -/
theorem isMode_iff_of_two_lt (hm : 2 < m) (hW : 2 ≤ W) (x : ℤ) :
    IsMode (stripedNonzeroSigneds W m) x
      ↔ x = 2 ^ (W - 1) - 1 ∨ x = -2 ^ (W - 1) ∨ x = -1 := by
  have hm1 : 1 < m := by linarith
  have := StripedSigneds.isProbabilityMeasure (W := W) hm1
  have h2 : (2 : ℤ) ≤ 2 ^ (W - 1) :=
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (W - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [stripedNonzeroSigneds, CondNonzero.isMode_iff (real_zero_lt_one hm1) (x₀ := -1)
    (by norm_num) ((StripedSigneds.isMode_iff_of_two_lt hm hW _).mpr (by tauto)),
    StripedSigneds.isMode_iff_of_two_lt hm hW]
  omega

/-- **The modes for `1 < m < 2`** (`W ≥ 2`) are the nonzero values whose low `W − 1` bits
alternate. -/
theorem isMode_iff_of_lt_two (hm1 : 1 < m) (hm2 : m < 2) (hW : 2 ≤ W) (x : ℤ) :
    IsMode (stripedNonzeroSigneds W m) x ↔ x ≠ 0 ∧
      (x = 2 ^ (W - 1) / 3 ∨ x = 2 ^ (W - 1 + 1) / 3 ∨
        x = 2 ^ (W - 1) / 3 - 2 ^ (W - 1) ∨ x = 2 ^ (W - 1 + 1) / 3 - 2 ^ (W - 1)) := by
  have := StripedSigneds.isProbabilityMeasure (W := W) hm1
  have h4 : (4 : ℤ) ≤ 2 ^ (W - 1 + 1) :=
    calc (4 : ℤ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (W - 1 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [stripedNonzeroSigneds, CondNonzero.isMode_iff (real_zero_lt_one hm1)
    (x₀ := 2 ^ (W - 1 + 1) / 3) (by omega)
    ((StripedSigneds.isMode_iff_of_lt_two hm1 hm2 hW _).mpr (by tauto)),
    StripedSigneds.isMode_iff_of_lt_two hm1 hm2 hW]

/-- **The modes for `m = 2`** are all the nonzero values. -/
theorem isMode_iff_of_eq_two (W : ℕ) (x : ℤ) :
    IsMode (stripedNonzeroSigneds W 2) x ↔ x ≠ 0 ∧ -2 ^ (W - 1) ≤ x ∧ x < 2 ^ (W - 1) := by
  have hm : (1 : ℝ) < 2 := by norm_num
  have := StripedSigneds.isProbabilityMeasure (W := W) hm
  have hpos : (0 : ℤ) < 2 ^ (W - 1) := by positivity
  rw [stripedNonzeroSigneds, CondNonzero.isMode_iff (real_zero_lt_one hm) (x₀ := -1)
    (by norm_num) ((StripedSigneds.isMode_iff_of_eq_two W _).mpr (by omega)),
    StripedSigneds.isMode_iff_of_eq_two]

/-! ### Medians -/

/-- **The only median** is `−1`. -/
theorem isMedian_iff (hm : 1 < m) (t : ℝ) :
    IsMedian intVal (stripedNonzeroSigneds W m) t ↔ t = -1 := by
  have := isProbabilityMeasure (W := W) hm
  have := StripedSigneds.isProbabilityMeasure (W := W) hm
  have hp := zeroProb_pos (W := W) hm
  have hp2 := zeroProb_le_half (W := W) hm
  have hq : 0 < 1 - stripedSignedZeroProb m W := by linarith
  have hneg : (stripedSigneds W m).real {y | y < 0} = 1 / 2 := StripedSignBits.measureReal_neg hm
  have hm1 : (stripedSigneds W m).real {(-1 : ℤ)} = stripedSignedZeroProb m W := by
    have h := StripedSigneds.measureReal_compl (W := W) hm 0
    rw [sub_zero] at h
    rw [h, real_zero hm]
  have hlt : (stripedSigneds W m).real {y | y < -1} = 1 / 2 - stripedSignedZeroProb m W := by
    have hu := measureReal_union (μ := stripedSigneds W m) (s₁ := {y | y < -1}) (s₂ := {-1})
      (by rw [Set.disjoint_singleton_right]; simp) (measurableSet_singleton _)
    rw [show ({y : ℤ | y < -1} ∪ {-1} : Set ℤ) = {y | y < 0} by
      ext y; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]; omega,
      hneg, hm1] at hu
    linarith
  have hgt : (stripedSigneds W m).real {y | -1 < y} = 1 / 2 := by
    rw [show {y : ℤ | -1 < y} = {y | y < 0}ᶜ by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]; omega,
      probReal_compl_eq_one_sub MeasurableSet.of_discrete, hneg]
    norm_num
  have hlow : (stripedNonzeroSigneds W m).real {y | y < ((-1 : ℤ))} < 1 / 2 := by
    rw [measureReal_eq hm, hlt, Set.indicator_of_notMem (by simp), mul_zero, sub_zero,
      div_lt_iff₀ hq]
    linarith
  have hhigh : (stripedNonzeroSigneds W m).real {y | ((-1 : ℤ)) < y} < 1 / 2 := by
    rw [measureReal_eq hm, hgt, Set.indicator_of_mem (by simp), Pi.one_apply, mul_one,
      div_lt_iff₀ hq]
    linarith
  have h := isMedian_iff_eq hlow hhigh t
  simpa using h

/-! ### Mean and central moments -/

/-- **The mean** is `−1/(2q)`. -/
theorem mean_eq (hm : 1 < m) :
    ∫ x, intVal x ∂(stripedNonzeroSigneds W m) = -1 / (2 * (1 - stripedSignedZeroProb m W)) := by
  have := StripedSigneds.isProbabilityMeasure (W := W) hm
  rw [stripedNonzeroSigneds, CondNonzero.mean_eq integrable, StripedSigneds.mean_eq hm,
    real_zero hm, div_div]

/-- **The variance** is `V/q − p/(4q²)`. -/
theorem variance_eq (hm : 1 < m) :
    variance intVal (stripedNonzeroSigneds W m)
      = variance intVal (stripedSigneds W m) / (1 - stripedSignedZeroProb m W)
        - stripedSignedZeroProb m W / (4 * (1 - stripedSignedZeroProb m W) ^ 2) := by
  have := StripedSigneds.isProbabilityMeasure (W := W) hm
  rw [stripedNonzeroSigneds, CondNonzero.variance_eq (real_zero_lt_one hm) integrable,
    StripedSigneds.mean_eq hm, real_zero hm]
  have hq : 1 - stripedSignedZeroProb m W ≠ 0 := by
    have := zeroProb_le_half (W := W) hm
    linarith
  generalize variance intVal (stripedSigneds W m) = V
  generalize stripedSignedZeroProb m W = p at hq ⊢
  field_simp
  ring

/-- **The third central moment** is `−p ((1 + p)/4 − 3 q V)/(2 q³)`. -/
theorem centralMoment_three_eq (hm : 1 < m) :
    centralMoment intVal 3 (stripedNonzeroSigneds W m)
      = -stripedSignedZeroProb m W
        * ((1 + stripedSignedZeroProb m W) / 4
          - 3 * (1 - stripedSignedZeroProb m W) * variance intVal (stripedSigneds W m))
        / (2 * (1 - stripedSignedZeroProb m W) ^ 3) := by
  have := StripedSigneds.isProbabilityMeasure (W := W) hm
  have h3 : centralMoment intVal 3 (stripedSigneds W m) = 0 :=
    StripedSignBits.centralMoment_three_eq hm
  rw [stripedNonzeroSigneds, CondNonzero.centralMoment_three_eq (real_zero_lt_one hm) integrable,
    StripedSigneds.mean_eq hm, real_zero hm, h3]
  have hq : 1 - stripedSignedZeroProb m W ≠ 0 := by
    have := zeroProb_le_half (W := W) hm
    linarith
  generalize variance intVal (stripedSigneds W m) = V
  generalize centralMoment intVal 4 (stripedSigneds W m) = D
  generalize stripedSignedZeroProb m W = p at hq ⊢
  field_simp
  ring

/-- **The fourth central moment** is `μ₄/q + 3 p² V/(2 q³) − p (1 + p + p²)/(16 q⁴)`. -/
theorem centralMoment_four_eq (hm : 1 < m) :
    centralMoment intVal 4 (stripedNonzeroSigneds W m)
      = centralMoment intVal 4 (stripedSigneds W m) / (1 - stripedSignedZeroProb m W)
        + 3 * stripedSignedZeroProb m W ^ 2 * variance intVal (stripedSigneds W m)
          / (2 * (1 - stripedSignedZeroProb m W) ^ 3)
        - stripedSignedZeroProb m W
          * (1 + stripedSignedZeroProb m W + stripedSignedZeroProb m W ^ 2)
          / (16 * (1 - stripedSignedZeroProb m W) ^ 4) := by
  have := StripedSigneds.isProbabilityMeasure (W := W) hm
  have h3 : centralMoment intVal 3 (stripedSigneds W m) = 0 :=
    StripedSignBits.centralMoment_three_eq hm
  rw [stripedNonzeroSigneds, CondNonzero.centralMoment_four_eq (real_zero_lt_one hm) integrable,
    StripedSigneds.mean_eq hm, real_zero hm, h3]
  have hq : 1 - stripedSignedZeroProb m W ≠ 0 := by
    have := zeroProb_le_half (W := W) hm
    linarith
  generalize variance intVal (stripedSigneds W m) = V
  generalize centralMoment intVal 4 (stripedSigneds W m) = D
  generalize stripedSignedZeroProb m W = p at hq ⊢
  field_simp
  ring

/-- The excess kurtosis in terms of the fourth central moment and the variance. -/
theorem excessKurtosis_eq (W : ℕ) (m : ℝ) :
    excessKurtosis intVal (stripedNonzeroSigneds W m)
      = centralMoment intVal 4 (stripedNonzeroSigneds W m)
        / variance intVal (stripedNonzeroSigneds W m) ^ 2 - 3 := by
  rw [excessKurtosis, stdDev, show (4 : ℕ) = 2 * 2 from rfl, pow_mul,
    Real.sq_sqrt (variance_nonneg _ _)]

end StripedNonzeroSigneds

end Azurite.Probability
