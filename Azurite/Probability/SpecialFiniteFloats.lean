/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.SpecialPositiveFiniteFloats

@[expose] public section

/-!
# Special random finite floats: negative, nonzero, and all

Three generators built on `special_random_positive_finite_primitive_floats` (`pos` below, the
distribution `specialPositiveFiniteFloats F mₑ mₚ` on the triples `(s, p, x)`):

* `specialNegativeFiniteFloats F mₑ mₚ`: Malachite's
  `special_random_negative_finite_primitive_floats`, the negation of `pos`;
* `specialNonzeroFiniteFloats F mₑ mₚ`: `special_random_nonzero_finite_primitive_floats`, a
  value of `pos` with an independent fair sign;
* `specialFiniteFloats F mₑ mₚ z`: `special_random_finite_primitive_floats` with zero
  probability `z ∈ [0, 1]`: with probability `z` a zero, `+0` or `−0` with equal probability,
  and otherwise a nonzero finite float as above.

The sample space is `SpecialSignedFloatIndex`: a sign (`true` for positive) and a triple; the
two zeros are the triples of precision `0` (`specialZero`). `specialSignedFloatValue` is the
value.

**Results.**

* All three are probability distributions, and expectations reduce to those of `pos`
  (`integral_eq`). The triple, and so the sci-exponent and the precision, has the distribution
  it has under `pos` (`integral_index`); for `specialFiniteFloats` this holds given that the
  float is not a zero. So the exact mean absolute sci-exponent and mean precision are those of
  `SpecialPositiveFiniteFloats`.
* Negative: the mean value is minus that of `pos` (`mean_value_eq`).
* Nonzero: the sign is fair (`real_sign`), the mean value is `0`, the mean absolute value is the
  mean of `pos`, and `0` is a median (`isMedian_zero`).
* All finite floats: a zero has probability `z`, each of `+0` and `−0` probability `z/2`
  (`real_zero`, `real_singleton_zero`); the mean value is `0` and the mean absolute value is
  `(1 − z)` times the mean of `pos`; for `z > 0` the median is exactly `0` (`isMedian_iff`).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Azurite.Probability

/-- The sample space of the signed generators: a sign (`true` for positive) and a triple
`(s, p, x)`; precision `p = 0` stands for a zero. -/
abbrev SpecialSignedFloatIndex := Bool × SpecialFloatIndex

/-- The zero of sign `σ`. -/
def specialZero (σ : Bool) : SpecialSignedFloatIndex := (σ, 0, 0, 0)

/-- The value: `0` at precision `0`, and `± mantissa · 2^(s − p + 1)` otherwise. -/
noncomputable def specialSignedFloatValue (ω : SpecialSignedFloatIndex) : ℝ :=
  if ω.2.2.1 = 0 then 0 else (if ω.1 then 1 else -1) * specialFloatValue ω.2

/-- Malachite's `special_random_negative_finite_primitive_floats`. -/
noncomputable def specialNegativeFiniteFloats (F : FloatFormat) (mₑ mₚ : ℝ≥0) :
    Measure SpecialSignedFloatIndex :=
  (specialPositiveFiniteFloats F mₑ mₚ).map fun ω => (false, ω)

/-- Malachite's `special_random_nonzero_finite_primitive_floats`. -/
noncomputable def specialNonzeroFiniteFloats (F : FloatFormat) (mₑ mₚ : ℝ≥0) :
    Measure SpecialSignedFloatIndex :=
  (2⁻¹ : ℝ≥0∞) • (specialPositiveFiniteFloats F mₑ mₚ).map (fun ω => (true, ω))
    + (2⁻¹ : ℝ≥0∞) • (specialPositiveFiniteFloats F mₑ mₚ).map (fun ω => (false, ω))

/-- Malachite's `special_random_finite_primitive_floats`, with zero probability `z`. -/
noncomputable def specialFiniteFloats (F : FloatFormat) (mₑ mₚ : ℝ≥0) (z : ℝ) :
    Measure SpecialSignedFloatIndex :=
  ENNReal.ofReal (1 - z) • specialNonzeroFiniteFloats F mₑ mₚ
    + ENNReal.ofReal (z / 2) • Measure.dirac (specialZero true)
    + ENNReal.ofReal (z / 2) • Measure.dirac (specialZero false)

/-- At least half of the mass, in real terms. -/
theorem two_inv_le_iff_real {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (s : Set Ω) : (2⁻¹ : ℝ≥0∞) ≤ μ s ↔ 1 / 2 ≤ μ.real s := by
  rw [← ofReal_measureReal, show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp,
    ENNReal.ofReal_le_ofReal_iff measureReal_nonneg]

theorem specialFloatValue_nonneg (ω : SpecialFloatIndex) : 0 ≤ specialFloatValue ω :=
  mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg (by norm_num) _)

/-- A value at most `t < 0` is a negative nonzero float. -/
theorem specialSigned_of_le_neg {ω : SpecialSignedFloatIndex} {t : ℝ} (ht : t < 0)
    (h : specialSignedFloatValue ω ≤ t) : ω.1 = false ∧ ω.2.2.1 ≠ 0 := by
  unfold specialSignedFloatValue at h
  have hv := specialFloatValue_nonneg ω.2
  by_cases hp : ω.2.2.1 = 0
  · rw [ite_eq_left hp] at h; linarith
  · rw [ite_eq_right hp] at h
    refine ⟨?_, hp⟩
    by_contra hσ
    rw [ite_eq_left (by simpa using hσ), one_mul] at h
    linarith

/-- A value at least `t > 0` is a positive nonzero float. -/
theorem specialSigned_of_ge_pos {ω : SpecialSignedFloatIndex} {t : ℝ} (ht : 0 < t)
    (h : t ≤ specialSignedFloatValue ω) : ω.1 = true ∧ ω.2.2.1 ≠ 0 := by
  unfold specialSignedFloatValue at h
  have hv := specialFloatValue_nonneg ω.2
  by_cases hp : ω.2.2.1 = 0
  · rw [ite_eq_left hp] at h; linarith
  · rw [ite_eq_right hp] at h
    refine ⟨?_, hp⟩
    by_contra hσ
    rw [ite_eq_right hσ] at h
    linarith

theorem specialSigned_nonpos_of_false {ω : SpecialSignedFloatIndex} (h : ω.1 = false) :
    specialSignedFloatValue ω ≤ 0 := by
  unfold specialSignedFloatValue
  have hv := specialFloatValue_nonneg ω.2
  split_ifs <;> simp_all

theorem specialSigned_nonneg_of_true {ω : SpecialSignedFloatIndex} (h : ω.1 = true) :
    0 ≤ specialSignedFloatValue ω := by
  unfold specialSignedFloatValue
  have hv := specialFloatValue_nonneg ω.2
  split_ifs <;> simp_all

theorem specialSigned_of_prec_zero {ω : SpecialSignedFloatIndex} (h : ω.2.2.1 = 0) :
    specialSignedFloatValue ω = 0 := by
  unfold specialSignedFloatValue; rw [ite_eq_left h]

namespace SpecialPositiveFiniteFloats

variable (F : FloatFormat) (mₑ mₚ : ℝ≥0)

/-- Every function is integrable: the distribution has finitely many values. -/
theorem integrable {E : Type*} [NormedAddCommGroup E] (g : SpecialFloatIndex → E) :
    Integrable g (specialPositiveFiniteFloats F mₑ mₚ) := by
  unfold specialPositiveFiniteFloats
  exact integrable_finsetSum_measure.mpr fun s _ => integrable_finsetSum_measure.mpr fun j _ =>
    integrable_finsetSum_measure.mpr fun x _ =>
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Expectations depend only on the values at the triples of precision at least `1`. -/
theorem integral_congr_support (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth)
    {g g' : SpecialFloatIndex → ℝ} (h : ∀ ω : SpecialFloatIndex, ω.2.1 ≠ 0 → g ω = g' ω) :
    ∫ ω, g ω ∂(specialPositiveFiniteFloats F mₑ mₚ)
      = ∫ ω, g' ω ∂(specialPositiveFiniteFloats F mₑ mₚ) := by
  rw [integral_eq F mₑ mₚ hE hM, integral_eq F mₑ mₚ hE hM]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun x _ => ?_
  rw [h (s, j + 1, x) (Nat.succ_ne_zero j)]

end SpecialPositiveFiniteFloats

/-! ### Negative finite floats -/

namespace SpecialNegativeFiniteFloats

variable (F : FloatFormat) (mₑ mₚ : ℝ≥0)

theorem integral_eq (g : SpecialSignedFloatIndex → ℝ) :
    ∫ ω, g ω ∂(specialNegativeFiniteFloats F mₑ mₚ)
      = ∫ ω, g (false, ω) ∂(specialPositiveFiniteFloats F mₑ mₚ) :=
  integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable

/-- The triple has the distribution it has for the positive floats. -/
theorem integral_index (g : SpecialFloatIndex → ℝ) :
    ∫ ω, g ω.2 ∂(specialNegativeFiniteFloats F mₑ mₚ)
      = ∫ ω, g ω ∂(specialPositiveFiniteFloats F mₑ mₚ) :=
  integral_eq F mₑ mₚ fun ω => g ω.2

theorem isProbabilityMeasure (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) :
    IsProbabilityMeasure (specialNegativeFiniteFloats F mₑ mₚ) :=
  have := SpecialPositiveFiniteFloats.isProbabilityMeasure F mₑ mₚ hE hM
  (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr this

/-- **The mean value** is minus that of the positive floats. -/
theorem mean_value_eq (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) :
    ∫ ω, specialSignedFloatValue ω ∂(specialNegativeFiniteFloats F mₑ mₚ)
      = -∫ ω, specialFloatValue ω ∂(specialPositiveFiniteFloats F mₑ mₚ) := by
  rw [integral_eq, ← integral_neg]
  refine SpecialPositiveFiniteFloats.integral_congr_support F mₑ mₚ hE hM fun ω hω => ?_
  simp [specialSignedFloatValue, hω]

end SpecialNegativeFiniteFloats

/-! ### Nonzero finite floats -/

namespace SpecialNonzeroFiniteFloats

variable (F : FloatFormat) (mₑ mₚ : ℝ≥0)

theorem integrable (g : SpecialSignedFloatIndex → ℝ) :
    Integrable g (specialNonzeroFiniteFloats F mₑ mₚ) := by
  have h : ∀ σ : Bool, Integrable g
      ((specialPositiveFiniteFloats F mₑ mₚ).map fun ω => (σ, ω)) := fun σ =>
    (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
      (measurable_of_countable _).aemeasurable).mpr (SpecialPositiveFiniteFloats.integrable _ _ _ _)
  exact ((h true).smul_measure (by simp)).add_measure ((h false).smul_measure (by simp))

/-- Expectations: the average over the two signs. -/
theorem integral_eq (g : SpecialSignedFloatIndex → ℝ) :
    ∫ ω, g ω ∂(specialNonzeroFiniteFloats F mₑ mₚ)
      = (∫ ω, g (true, ω) ∂(specialPositiveFiniteFloats F mₑ mₚ)
        + ∫ ω, g (false, ω) ∂(specialPositiveFiniteFloats F mₑ mₚ)) / 2 := by
  have hi := integrable F mₑ mₚ g
  unfold specialNonzeroFiniteFloats at hi ⊢
  rw [integral_add_measure (integrable_add_measure.mp hi).1 (integrable_add_measure.mp hi).2,
    integral_smul_measure, integral_smul_measure,
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable,
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- The triple has the distribution it has for the positive floats. -/
theorem integral_index (g : SpecialFloatIndex → ℝ) :
    ∫ ω, g ω.2 ∂(specialNonzeroFiniteFloats F mₑ mₚ)
      = ∫ ω, g ω ∂(specialPositiveFiniteFloats F mₑ mₚ) := by
  rw [integral_eq]; ring

theorem isProbabilityMeasure (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) :
    IsProbabilityMeasure (specialNonzeroFiniteFloats F mₑ mₚ) := by
  have h0 := SpecialPositiveFiniteFloats.isProbabilityMeasure F mₑ mₚ hE hM
  have h1 := (Measure.isProbabilityMeasure_map_iff
    (f := fun ω : SpecialFloatIndex => ((true, ω) : SpecialSignedFloatIndex))
    (measurable_of_countable _).aemeasurable).mpr h0
  have h2 := (Measure.isProbabilityMeasure_map_iff
    (f := fun ω : SpecialFloatIndex => ((false, ω) : SpecialSignedFloatIndex))
    (measurable_of_countable _).aemeasurable).mpr h0
  constructor
  unfold specialNonzeroFiniteFloats
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  exact ENNReal.inv_two_add_inv_two

/-- Probabilities: the average over the two signs. -/
theorem real_eq (S : Set SpecialSignedFloatIndex) :
    (specialNonzeroFiniteFloats F mₑ mₚ).real S
      = ((specialPositiveFiniteFloats F mₑ mₚ).real {ω | ((true, ω) : SpecialSignedFloatIndex) ∈ S}
        + (specialPositiveFiniteFloats F mₑ mₚ).real
          {ω | ((false, ω) : SpecialSignedFloatIndex) ∈ S}) / 2 := by
  rw [← integral_indicator_one MeasurableSet.of_discrete, integral_eq,
    ← integral_indicator_one MeasurableSet.of_discrete,
    ← integral_indicator_one MeasurableSet.of_discrete]
  rfl

/-- **The sign is a fair coin.** -/
theorem real_sign (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (σ : Bool) :
    (specialNonzeroFiniteFloats F mₑ mₚ).real {ω | ω.1 = σ} = 1 / 2 := by
  have := SpecialPositiveFiniteFloats.isProbabilityMeasure F mₑ mₚ hE hM
  rw [real_eq]
  cases σ <;> simp

/-- **The mean value is `0`.** -/
theorem mean_value_eq (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) :
    ∫ ω, specialSignedFloatValue ω ∂(specialNonzeroFiniteFloats F mₑ mₚ) = 0 := by
  rw [integral_eq,
    SpecialPositiveFiniteFloats.integral_congr_support F mₑ mₚ hE hM
      (g := fun ω => specialSignedFloatValue (true, ω)) (g' := fun ω => specialFloatValue ω)
      fun ω hω => by simp [specialSignedFloatValue, hω],
    SpecialPositiveFiniteFloats.integral_congr_support F mₑ mₚ hE hM
      (g := fun ω => specialSignedFloatValue (false, ω)) (g' := fun ω => -specialFloatValue ω)
      fun ω hω => by simp [specialSignedFloatValue, hω],
    integral_neg]
  ring

/-- **The mean absolute value** is the mean of the positive floats. -/
theorem mean_abs_value_eq (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) :
    ∫ ω, |specialSignedFloatValue ω| ∂(specialNonzeroFiniteFloats F mₑ mₚ)
      = ∫ ω, specialFloatValue ω ∂(specialPositiveFiniteFloats F mₑ mₚ) := by
  have h : ∀ σ : Bool, ∫ ω, |specialSignedFloatValue (σ, ω)| ∂(specialPositiveFiniteFloats F mₑ mₚ)
      = ∫ ω, specialFloatValue ω ∂(specialPositiveFiniteFloats F mₑ mₚ) := fun σ =>
    SpecialPositiveFiniteFloats.integral_congr_support F mₑ mₚ hE hM fun ω hω => by
      have hv := specialFloatValue_nonneg ω
      cases σ <;> simp [specialSignedFloatValue, hω, abs_of_nonneg hv]
  rw [integral_eq F mₑ mₚ fun ω => |specialSignedFloatValue ω|, h true, h false]
  ring

/-- **`0` is a median.** -/
theorem isMedian_zero (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) :
    IsMedian specialSignedFloatValue (specialNonzeroFiniteFloats F mₑ mₚ) 0 := by
  have := isProbabilityMeasure F mₑ mₚ hE hM
  unfold IsMedian
  rw [two_inv_le_iff_real, two_inv_le_iff_real]
  constructor
  · rw [← real_sign F mₑ mₚ hE hM false]
    exact measureReal_mono fun ω hω => specialSigned_nonpos_of_false hω
  · rw [← real_sign F mₑ mₚ hE hM true]
    exact measureReal_mono fun ω hω => specialSigned_nonneg_of_true hω

end SpecialNonzeroFiniteFloats

/-! ### All finite floats -/

namespace SpecialFiniteFloats

variable (F : FloatFormat) (mₑ mₚ : ℝ≥0) {z : ℝ}

/-- Expectations: `(1 − z)` times that of the nonzero floats, plus `z/2` for each zero. -/
theorem integral_eq (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (g : SpecialSignedFloatIndex → ℝ) :
    ∫ ω, g ω ∂(specialFiniteFloats F mₑ mₚ z)
      = (1 - z) * ∫ ω, g ω ∂(specialNonzeroFiniteFloats F mₑ mₚ)
        + z / 2 * (g (specialZero true) + g (specialZero false)) := by
  have h1 : Integrable g (ENNReal.ofReal (1 - z) • specialNonzeroFiniteFloats F mₑ mₚ) :=
    (SpecialNonzeroFiniteFloats.integrable F mₑ mₚ g).smul_measure ENNReal.ofReal_ne_top
  have h2 : ∀ σ : Bool, Integrable g (ENNReal.ofReal (z / 2) • Measure.dirac (specialZero σ)) :=
    fun σ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  unfold specialFiniteFloats
  rw [integral_add_measure (h1.add_measure (h2 true)) (h2 false),
    integral_add_measure h1 (h2 true), integral_smul_measure, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  simp only [smul_eq_mul]
  ring

theorem isProbabilityMeasure (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) : IsProbabilityMeasure (specialFiniteFloats F mₑ mₚ z) := by
  have := SpecialNonzeroFiniteFloats.isProbabilityMeasure F mₑ mₚ hE hM
  constructor
  unfold specialFiniteFloats
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith),
    ← ENNReal.ofReal_add (by linarith) (by linarith), show 1 - z + z / 2 + z / 2 = 1 by ring,
    ENNReal.ofReal_one]

/-- Probabilities. -/
theorem real_eq (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (S : Set SpecialSignedFloatIndex) :
    (specialFiniteFloats F mₑ mₚ z).real S
      = (1 - z) * (specialNonzeroFiniteFloats F mₑ mₚ).real S
        + z / 2 * (S.indicator 1 (specialZero true) + S.indicator 1 (specialZero false)) := by
  rw [← integral_indicator_one MeasurableSet.of_discrete, integral_eq F mₑ mₚ hz0 hz1,
    integral_indicator_one MeasurableSet.of_discrete]

/-- Given a nonzero float, the triple has the distribution it has for the positive floats. -/
theorem integral_index (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (g : SpecialFloatIndex → ℝ) :
    ∫ ω, g ω.2 ∂(specialFiniteFloats F mₑ mₚ z)
      = (1 - z) * ∫ ω, g ω ∂(specialPositiveFiniteFloats F mₑ mₚ) + z * g (0, 0, 0) := by
  rw [integral_eq F mₑ mₚ hz0 hz1, SpecialNonzeroFiniteFloats.integral_index]
  simp only [specialZero]
  ring

/-- The nonzero floats give no mass to precision `0`. -/
theorem nonzero_real_prec_zero (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) :
    (specialNonzeroFiniteFloats F mₑ mₚ).real {ω | ω.2.2.1 = 0} = 0 := by
  rw [← integral_indicator_one MeasurableSet.of_discrete,
    SpecialNonzeroFiniteFloats.integral_eq,
    SpecialPositiveFiniteFloats.integral_congr_support F mₑ mₚ hE hM
      (g := fun ω => ({ω : SpecialSignedFloatIndex | ω.2.2.1 = 0}).indicator
        (1 : SpecialSignedFloatIndex → ℝ) (true, ω)) (g' := fun _ => 0)
      fun ω hω => by simp [Set.indicator, hω],
    SpecialPositiveFiniteFloats.integral_congr_support F mₑ mₚ hE hM
      (g := fun ω => ({ω : SpecialSignedFloatIndex | ω.2.2.1 = 0}).indicator
        (1 : SpecialSignedFloatIndex → ℝ) (false, ω)) (g' := fun _ => 0)
      fun ω hω => by simp [Set.indicator, hω]]
  simp

/-- **A zero has probability `z`.** -/
theorem real_zero (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (specialFiniteFloats F mₑ mₚ z).real {ω | ω.2.2.1 = 0} = z := by
  rw [real_eq F mₑ mₚ hz0 hz1, nonzero_real_prec_zero F mₑ mₚ hE hM]
  simp [specialZero]
  ring

/-- **Each of `+0` and `−0` has probability `z/2`.** -/
theorem real_singleton_zero (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) (σ : Bool) :
    (specialFiniteFloats F mₑ mₚ z).real {specialZero σ} = z / 2 := by
  have := SpecialNonzeroFiniteFloats.isProbabilityMeasure F mₑ mₚ hE hM
  have h0 : (specialNonzeroFiniteFloats F mₑ mₚ).real {specialZero σ} = 0 :=
    le_antisymm ((measureReal_mono fun ω hω => by
      rw [Set.mem_singleton_iff] at hω; rw [hω]; rfl).trans_eq
        (nonzero_real_prec_zero F mₑ mₚ hE hM)) measureReal_nonneg
  rw [real_eq F mₑ mₚ hz0 hz1, h0]
  cases σ <;> simp [specialZero]

/-- **The mean value is `0`.** -/
theorem mean_value_eq (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ∫ ω, specialSignedFloatValue ω ∂(specialFiniteFloats F mₑ mₚ z) = 0 := by
  rw [integral_eq F mₑ mₚ hz0 hz1, SpecialNonzeroFiniteFloats.mean_value_eq F mₑ mₚ hE hM]
  simp [specialSignedFloatValue, specialZero]

/-- **The mean absolute value** is `(1 − z)` times the mean of the positive floats. -/
theorem mean_abs_value_eq (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) :
    ∫ ω, |specialSignedFloatValue ω| ∂(specialFiniteFloats F mₑ mₚ z)
      = (1 - z) * ∫ ω, specialFloatValue ω ∂(specialPositiveFiniteFloats F mₑ mₚ) := by
  rw [integral_eq F mₑ mₚ hz0 hz1, SpecialNonzeroFiniteFloats.mean_abs_value_eq F mₑ mₚ hE hM]
  simp [specialSignedFloatValue, specialZero]

/-- **The median is exactly `0`** when zeros are generated (`z > 0`). -/
theorem isMedian_iff (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (hz0 : 0 < z) (hz1 : z ≤ 1)
    (t : ℝ) : IsMedian specialSignedFloatValue (specialFiniteFloats F mₑ mₚ z) t ↔ t = 0 := by
  have := isProbabilityMeasure F mₑ mₚ hE hM hz0.le hz1
  have := SpecialNonzeroFiniteFloats.isProbabilityMeasure F mₑ mₚ hE hM
  have hsign := SpecialNonzeroFiniteFloats.real_sign F mₑ mₚ hE hM
  -- a set of nonzero floats of one sign has probability at most `(1 − z)/2`
  have hside : ∀ σ : Bool, (specialFiniteFloats F mₑ mₚ z).real {ω | ω.1 = σ ∧ ω.2.2.1 ≠ 0}
      ≤ (1 - z) / 2 := by
    intro σ
    rw [real_eq F mₑ mₚ hz0.le hz1]
    have h1 : (specialNonzeroFiniteFloats F mₑ mₚ).real {ω | ω.1 = σ ∧ ω.2.2.1 ≠ 0} ≤ 1 / 2 := by
      rw [← hsign σ]
      exact measureReal_mono fun ω hω => hω.1
    have h2 : ({ω : SpecialSignedFloatIndex | ω.1 = σ ∧ ω.2.2.1 ≠ 0}).indicator
        (1 : SpecialSignedFloatIndex → ℝ) (specialZero true) = 0 := by simp [specialZero]
    have h3 : ({ω : SpecialSignedFloatIndex | ω.1 = σ ∧ ω.2.2.1 ≠ 0}).indicator
        (1 : SpecialSignedFloatIndex → ℝ) (specialZero false) = 0 := by simp [specialZero]
    rw [h2, h3]
    nlinarith
  -- a set containing one sign and the zeros has probability at least `(1 + z)/2`
  have hbig : ∀ σ : Bool, (1 + z) / 2
      ≤ (specialFiniteFloats F mₑ mₚ z).real {ω | ω.1 = σ ∨ ω.2.2.1 = 0} := by
    intro σ
    rw [real_eq F mₑ mₚ hz0.le hz1]
    have h1 : 1 / 2 ≤ (specialNonzeroFiniteFloats F mₑ mₚ).real {ω | ω.1 = σ ∨ ω.2.2.1 = 0} := by
      rw [← hsign σ]
      exact measureReal_mono fun ω hω => Or.inl hω
    have h2 : ({ω : SpecialSignedFloatIndex | ω.1 = σ ∨ ω.2.2.1 = 0}).indicator
        (1 : SpecialSignedFloatIndex → ℝ) (specialZero true) = 1 := by simp [specialZero]
    have h3 : ({ω : SpecialSignedFloatIndex | ω.1 = σ ∨ ω.2.2.1 = 0}).indicator
        (1 : SpecialSignedFloatIndex → ℝ) (specialZero false) = 1 := by simp [specialZero]
    rw [h2, h3]
    nlinarith
  unfold IsMedian
  rw [two_inv_le_iff_real, two_inv_le_iff_real]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := (measureReal_mono (μ := specialFiniteFloats F mₑ mₚ z)
        (show {ω | specialSignedFloatValue ω ≤ t} ⊆ {ω | ω.1 = false ∧ ω.2.2.1 ≠ 0} from
          fun ω hω => specialSigned_of_le_neg hlt hω)).trans (hside false)
      linarith
    · have := (measureReal_mono (μ := specialFiniteFloats F mₑ mₚ z)
        (show {ω | t ≤ specialSignedFloatValue ω} ⊆ {ω | ω.1 = true ∧ ω.2.2.1 ≠ 0} from
          fun ω hω => specialSigned_of_ge_pos hgt hω)).trans (hside true)
      linarith
  · rintro rfl
    constructor
    · refine le_trans (by linarith) ((hbig false).trans (measureReal_mono fun ω hω => ?_))
      rcases hω with h | h
      · exact specialSigned_nonpos_of_false h
      · exact (specialSigned_of_prec_zero h).le
    · refine le_trans (by linarith) ((hbig true).trans (measureReal_mono fun ω hω => ?_))
      rcases hω with h | h
      · exact specialSigned_nonneg_of_true h
      · exact (specialSigned_of_prec_zero h).ge

end SpecialFiniteFloats

end Azurite.Probability
