/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.UniformFloatRange
public import Azurite.Probability.GeometricSignedRange

@[expose] public section

/-!
# Special random positive finite floats

Malachite's `special_random_positive_finite_primitive_floats(mₑ, mₚ)`, which favours floats with
a small sci-exponent and a low precision ("human-sized" floats: `1.0`, `0.5`, `3.0`, …).

**The generator.** For a format `F` with exponent width `E ≥ 2` and mantissa width `M ≥ 1`, the
sci-exponents of the positive finite floats are `eₘᵢₙ = 2 − 2^(E−1) − M` (`F.minExp`) through
`eₘₐₓ = 2^(E−1) − 1` (`F.maxExp`), and a float with sci-exponent `s` has precision (the bit
length of its odd integer mantissa) at most `P(s)` (`F.maxPrecision`): `M + 1`, or `s − eₘᵢₙ + 1`
for a subnormal `s`. A float is drawn in three steps:

1. the sci-exponent `s` from `geometric_random_signed_inclusive_range(eₘᵢₙ, eₘₐₓ, mₑ)`: the
   two-sided truncated geometric distribution `P(s) = ρ^|s| / ((1 + mₑ) D)`,
   `ρ = mₑ/(1 + mₑ)` (`geometricSignedRange`, `mixedProb`);
2. the precision `p` from `geometric_random_unsigned_inclusive_range(1, P(s), mₚ)`: the
   truncated geometric distribution on `1, …, P(s)` (`geometricUnsignedRange`, `truncProb`);
3. the mantissa uniformly among the `2^(p−2)` odd integers with `p` bits (the single value `1`
   for `p = 1`).

The value is `mantissa · 2^(s − p + 1)` (`specialFloatValue`). The sample space is the triples
`(s, p, x)`, `x` the index of the mantissa (`SpecialFloatIndex`, `specialMantissa`), and
`specialPositiveFiniteFloats F mₑ mₚ` is the distribution.

**Results** (`mₚ ≥ 1` where the precision is concerned).

* A probability distribution (`isProbabilityMeasure`); the triple `(s, p, x)` has probability
  `P(s) · P(p | s) / 2^(p−2)` (`measureReal_singleton`); expectations are finite sums
  (`integral_eq`, `integral_exp_prec`).
* **The sci-exponent** has exactly the truncated two-sided geometric distribution
  (`integral_exponent`), so its statistics are those of `GeometricSignedRange` (mixed case). In
  particular **the mean absolute sci-exponent** is

    `(2mₑ − ρ^B (B + mₑ) − ρ^A (A + mₑ)) / D`, `A = 1 − eₘᵢₙ`, `B = eₘₐₓ + 1`,
    `D = 2 − 1/(1 + mₑ) − ρ^A − ρ^B`

  (`mean_abs_exponent_eq`). This is not `mₑ`: without truncation it is `2mₑ(mₑ + 1)/(2mₑ + 1)`,
  which is larger than `mₑ` (nearly `2mₑ` for a small `mₑ`), because `mₑ` is the mean of the
  sci-exponent given that it is non-negative; truncation then lowers it slightly.
* **The mean precision** is `mₚ − E[P(s) ν(s)]`, where `ν(s) = Q/(1 − Q)`,
  `Q = ((mₚ − 1)/mₚ)^P(s)` (`mean_precision_eq`): strictly less than `mₚ` for `mₚ > 1`
  (`mean_precision_lt`), the shortfall being the truncation at `P(s)`.
* **The mean value**: given `s` and `p`, the mean of the significand `mantissa/2^(p−1)` is `3/2`
  for `p ≥ 2` and `1` for `p = 1`, so `E[X] = E[2^s (3/2 − P(p = 1 | s)/2)]`
  (`mean_value_eq`).

For `f32` (evaluating the formulas, not formalized): with nominal `(mₑ, mₚ) = (1/64, 65/64)`
the mean absolute sci-exponent is `0.0308` and the mean precision `1.0156`; with `(1, 2)` they
are `1.333` and `2.000`; with `(10, 10)` they are `10.48` and `7.92`. The mean value for
`(1/64, 65/64)` is `1.015752` (Malachite's sample of `10^6`: `1.015746`).

Not formalized: that the triples correspond one to one to the positive finite floats of the
format (the value is a multiple of the least float and below `2^(eₘₐₓ + 1)`), and the medians.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Azurite.Probability

open GeometricZero GeometricUnsignedRange

namespace FloatFormat

variable (F : FloatFormat)

/-- The least sci-exponent of a positive float, `2 − 2^(E−1) − M` (`MIN_EXPONENT`). -/
def minExp : ℤ := 2 - 2 ^ (F.expWidth - 1) - F.mantWidth

/-- The least sci-exponent of a normal float, `2 − 2^(E−1)` (`MIN_NORMAL_EXPONENT`). -/
def minNormalExp : ℤ := 2 - 2 ^ (F.expWidth - 1)

/-- The greatest sci-exponent of a finite float, `2^(E−1) − 1` (`MAX_EXPONENT`). -/
def maxExp : ℤ := 2 ^ (F.expWidth - 1) - 1

/-- The greatest precision of a float with sci-exponent `s` (`max_precision_for_sci_exponent`). -/
def maxPrecision (s : ℤ) : ℕ :=
  if F.minNormalExp ≤ s then F.mantWidth + 1 else (s - F.minExp).toNat + 1

theorem unit_eq : F.unit = (2 : ℝ) ^ F.minExp := rfl

theorem maxPrecision_pos (s : ℤ) : 1 ≤ F.maxPrecision s := by
  unfold maxPrecision; split_ifs <;> omega

theorem minExp_neg (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) : F.minExp < 0 := by
  have : (2 : ℤ) ^ 1 ≤ 2 ^ (F.expWidth - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  unfold minExp; omega

theorem one_lt_maxExp_succ (hE : 2 ≤ F.expWidth) : 1 < F.maxExp + 1 := by
  have : (2 : ℤ) ^ 1 ≤ 2 ^ (F.expWidth - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  unfold maxExp; omega

end FloatFormat

/-- The sample space: sci-exponent, precision, and the index of the mantissa among the odd
integers with that many bits. -/
abbrev SpecialFloatIndex := ℤ × ℕ × ℕ

/-- The `x`-th odd integer with `p` bits: `1` for `p = 1`, `2^(p−1) + 2x + 1` otherwise. -/
def specialMantissa (p x : ℕ) : ℕ := if p = 1 then 1 else 2 ^ (p - 1) + 2 * x + 1

/-- The float `mantissa · 2^(s − p + 1)`. -/
noncomputable def specialFloatValue (ω : SpecialFloatIndex) : ℝ :=
  (specialMantissa ω.2.1 ω.2.2 : ℝ) * (2 : ℝ) ^ (ω.1 - (ω.2.1 : ℤ) + 1)

/-- The probability of a triple with sci-exponent `s` and precision `j + 1`:
`P(s) · P(j + 1 | s) / 2^(j − 1)`. -/
noncomputable def FloatFormat.specialWeight (F : FloatFormat) (mₑ mₚ : ℝ≥0) (s : ℤ) (j : ℕ) : ℝ :=
  mixedProb F.minExp (F.maxExp + 1) mₑ s * truncProb 1 (F.maxPrecision s + 1) mₚ j
    / 2 ^ (j - 1)

/-- Malachite's `special_random_positive_finite_primitive_floats`, with nominal mean absolute
sci-exponent `mₑ` and nominal mean precision `mₚ`. -/
noncomputable def specialPositiveFiniteFloats (F : FloatFormat) (mₑ mₚ : ℝ≥0) :
    Measure SpecialFloatIndex :=
  ∑ s ∈ Finset.Ico F.minExp (F.maxExp + 1), ∑ j ∈ range (F.maxPrecision s),
    ∑ x ∈ range (2 ^ (j - 1)),
      ENNReal.ofReal (F.specialWeight mₑ mₚ s j) • Measure.dirac ((s, j + 1, x) : SpecialFloatIndex)

/-- **The mean absolute value** of the two-sided truncated geometric distribution:
`(S₁(b) + S₁(1 − a))/D`. -/
theorem GeometricSignedRange.integral_abs_mixed {a b : ℤ} {m : ℝ≥0} (ha : a < 0) (hb : 1 < b) :
    ∫ x, |intVal x| ∂(geometricSignedRange a b m)
      = (powSum 0 b.toNat m 1 + powSum 0 (1 - a).toNat m 1) / mixedDen a b m := by
  have h1 := one_add_pos m
  have hD := GeometricSignedRange.mixedDen_pos (m := m) ha hb
  rw [GeometricSignedRange.integral_mixed ha hb, GeometricSignedRange.sum_Ico_split ha hb]
  have hA : (1 - a).toNat = (-a).toNat + 1 := by omega
  have hpos : ∑ j ∈ range b.toNat, mixedProb a b m j * |intVal j|
      = powSum 0 b.toNat m 1 / mixedDen a b m := by
    rw [powSum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show |intVal (j : ℤ)| = (j : ℝ) ^ 1 by simp [intVal]]
    simp only [mixedProb, Int.natAbs_natCast, GeometricSignedRange.rangeOffset_zero]
    field_simp
  have hshift : powSum 0 (1 - a).toNat m 1
      = ∑ j ∈ range (-a).toNat, ((j : ℝ) + 1) ^ 1 * (ratio m ^ (j + 1) / (1 + (m : ℝ))) := by
    rw [powSum, Nat.sub_zero, hA, Finset.sum_range_succ', GeometricSignedRange.rangeOffset_zero]
    push_cast
    ring
  have hneg : ∑ j ∈ range (-a).toNat,
        mixedProb a b m (-((j : ℤ) + 1)) * |intVal (-((j : ℤ) + 1))|
      = powSum 0 (1 - a).toNat m 1 / mixedDen a b m := by
    rw [hshift, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (-((j : ℤ) + 1)).natAbs = j + 1 := by omega
    rw [show |intVal (-((j : ℤ) + 1))| = ((j : ℝ) + 1) ^ 1 by
      simp only [intVal]; push_cast; rw [abs_neg, pow_one]; exact abs_of_nonneg (by positivity)]
    simp only [mixedProb, hj]
    field_simp
  rw [hpos, hneg]
  ring

namespace SpecialPositiveFiniteFloats

variable (F : FloatFormat) (mₑ mₚ : ℝ≥0)

theorem weight_nonneg (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (s : ℤ) (j : ℕ) :
    0 ≤ F.specialWeight mₑ mₚ s j :=
  div_nonneg (mul_nonneg (GeometricSignedRange.mixedProb_nonneg (F.minExp_neg hE hM)
    (F.one_lt_maxExp_succ hE) s) (truncProb_nonneg j)) (by positivity)

instance (x : ℝ) (y : SpecialFloatIndex) : IsFiniteMeasure (ENNReal.ofReal x • Measure.dirac y) :=
  ⟨by simp [ENNReal.ofReal_lt_top]⟩

instance : IsFiniteMeasure (specialPositiveFiniteFloats F mₑ mₚ) := by
  unfold specialPositiveFiniteFloats; infer_instance

/-- Expectations are finite sums over the triples. -/
theorem integral_eq (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (g : SpecialFloatIndex → ℝ) :
    ∫ ω, g ω ∂(specialPositiveFiniteFloats F mₑ mₚ)
      = ∑ s ∈ Finset.Ico F.minExp (F.maxExp + 1), ∑ j ∈ range (F.maxPrecision s),
          ∑ x ∈ range (2 ^ (j - 1)), F.specialWeight mₑ mₚ s j * g (s, j + 1, x) := by
  have hint : ∀ (s : ℤ) (j x : ℕ), Integrable g
      (ENNReal.ofReal (F.specialWeight mₑ mₚ s j)
        • Measure.dirac ((s, j + 1, x) : SpecialFloatIndex)) := fun s j x =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  unfold specialPositiveFiniteFloats
  rw [integral_finsetSum_measure fun s _ => integrable_finsetSum_measure.mpr fun j _ =>
    integrable_finsetSum_measure.mpr fun x _ => hint s j x]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_finsetSum_measure fun j _ =>
    integrable_finsetSum_measure.mpr fun x _ => hint s j x]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum_measure fun x _ => hint s j x]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (weight_nonneg F mₑ mₚ hE hM s j), smul_eq_mul]

/-- Expectations of a function of the sci-exponent and the precision. -/
theorem integral_exp_prec (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (g : ℤ → ℕ → ℝ) :
    ∫ ω, g ω.1 ω.2.1 ∂(specialPositiveFiniteFloats F mₑ mₚ)
      = ∑ s ∈ Finset.Ico F.minExp (F.maxExp + 1), mixedProb F.minExp (F.maxExp + 1) mₑ s
          * ∑ j ∈ range (F.maxPrecision s), truncProb 1 (F.maxPrecision s + 1) mₚ j
            * g s (j + 1) := by
  rw [integral_eq F mₑ mₚ hE hM]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.sum_const, card_range, nsmul_eq_mul]
  unfold FloatFormat.specialWeight
  push_cast
  field_simp

theorem sum_truncProb_prec (s : ℤ) :
    ∑ j ∈ range (F.maxPrecision s), truncProb 1 (F.maxPrecision s + 1) mₚ j = 1 := by
  have := sum_truncProb (a := 1) (b := F.maxPrecision s + 1) (m := mₚ)
    (by have := F.maxPrecision_pos s; omega)
  simpa using this

/-- **The sci-exponent** has the truncated two-sided geometric distribution. -/
theorem integral_exponent (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (g : ℤ → ℝ) :
    ∫ ω, g ω.1 ∂(specialPositiveFiniteFloats F mₑ mₚ)
      = ∫ s, g s ∂(geometricSignedRange F.minExp (F.maxExp + 1) mₑ) := by
  rw [integral_exp_prec F mₑ mₚ hE hM fun s _ => g s,
    GeometricSignedRange.integral_mixed (F.minExp_neg hE hM) (F.one_lt_maxExp_succ hE)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_mul, sum_truncProb_prec, one_mul]

theorem isProbabilityMeasure (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) :
    IsProbabilityMeasure (specialPositiveFiniteFloats F mₑ mₚ) := by
  have := GeometricSignedRange.isProbabilityMeasure_mixed (m := mₑ) (F.minExp_neg hE hM)
    (F.one_lt_maxExp_succ hE)
  have h := integral_exponent F mₑ mₚ hE hM fun _ => 1
  simp only [integral_const, smul_eq_mul, mul_one, probReal_univ] at h
  constructor
  rw [← ofReal_measureReal, h, ENNReal.ofReal_one]

/-- **The probability of a float**: `P(s) · P(p | s) / 2^(p−2)`. -/
theorem measureReal_singleton (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) {s : ℤ} {j x : ℕ}
    (hs : s ∈ Finset.Ico F.minExp (F.maxExp + 1)) (hj : j < F.maxPrecision s)
    (hx : x < 2 ^ (j - 1)) :
    (specialPositiveFiniteFloats F mₑ mₚ).real {((s, j + 1, x) : SpecialFloatIndex)}
      = F.specialWeight mₑ mₚ s j := by
  rw [← integral_indicator_one (measurableSet_singleton _), integral_eq F mₑ mₚ hE hM,
    Finset.sum_eq_single s, Finset.sum_eq_single j, Finset.sum_eq_single x]
  · rw [Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one]
  · intro x' _ hne
    rw [Set.indicator_of_notMem (by simp [hne]), mul_zero]
  · intro h; exact absurd (mem_range.mpr hx) h
  · intro j' _ hne
    exact Finset.sum_eq_zero fun x' _ => by
      rw [Set.indicator_of_notMem (by simp [hne]), mul_zero]
  · intro h; exact absurd (mem_range.mpr hj) h
  · intro s' _ hne
    exact Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun x' _ => by
      rw [Set.indicator_of_notMem (by simp [hne]), mul_zero]
  · intro h; exact absurd hs h

/-- **The mean absolute sci-exponent** is
`(2mₑ − ρ^B (B + mₑ) − ρ^A (A + mₑ))/D`, `A = 1 − eₘᵢₙ`, `B = eₘₐₓ + 1`: not the nominal `mₑ`. -/
theorem mean_abs_exponent_eq (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) :
    ∫ ω, |intVal ω.1| ∂(specialPositiveFiniteFloats F mₑ mₚ)
      = (2 * (mₑ : ℝ)
          - ratio mₑ ^ (F.maxExp + 1).toNat * ((F.maxExp + 1).toNat + (mₑ : ℝ))
          - ratio mₑ ^ (1 - F.minExp).toNat * ((1 - F.minExp).toNat + (mₑ : ℝ)))
        / mixedDen F.minExp (F.maxExp + 1) mₑ := by
  rw [integral_exponent F mₑ mₚ hE hM fun s => |intVal s|,
    GeometricSignedRange.integral_abs_mixed (F.minExp_neg hE hM) (F.one_lt_maxExp_succ hE),
    powSum_one, powSum_one, wrapRatio, wrapRatio, GeometricSignedRange.rangeOffset_zero]
  simp only [Nat.sub_zero]
  ring

/-- **The mean precision** is the nominal `mₚ` less the truncation term `E[P(s) ν(s)]`. -/
theorem mean_precision_eq (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (hm : 1 ≤ mₚ) :
    ∫ ω, (ω.2.1 : ℝ) ∂(specialPositiveFiniteFloats F mₑ mₚ)
      = (mₚ : ℝ) - ∫ s, (F.maxPrecision s : ℝ) * wrapMean 1 (F.maxPrecision s + 1) mₚ
          ∂(geometricSignedRange F.minExp (F.maxExp + 1) mₑ) := by
  have ha := F.minExp_neg hE hM
  have hb := F.one_lt_maxExp_succ hE
  have := GeometricSignedRange.isProbabilityMeasure_mixed (m := mₑ) ha hb
  have hone : ∑ s ∈ Finset.Ico F.minExp (F.maxExp + 1), mixedProb F.minExp (F.maxExp + 1) mₑ s
      = 1 := by
    have h := GeometricSignedRange.integral_mixed (m := mₑ) ha hb fun _ => (1 : ℝ)
    simp only [integral_const, smul_eq_mul, mul_one, probReal_univ] at h
    exact h.symm
  have hinner : ∀ s : ℤ, ∑ j ∈ range (F.maxPrecision s),
        truncProb 1 (F.maxPrecision s + 1) mₚ j * ((j + 1 : ℕ) : ℝ)
      = (mₚ : ℝ) - (F.maxPrecision s : ℝ) * wrapMean 1 (F.maxPrecision s + 1) mₚ := by
    intro s
    have h := GeometricUnsignedRange.mean_eq (a := 1) (b := F.maxPrecision s + 1) (m := mₚ)
      (by have := F.maxPrecision_pos s; omega)
    rw [GeometricUnsignedRange.integral_eq, rangeOffset_coe (by simpa using hm)] at h
    simp only [Nat.add_sub_cancel, natVal] at h
    rw [show (fun j : ℕ => truncProb 1 (F.maxPrecision s + 1) mₚ j * ((j + 1 : ℕ) : ℝ))
        = fun j : ℕ => truncProb 1 (F.maxPrecision s + 1) mₚ j * ((1 + j : ℕ) : ℝ) by
      funext j; rw [Nat.add_comm j 1], h]
    push_cast
    ring
  rw [integral_exp_prec F mₑ mₚ hE hM fun _ p => (p : ℝ),
    GeometricSignedRange.integral_mixed ha hb]
  simp only [hinner, mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hone, one_mul]

/-- **The mean precision is below the nominal `mₚ`.** -/
theorem mean_precision_lt (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (hm : 1 < mₚ) :
    ∫ ω, (ω.2.1 : ℝ) ∂(specialPositiveFiniteFloats F mₑ mₚ) < mₚ := by
  have ha := F.minExp_neg hE hM
  have hb := F.one_lt_maxExp_succ hE
  rw [mean_precision_eq F mₑ mₚ hE hM hm.le, GeometricSignedRange.integral_mixed ha hb]
  have hρ : 0 < ratio (rangeOffset 1 mₚ) := by
    have h1 : (0 : ℝ) < rangeOffset 1 mₚ := by
      rw [rangeOffset_coe (by simpa using hm.le)]
      have : (1 : ℝ) < mₚ := by exact_mod_cast hm
      simpa using sub_pos.mpr this
    exact div_pos h1 (one_add_pos _)
  have hterm : ∀ s : ℤ, 0 < (F.maxPrecision s : ℝ) * wrapMean 1 (F.maxPrecision s + 1) mₚ := by
    intro s
    have hP : (0 : ℝ) < F.maxPrecision s := by exact_mod_cast F.maxPrecision_pos s
    have hQ1 := wrapRatio_lt_one (a := 1) (b := F.maxPrecision s + 1) (m := mₚ) (by
      have := F.maxPrecision_pos s; omega)
    have hQ0 : 0 < wrapRatio 1 (F.maxPrecision s + 1) mₚ := pow_pos hρ _
    exact mul_pos hP (div_pos hQ0 (by linarith))
  have hpos : 0 < ∑ s ∈ Finset.Ico F.minExp (F.maxExp + 1),
      mixedProb F.minExp (F.maxExp + 1) mₑ s
        * ((F.maxPrecision s : ℝ) * wrapMean 1 (F.maxPrecision s + 1) mₚ) := by
    refine Finset.sum_pos' (fun s _ => mul_nonneg
      (GeometricSignedRange.mixedProb_nonneg ha hb s) (hterm s).le)
      ⟨0, Finset.mem_Ico.mpr ⟨ha.le, by omega⟩, mul_pos ?_ (hterm 0)⟩
    unfold mixedProb
    simp only [Int.natAbs_zero, pow_zero]
    exact div_pos one_pos (mul_pos (one_add_pos _) (GeometricSignedRange.mixedDen_pos ha hb))
  linarith

/-- The sum of the odd numbers `c + 2x + 1`, `x < n`. -/
theorem sum_odd (c : ℝ) (n : ℕ) : ∑ x ∈ range n, (c + 2 * (x : ℝ) + 1) = n * c + (n : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- **The mean significand** is `1` at precision `1` and `3/2` at every other precision: the
values with sci-exponent `s` and precision `j + 1` sum to `2^(j−1) · 2^s` or
`2^(j−1) · (3/2) 2^s`. -/
theorem sum_value (s : ℤ) (j : ℕ) :
    ∑ x ∈ range (2 ^ (j - 1)), specialFloatValue (s, j + 1, x)
      = (2 : ℝ) ^ (j - 1) * (3 / 2 * (2 : ℝ) ^ s - if j = 0 then (2 : ℝ) ^ s / 2 else 0) := by
  rcases j with _ | i
  · simp [specialFloatValue, specialMantissa]
    ring
  · have hz : (2 : ℝ) ^ (s - ((i + 1 + 1 : ℕ) : ℤ) + 1) * 2 ^ (i + 1) = (2 : ℝ) ^ s := by
      rw [← zpow_natCast (2 : ℝ) (i + 1), ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
      congr 1
      push_cast
      ring
    have hm : ∀ x : ℕ, specialFloatValue (s, i + 1 + 1, x)
        = ((2 : ℝ) ^ (i + 1) + 2 * (x : ℝ) + 1) * (2 : ℝ) ^ (s - ((i + 1 + 1 : ℕ) : ℤ) + 1) := by
      intro x
      simp [specialFloatValue, specialMantissa]
    simp only [hm, Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte, sub_zero]
    rw [← Finset.sum_mul, sum_odd, ← hz]
    push_cast
    ring

/-- **The mean value**: `E[2^s (3/2 − P(p = 1 | s)/2)]` over the sci-exponent `s`. -/
theorem mean_value_eq (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) :
    ∫ ω, specialFloatValue ω ∂(specialPositiveFiniteFloats F mₑ mₚ)
      = ∫ s, (2 : ℝ) ^ s * (3 / 2 - truncProb 1 (F.maxPrecision s + 1) mₚ 0 / 2)
          ∂(geometricSignedRange F.minExp (F.maxExp + 1) mₑ) := by
  rw [integral_eq F mₑ mₚ hE hM,
    GeometricSignedRange.integral_mixed (F.minExp_neg hE hM) (F.one_lt_maxExp_succ hE)]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hP := F.maxPrecision_pos s
  have hj : ∀ j ∈ range (F.maxPrecision s),
      ∑ x ∈ range (2 ^ (j - 1)), F.specialWeight mₑ mₚ s j * specialFloatValue (s, j + 1, x)
        = mixedProb F.minExp (F.maxExp + 1) mₑ s * (truncProb 1 (F.maxPrecision s + 1) mₚ j
          * (3 / 2 * (2 : ℝ) ^ s) - if j = 0 then
            truncProb 1 (F.maxPrecision s + 1) mₚ 0 * ((2 : ℝ) ^ s / 2) else 0) := by
    intro j _
    rw [← Finset.mul_sum, sum_value]
    unfold FloatFormat.specialWeight
    split_ifs with h0
    · subst h0; field_simp
    · field_simp
      ring
  rw [Finset.sum_congr rfl hj, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_truncProb_prec, Finset.sum_ite_eq' (range (F.maxPrecision s)) 0,
    ite_eq_left (mem_range.mpr (by omega))]
  ring

end SpecialPositiveFiniteFloats

end Azurite.Probability
