/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.UniformFloatNonzero

@[expose] public section

/-!
# Uniform floats with the infinities

The float generators whose range includes an infinity (`random_nonzero_primitive_floats` is in
`UniformFloatNonzero`). `F` is a format with exponent width `E ≥ 2` and mantissa width `M ≥ 2`,
`K = 2^M`, `Z = (2^E − 1) K`.

* `positiveFloats F`: Malachite's `random_positive_primitive_floats`, the range
  `[MIN_POSITIVE_SUBNORMAL, +∞]`: the `Z − 1` positive finite floats and `+∞`, `Z` slots.
  `+∞` has probability `1/Z` (`measure_infinity`). The two middle floats are `1.5` and the next
  float, so the medians are exactly the points of `[3/2, 3/2 + 2^-M]` (`isMedian_iff`,
  `isEMedian_iff`): adding `+∞` to the positive finite floats, whose median is `1.5`, widens
  the median by one float. Conditioned on a finite value it is `positiveFiniteFloats F`
  (`cond_finite`); the mean and the higher moments do not exist.
* `negativeFloats F`: `random_negative_primitive_floats`, the range
  `[−∞, −MIN_POSITIVE_SUBNORMAL]`, its mirror image: medians `[−3/2 − 2^-M, −3/2]`.
* `allFloats F`: `random_primitive_floats`, the `2Z + 2` floats and `NaN`, `2Z + 3` slots.
  `NaN` has probability `1/(2Z + 3)` (`measure_nan`) and the value `0` probability `2/(2Z + 3)`
  (`measure_zero`). With `NaN` comparable with nothing, at least half of the slots are floats
  `≤ t` and at least half are floats `≥ t` exactly when `t = 0` (`median_iff`): the `Z + 1`
  negative floats and one zero are `Z + 2` of the `2Z + 3` slots. Conditioned on not being `NaN`
  it is the uniform distribution on all floats (`cond_not_nan`), and conditioned on a finite
  value it is `finiteFloats F` (`cond_finite`).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Azurite.Probability

open FloatFormat UniformIcc

/-- Malachite's `random_positive_primitive_floats`: the positive finite floats and `+∞`. -/
noncomputable def positiveFloats (F : FloatFormat) : Measure ℤ :=
  uniformFloatInclusiveRange (F.posOrd 1) F.largestOrd

/-- Malachite's `random_negative_primitive_floats`: `−∞` and the negative finite floats. -/
noncomputable def negativeFloats (F : FloatFormat) : Measure ℤ :=
  uniformFloatInclusiveRange 0 (F.negOrd 1)

namespace FloatFormat

variable (F : FloatFormat)

/-- `u 2^(B − 1) = 1/K`: the spacing of the floats in the binade of `1`. -/
theorem unit_mul_pow (hE : 2 ≤ F.expWidth) :
    F.unit * 2 ^ (2 ^ (F.expWidth - 1) - 1 - 1) = 1 / (F.radix : ℝ) := by
  have h1 := F.unit_mul_one hE
  have hK0 : (F.radix : ℝ) ≠ 0 := by exact_mod_cast F.radix_pos.ne'
  rw [eq_div_iff hK0]
  linear_combination h1

/-- **The float after `1.5`** is `3/2 + 1/K`. -/
theorem mag_half_zeroExp_succ (hE : 2 ≤ F.expWidth) (hM : 2 ≤ F.mantWidth) :
    F.mag (F.radix * (2 ^ (F.expWidth - 1) - 1) + 2 ^ (F.mantWidth - 1) + 1)
      = 3 / 2 + 1 / (F.radix : ℝ) := by
  obtain ⟨-, hK, hB⟩ := F.zeroExp_half hE (by omega)
  have h2 : 2 ^ 1 ≤ 2 ^ (F.mantWidth - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hu := F.unit_mul_pow hE
  have hK0 : (F.radix : ℝ) ≠ 0 := by exact_mod_cast F.radix_pos.ne'
  have hK' : (F.radix : ℝ) = 2 * (2 : ℝ) ^ (F.mantWidth - 1) := by exact_mod_cast hK
  rw [add_assoc, mag, F.magUnits_mk _ (show 2 ^ (F.mantWidth - 1) + 1 < F.radix by omega),
    ite_eq_right (by omega)]
  push_cast
  rw [show F.unit * (((F.radix : ℝ) + ((2 : ℝ) ^ (F.mantWidth - 1) + 1))
        * 2 ^ (2 ^ (F.expWidth - 1) - 1 - 1))
      = ((F.radix : ℝ) + ((2 : ℝ) ^ (F.mantWidth - 1) + 1))
        * (F.unit * 2 ^ (2 ^ (F.expWidth - 1) - 1 - 1)) by ring, hu]
  field_simp
  rw [hK']
  ring

/-- The middle bit pattern `H = Z/2` is at least `3`. -/
theorem three_le_half (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) :
    3 ≤ F.radix * (2 ^ (F.expWidth - 1) - 1) + 2 ^ (F.mantWidth - 1) := by
  obtain ⟨-, hK, hB⟩ := F.zeroExp_half hE hM
  have := Nat.le_mul_of_pos_right F.radix hB
  have := Nat.two_pow_pos (F.mantWidth - 1)
  omega

end FloatFormat

/-! ### Positive floats -/

namespace PositiveFloats

variable (F : FloatFormat)

theorem ends_le (hZ : 2 ≤ F.zeroExp) : F.posOrd 1 ≤ F.largestOrd := by
  unfold posOrd largestOrd; push_cast; omega

theorem count_eq : count (F.posOrd 1) F.largestOrd = F.zeroExp := by
  unfold count posOrd largestOrd; push_cast; omega

/-- **`+∞` has probability `1/Z`.** -/
theorem measure_infinity (hZ : 2 ≤ F.zeroExp) :
    positiveFloats F {(F.largestOrd : ℤ)} = (F.zeroExp : ℝ≥0∞)⁻¹ := by
  unfold positiveFloats uniformFloatInclusiveRange
  rw [measure_singleton, ite_eq_left ⟨ends_le F hZ, le_rfl⟩, count_eq]

/-- The two middle floats: `1.5` and the next float. -/
theorem middle (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) :
    F.posOrd 1 + (((count (F.posOrd 1) F.largestOrd - 1) / 2 : ℕ) : ℤ)
        = F.posOrd (F.radix * (2 ^ (F.expWidth - 1) - 1) + 2 ^ (F.mantWidth - 1)) ∧
      F.posOrd 1 + ((count (F.posOrd 1) F.largestOrd / 2 : ℕ) : ℤ)
        = F.posOrd (F.radix * (2 ^ (F.expWidth - 1) - 1) + 2 ^ (F.mantWidth - 1) + 1) := by
  obtain ⟨hhalf, -, -⟩ := F.zeroExp_half hE hM
  have h3 := F.three_le_half hE hM
  rw [count_eq]
  unfold posOrd
  constructor <;> omega

/-- **The medians** are exactly the reals in `[3/2, 3/2 + 1/K]`. -/
theorem isMedian_iff (hE : 2 ≤ F.expWidth) (hM : 2 ≤ F.mantWidth) (t : ℝ) :
    IsMedian F.ordVal (positiveFloats F) t ↔ 3 / 2 ≤ t ∧ t ≤ 3 / 2 + 1 / (F.radix : ℝ) := by
  obtain ⟨h1, h2⟩ := middle F hE (by omega)
  unfold positiveFloats
  rw [UniformFloat.isMedian_iff F (ends_le F (F.two_le_zeroExp hE (by omega))), h1, h2,
    ordVal_posOrd, ordVal_posOrd, F.mag_half_zeroExp hE (by omega),
    F.mag_half_zeroExp_succ hE hM]

/-- **The medians in `EReal`**: the same interval; `+∞` is not a median. -/
theorem isEMedian_iff (hE : 2 ≤ F.expWidth) (hM : 2 ≤ F.mantWidth) (t : EReal) :
    IsEMedian F.ordEVal (positiveFloats F) t ↔
      ((3 / 2 : ℝ) : EReal) ≤ t ∧ t ≤ ((3 / 2 + 1 / (F.radix : ℝ) : ℝ) : EReal) := by
  obtain ⟨h1, h2⟩ := middle F hE (by omega)
  obtain ⟨hhalf, -, -⟩ := F.zeroExp_half hE (by omega)
  have h3 := F.three_le_half hE (by omega)
  have hb : ∀ H : ℕ, F.zeroExp = 2 * H → 3 ≤ H →
      0 < F.posOrd H ∧ F.posOrd H < F.largestOrd ∧ 0 < F.posOrd (H + 1)
        ∧ F.posOrd (H + 1) < F.largestOrd := by
    intro H h a
    unfold posOrd largestOrd
    push_cast
    omega
  obtain ⟨b1, b2, b3, b4⟩ := hb _ hhalf h3
  unfold positiveFloats
  rw [UniformFloat.isEMedian_iff F (ends_le F (F.two_le_zeroExp hE (by omega))), h1, h2,
    F.ordEVal_of_finite b1 b2, F.ordEVal_of_finite b3 b4,
    ordVal_posOrd, ordVal_posOrd, F.mag_half_zeroExp hE (by omega),
    F.mag_half_zeroExp_succ hE hM]

/-- **Conditioned on a finite value**: the positive finite floats. -/
theorem cond_finite (hZ : 2 ≤ F.zeroExp) :
    (positiveFloats F)[|{n | 1 ≤ n ∧ n ≤ (F.largestOrd : ℤ) - 1}] = positiveFiniteFloats F := by
  have e1 : max (F.posOrd 1) 1 = F.posOrd 1 := by unfold posOrd; omega
  have e2 : min (F.largestOrd : ℤ) (F.largestOrd - 1) = F.posOrd (F.zeroExp - 1) := by
    unfold posOrd largestOrd; push_cast; omega
  have := UniformFloat.cond_finite F (α := F.posOrd 1) (β := F.largestOrd) (by
    rw [e1, e2]; unfold posOrd; omega)
  rw [e1, e2] at this
  exact this

end PositiveFloats

/-! ### Negative floats -/

namespace NegativeFloats

variable (F : FloatFormat)

theorem ends_le (hZ : 2 ≤ F.zeroExp) : (0 : ℤ) ≤ F.negOrd 1 := by unfold negOrd; omega

theorem count_eq (hZ : 2 ≤ F.zeroExp) : count 0 (F.negOrd 1) = F.zeroExp := by
  unfold count negOrd; omega

/-- **`−∞` has probability `1/Z`.** -/
theorem measure_infinity (hZ : 2 ≤ F.zeroExp) :
    negativeFloats F {(0 : ℤ)} = (F.zeroExp : ℝ≥0∞)⁻¹ := by
  unfold negativeFloats uniformFloatInclusiveRange
  rw [measure_singleton, ite_eq_left ⟨le_rfl, ends_le F hZ⟩, count_eq F hZ]

/-- The two middle floats: the float before `−1.5`, and `−1.5`. -/
theorem middle (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) :
    (0 : ℤ) + (((count 0 (F.negOrd 1) - 1) / 2 : ℕ) : ℤ)
        = F.negOrd (F.radix * (2 ^ (F.expWidth - 1) - 1) + 2 ^ (F.mantWidth - 1) + 1) ∧
      (0 : ℤ) + ((count 0 (F.negOrd 1) / 2 : ℕ) : ℤ)
        = F.negOrd (F.radix * (2 ^ (F.expWidth - 1) - 1) + 2 ^ (F.mantWidth - 1)) := by
  obtain ⟨hhalf, -, -⟩ := F.zeroExp_half hE hM
  have h3 := F.three_le_half hE hM
  rw [count_eq F (F.two_le_zeroExp hE hM)]
  unfold negOrd
  constructor <;> omega

/-- **The medians** are exactly the reals in `[−3/2 − 1/K, −3/2]`. -/
theorem isMedian_iff (hE : 2 ≤ F.expWidth) (hM : 2 ≤ F.mantWidth) (t : ℝ) :
    IsMedian F.ordVal (negativeFloats F) t ↔
      -(3 / 2 + 1 / (F.radix : ℝ)) ≤ t ∧ t ≤ -(3 / 2) := by
  obtain ⟨h1, h2⟩ := middle F hE (by omega)
  unfold negativeFloats
  rw [UniformFloat.isMedian_iff F (ends_le F (F.two_le_zeroExp hE (by omega))), h1, h2,
    ordVal_negOrd, ordVal_negOrd, F.mag_half_zeroExp hE (by omega),
    F.mag_half_zeroExp_succ hE hM]

/-- **The medians in `EReal`**: the same interval; `−∞` is not a median. -/
theorem isEMedian_iff (hE : 2 ≤ F.expWidth) (hM : 2 ≤ F.mantWidth) (t : EReal) :
    IsEMedian F.ordEVal (negativeFloats F) t ↔
      ((-(3 / 2 + 1 / (F.radix : ℝ)) : ℝ) : EReal) ≤ t ∧ t ≤ ((-(3 / 2) : ℝ) : EReal) := by
  obtain ⟨h1, h2⟩ := middle F hE (by omega)
  obtain ⟨hhalf, -, -⟩ := F.zeroExp_half hE (by omega)
  have h3 := F.three_le_half hE (by omega)
  have hb : ∀ H : ℕ, F.zeroExp = 2 * H → 3 ≤ H →
      0 < F.negOrd H ∧ F.negOrd H < F.largestOrd ∧ 0 < F.negOrd (H + 1)
        ∧ F.negOrd (H + 1) < F.largestOrd := by
    intro H h a
    unfold negOrd largestOrd
    push_cast
    omega
  obtain ⟨b1, b2, b3, b4⟩ := hb _ hhalf h3
  unfold negativeFloats
  rw [UniformFloat.isEMedian_iff F (ends_le F (F.two_le_zeroExp hE (by omega))), h1, h2,
    F.ordEVal_of_finite b3 b4, F.ordEVal_of_finite b1 b2,
    ordVal_negOrd, ordVal_negOrd, F.mag_half_zeroExp hE (by omega),
    F.mag_half_zeroExp_succ hE hM]

/-- **Conditioned on a finite value**: the negative finite floats. -/
theorem cond_finite (hZ : 2 ≤ F.zeroExp) :
    (negativeFloats F)[|{n | 1 ≤ n ∧ n ≤ (F.largestOrd : ℤ) - 1}] = negativeFiniteFloats F := by
  have e1 : max (0 : ℤ) 1 = F.negOrd (F.zeroExp - 1) := by unfold negOrd; omega
  have e2 : min (F.negOrd 1) ((F.largestOrd : ℤ) - 1) = F.negOrd 1 := by
    unfold negOrd largestOrd; push_cast; omega
  have := UniformFloat.cond_finite F (α := 0) (β := F.negOrd 1) (by
    rw [e1, e2]; unfold negOrd; omega)
  rw [e1, e2] at this
  exact this

end NegativeFloats

/-! ### All floats and `NaN` -/

namespace AllFloats

variable (F : FloatFormat)

theorem count_eq : count 0 F.nanOrd = 2 * F.zeroExp + 3 := by
  unfold count nanOrd; omega

/-- **`NaN` has probability `1/(2Z + 3)`.** -/
theorem measure_nan : allFloats F {F.nanOrd} = ((2 * F.zeroExp + 3 : ℕ) : ℝ≥0∞)⁻¹ := by
  unfold allFloats
  rw [measure_singleton, ite_eq_left ⟨by unfold nanOrd; omega, le_rfl⟩, count_eq]

/-- **The value `0` has probability `2/(2Z + 3)`**: the two zeros are two slots. -/
theorem measure_zero :
    allFloats F {n | F.ordVal n = 0} = 2 * ((2 * F.zeroExp + 3 : ℕ) : ℝ≥0∞)⁻¹ := by
  have := UniformFloat.measure_ordVal_eq_zero F (α := 0) (β := F.nanOrd) (by omega)
    (by unfold nanOrd; omega)
  rw [count_eq] at this
  exact this

/-- **Conditioned on not being `NaN`**: uniform on all the floats, infinities included. -/
theorem cond_not_nan :
    (allFloats F)[|{n | n ≤ (F.largestOrd : ℤ)}] = uniformFloatInclusiveRange 0 F.largestOrd := by
  unfold allFloats uniformFloatInclusiveRange
  refine cond_eq le_rfl (by omega) (by rw [nanOrd_eq]; omega) fun k h1 h2 => ?_
  simp only [Set.mem_ofPred_eq]
  omega

/-- **Conditioned on a finite value**: the finite floats. -/
theorem cond_finite (hZ : 2 ≤ F.zeroExp) :
    (allFloats F)[|{n | 1 ≤ n ∧ n ≤ (F.largestOrd : ℤ) - 1}] = finiteFloats F := by
  obtain ⟨h1, h2, -, -⟩ := FiniteFloats.ends_eq F hZ
  unfold allFloats finiteFloats uniformFloatInclusiveRange
  rw [h1, h2]
  refine cond_eq (by omega) (by omega) (by unfold nanOrd; omega) fun k _ _ => ?_
  simp only [Set.mem_ofPred_eq, largestOrd]
  push_cast
  omega

/-- **The median is `0`**, with `NaN` comparable with nothing: at least half of the slots are
floats `≤ t` and at least half are floats `≥ t` exactly when `t = 0`. -/
theorem median_iff (hZ : 2 ≤ F.zeroExp) (t : EReal) :
    ((2⁻¹ : ℝ≥0∞) ≤ allFloats F {n | n ≤ F.largestOrd ∧ F.ordEVal n ≤ t} ∧
      (2⁻¹ : ℝ≥0∞) ≤ allFloats F {n | n ≤ F.largestOrd ∧ t ≤ F.ordEVal n}) ↔ t = 0 := by
  have hcard : #(Icc (0 : ℤ) F.nanOrd) = 2 * F.zeroExp + 3 := by rw [card_Icc, count_eq]
  have hL : (F.largestOrd : ℤ) = 2 * F.zeroExp + 1 := by unfold largestOrd; push_cast; ring
  have hz1 : F.ordEVal (F.zeroExp : ℤ) = 0 := by
    rw [F.ordEVal_of_finite (by omega) (by omega), (F.ordVal_eq_zero_iff _).mpr (Or.inl rfl)]
    rfl
  have hz2 : F.ordEVal ((F.zeroExp : ℤ) + 1) = 0 := by
    rw [F.ordEVal_of_finite (by omega) (by omega), (F.ordVal_eq_zero_iff _).mpr (Or.inr rfl)]
    rfl
  unfold allFloats uniformIcc
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine not_half_le_uniformOfFinset (T := Icc 0 ((F.zeroExp : ℤ) - 1)) (fun k hk hkS => ?_)
        (by rw [hcard, Int.card_Icc]; omega) h1
      rw [mem_Icc] at hk ⊢
      have hkt : F.ordEVal k ≤ t := hkS.2
      have hk' : k < (F.zeroExp : ℤ) := by
        by_contra hge
        have := F.ordEVal_monotone (not_lt.mp hge)
        rw [hz1] at this
        exact absurd (this.trans hkt) (not_le.mpr hlt)
      omega
    · refine not_half_le_uniformOfFinset (T := Icc ((F.zeroExp : ℤ) + 2) F.largestOrd)
        (fun k hk hkS => ?_) (by rw [hcard, Int.card_Icc]; omega) h2
      rw [mem_Icc] at hk ⊢
      have hkt : t ≤ F.ordEVal k := hkS.2
      have hk' : (F.zeroExp : ℤ) + 1 < k := by
        by_contra hge
        have := F.ordEVal_monotone (not_lt.mp hge)
        rw [hz2] at this
        exact absurd (hkt.trans this) (not_le.mpr hgt)
      exact ⟨by omega, hkS.1⟩
  · rintro rfl
    constructor
    · refine half_le_uniformOfFinset (T := Icc 0 ((F.zeroExp : ℤ) + 1))
        (Icc_subset_Icc le_rfl (by unfold nanOrd; omega)) (fun k hk => ?_)
        (by rw [hcard, Int.card_Icc]; omega) (by rw [hcard]; omega)
      have hk' := mem_Icc.mp hk
      exact ⟨by omega, by rw [← hz2]; exact F.ordEVal_monotone hk'.2⟩
    · refine half_le_uniformOfFinset (T := Icc (F.zeroExp : ℤ) F.largestOrd)
        (Icc_subset_Icc (by omega) (by unfold nanOrd; omega)) (fun k hk => ?_)
        (by rw [hcard, Int.card_Icc]; omega) (by rw [hcard]; omega)
      have hk' := mem_Icc.mp hk
      exact ⟨hk'.2, by rw [← hz1]; exact F.ordEVal_monotone hk'.1⟩

end AllFloats

end Azurite.Probability
