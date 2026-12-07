/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.UniformFloatRange

@[expose] public section

/-!
# Uniform finite floats: positive, negative, and all

Three special cases of `uniformFloatInclusiveRange`, for a format `F` with exponent width
`E ≥ 2` and mantissa width `M ≥ 1` (`K = 2^M`, `Z = (2^E − 1) K`, `u` the least positive float):

* `positiveFiniteFloats F`: Malachite's `random_positive_finite_primitive_floats`, the range
  `[MIN_POSITIVE_SUBNORMAL, MAX_FINITE]`, with `Z − 1` floats;
* `negativeFiniteFloats F`: `random_negative_finite_primitive_floats`, the range
  `[−MAX_FINITE, −MIN_POSITIVE_SUBNORMAL]`, its mirror image;
* `finiteFloats F`: `random_finite_primitive_floats`, the range `[−MAX_FINITE, MAX_FINITE]`,
  with `2Z` floats, both zeros included.

**Medians.** The middle positive finite float is `1.5`: the positive floats below the binade of
`1` and those above it are equally many, and `1.5` is the middle of that binade. So the median
is exactly `3/2` (`PositiveFiniteFloats.isMedian_iff`), `−3/2` for the negative floats, and `0`
for all finite floats, whose two middle floats are `−0` and `+0` (`FiniteFloats.isMedian_iff`).

**Moments.** With `P_p = ∑_{k<Z} (magUnits k)^p` (`magPowSum p Z`, in closed form:
`magSum1_zeroExp`, `magSum2_zeroExp`, `magPowSum_three_zeroExp`, `magPowSum_four_zeroExp`) and
`m_p = u^p P_p/(Z − 1)` (`F.positiveFiniteMoment`):

* positive: raw moments `m_p`; mean `m₁`, variance `m₂ − m₁²`, skewness and excess kurtosis by
  the usual formulas;
* negative: raw moments `(−1)^p m_p`; mean `−m₁`, the same variance and excess kurtosis, the
  opposite skewness;
* all finite floats: the odd raw moments vanish and the even ones are `M_p = u^p P_p/Z`
  (`F.finiteMoment`); mean `0`, variance `M₂`, skewness `0`, excess kurtosis `M₄/M₂² − 3`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Azurite.Probability

open FloatFormat UniformIcc

/-- Malachite's `random_positive_finite_primitive_floats`. -/
noncomputable def positiveFiniteFloats (F : FloatFormat) : Measure ℤ :=
  uniformFloatInclusiveRange (F.posOrd 1) (F.posOrd (F.zeroExp - 1))

/-- Malachite's `random_negative_finite_primitive_floats`. -/
noncomputable def negativeFiniteFloats (F : FloatFormat) : Measure ℤ :=
  uniformFloatInclusiveRange (F.negOrd (F.zeroExp - 1)) (F.negOrd 1)

/-- Malachite's `random_finite_primitive_floats`. -/
noncomputable def finiteFloats (F : FloatFormat) : Measure ℤ :=
  uniformFloatInclusiveRange (F.negOrd (F.zeroExp - 1)) (F.posOrd (F.zeroExp - 1))

namespace FloatFormat

variable (F : FloatFormat)

/-- `m_p = u^p P_p/(Z − 1)`: the `p`-th raw moment of the positive finite floats. -/
noncomputable def positiveFiniteMoment (p : ℕ) : ℝ :=
  F.unit ^ p * F.magPowSum p F.zeroExp / ((F.zeroExp : ℝ) - 1)

/-- `M_p = u^p P_p/Z`: the `p`-th raw moment of the finite floats, for even `p`. -/
noncomputable def finiteMoment (p : ℕ) : ℝ :=
  F.unit ^ p * F.magPowSum p F.zeroExp / F.zeroExp

/-- `Z = 2 (K B + K/2)` with `B = 2^(E−1) − 1` the exponent bias: the middle bit pattern
`Z/2` is that of `1.5`. -/
theorem zeroExp_half (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) :
    F.zeroExp = 2 * (F.radix * (2 ^ (F.expWidth - 1) - 1) + 2 ^ (F.mantWidth - 1)) ∧
      F.radix = 2 * 2 ^ (F.mantWidth - 1) ∧ 1 ≤ 2 ^ (F.expWidth - 1) - 1 := by
  obtain ⟨Q, hQ⟩ : ∃ Q, 2 ^ (F.expWidth - 1) = Q + 2 :=
    ⟨2 ^ (F.expWidth - 1) - 2, by
      have : 2 ^ 1 ≤ 2 ^ (F.expWidth - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega⟩
  have hE' : 2 ^ F.expWidth = 2 * (Q + 2) := by
    rw [← hQ, ← pow_succ', show F.expWidth - 1 + 1 = F.expWidth by omega]
  have hK : 2 ^ F.mantWidth = 2 * 2 ^ (F.mantWidth - 1) := by
    rw [← pow_succ', show F.mantWidth - 1 + 1 = F.mantWidth by omega]
  unfold zeroExp radix
  rw [hE', hQ, hK, show 2 * (Q + 2) - 1 = 2 * Q + 3 by omega, show Q + 2 - 1 = Q + 1 by omega]
  refine ⟨by ring, rfl, by omega⟩

theorem two_le_zeroExp (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) : 2 ≤ F.zeroExp := by
  obtain ⟨h1, -, h3⟩ := F.zeroExp_half hE hM
  have := F.radix_pos
  nlinarith [Nat.two_pow_pos (F.mantWidth - 1)]

/-- `Z = K ((2^E − 2) + 1)`: the bit pattern of `+∞` opens binade `2^E − 1`. -/
theorem zeroExp_eq (hE : 2 ≤ F.expWidth) : F.zeroExp = F.radix * (2 ^ F.expWidth - 2 + 1) := by
  have : 2 ^ 2 ≤ 2 ^ F.expWidth := Nat.pow_le_pow_right (by norm_num) hE
  unfold zeroExp radix
  rw [show 2 ^ F.expWidth - 2 + 1 = 2 ^ F.expWidth - 1 by omega, mul_comm]

/-- `u K 2^(B − 1) = 1`: the first float of the binade with exponent field `B` is `1`. -/
theorem unit_mul_one (hE : 2 ≤ F.expWidth) :
    F.unit * ((F.radix : ℝ) * 2 ^ (2 ^ (F.expWidth - 1) - 1 - 1)) = 1 := by
  have h2 : 2 ^ 1 ≤ 2 ^ (F.expWidth - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold unit radix
  rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ) F.mantWidth,
    ← zpow_natCast (2 : ℝ) (2 ^ (F.expWidth - 1) - 1 - 1),
    ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), ← zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
  rw [show ((2 : ℤ) - 2 ^ (F.expWidth - 1) - F.mantWidth
      + ((F.mantWidth : ℤ) + ((2 ^ (F.expWidth - 1) - 1 - 1 : ℕ) : ℤ))) = 0 by
    push_cast [Nat.sub_sub, show 1 + 1 ≤ 2 ^ (F.expWidth - 1) from h2]
    ring]
  exact zpow_zero _

/-- **The middle positive finite float is `1.5`.** -/
theorem mag_half_zeroExp (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) :
    F.mag (F.radix * (2 ^ (F.expWidth - 1) - 1) + 2 ^ (F.mantWidth - 1)) = 3 / 2 := by
  obtain ⟨-, hK, hB⟩ := F.zeroExp_half hE hM
  have h1 := F.unit_mul_one hE
  rw [mag, F.magUnits_mk _ (show 2 ^ (F.mantWidth - 1) < F.radix by
    have := Nat.two_pow_pos (F.mantWidth - 1); omega), ite_eq_right (by omega)]
  have hK' : (F.radix : ℝ) = 2 * (2 : ℝ) ^ (F.mantWidth - 1) := by exact_mod_cast hK
  push_cast
  rw [hK'] at h1 ⊢
  linear_combination (3 / 2 : ℝ) * h1

theorem magPowSum_at_one {p : ℕ} (hp : p ≠ 0) : F.magPowSum p 1 = 0 := by
  simp [magPowSum, hp]

/-- `P₁ = K(K − 1)/2 + (2^(2^E − 2) − 1) K(3K − 1)/2`. -/
theorem magSum1_zeroExp (hE : 2 ≤ F.expWidth) :
    F.magSum1 F.zeroExp = (F.radix : ℝ) * (F.radix - 1) / 2
      + (2 ^ (2 ^ F.expWidth - 2) - 1) * (F.radix * (3 * F.radix - 1) / 2) := by
  rw [F.zeroExp_eq hE, magSum1_block]

theorem magSum2_zeroExp (hE : 2 ≤ F.expWidth) :
    F.magSum2 F.zeroExp = ((F.radix : ℝ) - 1) * F.radix * (2 * F.radix - 1) / 6
      + ((2 ^ (2 ^ F.expWidth - 2)) ^ 2 - 1) / 3
        * (F.radix * (14 * F.radix ^ 2 - 9 * F.radix + 1) / 6) := by
  rw [F.zeroExp_eq hE, magSum2_block]

theorem magPowSum_three_zeroExp (hE : 2 ≤ F.expWidth) :
    F.magPowSum 3 F.zeroExp = ((F.radix : ℝ) * (F.radix - 1) / 2) ^ 2
      + ((2 ^ (2 ^ F.expWidth - 2)) ^ 3 - 1) / 7 * binadeSum3 F.radix F.radix := by
  rw [F.zeroExp_eq hE, magPowSum_three_block]

theorem magPowSum_four_zeroExp (hE : 2 ≤ F.expWidth) :
    F.magPowSum 4 F.zeroExp = ((F.radix : ℝ) - 1) * F.radix * (2 * F.radix - 1)
        * (3 * F.radix ^ 2 - 3 * F.radix - 1) / 30
      + ((2 ^ (2 ^ F.expWidth - 2)) ^ 4 - 1) / 15 * binadeSum4 F.radix F.radix := by
  rw [F.zeroExp_eq hE, magPowSum_four_block]

end FloatFormat

/-! ### Positive finite floats -/

namespace PositiveFiniteFloats

variable (F : FloatFormat)

theorem ends_eq (hZ : 2 ≤ F.zeroExp) :
    F.posOrd 1 = F.zeroExp + 2 ∧ F.posOrd (F.zeroExp - 1) = 2 * F.zeroExp ∧
      F.posOrd 1 ≤ F.posOrd (F.zeroExp - 1) := by
  unfold posOrd
  refine ⟨by push_cast; ring, by omega, by omega⟩

theorem count_eq (hZ : 2 ≤ F.zeroExp) :
    count (F.posOrd 1) (F.posOrd (F.zeroExp - 1)) = F.zeroExp - 1 := by
  unfold count posOrd; omega

/-- **The raw moments**: `m_p = u^p P_p/(Z − 1)`. -/
theorem rangeMoment_eq (hZ : 2 ≤ F.zeroExp) {p : ℕ} (hp : p ≠ 0) :
    F.rangeMoment (F.posOrd 1) (F.posOrd (F.zeroExp - 1)) p = F.positiveFiniteMoment p := by
  obtain ⟨h1, h2, -⟩ := ends_eq F hZ
  unfold rangeMoment positiveFiniteMoment ordPowSum
  rw [count_eq F hZ, h1, h2, show ((2 : ℤ) * F.zeroExp + 1 - F.zeroExp - 1).natAbs = F.zeroExp by
      omega, show ((F.zeroExp : ℤ) + 2 - F.zeroExp - 1).natAbs = 1 by omega,
    ite_eq_left (by omega), ite_eq_left (by omega), F.magPowSum_at_one hp,
    Nat.cast_sub (by omega)]
  simp

theorem moment_eq (hZ : 2 ≤ F.zeroExp) {p : ℕ} (hp : p ≠ 0) :
    ∫ n, F.ordVal n ^ p ∂(positiveFiniteFloats F) = F.positiveFiniteMoment p := by
  unfold positiveFiniteFloats
  rw [UniformFloat.moment_eq F (ends_eq F hZ).2.2, rangeMoment_eq F hZ hp]

/-- **The mean** is `m₁ = u P₁/(Z − 1)`. -/
theorem mean_eq (hZ : 2 ≤ F.zeroExp) :
    ∫ n, F.ordVal n ∂(positiveFiniteFloats F) = F.positiveFiniteMoment 1 := by
  rw [← moment_eq F hZ one_ne_zero]
  simp only [pow_one]

/-- **The variance** is `m₂ − m₁²`. -/
theorem variance_eq (hZ : 2 ≤ F.zeroExp) :
    variance F.ordVal (positiveFiniteFloats F)
      = F.positiveFiniteMoment 2 - F.positiveFiniteMoment 1 ^ 2 := by
  unfold positiveFiniteFloats
  rw [UniformFloat.variance_eq_moment F (ends_eq F hZ).2.2, rangeMoment_eq F hZ two_ne_zero,
    rangeMoment_eq F hZ one_ne_zero]

/-- **The skewness.** -/
theorem skewness_eq (hZ : 2 ≤ F.zeroExp) :
    skewness F.ordVal (positiveFiniteFloats F)
      = (F.positiveFiniteMoment 3 - 3 * F.positiveFiniteMoment 1 * F.positiveFiniteMoment 2
          + 2 * F.positiveFiniteMoment 1 ^ 3)
        / Real.sqrt (F.positiveFiniteMoment 2 - F.positiveFiniteMoment 1 ^ 2) ^ 3 := by
  unfold positiveFiniteFloats
  rw [UniformFloat.skewness_eq F (ends_eq F hZ).2.2, rangeMoment_eq F hZ three_ne_zero,
    rangeMoment_eq F hZ two_ne_zero, rangeMoment_eq F hZ one_ne_zero]

/-- **The excess kurtosis.** -/
theorem excessKurtosis_eq (hZ : 2 ≤ F.zeroExp) :
    excessKurtosis F.ordVal (positiveFiniteFloats F)
      = (F.positiveFiniteMoment 4 - 4 * F.positiveFiniteMoment 1 * F.positiveFiniteMoment 3
          + 6 * F.positiveFiniteMoment 1 ^ 2 * F.positiveFiniteMoment 2
          - 3 * F.positiveFiniteMoment 1 ^ 4)
        / (F.positiveFiniteMoment 2 - F.positiveFiniteMoment 1 ^ 2) ^ 2 - 3 := by
  unfold positiveFiniteFloats
  rw [UniformFloat.excessKurtosis_eq F (ends_eq F hZ).2.2, rangeMoment_eq F hZ four_ne_zero,
    rangeMoment_eq F hZ three_ne_zero, rangeMoment_eq F hZ two_ne_zero,
    rangeMoment_eq F hZ one_ne_zero]

/-- **The median is `1.5`.** -/
theorem isMedian_iff (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (t : ℝ) :
    IsMedian F.ordVal (positiveFiniteFloats F) t ↔ t = 3 / 2 := by
  have hZ := F.two_le_zeroExp hE hM
  obtain ⟨hhalf, -, -⟩ := F.zeroExp_half hE hM
  set H := F.radix * (2 ^ (F.expWidth - 1) - 1) + 2 ^ (F.mantWidth - 1) with hH
  have hc := count_eq F hZ
  unfold positiveFiniteFloats
  rw [UniformFloat.isMedian_iff F (ends_eq F hZ).2.2,
    show F.posOrd 1 + (((count (F.posOrd 1) (F.posOrd (F.zeroExp - 1)) - 1) / 2 : ℕ) : ℤ)
      = F.posOrd H by rw [hc]; unfold posOrd; omega,
    show F.posOrd 1 + ((count (F.posOrd 1) (F.posOrd (F.zeroExp - 1)) / 2 : ℕ) : ℤ)
      = F.posOrd H by rw [hc]; unfold posOrd; omega,
    ordVal_posOrd, F.mag_half_zeroExp hE hM, ← le_antisymm_iff, eq_comm]

end PositiveFiniteFloats

/-! ### Negative finite floats -/

namespace NegativeFiniteFloats

variable (F : FloatFormat)

theorem ends_eq (hZ : 2 ≤ F.zeroExp) :
    F.negOrd (F.zeroExp - 1) = 1 ∧ F.negOrd 1 = F.zeroExp - 1 ∧
      F.negOrd (F.zeroExp - 1) ≤ F.negOrd 1 := by
  unfold negOrd
  refine ⟨by omega, by push_cast; ring, by omega⟩

theorem count_eq (hZ : 2 ≤ F.zeroExp) :
    count (F.negOrd (F.zeroExp - 1)) (F.negOrd 1) = F.zeroExp - 1 := by
  unfold count negOrd; omega

/-- **The raw moments**: `(−1)^p m_p`. -/
theorem rangeMoment_eq (hZ : 2 ≤ F.zeroExp) {p : ℕ} (hp : p ≠ 0) :
    F.rangeMoment (F.negOrd (F.zeroExp - 1)) (F.negOrd 1) p
      = (-1) ^ p * F.positiveFiniteMoment p := by
  obtain ⟨h1, h2, -⟩ := ends_eq F hZ
  unfold rangeMoment positiveFiniteMoment ordPowSum
  rw [count_eq F hZ, h1, h2, show ((F.zeroExp : ℤ) - 1 + 1 - F.zeroExp - 1).natAbs = 1 by omega,
    show ((1 : ℤ) - F.zeroExp - 1).natAbs = F.zeroExp by omega,
    ite_eq_right (by omega), ite_eq_right (by omega), F.magPowSum_at_one hp,
    Nat.cast_sub (by omega)]
  simp only [mul_zero, zero_sub, Nat.cast_one]
  ring

theorem moment_eq (hZ : 2 ≤ F.zeroExp) {p : ℕ} (hp : p ≠ 0) :
    ∫ n, F.ordVal n ^ p ∂(negativeFiniteFloats F) = (-1) ^ p * F.positiveFiniteMoment p := by
  unfold negativeFiniteFloats
  rw [UniformFloat.moment_eq F (ends_eq F hZ).2.2, rangeMoment_eq F hZ hp]

/-- **The mean** is `−m₁`. -/
theorem mean_eq (hZ : 2 ≤ F.zeroExp) :
    ∫ n, F.ordVal n ∂(negativeFiniteFloats F) = -F.positiveFiniteMoment 1 := by
  have := moment_eq F hZ one_ne_zero
  simpa using this

/-- **The variance** is that of the positive finite floats. -/
theorem variance_eq (hZ : 2 ≤ F.zeroExp) :
    variance F.ordVal (negativeFiniteFloats F)
      = F.positiveFiniteMoment 2 - F.positiveFiniteMoment 1 ^ 2 := by
  unfold negativeFiniteFloats
  rw [UniformFloat.variance_eq_moment F (ends_eq F hZ).2.2, rangeMoment_eq F hZ two_ne_zero,
    rangeMoment_eq F hZ one_ne_zero]
  ring

/-- **The skewness** is minus that of the positive finite floats. -/
theorem skewness_eq (hZ : 2 ≤ F.zeroExp) :
    skewness F.ordVal (negativeFiniteFloats F) = -skewness F.ordVal (positiveFiniteFloats F) := by
  rw [PositiveFiniteFloats.skewness_eq F hZ]
  unfold negativeFiniteFloats
  rw [UniformFloat.skewness_eq F (ends_eq F hZ).2.2, rangeMoment_eq F hZ three_ne_zero,
    rangeMoment_eq F hZ two_ne_zero, rangeMoment_eq F hZ one_ne_zero,
    show ((-1 : ℝ) ^ 2 * F.positiveFiniteMoment 2 - ((-1) ^ 1 * F.positiveFiniteMoment 1) ^ 2)
      = F.positiveFiniteMoment 2 - F.positiveFiniteMoment 1 ^ 2 by ring]
  ring

/-- **The excess kurtosis** is that of the positive finite floats. -/
theorem excessKurtosis_eq (hZ : 2 ≤ F.zeroExp) :
    excessKurtosis F.ordVal (negativeFiniteFloats F)
      = excessKurtosis F.ordVal (positiveFiniteFloats F) := by
  rw [PositiveFiniteFloats.excessKurtosis_eq F hZ]
  unfold negativeFiniteFloats
  rw [UniformFloat.excessKurtosis_eq F (ends_eq F hZ).2.2, rangeMoment_eq F hZ four_ne_zero,
    rangeMoment_eq F hZ three_ne_zero, rangeMoment_eq F hZ two_ne_zero,
    rangeMoment_eq F hZ one_ne_zero]
  ring

/-- **The median is `−1.5`.** -/
theorem isMedian_iff (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (t : ℝ) :
    IsMedian F.ordVal (negativeFiniteFloats F) t ↔ t = -(3 / 2) := by
  have hZ := F.two_le_zeroExp hE hM
  obtain ⟨hhalf, -, -⟩ := F.zeroExp_half hE hM
  set H := F.radix * (2 ^ (F.expWidth - 1) - 1) + 2 ^ (F.mantWidth - 1) with hH
  have hc := count_eq F hZ
  unfold negativeFiniteFloats
  rw [UniformFloat.isMedian_iff F (ends_eq F hZ).2.2,
    show F.negOrd (F.zeroExp - 1)
        + (((count (F.negOrd (F.zeroExp - 1)) (F.negOrd 1) - 1) / 2 : ℕ) : ℤ)
      = F.negOrd H by rw [hc]; unfold negOrd; omega,
    show F.negOrd (F.zeroExp - 1) + ((count (F.negOrd (F.zeroExp - 1)) (F.negOrd 1) / 2 : ℕ) : ℤ)
      = F.negOrd H by rw [hc]; unfold negOrd; omega,
    ordVal_negOrd, F.mag_half_zeroExp hE hM, ← le_antisymm_iff, eq_comm]

end NegativeFiniteFloats

/-! ### All finite floats -/

namespace FiniteFloats

variable (F : FloatFormat)

theorem ends_eq (hZ : 2 ≤ F.zeroExp) :
    F.negOrd (F.zeroExp - 1) = 1 ∧ F.posOrd (F.zeroExp - 1) = 2 * F.zeroExp ∧
      F.negOrd (F.zeroExp - 1) ≤ F.posOrd (F.zeroExp - 1) ∧
      F.negOrd (F.zeroExp - 1) + F.posOrd (F.zeroExp - 1) = F.largestOrd := by
  unfold negOrd posOrd largestOrd
  refine ⟨by omega, by omega, by omega, by push_cast; omega⟩

theorem count_eq (hZ : 2 ≤ F.zeroExp) :
    count (F.negOrd (F.zeroExp - 1)) (F.posOrd (F.zeroExp - 1)) = 2 * F.zeroExp := by
  unfold count negOrd posOrd; omega

/-- **The even raw moments**: `M_p = u^p P_p/Z`. -/
theorem rangeMoment_even (hZ : 2 ≤ F.zeroExp) {p : ℕ} (hp : Even p) :
    F.rangeMoment (F.negOrd (F.zeroExp - 1)) (F.posOrd (F.zeroExp - 1)) p = F.finiteMoment p := by
  obtain ⟨h1, h2, -, -⟩ := ends_eq F hZ
  have hZ0 : (F.zeroExp : ℝ) ≠ 0 := by exact_mod_cast (show F.zeroExp ≠ 0 by omega)
  unfold rangeMoment finiteMoment ordPowSum
  rw [count_eq F hZ, h1, h2, show ((2 : ℤ) * F.zeroExp + 1 - F.zeroExp - 1).natAbs = F.zeroExp by
      omega, show ((1 : ℤ) - F.zeroExp - 1).natAbs = F.zeroExp by omega,
    ite_eq_left (by omega), ite_eq_right (by omega), hp.neg_one_pow]
  push_cast
  field_simp
  ring

/-- **The mean is `0`.** -/
theorem mean_eq (hZ : 2 ≤ F.zeroExp) : ∫ n, F.ordVal n ∂(finiteFloats F) = 0 :=
  UniformFloat.mean_symm F (ends_eq F hZ).2.2.1 (ends_eq F hZ).2.2.2

/-- **The variance** is `M₂ = u² P₂/Z`. -/
theorem variance_eq (hZ : 2 ≤ F.zeroExp) :
    variance F.ordVal (finiteFloats F) = F.finiteMoment 2 := by
  obtain ⟨-, -, h, hs⟩ := ends_eq F hZ
  unfold finiteFloats
  rw [UniformFloat.variance_eq_moment F h, rangeMoment_even F hZ (by decide),
    UniformFloat.rangeMoment_odd_symm F h hs (by decide : Odd 1)]
  ring

/-- **The skewness is `0`.** -/
theorem skewness_eq (hZ : 2 ≤ F.zeroExp) : skewness F.ordVal (finiteFloats F) = 0 :=
  UniformFloat.skewness_symm F (ends_eq F hZ).2.2.1 (ends_eq F hZ).2.2.2

/-- **The excess kurtosis** is `M₄/M₂² − 3`. -/
theorem excessKurtosis_eq (hZ : 2 ≤ F.zeroExp) :
    excessKurtosis F.ordVal (finiteFloats F) = F.finiteMoment 4 / F.finiteMoment 2 ^ 2 - 3 := by
  obtain ⟨-, -, h, hs⟩ := ends_eq F hZ
  unfold finiteFloats
  rw [UniformFloat.excessKurtosis_symm F h hs, rangeMoment_even F hZ (by decide),
    rangeMoment_even F hZ (by decide)]

/-- **The median is `0`**: the two middle floats are `−0` and `+0`. -/
theorem isMedian_iff (hZ : 2 ≤ F.zeroExp) (t : ℝ) :
    IsMedian F.ordVal (finiteFloats F) t ↔ t = 0 := by
  have hc := count_eq F hZ
  unfold finiteFloats
  rw [UniformFloat.isMedian_iff F (ends_eq F hZ).2.2.1,
    show F.negOrd (F.zeroExp - 1)
        + (((count (F.negOrd (F.zeroExp - 1)) (F.posOrd (F.zeroExp - 1)) - 1) / 2 : ℕ) : ℤ)
      = F.negOrd 0 by rw [hc]; unfold negOrd; omega,
    show F.negOrd (F.zeroExp - 1)
        + ((count (F.negOrd (F.zeroExp - 1)) (F.posOrd (F.zeroExp - 1)) / 2 : ℕ) : ℤ)
      = F.posOrd 0 by rw [hc]; unfold negOrd posOrd; omega,
    ordVal_negOrd, ordVal_posOrd, (F.mag_eq_zero_iff 0).mpr rfl, neg_zero, ← le_antisymm_iff,
    eq_comm]

end FiniteFloats

end Azurite.Probability
