/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.UniformNat

@[expose] public section

/-!
# The uniform distribution on positive `k`-bit numbers

`uniformPositiveBits k = uniformNatIcc 1 (2^k − 1)` is the uniform distribution on `1, …, 2^k − 1`,
`n = 2^k − 1` values (`k ≥ 1`). Two Malachite generators have it:

* `random_positive_unsigneds` on an unsigned type of width `W`: `uniformPositiveBits W`
  (`positiveUnsigneds`);
* `random_positive_signeds` on a signed type of width `W`: `uniformPositiveBits (W − 1)`, seen
  on the integers (`positiveSigneds`, `W ≥ 2`).

With `K = 2^k` and `X` the identity (as a real):

* each value has probability `1/(K − 1)`, every other natural `0` (`measure_singleton`);
* the modes are exactly the values (`isMode_iff`);
* the only median is `2^(k − 1)` (`isMedian_iff`), since `n` is odd;
* the mean is `K/2 = 2^(k − 1)` (`mean_eq`);
* the variance is `K(K − 2)/12` (`variance_eq`);
* the third central moment and the skewness are `0` (`skewness_eq`);
* the fourth central moment is `K(K − 2)(3(K − 1)² − 7)/240` (`centralMoment_four_eq`), and the
  excess kurtosis is `−6((K − 1)² + 1)/(5K(K − 2))` for `k ≥ 2` (`excessKurtosis_eq`).

`PositiveUnsigneds` and `PositiveSigneds` restate these in terms of the width `W`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Azurite.Probability

/-- The uniform distribution on `1, 2, …, 2^k − 1`. -/
noncomputable def uniformPositiveBits (k : ℕ) : Measure ℕ := uniformNatIcc 1 (2 ^ k - 1)

/-- Malachite's `random_positive_unsigneds` on a type of width `W`. -/
noncomputable def positiveUnsigneds (W : ℕ) : Measure ℕ := uniformPositiveBits W

/-- Malachite's `random_positive_signeds` on a type of width `W`. -/
noncomputable def positiveSigneds (W : ℕ) : Measure ℤ :=
  (uniformPositiveBits (W - 1)).map (Nat.cast : ℕ → ℤ)

namespace UniformPositiveBits

variable {k : ℕ}

theorem two_le (hk : 1 ≤ k) : 2 ≤ 2 ^ k :=
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk

theorem le (hk : 1 ≤ k) : 1 ≤ 2 ^ k - 1 := by have := two_le hk; omega

theorem lt (hk : 2 ≤ k) : 1 < 2 ^ k - 1 := by
  have : 4 ≤ 2 ^ k :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  omega

theorem count_eq (hk : 1 ≤ k) : UniformNatIcc.count 1 (2 ^ k - 1) = 2 ^ k - 1 := by
  have := two_le hk
  unfold UniformNatIcc.count
  omega

theorem cast_top (k : ℕ) : ((2 ^ k - 1 : ℕ) : ℝ) = 2 ^ k - 1 := by
  rw [Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  rfl

/-- The number of values as a real, `2^k − 1`. -/
theorem count_cast (hk : 1 ≤ k) : (UniformNatIcc.count 1 (2 ^ k - 1) : ℝ) = 2 ^ k - 1 := by
  rw [count_eq hk, cast_top]

/-- **Each value has probability `1/(2^k − 1)`**, every other natural `0`. -/
theorem measure_singleton (hk : 1 ≤ k) (x : ℕ) :
    uniformPositiveBits k {x}
      = if 1 ≤ x ∧ x < 2 ^ k then (((2 ^ k - 1 : ℕ) : ℝ≥0∞))⁻¹ else 0 := by
  rw [uniformPositiveBits, UniformNatIcc.measure_singleton, count_eq hk]
  congr 1
  apply propext
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-- **The modes** are exactly the values `1, …, 2^k − 1`. -/
theorem isMode_iff (hk : 1 ≤ k) (x : ℕ) :
    IsMode (uniformPositiveBits k) x ↔ 1 ≤ x ∧ x < 2 ^ k := by
  rw [uniformPositiveBits, UniformNatIcc.isMode_iff (le hk)]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-- **The only median** is `2^(k − 1)`. -/
theorem isMedian_iff (hk : 1 ≤ k) (m : ℝ) :
    IsMedian natVal (uniformPositiveBits k) m ↔ m = 2 ^ (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [uniformPositiveBits, UniformNatIcc.isMedian_iff (le hk), count_eq hk, Nat.add_sub_cancel]
  have hp : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have e1 : 1 + (2 ^ (j + 1) - 1 - 1) / 2 = 2 ^ j := by rw [pow_succ]; omega
  have e2 : 1 + (2 ^ (j + 1) - 1) / 2 = 2 ^ j := by rw [pow_succ]; omega
  rw [e1, e2]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · rintro rfl; exact ⟨le_rfl, le_rfl⟩

/-- **The mean** is `2^(k − 1)`, i.e. `K/2`. -/
theorem mean_eq (hk : 1 ≤ k) : ∫ x, natVal x ∂(uniformPositiveBits k) = 2 ^ k / 2 := by
  rw [uniformPositiveBits, UniformNatIcc.mean_eq (le hk), cast_top]
  push_cast
  ring

/-- **The variance** is `K(K − 2)/12` with `K = 2^k`. -/
theorem variance_eq (hk : 1 ≤ k) :
    variance natVal (uniformPositiveBits k) = 2 ^ k * (2 ^ k - 2) / 12 := by
  rw [uniformPositiveBits, UniformNatIcc.variance_eq (le hk), count_cast hk]
  ring

/-- **The standard deviation** is `√(K(K − 2)/12)`. -/
theorem stdDev_eq (hk : 1 ≤ k) :
    stdDev natVal (uniformPositiveBits k) = Real.sqrt (2 ^ k * (2 ^ k - 2) / 12) := by
  rw [stdDev, variance_eq hk]

/-- The third central moment vanishes. -/
theorem centralMoment_three_eq (hk : 1 ≤ k) :
    centralMoment natVal 3 (uniformPositiveBits k) = 0 :=
  UniformNatIcc.centralMoment_three_eq (le hk)

/-- **The skewness** is `0`. -/
theorem skewness_eq (hk : 1 ≤ k) : skewness natVal (uniformPositiveBits k) = 0 :=
  UniformNatIcc.skewness_eq (le hk)

/-- The fourth central moment is `K(K − 2)(3(K − 1)² − 7)/240`. -/
theorem centralMoment_four_eq (hk : 1 ≤ k) :
    centralMoment natVal 4 (uniformPositiveBits k)
      = 2 ^ k * (2 ^ k - 2) * (3 * (2 ^ k - 1) ^ 2 - 7) / 240 := by
  rw [uniformPositiveBits, UniformNatIcc.centralMoment_four_eq (le hk), count_cast hk]
  ring

/-- **The excess kurtosis** is `−6((K − 1)² + 1)/(5K(K − 2))` for `k ≥ 2`. -/
theorem excessKurtosis_eq (hk : 2 ≤ k) :
    excessKurtosis natVal (uniformPositiveBits k)
      = -6 * ((2 ^ k - 1) ^ 2 + 1) / (5 * (2 ^ k * (2 ^ k - 2))) := by
  rw [uniformPositiveBits, UniformNatIcc.excessKurtosis_eq (lt hk), count_cast (by omega)]
  ring

end UniformPositiveBits

namespace PositiveUnsigneds

variable {W : ℕ}

/-- `random_positive_unsigneds`: each of `1, …, 2^W − 1` has probability `1/(2^W − 1)`. -/
theorem measure_singleton (hW : 1 ≤ W) (x : ℕ) :
    positiveUnsigneds W {x}
      = if 1 ≤ x ∧ x < 2 ^ W then (((2 ^ W - 1 : ℕ) : ℝ≥0∞))⁻¹ else 0 :=
  UniformPositiveBits.measure_singleton hW x

/-- The only median is `2^(W − 1)`. -/
theorem isMedian_iff (hW : 1 ≤ W) (m : ℝ) :
    IsMedian natVal (positiveUnsigneds W) m ↔ m = 2 ^ (W - 1) :=
  UniformPositiveBits.isMedian_iff hW m

/-- The mean is `2^W/2`. -/
theorem mean_eq (hW : 1 ≤ W) : ∫ x, natVal x ∂(positiveUnsigneds W) = 2 ^ W / 2 :=
  UniformPositiveBits.mean_eq hW

/-- The variance is `2^W(2^W − 2)/12`. -/
theorem variance_eq (hW : 1 ≤ W) :
    variance natVal (positiveUnsigneds W) = 2 ^ W * (2 ^ W - 2) / 12 :=
  UniformPositiveBits.variance_eq hW

/-- The skewness is `0`. -/
theorem skewness_eq (hW : 1 ≤ W) : skewness natVal (positiveUnsigneds W) = 0 :=
  UniformPositiveBits.skewness_eq hW

/-- The excess kurtosis is `−6((2^W − 1)² + 1)/(5 · 2^W(2^W − 2))` for `W ≥ 2`. -/
theorem excessKurtosis_eq (hW : 2 ≤ W) :
    excessKurtosis natVal (positiveUnsigneds W)
      = -6 * ((2 ^ W - 1) ^ 2 + 1) / (5 * (2 ^ W * (2 ^ W - 2))) :=
  UniformPositiveBits.excessKurtosis_eq hW

end PositiveUnsigneds

namespace PositiveSigneds

variable {W : ℕ}

/-- `random_positive_signeds`: each of `1, …, 2^(W − 1) − 1` has probability
`1/(2^(W − 1) − 1)`. -/
theorem measure_singleton (hW : 2 ≤ W) (x : ℤ) :
    positiveSigneds W {x}
      = if 1 ≤ x ∧ x < 2 ^ (W - 1) then (((2 ^ (W - 1) - 1 : ℕ) : ℝ≥0∞))⁻¹ else 0 := by
  rw [positiveSigneds, NatCast.map_singleton_eq]
  by_cases hx : 0 ≤ x
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hx
    rw [ite_eq_left hx, Int.toNat_natCast, UniformPositiveBits.measure_singleton (by omega)]
    congr 1
    apply propext
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · rw [ite_eq_right hx, ite_eq_right (by omega)]

/-- The only median is `2^(W − 2)`. -/
theorem isMedian_iff (hW : 2 ≤ W) (m : ℝ) :
    IsMedian intVal (positiveSigneds W) m ↔ m = 2 ^ (W - 2) := by
  rw [positiveSigneds, NatCast.isMedian_map, UniformPositiveBits.isMedian_iff (by omega),
    Nat.sub_sub]

/-- The mean is `2^(W − 1)/2`. -/
theorem mean_eq (hW : 2 ≤ W) : ∫ x, intVal x ∂(positiveSigneds W) = 2 ^ (W - 1) / 2 := by
  rw [positiveSigneds, NatCast.mean_map, UniformPositiveBits.mean_eq (by omega)]

/-- The variance is `2^(W − 1)(2^(W − 1) − 2)/12`. -/
theorem variance_eq (hW : 2 ≤ W) :
    variance intVal (positiveSigneds W) = 2 ^ (W - 1) * (2 ^ (W - 1) - 2) / 12 := by
  rw [positiveSigneds, NatCast.variance_map, UniformPositiveBits.variance_eq (by omega)]

/-- The skewness is `0`. -/
theorem skewness_eq (hW : 2 ≤ W) : skewness intVal (positiveSigneds W) = 0 := by
  rw [positiveSigneds, NatCast.skewness_map, UniformPositiveBits.skewness_eq (by omega)]

/-- The excess kurtosis is `−6((2^(W−1) − 1)² + 1)/(5 · 2^(W−1)(2^(W−1) − 2))` for `W ≥ 3`. -/
theorem excessKurtosis_eq (hW : 3 ≤ W) :
    excessKurtosis intVal (positiveSigneds W)
      = -6 * ((2 ^ (W - 1) - 1) ^ 2 + 1) / (5 * (2 ^ (W - 1) * (2 ^ (W - 1) - 2))) := by
  rw [positiveSigneds, NatCast.excessKurtosis_map,
    UniformPositiveBits.excessKurtosis_eq (by omega)]

end PositiveSigneds

end Azurite.Probability
