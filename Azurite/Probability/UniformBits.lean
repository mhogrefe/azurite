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
# The uniform distribution on `k`-bit numbers

`uniformBits k = uniformNatIcc 0 (2^k − 1)` is the uniform distribution on `0, 1, …, 2^k − 1`, the
distribution of Malachite's `random_unsigned_bit_chunks` with chunk size `k` (and, for `k` the
width of the type, of `random_primitive_ints` on an unsigned type). It is the special case
`n = 2^k` of `uniformNatIcc`; with `X` the identity (as a real):

* each of the `2^k` values has probability `2^(−k)`, every other natural `0` (`measure_singleton`);
* the modes are exactly the values `0, …, 2^k − 1` (`isMode_iff`);
* for `k ≥ 1` the medians are exactly the reals in `[2^(k−1) − 1, 2^(k−1)]` (`isMedian_iff`); for
  `k = 0` the only median is `0` (`isMedian_zero_iff`); `(2^k − 1)/2` is always one
  (`isMedian_mid`);
* the mean is `(2^k − 1)/2` (`mean_eq`);
* the variance is `(4^k − 1)/12` (`variance_eq`), so the standard deviation is `√((4^k − 1)/12)`
  (`stdDev_eq`);
* the third central moment and the skewness are `0` (`skewness_eq`);
* the fourth central moment is `(4^k − 1)(3 · 4^k − 7)/240` (`centralMoment_four_eq`);
* the excess kurtosis is `−6(4^k + 1)/(5(4^k − 1))` for `k ≥ 1` (`excessKurtosis_eq`), tending
  to `−6/5`, the value for the continuous uniform distribution.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Azurite.Probability

/-- The uniform distribution on the `k`-bit numbers `0, 1, …, 2^k − 1`. -/
noncomputable def uniformBits (k : ℕ) : Measure ℕ := uniformNatIcc 0 (2 ^ k - 1)

namespace UniformBits

theorem le (k : ℕ) : 0 ≤ 2 ^ k - 1 := Nat.zero_le _

theorem count_eq (k : ℕ) : UniformNatIcc.count 0 (2 ^ k - 1) = 2 ^ k := by
  have := Nat.two_pow_pos k
  unfold UniformNatIcc.count
  omega

theorem count_sq (k : ℕ) : ((UniformNatIcc.count 0 (2 ^ k - 1) : ℕ) : ℝ) ^ 2 = 4 ^ k := by
  rw [count_eq]
  push_cast
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

theorem cast_top (k : ℕ) : ((2 ^ k - 1 : ℕ) : ℝ) = 2 ^ k - 1 := by
  rw [Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  rfl

/-- **Seen on the integers**, the distribution is `uniformIcc 0 (2^k − 1)`. -/
theorem map_cast (k : ℕ) :
    (uniformBits k).map (Nat.cast : ℕ → ℤ) = uniformIcc 0 (2 ^ k - 1) := by
  rw [uniformBits, UniformNatIcc.map_cast, Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  rfl

/-- **Each value has probability `2^(−k)`**, every other natural `0`. -/
theorem measure_singleton (k x : ℕ) :
    uniformBits k {x} = if x < 2 ^ k then ((2 : ℝ≥0∞) ^ k)⁻¹ else 0 := by
  have := Nat.two_pow_pos k
  rw [uniformBits, UniformNatIcc.measure_singleton, count_eq]
  push_cast
  congr 1
  apply propext
  constructor
  · rintro ⟨-, h2⟩; omega
  · intro h; exact ⟨Nat.zero_le _, by omega⟩

/-- **The modes** are exactly the values `0, …, 2^k − 1`. -/
theorem isMode_iff (k x : ℕ) : IsMode (uniformBits k) x ↔ x < 2 ^ k := by
  have := Nat.two_pow_pos k
  rw [uniformBits, UniformNatIcc.isMode_iff (le k)]
  constructor
  · rintro ⟨-, h2⟩; omega
  · intro h; exact ⟨Nat.zero_le _, by omega⟩

/-- **The mean** is `(2^k − 1)/2`. -/
theorem mean_eq (k : ℕ) : ∫ x, natVal x ∂(uniformBits k) = (2 ^ k - 1) / 2 := by
  rw [uniformBits, UniformNatIcc.mean_eq (le k), cast_top]
  push_cast
  ring

/-- **The variance** is `(4^k − 1)/12`. -/
theorem variance_eq (k : ℕ) : variance natVal (uniformBits k) = (4 ^ k - 1) / 12 := by
  rw [uniformBits, UniformNatIcc.variance_eq (le k), count_sq]

/-- **The standard deviation** is `√((4^k − 1)/12)`. -/
theorem stdDev_eq (k : ℕ) : stdDev natVal (uniformBits k) = Real.sqrt ((4 ^ k - 1) / 12) := by
  rw [stdDev, variance_eq]

/-- The third central moment vanishes. -/
theorem centralMoment_three_eq (k : ℕ) : centralMoment natVal 3 (uniformBits k) = 0 :=
  UniformNatIcc.centralMoment_three_eq (le k)

/-- The fourth central moment is `(4^k − 1)(3 · 4^k − 7)/240`. -/
theorem centralMoment_four_eq (k : ℕ) :
    centralMoment natVal 4 (uniformBits k) = (4 ^ k - 1) * (3 * 4 ^ k - 7) / 240 := by
  rw [uniformBits, UniformNatIcc.centralMoment_four_eq (le k), count_sq]

/-- **The skewness** is `0`. -/
theorem skewness_eq (k : ℕ) : skewness natVal (uniformBits k) = 0 :=
  UniformNatIcc.skewness_eq (le k)

/-- **The excess kurtosis** is `−6(4^k + 1)/(5(4^k − 1))` when `k ≥ 1`. -/
theorem excessKurtosis_eq {k : ℕ} (hk : 0 < k) :
    excessKurtosis natVal (uniformBits k) = -6 * (4 ^ k + 1) / (5 * (4 ^ k - 1)) := by
  have h2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  rw [uniformBits, UniformNatIcc.excessKurtosis_eq (by omega), count_sq]

/-- **The medians** for `k ≥ 1` are exactly the reals in `[2^(k−1) − 1, 2^(k−1)]`. -/
theorem isMedian_iff {k : ℕ} (hk : 0 < k) (m : ℝ) :
    IsMedian natVal (uniformBits k) m ↔ 2 ^ (k - 1) - 1 ≤ m ∧ m ≤ 2 ^ (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [uniformBits, UniformNatIcc.isMedian_iff (le _), count_eq, Nat.add_sub_cancel]
  have hp : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have e1 : (2 ^ (j + 1) - 1) / 2 = 2 ^ j - 1 := by rw [pow_succ]; omega
  have e2 : 2 ^ (j + 1) / 2 = 2 ^ j := by rw [pow_succ]; omega
  rw [e1, e2]
  push_cast [Nat.cast_sub hp]
  simp

/-- For `k = 0` the only value, and the only median, is `0`. -/
theorem isMedian_zero_iff (m : ℝ) : IsMedian natVal (uniformBits 0) m ↔ m = 0 := by
  rw [uniformBits, UniformNatIcc.isMedian_iff (le _), count_eq]
  norm_num
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · rintro rfl; simp

/-- The mean `(2^k − 1)/2` is always a median. -/
theorem isMedian_mid (k : ℕ) : IsMedian natVal (uniformBits k) ((2 ^ k - 1) / 2) := by
  have := UniformNatIcc.isMedian_mid (le k)
  rw [cast_top] at this
  simpa [uniformBits] using this

end UniformBits

end Azurite.Probability
