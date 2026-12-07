/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.UniformInt

@[expose] public section

/-!
# The uniform distribution on `k`-bit numbers

`uniformBits k = uniformIcc 0 (2^k − 1)` is the uniform distribution on `0, 1, …, 2^k − 1`, the
distribution of Malachite's `random_unsigned_bit_chunks` with chunk size `k` (and, for `k` the
width of the type, of `random_primitive_ints` on an unsigned type). It is the special case
`n = 2^k` of `uniformIcc`; with `X` the identity (as a real):

* each of the `2^k` values has probability `2^(−k)`, every other integer `0` (`measure_singleton`);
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
noncomputable def uniformBits (k : ℕ) : Measure ℤ := uniformIcc 0 (2 ^ k - 1)

namespace UniformBits

theorem le (k : ℕ) : (0 : ℤ) ≤ 2 ^ k - 1 := by
  have : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  linarith

theorem count_eq (k : ℕ) : UniformIcc.count 0 (2 ^ k - 1) = 2 ^ k := by
  unfold UniformIcc.count
  rw [show (2 : ℤ) ^ k - 1 + 1 - 0 = ((2 ^ k : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]

theorem count_sq (k : ℕ) : ((UniformIcc.count 0 (2 ^ k - 1) : ℕ) : ℝ) ^ 2 = 4 ^ k := by
  rw [count_eq]
  push_cast
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

/-- **Each value has probability `2^(−k)`**, every other integer `0`. -/
theorem measure_singleton (k : ℕ) (x : ℤ) :
    uniformBits k {x} = if 0 ≤ x ∧ x < 2 ^ k then ((2 : ℝ≥0∞) ^ k)⁻¹ else 0 := by
  rw [uniformBits, UniformIcc.measure_singleton, count_eq]
  push_cast
  congr 1
  apply propext
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-- **The modes** are exactly the values `0, …, 2^k − 1`. -/
theorem isMode_iff (k : ℕ) (x : ℤ) : IsMode (uniformBits k) x ↔ 0 ≤ x ∧ x < 2 ^ k := by
  rw [uniformBits, UniformIcc.isMode_iff (le k)]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-- **The mean** is `(2^k − 1)/2`. -/
theorem mean_eq (k : ℕ) : ∫ x, intVal x ∂(uniformBits k) = (2 ^ k - 1) / 2 := by
  rw [uniformBits, UniformIcc.mean_eq (le k)]
  push_cast
  ring

/-- **The variance** is `(4^k − 1)/12`. -/
theorem variance_eq (k : ℕ) : variance intVal (uniformBits k) = (4 ^ k - 1) / 12 := by
  rw [uniformBits, UniformIcc.variance_eq (le k), count_sq]

/-- **The standard deviation** is `√((4^k − 1)/12)`. -/
theorem stdDev_eq (k : ℕ) : stdDev intVal (uniformBits k) = Real.sqrt ((4 ^ k - 1) / 12) := by
  rw [stdDev, variance_eq]

/-- The third central moment vanishes. -/
theorem centralMoment_three_eq (k : ℕ) : centralMoment intVal 3 (uniformBits k) = 0 :=
  UniformIcc.centralMoment_three_eq (le k)

/-- The fourth central moment is `(4^k − 1)(3 · 4^k − 7)/240`. -/
theorem centralMoment_four_eq (k : ℕ) :
    centralMoment intVal 4 (uniformBits k) = (4 ^ k - 1) * (3 * 4 ^ k - 7) / 240 := by
  rw [uniformBits, UniformIcc.centralMoment_four_eq (le k), count_sq]

/-- **The skewness** is `0`. -/
theorem skewness_eq (k : ℕ) : skewness intVal (uniformBits k) = 0 :=
  UniformIcc.skewness_eq (le k)

/-- **The excess kurtosis** is `−6(4^k + 1)/(5(4^k − 1))` when `k ≥ 1`. -/
theorem excessKurtosis_eq {k : ℕ} (hk : 0 < k) :
    excessKurtosis intVal (uniformBits k) = -6 * (4 ^ k + 1) / (5 * (4 ^ k - 1)) := by
  have h2 : (2 : ℤ) ≤ 2 ^ k := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  rw [uniformBits, UniformIcc.excessKurtosis_eq (by omega), count_sq]

/-- **The medians** for `k ≥ 1` are exactly the reals in `[2^(k−1) − 1, 2^(k−1)]`. -/
theorem isMedian_iff {k : ℕ} (hk : 0 < k) (m : ℝ) :
    IsMedian intVal (uniformBits k) m ↔ 2 ^ (k - 1) - 1 ≤ m ∧ m ≤ 2 ^ (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [uniformBits, UniformIcc.isMedian_iff (le _), count_eq, Nat.add_sub_cancel]
  have hp : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have e1 : (2 ^ (j + 1) - 1) / 2 = 2 ^ j - 1 := by rw [pow_succ]; omega
  have e2 : 2 ^ (j + 1) / 2 = 2 ^ j := by rw [pow_succ]; omega
  rw [e1, e2]
  push_cast [Nat.cast_sub hp]
  simp

/-- For `k = 0` the only value, and the only median, is `0`. -/
theorem isMedian_zero_iff (m : ℝ) : IsMedian intVal (uniformBits 0) m ↔ m = 0 := by
  rw [uniformBits, UniformIcc.isMedian_iff (le _), count_eq]
  norm_num
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · rintro rfl; simp

/-- The mean `(2^k − 1)/2` is always a median. -/
theorem isMedian_mid (k : ℕ) : IsMedian intVal (uniformBits k) ((2 ^ k - 1) / 2) := by
  have := UniformIcc.isMedian_mid (le k)
  push_cast at this
  simpa [uniformBits] using this

end UniformBits

end Azurite.Probability
