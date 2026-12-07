/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.UniformBits

@[expose] public section

/-!
# The uniform distribution on `k`-bit signed integers

`uniformSigned k = uniformIcc (−2^(k−1)) (2^(k−1) − 1)` is the uniform distribution on the
integers representable in a signed type of width `k ≥ 1`, the distribution of Malachite's
`random_primitive_ints` on a signed type. It is the special case `n = 2^k` of `uniformIcc`;
with `X` the identity (as a real):

* each of the `2^k` values has probability `2^(−k)`, every other integer `0` (`measure_singleton`);
* the modes are exactly the values `−2^(k−1), …, 2^(k−1) − 1` (`isMode_iff`);
* the medians are exactly the reals in `[−1, 0]` (`isMedian_iff`);
* the mean is `−1/2` (`mean_eq`);
* the variance is `(4^k − 1)/12` (`variance_eq`), so the standard deviation is `√((4^k − 1)/12)`
  (`stdDev_eq`);
* the third central moment and the skewness are `0` (`skewness_eq`);
* the fourth central moment is `(4^k − 1)(3 · 4^k − 7)/240` (`centralMoment_four_eq`);
* the excess kurtosis is `−6(4^k + 1)/(5(4^k − 1))` (`excessKurtosis_eq`).

The distribution is `uniformBits k` shifted by `−2^(k−1)`, so all central moments agree with
those of `uniformBits k` (`centralMoment_eq_uniformBits`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Azurite.Probability

/-- The uniform distribution on the `k`-bit signed integers `−2^(k−1), …, 2^(k−1) − 1`. -/
noncomputable def uniformSigned (k : ℕ) : Measure ℤ := uniformIcc (-2 ^ (k - 1)) (2 ^ (k - 1) - 1)

namespace UniformSigned

variable {k : ℕ}

theorem le (k : ℕ) : -(2 : ℤ) ^ (k - 1) ≤ 2 ^ (k - 1) - 1 := by
  have : (1 : ℤ) ≤ 2 ^ (k - 1) := one_le_pow₀ (by norm_num)
  linarith

theorem count_eq (hk : 1 ≤ k) : UniformIcc.count (-2 ^ (k - 1)) (2 ^ (k - 1) - 1) = 2 ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  unfold UniformIcc.count
  rw [Nat.add_sub_cancel, show (2 : ℤ) ^ j - 1 + 1 - -2 ^ j = ((2 ^ (j + 1) : ℕ) : ℤ) by
    push_cast; ring, Int.toNat_natCast]

theorem count_sq (hk : 1 ≤ k) :
    ((UniformIcc.count (-2 ^ (k - 1)) (2 ^ (k - 1) - 1) : ℕ) : ℝ) ^ 2 = 4 ^ k := by
  rw [count_eq hk]
  push_cast
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

/-- **Each value has probability `2^(−k)`**, every other integer `0`. -/
theorem measure_singleton (hk : 1 ≤ k) (x : ℤ) :
    uniformSigned k {x}
      = if -2 ^ (k - 1) ≤ x ∧ x < 2 ^ (k - 1) then ((2 : ℝ≥0∞) ^ k)⁻¹ else 0 := by
  rw [uniformSigned, UniformIcc.measure_singleton, count_eq hk]
  push_cast
  congr 1
  apply propext
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-- **The modes** are exactly the values `−2^(k−1), …, 2^(k−1) − 1`. -/
theorem isMode_iff (x : ℤ) :
    IsMode (uniformSigned k) x ↔ -2 ^ (k - 1) ≤ x ∧ x < 2 ^ (k - 1) := by
  rw [uniformSigned, UniformIcc.isMode_iff (le k)]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-- **The mean** is `−1/2`. -/
theorem mean_eq : ∫ x, intVal x ∂(uniformSigned k) = -1 / 2 := by
  rw [uniformSigned, UniformIcc.mean_eq (le k)]
  push_cast
  ring

/-- **Translation invariance**: every central moment equals that of `uniformBits k`, the same
number `2^k` of consecutive values. -/
theorem centralMoment_eq_uniformBits (hk : 1 ≤ k) (p : ℕ) :
    centralMoment intVal p (uniformSigned k) = centralMoment natVal p (uniformBits k) := by
  rw [uniformSigned, uniformBits, UniformIcc.centralMoment_eq (le k),
    UniformNatIcc.centralMoment_eq (UniformBits.le k), count_eq hk, UniformBits.count_eq]

/-- **The variance** is `(4^k − 1)/12`. -/
theorem variance_eq (hk : 1 ≤ k) : variance intVal (uniformSigned k) = (4 ^ k - 1) / 12 := by
  rw [uniformSigned, UniformIcc.variance_eq (le k), count_sq hk]

/-- **The standard deviation** is `√((4^k − 1)/12)`. -/
theorem stdDev_eq (hk : 1 ≤ k) :
    stdDev intVal (uniformSigned k) = Real.sqrt ((4 ^ k - 1) / 12) := by
  rw [stdDev, variance_eq hk]

/-- The third central moment vanishes. -/
theorem centralMoment_three_eq : centralMoment intVal 3 (uniformSigned k) = 0 :=
  UniformIcc.centralMoment_three_eq (le k)

/-- The fourth central moment is `(4^k − 1)(3 · 4^k − 7)/240`. -/
theorem centralMoment_four_eq (hk : 1 ≤ k) :
    centralMoment intVal 4 (uniformSigned k) = (4 ^ k - 1) * (3 * 4 ^ k - 7) / 240 := by
  rw [uniformSigned, UniformIcc.centralMoment_four_eq (le k), count_sq hk]

/-- **The skewness** is `0`. -/
theorem skewness_eq : skewness intVal (uniformSigned k) = 0 :=
  UniformIcc.skewness_eq (le k)

/-- **The excess kurtosis** is `−6(4^k + 1)/(5(4^k − 1))`. -/
theorem excessKurtosis_eq (hk : 1 ≤ k) :
    excessKurtosis intVal (uniformSigned k) = -6 * (4 ^ k + 1) / (5 * (4 ^ k - 1)) := by
  have : (1 : ℤ) ≤ 2 ^ (k - 1) := one_le_pow₀ (by norm_num)
  rw [uniformSigned, UniformIcc.excessKurtosis_eq (by linarith), count_sq hk]

/-- **The medians** are exactly the reals in `[−1, 0]`. -/
theorem isMedian_iff (hk : 1 ≤ k) (m : ℝ) :
    IsMedian intVal (uniformSigned k) m ↔ -1 ≤ m ∧ m ≤ 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [uniformSigned, UniformIcc.isMedian_iff (le _), count_eq hk, Nat.add_sub_cancel]
  have hp : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have e1 : (2 ^ (j + 1) - 1) / 2 = 2 ^ j - 1 := by rw [pow_succ]; omega
  have e2 : 2 ^ (j + 1) / 2 = 2 ^ j := by rw [pow_succ]; omega
  rw [e1, e2]
  push_cast [Nat.cast_sub hp]
  ring_nf

end UniformSigned

end Azurite.Probability
