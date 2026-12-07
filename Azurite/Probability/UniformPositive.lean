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
# The uniform distribution on positive `k`-bit numbers

`uniformPositiveBits k = uniformIcc 1 (2^k − 1)` is the uniform distribution on `1, …, 2^k − 1`,
`n = 2^k − 1` values (`k ≥ 1`). Two Malachite generators have it:

* `random_positive_unsigneds` on an unsigned type of width `W`: `uniformPositiveBits W`
  (`positiveUnsigneds`);
* `random_positive_signeds` on a signed type of width `W`: `uniformPositiveBits (W − 1)`
  (`positiveSigneds`, `W ≥ 2`).

With `K = 2^k` and `X` the identity (as a real):

* each value has probability `1/(K − 1)`, every other integer `0` (`measure_singleton`);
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
noncomputable def uniformPositiveBits (k : ℕ) : Measure ℤ := uniformIcc 1 (2 ^ k - 1)

/-- Malachite's `random_positive_unsigneds` on a type of width `W`. -/
noncomputable def positiveUnsigneds (W : ℕ) : Measure ℤ := uniformPositiveBits W

/-- Malachite's `random_positive_signeds` on a type of width `W`. -/
noncomputable def positiveSigneds (W : ℕ) : Measure ℤ := uniformPositiveBits (W - 1)

namespace UniformPositiveBits

variable {k : ℕ}

theorem two_le (hk : 1 ≤ k) : (2 : ℤ) ≤ 2 ^ k :=
  calc (2 : ℤ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk

theorem le (hk : 1 ≤ k) : (1 : ℤ) ≤ 2 ^ k - 1 := by have := two_le hk; omega

theorem lt (hk : 2 ≤ k) : (1 : ℤ) < 2 ^ k - 1 := by
  have : (4 : ℤ) ≤ 2 ^ k :=
    calc (4 : ℤ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  omega

/-- The number of values as a real, `2^k − 1`. -/
theorem count_cast (hk : 1 ≤ k) : (UniformIcc.count 1 (2 ^ k - 1) : ℝ) = 2 ^ k - 1 := by
  rw [UniformIcc.count_cast (le hk)]; push_cast; ring

theorem count_eq (hk : 1 ≤ k) : UniformIcc.count 1 (2 ^ k - 1) = 2 ^ k - 1 := by
  have h : (UniformIcc.count 1 (2 ^ k - 1) : ℝ) = ((2 ^ k - 1 : ℕ) : ℝ) := by
    rw [count_cast hk, Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
  exact_mod_cast h

/-- **Each value has probability `1/(2^k − 1)`**, every other integer `0`. -/
theorem measure_singleton (hk : 1 ≤ k) (x : ℤ) :
    uniformPositiveBits k {x}
      = if 1 ≤ x ∧ x < 2 ^ k then (((2 ^ k - 1 : ℕ) : ℝ≥0∞))⁻¹ else 0 := by
  rw [uniformPositiveBits, UniformIcc.measure_singleton, count_eq hk]
  congr 1
  apply propext
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-- **The modes** are exactly the values `1, …, 2^k − 1`. -/
theorem isMode_iff (hk : 1 ≤ k) (x : ℤ) :
    IsMode (uniformPositiveBits k) x ↔ 1 ≤ x ∧ x < 2 ^ k := by
  rw [uniformPositiveBits, UniformIcc.isMode_iff (le hk)]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

/-- **The only median** is `2^(k − 1)`. -/
theorem isMedian_iff (hk : 1 ≤ k) (m : ℝ) :
    IsMedian intVal (uniformPositiveBits k) m ↔ m = 2 ^ (k - 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [uniformPositiveBits, UniformIcc.isMedian_iff (le hk), count_eq hk, Nat.add_sub_cancel]
  have hp : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have e1 : (2 ^ (j + 1) - 1 - 1) / 2 = 2 ^ j - 1 := by rw [pow_succ]; omega
  have e2 : (2 ^ (j + 1) - 1) / 2 = 2 ^ j - 1 := by rw [pow_succ]; omega
  rw [e1, e2]
  push_cast [Nat.cast_sub hp]
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · rintro rfl; constructor <;> ring_nf <;> rfl

/-- **The mean** is `2^(k − 1)`, i.e. `K/2`. -/
theorem mean_eq (hk : 1 ≤ k) : ∫ x, intVal x ∂(uniformPositiveBits k) = 2 ^ k / 2 := by
  rw [uniformPositiveBits, UniformIcc.mean_eq (le hk)]
  push_cast
  ring

/-- **The variance** is `K(K − 2)/12` with `K = 2^k`. -/
theorem variance_eq (hk : 1 ≤ k) :
    variance intVal (uniformPositiveBits k) = 2 ^ k * (2 ^ k - 2) / 12 := by
  rw [uniformPositiveBits, UniformIcc.variance_eq (le hk), count_cast hk]
  ring

/-- **The standard deviation** is `√(K(K − 2)/12)`. -/
theorem stdDev_eq (hk : 1 ≤ k) :
    stdDev intVal (uniformPositiveBits k) = Real.sqrt (2 ^ k * (2 ^ k - 2) / 12) := by
  rw [stdDev, variance_eq hk]

/-- The third central moment vanishes. -/
theorem centralMoment_three_eq (hk : 1 ≤ k) :
    centralMoment intVal 3 (uniformPositiveBits k) = 0 :=
  UniformIcc.centralMoment_three_eq (le hk)

/-- **The skewness** is `0`. -/
theorem skewness_eq (hk : 1 ≤ k) : skewness intVal (uniformPositiveBits k) = 0 :=
  UniformIcc.skewness_eq (le hk)

/-- The fourth central moment is `K(K − 2)(3(K − 1)² − 7)/240`. -/
theorem centralMoment_four_eq (hk : 1 ≤ k) :
    centralMoment intVal 4 (uniformPositiveBits k)
      = 2 ^ k * (2 ^ k - 2) * (3 * (2 ^ k - 1) ^ 2 - 7) / 240 := by
  rw [uniformPositiveBits, UniformIcc.centralMoment_four_eq (le hk), count_cast hk]
  ring

/-- **The excess kurtosis** is `−6((K − 1)² + 1)/(5K(K − 2))` for `k ≥ 2`. -/
theorem excessKurtosis_eq (hk : 2 ≤ k) :
    excessKurtosis intVal (uniformPositiveBits k)
      = -6 * ((2 ^ k - 1) ^ 2 + 1) / (5 * (2 ^ k * (2 ^ k - 2))) := by
  rw [uniformPositiveBits, UniformIcc.excessKurtosis_eq (lt hk), count_cast (by omega)]
  ring

end UniformPositiveBits

namespace PositiveUnsigneds

variable {W : ℕ}

/-- `random_positive_unsigneds`: each of `1, …, 2^W − 1` has probability `1/(2^W − 1)`. -/
theorem measure_singleton (hW : 1 ≤ W) (x : ℤ) :
    positiveUnsigneds W {x}
      = if 1 ≤ x ∧ x < 2 ^ W then (((2 ^ W - 1 : ℕ) : ℝ≥0∞))⁻¹ else 0 :=
  UniformPositiveBits.measure_singleton hW x

/-- The only median is `2^(W − 1)`. -/
theorem isMedian_iff (hW : 1 ≤ W) (m : ℝ) :
    IsMedian intVal (positiveUnsigneds W) m ↔ m = 2 ^ (W - 1) :=
  UniformPositiveBits.isMedian_iff hW m

/-- The mean is `2^W/2`. -/
theorem mean_eq (hW : 1 ≤ W) : ∫ x, intVal x ∂(positiveUnsigneds W) = 2 ^ W / 2 :=
  UniformPositiveBits.mean_eq hW

/-- The variance is `2^W(2^W − 2)/12`. -/
theorem variance_eq (hW : 1 ≤ W) :
    variance intVal (positiveUnsigneds W) = 2 ^ W * (2 ^ W - 2) / 12 :=
  UniformPositiveBits.variance_eq hW

/-- The skewness is `0`. -/
theorem skewness_eq (hW : 1 ≤ W) : skewness intVal (positiveUnsigneds W) = 0 :=
  UniformPositiveBits.skewness_eq hW

/-- The excess kurtosis is `−6((2^W − 1)² + 1)/(5 · 2^W(2^W − 2))` for `W ≥ 2`. -/
theorem excessKurtosis_eq (hW : 2 ≤ W) :
    excessKurtosis intVal (positiveUnsigneds W)
      = -6 * ((2 ^ W - 1) ^ 2 + 1) / (5 * (2 ^ W * (2 ^ W - 2))) :=
  UniformPositiveBits.excessKurtosis_eq hW

end PositiveUnsigneds

namespace PositiveSigneds

variable {W : ℕ}

/-- `random_positive_signeds`: each of `1, …, 2^(W − 1) − 1` has probability
`1/(2^(W − 1) − 1)`. -/
theorem measure_singleton (hW : 2 ≤ W) (x : ℤ) :
    positiveSigneds W {x}
      = if 1 ≤ x ∧ x < 2 ^ (W - 1) then (((2 ^ (W - 1) - 1 : ℕ) : ℝ≥0∞))⁻¹ else 0 :=
  UniformPositiveBits.measure_singleton (by omega) x

/-- The only median is `2^(W − 2)`. -/
theorem isMedian_iff (hW : 2 ≤ W) (m : ℝ) :
    IsMedian intVal (positiveSigneds W) m ↔ m = 2 ^ (W - 2) := by
  rw [positiveSigneds, UniformPositiveBits.isMedian_iff (by omega), Nat.sub_sub]

/-- The mean is `2^(W − 1)/2`. -/
theorem mean_eq (hW : 2 ≤ W) : ∫ x, intVal x ∂(positiveSigneds W) = 2 ^ (W - 1) / 2 :=
  UniformPositiveBits.mean_eq (by omega)

/-- The variance is `2^(W − 1)(2^(W − 1) − 2)/12`. -/
theorem variance_eq (hW : 2 ≤ W) :
    variance intVal (positiveSigneds W) = 2 ^ (W - 1) * (2 ^ (W - 1) - 2) / 12 :=
  UniformPositiveBits.variance_eq (by omega)

/-- The skewness is `0`. -/
theorem skewness_eq (hW : 2 ≤ W) : skewness intVal (positiveSigneds W) = 0 :=
  UniformPositiveBits.skewness_eq (by omega)

/-- The excess kurtosis is `−6((2^(W−1) − 1)² + 1)/(5 · 2^(W−1)(2^(W−1) − 2))` for `W ≥ 3`. -/
theorem excessKurtosis_eq (hW : 3 ≤ W) :
    excessKurtosis intVal (positiveSigneds W)
      = -6 * ((2 ^ (W - 1) - 1) ^ 2 + 1) / (5 * (2 ^ (W - 1) * (2 ^ (W - 1) - 2))) :=
  UniformPositiveBits.excessKurtosis_eq (by omega)

end PositiveSigneds

end Azurite.Probability
