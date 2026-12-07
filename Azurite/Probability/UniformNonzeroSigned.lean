/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.UniformTwoRanges

@[expose] public section

/-!
# The uniform distribution on nonzero `k`-bit signed integers

`uniformNonzeroSigned k` is the uniform distribution on the nonzero integers in
`[−2^(k−1), 2^(k−1) − 1]`, that is `uniformTwoRanges (−2^(k−1)) (−1) 1 (2^(k−1) − 1)`: the
distribution of Malachite's `random_nonzero_signeds` on a signed type of width `k`. It needs
`k ≥ 2` (for `k = 1` the only nonzero value is `−1`). There are `2^k − 1` values: `2^(k−1)`
negative and `2^(k−1) − 1` positive. Writing `K = 2^k`, with `X` the identity (as a real):

* each value has probability `1/(K − 1)`, every other integer `0` (`measure_singleton`);
* the modes are exactly the values (`isMode_iff`);
* the only median is `−1` (`isMedian_iff`);
* the mean is `−K/(2(K − 1))` (`mean_eq`), slightly below `−1/2`;
* the variance is `K(K − 2)(K² + K + 1)/(12(K − 1)²)` (`variance_eq`);
* the third central moment is `K²(K − 2)(K + 1)/(8(K − 1)³)` (`centralMoment_three_eq`), and
  the skewness is `√(27K(K + 1)²/((K − 2)(K² + K + 1)³))` (`skewness_eq`), positive and tending
  to `0`;
* the fourth central moment is
  `K(K − 2)(3K⁶ − 3K⁵ − 7K⁴ + 13K³ + 33K² + 10K − 4)/(240(K − 1)⁴)`
  (`centralMoment_four_eq`), and the excess kurtosis is
  `−3(2K⁶ + 3K⁵ + 2K⁴ − 33K³ − 48K² − 20K + 4)/(5K(K − 2)(K² + K + 1)²)`
  (`excessKurtosis_eq`), tending to `−6/5`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Azurite.Probability

/-- The uniform distribution on the nonzero integers in `[−2^(k−1), 2^(k−1) − 1]`. -/
noncomputable def uniformNonzeroSigned (k : ℕ) : Measure ℤ :=
  uniformTwoRanges (-2 ^ (k - 1)) (-1) 1 (2 ^ (k - 1) - 1)

namespace UniformNonzeroSigned

open UniformIcc UniformTwoRanges

variable {k : ℕ}

theorem two_le (hk : 2 ≤ k) : (2 : ℤ) ≤ 2 ^ (k - 1) :=
  calc (2 : ℤ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)

theorem hab (hk : 2 ≤ k) : -(2 : ℤ) ^ (k - 1) ≤ -1 := by have := two_le hk; omega
theorem hbc : (-1 : ℤ) < 1 := by norm_num
theorem hcd (hk : 2 ≤ k) : (1 : ℤ) ≤ 2 ^ (k - 1) - 1 := by have := two_le hk; omega

/-- `2^k = 2 · 2^(k−1)` for `k ≥ 1`. -/
theorem pow_eq (hk : 2 ≤ k) : (2 : ℝ) ^ (k - 1) = 2 ^ k / 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]; ring

/-- The sizes and the ends, as reals in terms of `K = 2^k`. -/
theorem facts (hk : 2 ≤ k) :
    (count (-2 ^ (k - 1)) (-1) : ℝ) = 2 ^ k / 2 ∧
      (count 1 (2 ^ (k - 1) - 1) : ℝ) = 2 ^ k / 2 - 1 ∧
      (total (-2 ^ (k - 1)) (-1) 1 (2 ^ (k - 1) - 1) : ℝ) = 2 ^ k - 1 := by
  have h1 := count_cast (hab hk)
  have h2 := count_cast (hcd hk)
  push_cast at h1 h2
  rw [pow_eq hk] at h1 h2
  refine ⟨by rw [h1]; ring, by rw [h2]; ring, ?_⟩
  unfold total; push_cast; rw [h1, h2]; ring

theorem four_le (hk : 2 ≤ k) : (4 : ℝ) ≤ 2 ^ k :=
  calc (4 : ℝ) = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk

/-- The sizes as natural numbers, with `P = 2^(k−1)`. -/
theorem counts (hk : 2 ≤ k) :
    count (-2 ^ (k - 1)) (-1) = 2 ^ (k - 1) ∧ count 1 (2 ^ (k - 1) - 1) = 2 ^ (k - 1) - 1 := by
  have e : ((2 ^ (k - 1) : ℕ) : ℤ) = (2 : ℤ) ^ (k - 1) := by push_cast; rfl
  have := two_le hk
  rw [← e] at this ⊢
  unfold count
  omega

/-- **Each value has probability `1/(2^k − 1)`**, every other integer `0`. -/
theorem measure_singleton (hk : 2 ≤ k) (x : ℤ) :
    uniformNonzeroSigned k {x}
      = if -2 ^ (k - 1) ≤ x ∧ x < 2 ^ (k - 1) ∧ x ≠ 0 then ((2 ^ k - 1 : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  rw [uniformNonzeroSigned, UniformTwoRanges.measure_singleton hbc]
  have ht : total (-2 ^ (k - 1)) (-1) 1 (2 ^ (k - 1) - 1) = 2 ^ k - 1 := by
    obtain ⟨c1, c2⟩ := counts hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    rw [total, c1, c2, Nat.add_sub_cancel, pow_succ]
    omega
  rw [ht]
  congr 1
  apply propext
  omega

/-- **The modes** are exactly the nonzero values in `[−2^(k−1), 2^(k−1) − 1]`. -/
theorem isMode_iff (hk : 2 ≤ k) (x : ℤ) :
    IsMode (uniformNonzeroSigned k) x ↔ -2 ^ (k - 1) ≤ x ∧ x < 2 ^ (k - 1) ∧ x ≠ 0 := by
  rw [uniformNonzeroSigned, UniformTwoRanges.isMode_iff (hab hk) hbc]
  omega

/-- **The only median** is `−1`. -/
theorem isMedian_iff (hk : 2 ≤ k) (m : ℝ) :
    IsMedian intVal (uniformNonzeroSigned k) m ↔ m = -1 := by
  rw [uniformNonzeroSigned, UniformTwoRanges.isMedian_iff (hab hk) hbc (hcd hk)]
  obtain ⟨c1, c2⟩ := counts hk
  have hp : 2 ≤ 2 ^ (k - 1) := by
    obtain ⟨j, hj⟩ : ∃ j, k - 1 = j + 1 := ⟨k - 2, by omega⟩
    rw [hj, pow_succ]; have : 1 ≤ 2 ^ j := Nat.one_le_two_pow; omega
  have e : ((2 ^ (k - 1) : ℕ) : ℤ) = (2 : ℤ) ^ (k - 1) := by push_cast; rfl
  have o1 : orderStat (-2 ^ (k - 1)) (-1) 1
      ((total (-2 ^ (k - 1)) (-1) 1 (2 ^ (k - 1) - 1) - 1) / 2) = -1 := by
    unfold orderStat total; rw [c1, c2, ← e]; split_ifs <;> omega
  have o2 : orderStat (-2 ^ (k - 1)) (-1) 1
      (total (-2 ^ (k - 1)) (-1) 1 (2 ^ (k - 1) - 1) / 2) = -1 := by
    unfold orderStat total; rw [c1, c2, ← e]; split_ifs <;> omega
  rw [o1, o2]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · rintro rfl; simp

/-- **The mean** is `−2^k/(2(2^k − 1))`. -/
theorem mean_eq (hk : 2 ≤ k) :
    ∫ x, intVal x ∂(uniformNonzeroSigned k) = -2 ^ k / (2 * (2 ^ k - 1)) := by
  obtain ⟨c1, c2, ct⟩ := facts hk
  have h4 := four_le hk
  rw [uniformNonzeroSigned, mean_eq_span (hab hk) hbc (hcd hk), c1, c2, ct]
  push_cast
  rw [pow_eq hk]
  have : (2 : ℝ) ^ k - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- **The variance** is `K(K − 2)(K² + K + 1)/(12(K − 1)²)` with `K = 2^k`. -/
theorem variance_eq (hk : 2 ≤ k) :
    variance intVal (uniformNonzeroSigned k)
      = 2 ^ k * (2 ^ k - 2) * ((2 ^ k) ^ 2 + 2 ^ k + 1) / (12 * (2 ^ k - 1) ^ 2) := by
  obtain ⟨c1, c2, ct⟩ := facts hk
  have h4 := four_le hk
  rw [uniformNonzeroSigned, variance_eq_span (hab hk) hbc (hcd hk), c1, c2, ct]
  push_cast
  rw [pow_eq hk]
  have : (2 : ℝ) ^ k - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- **The standard deviation** is `√(K(K − 2)(K² + K + 1)/(12(K − 1)²))` with `K = 2^k`. -/
theorem stdDev_eq (hk : 2 ≤ k) :
    stdDev intVal (uniformNonzeroSigned k)
      = Real.sqrt (2 ^ k * (2 ^ k - 2) * ((2 ^ k) ^ 2 + 2 ^ k + 1) / (12 * (2 ^ k - 1) ^ 2)) := by
  rw [stdDev, variance_eq hk]

/-- The third central moment is `K²(K − 2)(K + 1)/(8(K − 1)³)` with `K = 2^k`. -/
theorem centralMoment_three_eq (hk : 2 ≤ k) :
    centralMoment intVal 3 (uniformNonzeroSigned k)
      = (2 ^ k) ^ 2 * (2 ^ k - 2) * (2 ^ k + 1) / (8 * (2 ^ k - 1) ^ 3) := by
  obtain ⟨c1, c2, ct⟩ := facts hk
  have h4 := four_le hk
  rw [uniformNonzeroSigned, centralMoment_three_eq_span (hab hk) hbc (hcd hk), c1, c2, ct]
  push_cast
  rw [pow_eq hk]
  have : (2 : ℝ) ^ k - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- The fourth central moment is
`K(K − 2)(3K⁶ − 3K⁵ − 7K⁴ + 13K³ + 33K² + 10K − 4)/(240(K − 1)⁴)` with `K = 2^k`. -/
theorem centralMoment_four_eq (hk : 2 ≤ k) :
    centralMoment intVal 4 (uniformNonzeroSigned k)
      = 2 ^ k * (2 ^ k - 2) * (3 * (2 ^ k) ^ 6 - 3 * (2 ^ k) ^ 5 - 7 * (2 ^ k) ^ 4
          + 13 * (2 ^ k) ^ 3 + 33 * (2 ^ k) ^ 2 + 10 * 2 ^ k - 4) / (240 * (2 ^ k - 1) ^ 4) := by
  obtain ⟨c1, c2, ct⟩ := facts hk
  have h4 := four_le hk
  rw [uniformNonzeroSigned, centralMoment_four_eq_span (hab hk) hbc (hcd hk), c1, c2, ct]
  push_cast
  rw [pow_eq hk]
  have : (2 : ℝ) ^ k - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- **The skewness** is `√(27K(K + 1)²/((K − 2)(K² + K + 1)³))` with `K = 2^k`. -/
theorem skewness_eq (hk : 2 ≤ k) :
    skewness intVal (uniformNonzeroSigned k)
      = Real.sqrt (27 * 2 ^ k * (2 ^ k + 1) ^ 2
          / ((2 ^ k - 2) * ((2 ^ k) ^ 2 + 2 ^ k + 1) ^ 3)) := by
  rw [skewness, centralMoment_three_eq hk, stdDev_eq hk]
  have h4 := four_le hk
  generalize (2 : ℝ) ^ k = K at *
  have hv : 0 < K * (K - 2) * (K ^ 2 + K + 1) / (12 * (K - 1) ^ 2) := by
    apply div_pos _ (by nlinarith); apply mul_pos (mul_pos (by linarith) (by linarith))
    nlinarith
  have hpos : 0 ≤ K ^ 2 * (K - 2) * (K + 1) / (8 * (K - 1) ^ 3)
      / Real.sqrt (K * (K - 2) * (K ^ 2 + K + 1) / (12 * (K - 1) ^ 2)) ^ 3 := by
    apply div_nonneg _ (pow_nonneg (Real.sqrt_nonneg _) 3)
    apply div_nonneg _ (by have : 0 ≤ K - 1 := by linarith
                           positivity)
    apply mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
  rw [← Real.sqrt_sq hpos]
  congr 1
  rw [div_pow, ← pow_mul, show (3 * 2 : ℕ) = 2 * 3 from rfl, pow_mul, Real.sq_sqrt hv.le]
  have : K - 2 ≠ 0 := by linarith
  have : K - 1 ≠ 0 := by linarith
  have : K ^ 2 + K + 1 ≠ 0 := by nlinarith
  have : K ≠ 0 := by linarith
  field_simp
  ring

/-- **The excess kurtosis** is
`−3(2K⁶ + 3K⁵ + 2K⁴ − 33K³ − 48K² − 20K + 4)/(5K(K − 2)(K² + K + 1)²)` with `K = 2^k`. -/
theorem excessKurtosis_eq (hk : 2 ≤ k) :
    excessKurtosis intVal (uniformNonzeroSigned k)
      = -3 * (2 * (2 ^ k) ^ 6 + 3 * (2 ^ k) ^ 5 + 2 * (2 ^ k) ^ 4 - 33 * (2 ^ k) ^ 3
          - 48 * (2 ^ k) ^ 2 - 20 * 2 ^ k + 4)
        / (5 * 2 ^ k * (2 ^ k - 2) * ((2 ^ k) ^ 2 + 2 ^ k + 1) ^ 2) := by
  have hv : 0 ≤ variance intVal (uniformNonzeroSigned k) := variance_nonneg _ _
  have hσ : stdDev intVal (uniformNonzeroSigned k) ^ 4
      = variance intVal (uniformNonzeroSigned k) ^ 2 := by
    rw [stdDev, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hv]
  rw [excessKurtosis, hσ, centralMoment_four_eq hk, variance_eq hk]
  have h4 := four_le hk
  generalize (2 : ℝ) ^ k = K at *
  have : K - 2 ≠ 0 := by linarith
  have : K - 1 ≠ 0 := by linarith
  have : K ^ 2 + K + 1 ≠ 0 := by nlinarith
  have : K ≠ 0 := by linarith
  field_simp
  ring

end UniformNonzeroSigned

end Azurite.Probability
