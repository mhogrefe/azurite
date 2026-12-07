/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.NatCast
public import Azurite.Probability.UniformInt

@[expose] public section

/-!
# The discrete uniform distribution on a range of naturals

`uniformNatIcc a b` is the uniform probability measure on the naturals `a, a + 1, …, b`
(`a ≤ b`), the distribution of Malachite's `random_unsigned_inclusive_range(a, b)`; with `b − 1`
for `b`, of `random_unsigned_range`; and `uniformNatIcc 0 (n − 1)` is that of
`random_unsigneds_less_than(n)`. Seen on the integers it is `uniformIcc a b` (`map_cast`), and
its statistics are those of `uniformIcc`. With `n = b + 1 − a` values (`count`) and `X` the
identity (as a real):

* each of the `n` values has probability `1/n`, every other natural `0` (`measure_singleton`);
* the modes are exactly the values `a, …, b` (`isMode_iff`);
* the medians are exactly the reals in `[a + ⌊(n − 1)/2⌋, a + ⌊n/2⌋]` (`isMedian_iff`), and
  `(a + b)/2` is always one (`isMedian_mid`);
* the mean is `(a + b)/2` (`mean_eq`);
* the variance is `(n² − 1)/12` (`variance_eq`);
* the skewness is `0` (`skewness_eq`);
* the excess kurtosis is `−6(n² + 1)/(5(n² − 1))` for `n ≥ 2` (`excessKurtosis_eq`).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Azurite.Probability

/-- The uniform distribution on the naturals `a, a + 1, …, b`. -/
noncomputable def uniformNatIcc (a b : ℕ) : Measure ℕ := Measure.uniformOfFinset (Icc a b)

namespace UniformNatIcc

variable {a b : ℕ}

/-- The number of values, `b + 1 − a`. -/
def count (a b : ℕ) : ℕ := b + 1 - a

theorem count_eq (a b : ℕ) : UniformIcc.count (a : ℤ) (b : ℤ) = count a b := by
  unfold UniformIcc.count count; omega

/-- **Each value has probability `1/n`**, every other natural `0`. -/
theorem measure_singleton (k : ℕ) :
    uniformNatIcc a b {k} = if a ≤ k ∧ k ≤ b then ((count a b : ℝ≥0∞))⁻¹ else 0 := by
  rw [uniformNatIcc, Measure.uniformOfFinset_apply_singleton, Nat.card_Icc]
  simp only [mem_Icc, count]

/-- **Seen on the integers**, the distribution is `uniformIcc a b`. -/
theorem map_cast (a b : ℕ) : (uniformNatIcc a b).map (Nat.cast : ℕ → ℤ) = uniformIcc a b := by
  refine Measure.ext_of_singleton fun x => ?_
  rw [NatCast.map_singleton_eq, UniformIcc.measure_singleton, count_eq, measure_singleton]
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx]
    congr 1
    apply propext
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩
  · rw [ite_eq_right hx, ite_eq_right (by omega)]

/-- **The modes** are exactly the values `a, …, b`. -/
theorem isMode_iff (h : a ≤ b) (k : ℕ) : IsMode (uniformNatIcc a b) k ↔ a ≤ k ∧ k ≤ b := by
  have hn : (count a b : ℝ≥0∞)⁻¹ ≠ 0 := by simp
  constructor
  · intro hk
    by_contra hout
    have := hk a
    rw [measure_singleton, measure_singleton, ite_eq_left ⟨le_rfl, h⟩, ite_eq_right hout] at this
    exact hn (le_antisymm this zero_le)
  · intro hk y
    rw [measure_singleton, measure_singleton, ite_eq_left hk]
    split_ifs
    · exact le_rfl
    · exact zero_le

/-- **The mean** is `(a + b)/2`. -/
theorem mean_eq (h : a ≤ b) : ∫ k, natVal k ∂(uniformNatIcc a b) = ((a : ℝ) + b) / 2 := by
  rw [← NatCast.mean_map, map_cast, UniformIcc.mean_eq (by exact_mod_cast h)]
  push_cast
  rfl

/-- The central moments are those of the centred uniform distribution on `n` points. -/
theorem centralMoment_eq (h : a ≤ b) (p : ℕ) :
    centralMoment natVal p (uniformNatIcc a b)
      = (∑ i ∈ range (count a b), ((i : ℝ) - (count a b - 1) / 2) ^ p) / count a b := by
  rw [← NatCast.centralMoment_map, map_cast, UniformIcc.centralMoment_eq (by exact_mod_cast h),
    count_eq]

/-- **The variance** is `(n² − 1)/12`. -/
theorem variance_eq (h : a ≤ b) :
    variance natVal (uniformNatIcc a b) = ((count a b : ℝ) ^ 2 - 1) / 12 := by
  rw [← NatCast.variance_map, map_cast, UniformIcc.variance_eq (by exact_mod_cast h), count_eq]

/-- **The standard deviation** is `√((n² − 1)/12)`. -/
theorem stdDev_eq (h : a ≤ b) :
    stdDev natVal (uniformNatIcc a b) = Real.sqrt (((count a b : ℝ) ^ 2 - 1) / 12) := by
  rw [stdDev, variance_eq h]

/-- The third central moment vanishes. -/
theorem centralMoment_three_eq (h : a ≤ b) : centralMoment natVal 3 (uniformNatIcc a b) = 0 := by
  rw [← NatCast.centralMoment_map, map_cast,
    UniformIcc.centralMoment_three_eq (by exact_mod_cast h)]

/-- The fourth central moment is `(n² − 1)(3n² − 7)/240`. -/
theorem centralMoment_four_eq (h : a ≤ b) :
    centralMoment natVal 4 (uniformNatIcc a b)
      = ((count a b : ℝ) ^ 2 - 1) * (3 * (count a b : ℝ) ^ 2 - 7) / 240 := by
  rw [← NatCast.centralMoment_map, map_cast,
    UniformIcc.centralMoment_four_eq (by exact_mod_cast h), count_eq]

/-- **The skewness** is `0`. -/
theorem skewness_eq (h : a ≤ b) : skewness natVal (uniformNatIcc a b) = 0 := by
  rw [← NatCast.skewness_map, map_cast, UniformIcc.skewness_eq (by exact_mod_cast h)]

/-- **The excess kurtosis** is `−6(n² + 1)/(5(n² − 1))` when there are at least two values. -/
theorem excessKurtosis_eq (h : a < b) :
    excessKurtosis natVal (uniformNatIcc a b)
      = -6 * ((count a b : ℝ) ^ 2 + 1) / (5 * ((count a b : ℝ) ^ 2 - 1)) := by
  rw [← NatCast.excessKurtosis_map, map_cast,
    UniformIcc.excessKurtosis_eq (by exact_mod_cast h), count_eq]

/-- **The medians** are exactly the reals in `[a + ⌊(n − 1)/2⌋, a + ⌊n/2⌋]`: a single point for
odd `n`, the middle unit interval for even `n`. -/
theorem isMedian_iff (h : a ≤ b) (m : ℝ) :
    IsMedian natVal (uniformNatIcc a b) m ↔
      ((a + (count a b - 1) / 2 : ℕ) : ℝ) ≤ m ∧ m ≤ ((a + count a b / 2 : ℕ) : ℝ) := by
  rw [← NatCast.isMedian_map, map_cast, UniformIcc.isMedian_iff (by exact_mod_cast h), count_eq]
  push_cast
  rfl

/-- `(a + b)/2` is always a median. -/
theorem isMedian_mid (h : a ≤ b) : IsMedian natVal (uniformNatIcc a b) (((a : ℝ) + b) / 2) := by
  rw [← NatCast.isMedian_map, map_cast]
  have := UniformIcc.isMedian_mid (a := (a : ℤ)) (b := (b : ℤ)) (by exact_mod_cast h)
  push_cast at this
  exact this

end UniformNatIcc

end Azurite.Probability
