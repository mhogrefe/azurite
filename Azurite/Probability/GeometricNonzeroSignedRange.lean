/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.GeometricSignedRange

@[expose] public section

/-!
# The truncated nonzero geometric distribution on `[a, b] \ {0}`

`geometricNonzeroSignedRange a b m` is the distribution of Malachite's (private)
`geometric_random_nonzero_signeds_inclusive_range(a, b, m)` for `a ≤ −1` and `1 ≤ b` (unadjusted
mean `m ≥ 1`; `geometric_random_nonzero_signeds` is the case `[T::MIN, T::MAX]`). Its generator
draws a fair sign and counts up from `1` (or down from `−1`) with success probability `p = 1/m`,
restarting when it passes `b` (or `a`). With `ρ = 1 − 1/m` and `D = 2 − ρ^b − ρ^(−a)`,

  `P(n) = ρ^(|n| − 1) p / D` for `n ∈ [a, b]`, `n ≠ 0` (`measureReal_singleton`).

It is a mixture (`integral_eq`): with weight `w₊ = (1 − ρ^b)/D` the value is
`Z₊ ∼ geometricUnsignedRange 1 (b + 1) m` (on `1, …, b`), and with weight `w₋ = (1 − ρ^(−a))/D`
it is `−Z₋`, `Z₋ ∼ geometricUnsignedRange 1 (1 − a) m`. So, with X the identity (as a real):

* the modes are exactly `±1` (`isMode_iff`);
* `P(X ≥ 1) = w₊`, `P(X ≤ −1) = w₋` (`measureReal_pos`, `measureReal_neg`);
* `E[X^k] = w₊ E[Z₊^k] + (−1)^k w₋ E[Z₋^k]` (`integral_pow`), the raw moments of the unsigned
  ranges having closed forms (`GeometricUnsignedRange.integral_sub_pow`, `powSum_eq`);
* the mean is `w₊ E[Z₊] − w₋ E[Z₋]` with `E[Z] = m − Lν` (`mean_eq`), and the variance is
  `E[X²] − E[X]²` (`variance_eq`).
* the medians: with equal weights (`ρ^b = ρ^(−a)`) exactly `[−1, 1]` (`isMedian_iff_of_eq`);
  otherwise on the heavier side, exactly `[⌈t⌉, ⌊t⌋ + 1]` with `t = log(1/c)/log(1/ρ)`,
  `c = 1 − (ρ^(−a) − ρ^b)/2` (`isMedian_iff_of_pos`), or its reflection
  (`isMedian_iff_of_neg`).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Azurite.Probability

open GeometricZero GeometricUnsignedRange

/-- The normalizer `D = 2 − ρ^b − ρ^(−a)`, `ρ = ratio (m − 1) = 1 − 1/m`. -/
noncomputable def nzRangeDen (a b : ℤ) (m : ℝ≥0) : ℝ :=
  2 - ratio (m - 1) ^ b.toNat - ratio (m - 1) ^ (-a).toNat

/-- The probabilities `ρ^(|n| − 1) p / D` (`0` at `0`), `p = 1/(1 + (m − 1))`. -/
noncomputable def nzRangeProb (a b : ℤ) (m : ℝ≥0) (n : ℤ) : ℝ :=
  if n = 0 then 0
  else ratio (m - 1) ^ (n.natAbs - 1) / ((1 + ((m - 1 : ℝ≥0) : ℝ)) * nzRangeDen a b m)

/-- Malachite's `geometric_random_nonzero_signeds_inclusive_range(a, b, m)`. -/
noncomputable def geometricNonzeroSignedRange (a b : ℤ) (m : ℝ≥0) : Measure ℤ :=
  ∑ n ∈ Finset.Icc a b, ENNReal.ofReal (nzRangeProb a b m n) • Measure.dirac n

namespace GeometricNonzeroSignedRange

variable {a b : ℤ} {m : ℝ≥0}

/-- The positive part, `geometricUnsignedRange 1 (b + 1) m` on `1, …, b`. -/
noncomputable abbrev posPart (b : ℤ) (m : ℝ≥0) : Measure ℕ :=
  geometricUnsignedRange 1 (b.toNat + 1) m

/-- The (reflected) negative part, `geometricUnsignedRange 1 (1 − a) m` on `1, …, −a`. -/
noncomputable abbrev negPart (a : ℤ) (m : ℝ≥0) : Measure ℕ :=
  geometricUnsignedRange 1 ((-a).toNat + 1) m

/-- The weight `w₊ = (1 − ρ^b)/D` of the positive part. -/
noncomputable def posWeight (a b : ℤ) (m : ℝ≥0) : ℝ :=
  (1 - ratio (m - 1) ^ b.toNat) / nzRangeDen a b m

/-- The weight `w₋ = (1 − ρ^(−a))/D` of the negative part. -/
noncomputable def negWeight (a b : ℤ) (m : ℝ≥0) : ℝ :=
  (1 - ratio (m - 1) ^ (-a).toNat) / nzRangeDen a b m

theorem rangeOffset_one : rangeOffset 1 m = m - 1 := by simp [rangeOffset]

theorem den_pos (ha : a ≤ -1) (hb : 1 ≤ b) : 0 < nzRangeDen a b m := by
  have h0 := ratio_nonneg (m - 1)
  have h1 := ratio_lt_one (m - 1)
  have hB : ratio (m - 1) ^ b.toNat ≤ ratio (m - 1) ^ 1 :=
    pow_le_pow_of_le_one h0 h1.le (by omega)
  have hA : ratio (m - 1) ^ (-a).toNat ≤ ratio (m - 1) ^ 1 :=
    pow_le_pow_of_le_one h0 h1.le (by omega)
  rw [pow_one] at hA hB
  rw [nzRangeDen]; linarith

theorem prob_nonneg (ha : a ≤ -1) (hb : 1 ≤ b) (n : ℤ) : 0 ≤ nzRangeProb a b m n := by
  unfold nzRangeProb
  split_ifs
  · exact le_rfl
  · exact div_nonneg (pow_nonneg (ratio_nonneg _) _)
      (mul_nonneg (one_add_pos _).le (den_pos ha hb).le)

instance (x : ℝ) (y : ℤ) : IsFiniteMeasure (ENNReal.ofReal x • Measure.dirac y) :=
  ⟨by simp [ENNReal.ofReal_lt_top]⟩

instance : IsFiniteMeasure (geometricNonzeroSignedRange a b m) := by
  unfold geometricNonzeroSignedRange; infer_instance

/-- Integrals are finite sums over `[a, b]`. -/
theorem integral_sum (ha : a ≤ -1) (hb : 1 ≤ b) (f : ℤ → ℝ) :
    ∫ x, f x ∂(geometricNonzeroSignedRange a b m)
      = ∑ n ∈ Finset.Icc a b, nzRangeProb a b m n * f n := by
  unfold geometricNonzeroSignedRange
  rw [integral_finsetSum_measure (fun n _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (prob_nonneg ha hb n),
    smul_eq_mul]

/-- `[a, b]` splits into `0`, `1, …, b` and `−1, …, a`. -/
theorem sum_Icc_split (ha : a ≤ -1) (hb : 1 ≤ b) (g : ℤ → ℝ) :
    ∑ n ∈ Finset.Icc a b, g n
      = g 0 + ∑ j ∈ range b.toNat, g ((j : ℤ) + 1)
        + ∑ j ∈ range (-a).toNat, g (-((j : ℤ) + 1)) := by
  rw [show Finset.Icc a b = Finset.Ico a (b + 1) by
      ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
    GeometricSignedRange.sum_Ico_split (by omega) (by omega),
    show (b + 1).toNat = b.toNat + 1 by omega, Finset.sum_range_succ']
  push_cast
  ring

/-- **The mixture**: `E[f(X)] = w₊ E[f(Z₊)] + w₋ E[f(−Z₋)]`. -/
theorem integral_eq (ha : a ≤ -1) (hb : 1 ≤ b) (f : ℤ → ℝ) :
    ∫ x, f x ∂(geometricNonzeroSignedRange a b m)
      = posWeight a b m * ∫ n, f n ∂(posPart b m)
        + negWeight a b m * ∫ n, f (-(n : ℤ)) ∂(negPart a m) := by
  have hD := den_pos (m := m) ha hb
  have h1 := one_add_pos (m - 1)
  have hρ := ratio_lt_one (m - 1)
  have hQb : 1 - ratio (m - 1) ^ b.toNat ≠ 0 := by
    have := pow_lt_one₀ (ratio_nonneg (m - 1)) hρ (show b.toNat ≠ 0 by omega); linarith
  have hQa : 1 - ratio (m - 1) ^ (-a).toNat ≠ 0 := by
    have := pow_lt_one₀ (ratio_nonneg (m - 1)) hρ (show (-a).toNat ≠ 0 by omega); linarith
  rw [integral_sum ha hb, sum_Icc_split ha hb, GeometricUnsignedRange.integral_eq,
    GeometricUnsignedRange.integral_eq, Finset.mul_sum, Finset.mul_sum]
  simp only [nzRangeProb, ↓reduceIte, zero_mul, zero_add, Nat.add_sub_cancel]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [ite_eq_right (by omega), show ((j : ℤ) + 1).natAbs - 1 = j by omega, posWeight,
      truncProb, wrapRatio, rangeOffset_one, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring_nf
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [ite_eq_right (by omega), show (-((j : ℤ) + 1)).natAbs - 1 = j by omega, negWeight,
      truncProb, wrapRatio, rangeOffset_one, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring_nf

theorem posWeight_add_negWeight (ha : a ≤ -1) (hb : 1 ≤ b) :
    posWeight a b m + negWeight a b m = 1 := by
  have hD := den_pos (m := m) ha hb
  rw [posWeight, negWeight, ← add_div, div_eq_one_iff_eq hD.ne', nzRangeDen]; ring

theorem isProbabilityMeasure (ha : a ≤ -1) (hb : 1 ≤ b) :
    IsProbabilityMeasure (geometricNonzeroSignedRange a b m) := by
  have h := integral_eq (m := m) ha hb (fun _ => (1 : ℝ))
  have := GeometricUnsignedRange.isProbabilityMeasure (a := 1) (b := b.toNat + 1) (m := m)
    (by omega)
  have := GeometricUnsignedRange.isProbabilityMeasure (a := 1) (b := (-a).toNat + 1) (m := m)
    (by omega)
  simp only [integral_const, smul_eq_mul, mul_one, probReal_univ] at h
  rw [posWeight_add_negWeight ha hb] at h
  constructor
  rw [← ofReal_measureReal, h, ENNReal.ofReal_one]

/-- **The point probabilities** `ρ^(|n| − 1) p / D` on `[a, b] \ {0}`. -/
theorem measureReal_singleton (ha : a ≤ -1) (hb : 1 ≤ b) (n : ℤ) :
    (geometricNonzeroSignedRange a b m).real {n}
      = if a ≤ n ∧ n ≤ b then nzRangeProb a b m n else 0 := by
  rw [← integral_indicator_one (measurableSet_singleton n), integral_sum ha hb]
  have : ∀ x ∈ Finset.Icc a b, nzRangeProb a b m x * ({n} : Set ℤ).indicator 1 x
      = if n = x then nzRangeProb a b m x else 0 := by
    intro x _
    by_cases hx : x = n
    · subst hx; simp
    · rw [Set.indicator_of_notMem (by simpa using hx), mul_zero, ite_eq_right (Ne.symm hx)]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
  simp only [Finset.mem_Icc]

/-- **The modes** are exactly `±1`. -/
theorem isMode_iff (ha : a ≤ -1) (hb : 1 ≤ b) (x : ℤ) :
    IsMode (geometricNonzeroSignedRange a b m) x ↔ x = 1 ∨ x = -1 := by
  have hD := den_pos (m := m) ha hb
  have h1 := one_add_pos (m - 1)
  have h0 := ratio_nonneg (m - 1)
  have hρ := ratio_lt_one (m - 1)
  have hone : nzRangeProb a b m 1 = 1 / ((1 + ((m - 1 : ℝ≥0) : ℝ)) * nzRangeDen a b m) := by
    simp [nzRangeProb]
  have hpos : 0 < nzRangeProb a b m 1 := by rw [hone]; positivity
  have hval : ∀ y, (geometricNonzeroSignedRange a b m).real {y}
      ≤ nzRangeProb a b m 1 := by
    intro y
    rw [measureReal_singleton ha hb]
    split_ifs
    · rw [hone]; unfold nzRangeProb
      split_ifs
      · positivity
      · exact div_le_div_of_nonneg_right (pow_le_one₀ h0 hρ.le) (by positivity)
    · exact hpos.le
  have hat : ∀ y, (y = 1 ∨ y = -1) → (geometricNonzeroSignedRange a b m).real {y}
      = nzRangeProb a b m 1 := by
    rintro y (rfl | rfl)
    · rw [measureReal_singleton ha hb, ite_eq_left (by omega)]
    · rw [measureReal_singleton ha hb, ite_eq_left (by omega)]
      simp [nzRangeProb]
  simp only [IsMode]
  constructor
  · intro h
    by_contra hx
    have := h 1
    rw [← ofReal_measureReal, ← ofReal_measureReal,
      ENNReal.ofReal_le_ofReal_iff measureReal_nonneg, hat 1 (Or.inl rfl),
      measureReal_singleton ha hb] at this
    split_ifs at this
    · rw [hone] at this; unfold nzRangeProb at this
      split_ifs at this
      · have : (0 : ℝ) < 1 / ((1 + ((m - 1 : ℝ≥0) : ℝ)) * nzRangeDen a b m) := by positivity
        linarith
      · rw [div_le_div_iff_of_pos_right (by positivity)] at this
        exact absurd (pow_lt_one₀ h0 hρ (show x.natAbs - 1 ≠ 0 by omega)) (not_lt.mpr this)
    · linarith
  · intro hx y
    rw [← ofReal_measureReal, ← ofReal_measureReal, hat x hx]
    exact ENNReal.ofReal_le_ofReal (hval y)

theorem geom_sum (L : ℕ) :
    ∑ j ∈ range L, ratio (m - 1) ^ j / (1 + ((m - 1 : ℝ≥0) : ℝ))
      = 1 - ratio (m - 1) ^ L := by
  have h1 := one_add_pos (m - 1)
  have hρ := ratio_lt_one (m - 1)
  have e : (1 + ((m - 1 : ℝ≥0) : ℝ)) * (1 - ratio (m - 1)) = 1 := by
    rw [one_sub_ratio]; field_simp
  rw [← Finset.sum_div, geom_sum_eq hρ.ne, div_div, div_eq_iff (by
    have : ratio (m - 1) - 1 ≠ 0 := by linarith
    positivity)]
  linear_combination (1 - ratio (m - 1) ^ L) * e

/-- `P(X ≥ 1) = w₊ = (1 − ρ^b)/D`. -/
theorem measureReal_pos (ha : a ≤ -1) (hb : 1 ≤ b) :
    (geometricNonzeroSignedRange a b m).real {n | 1 ≤ n} = posWeight a b m := by
  have hD := den_pos (m := m) ha hb
  rw [← integral_indicator_one MeasurableSet.of_discrete, integral_sum ha hb,
    sum_Icc_split ha hb]
  rw [Set.indicator_of_notMem (by simp), mul_zero, zero_add]
  have hneg : ∑ j ∈ range (-a).toNat,
      nzRangeProb a b m (-((j : ℤ) + 1)) * ({n : ℤ | 1 ≤ n} : Set ℤ).indicator 1 (-((j : ℤ) + 1))
      = 0 := Finset.sum_eq_zero fun j _ => by
    rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq]; omega), mul_zero]
  rw [hneg, add_zero, posWeight, ← geom_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq]; omega), Pi.one_apply, mul_one,
    nzRangeProb, ite_eq_right (by omega), show ((j : ℤ) + 1).natAbs - 1 = j by omega, div_div]

/-- `P(X ≤ −1) = w₋ = (1 − ρ^(−a))/D`. -/
theorem measureReal_neg (ha : a ≤ -1) (hb : 1 ≤ b) :
    (geometricNonzeroSignedRange a b m).real {n | n ≤ -1} = negWeight a b m := by
  have hD := den_pos (m := m) ha hb
  rw [← integral_indicator_one MeasurableSet.of_discrete, integral_sum ha hb,
    sum_Icc_split ha hb]
  rw [Set.indicator_of_notMem (by simp), mul_zero, zero_add]
  have hpos : ∑ j ∈ range b.toNat,
      nzRangeProb a b m ((j : ℤ) + 1) * ({n : ℤ | n ≤ -1} : Set ℤ).indicator 1 ((j : ℤ) + 1)
      = 0 := Finset.sum_eq_zero fun j _ => by
    rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq]; omega), mul_zero]
  rw [hpos, zero_add, negWeight, ← geom_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq]; omega), Pi.one_apply, mul_one,
    nzRangeProb, ite_eq_right (by omega), show (-((j : ℤ) + 1)).natAbs - 1 = j by omega, div_div]

/-- **The raw moments** `E[X^k] = w₊ E[Z₊^k] + (−1)^k w₋ E[Z₋^k]`. -/
theorem integral_pow (ha : a ≤ -1) (hb : 1 ≤ b) (k : ℕ) :
    ∫ x, intVal x ^ k ∂(geometricNonzeroSignedRange a b m)
      = posWeight a b m * ∫ n, natVal n ^ k ∂(posPart b m)
        + (-1) ^ k * negWeight a b m * ∫ n, natVal n ^ k ∂(negPart a m) := by
  have e1 : ∫ n, intVal (n : ℤ) ^ k ∂(posPart b m) = ∫ n, natVal n ^ k ∂(posPart b m) := by
    congr 1
  have e2 : ∫ n, intVal (-(n : ℤ)) ^ k ∂(negPart a m)
      = (-1) ^ k * ∫ n, natVal n ^ k ∂(negPart a m) := by
    rw [← integral_const_mul]
    congr 1; funext n
    simp only [intVal, natVal, Int.cast_neg, Int.cast_natCast]
    rw [neg_pow]
  rw [integral_eq ha hb, e1, e2]
  ring

/-- **The mean** is `w₊ (m − b ν₊) − w₋ (m − (−a) ν₋)`, with `ν` the wrap means of the two
unsigned ranges (`GeometricUnsignedRange.mean_eq`). -/
theorem mean_eq (ha : a ≤ -1) (hb : 1 ≤ b) (hm : 1 ≤ m) :
    ∫ x, intVal x ∂(geometricNonzeroSignedRange a b m)
      = posWeight a b m * (m - b.toNat * wrapMean 1 (b.toNat + 1) m)
        - negWeight a b m * (m - (-a).toNat * wrapMean 1 ((-a).toNat + 1) m) := by
  have := integral_pow (m := m) ha hb 1
  simp only [pow_one] at this
  rw [this, GeometricUnsignedRange.mean_eq (by omega), GeometricUnsignedRange.mean_eq (by omega),
    rangeOffset_coe (by simpa using hm)]
  simp only [Nat.add_sub_cancel]
  push_cast
  ring

theorem centralMoment_eq (ha : a ≤ -1) (hb : 1 ≤ b) (p : ℕ) :
    centralMoment intVal p (geometricNonzeroSignedRange a b m)
      = ∑ i ∈ range (p + 1), (p.choose i : ℝ)
          * (-∫ x, intVal x ∂(geometricNonzeroSignedRange a b m)) ^ (p - i)
          * ∫ x, intVal x ^ i ∂(geometricNonzeroSignedRange a b m) := by
  unfold centralMoment
  simp only [Pi.pow_apply, Pi.sub_apply]
  set c := ∫ x, intVal x ∂(geometricNonzeroSignedRange a b m)
  simp_rw [integral_sum ha hb, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **The variance** is `E[X²] − E[X]²`. -/
theorem variance_eq (ha : a ≤ -1) (hb : 1 ≤ b) :
    variance intVal (geometricNonzeroSignedRange a b m)
      = ∫ x, intVal x ^ 2 ∂(geometricNonzeroSignedRange a b m)
        - (∫ x, intVal x ∂(geometricNonzeroSignedRange a b m)) ^ 2 := by
  have := isProbabilityMeasure (m := m) ha hb
  rw [← centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable,
    centralMoment_eq ha hb]
  simp only [sum_range_succ, sum_range_zero, pow_zero, integral_const, probReal_univ,
    smul_eq_mul, mul_one, pow_one]
  norm_num
  ring

/-! ### Medians -/

theorem sum_range_ite_lt (f : ℕ → ℝ) (K L : ℕ) :
    ∑ j ∈ range L, (if j < K then f j else 0) = ∑ j ∈ range (min K L), f j := by
  rw [← Finset.sum_filter]
  congr 1
  ext j; simp only [Finset.mem_filter, mem_range]; omega

/-- `∑_{j<L} P(j + 1) = (1 − ρ^L)/D`. -/
theorem sum_pos_prob (L : ℕ) :
    ∑ j ∈ range L, ratio (m - 1) ^ j / ((1 + ((m - 1 : ℝ≥0) : ℝ)) * nzRangeDen a b m)
      = (1 - ratio (m - 1) ^ L) / nzRangeDen a b m := by
  rw [← geom_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [div_div]

/-- `P(X ≤ t) = w₋ + (1 − ρ^min(⌊t⌋, b))/D` for `t ≥ 0`. -/
theorem measureReal_le_of_nonneg (ha : a ≤ -1) (hb : 1 ≤ b) {t : ℝ} (ht : 0 ≤ t) :
    (geometricNonzeroSignedRange a b m).real {x | intVal x ≤ t}
      = negWeight a b m + (1 - ratio (m - 1) ^ min ⌊t⌋₊ b.toNat) / nzRangeDen a b m := by
  rw [← integral_indicator_one MeasurableSet.of_discrete, integral_sum ha hb,
    sum_Icc_split ha hb, Set.indicator_of_mem (by simp [intVal, ht]), nzRangeProb,
    ite_eq_left rfl, zero_mul, zero_add, add_comm, negWeight, ← sum_pos_prob, ← sum_pos_prob,
    ← sum_range_ite_lt]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Set.indicator_of_mem (by
        simp only [Set.mem_ofPred_eq, intVal]; push_cast
        have := Nat.cast_nonneg (α := ℝ) j; linarith),
      Pi.one_apply, mul_one, nzRangeProb, ite_eq_right (by omega),
      show (-((j : ℤ) + 1)).natAbs - 1 = j by omega]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [nzRangeProb, ite_eq_right (by omega), show ((j : ℤ) + 1).natAbs - 1 = j by omega]
    by_cases hj : j < ⌊t⌋₊
    · rw [Set.indicator_of_mem (by
          simp only [Set.mem_ofPred_eq, intVal]; push_cast
          have : ((j + 1 : ℕ) : ℝ) ≤ t := (Nat.le_floor_iff ht).mp (by omega)
          push_cast at this; exact this),
        Pi.one_apply, mul_one, ite_eq_left hj]
    · rw [Set.indicator_of_notMem (by
          simp only [Set.mem_ofPred_eq, intVal, not_le]; push_cast
          have := Nat.lt_floor_add_one t
          have : (⌊t⌋₊ : ℝ) ≤ j := by exact_mod_cast (by omega : ⌊t⌋₊ ≤ j)
          linarith),
        mul_zero, ite_eq_right hj]

/-- `P(X ≥ t) = (ρ^min(⌈t⌉ − 1, b) − ρ^b)/D` for `t > 0`. -/
theorem measureReal_ge_of_pos (ha : a ≤ -1) (hb : 1 ≤ b) {t : ℝ} (ht : 0 < t) :
    (geometricNonzeroSignedRange a b m).real {x | t ≤ intVal x}
      = (ratio (m - 1) ^ min (⌈t⌉₊ - 1) b.toNat - ratio (m - 1) ^ b.toNat)
        / nzRangeDen a b m := by
  have hc : 1 ≤ ⌈t⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ht).ne'
  rw [← integral_indicator_one MeasurableSet.of_discrete, integral_sum ha hb,
    sum_Icc_split ha hb, Set.indicator_of_notMem (by simp [intVal, ht]), mul_zero, zero_add]
  have hneg : ∑ j ∈ range (-a).toNat, nzRangeProb a b m (-((j : ℤ) + 1))
      * ({x : ℤ | t ≤ intVal x} : Set ℤ).indicator 1 (-((j : ℤ) + 1)) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      rw [Set.indicator_of_notMem (by
          simp only [Set.mem_ofPred_eq, intVal, not_le]; push_cast
          have := Nat.cast_nonneg (α := ℝ) j; linarith), mul_zero]
  rw [hneg, add_zero]
  have hsplit : ∀ j ∈ range b.toNat, nzRangeProb a b m ((j : ℤ) + 1)
      * ({x : ℤ | t ≤ intVal x} : Set ℤ).indicator 1 ((j : ℤ) + 1)
      = ratio (m - 1) ^ j / ((1 + ((m - 1 : ℝ≥0) : ℝ)) * nzRangeDen a b m)
        - if j < ⌈t⌉₊ - 1 then
            ratio (m - 1) ^ j / ((1 + ((m - 1 : ℝ≥0) : ℝ)) * nzRangeDen a b m) else 0 := by
    intro j _
    rw [nzRangeProb, ite_eq_right (by omega), show ((j : ℤ) + 1).natAbs - 1 = j by omega]
    by_cases hj : j < ⌈t⌉₊ - 1
    · rw [Set.indicator_of_notMem (by
          simp only [Set.mem_ofPred_eq, intVal, not_le]; push_cast
          have : ((j + 1 : ℕ) : ℝ) < t := (Nat.lt_ceil).mp (by omega)
          push_cast at this; exact this),
        mul_zero, ite_eq_left hj, sub_self]
    · rw [Set.indicator_of_mem (by
          simp only [Set.mem_ofPred_eq, intVal]; push_cast
          have : t ≤ ((j + 1 : ℕ) : ℝ) := (Nat.ceil_le).mp (by omega)
          push_cast at this; exact this),
        Pi.one_apply, mul_one, ite_eq_right hj, sub_zero]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, sum_range_ite_lt, sum_pos_prob,
    sum_pos_prob]
  ring

/-- The reflection `x ↦ −x` of `[a, b]` is `[−b, −a]`. -/
theorem map_neg (ha : a ≤ -1) (hb : 1 ≤ b) :
    (geometricNonzeroSignedRange a b m).map (fun x => -x)
      = geometricNonzeroSignedRange (-b) (-a) m := by
  have := isProbabilityMeasure (m := m) ha hb
  refine Measure.ext_iff_singleton.mpr fun x => ?_
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
    show (fun x : ℤ => -x) ⁻¹' {x} = {-x} by ext; simp,
    ← ofReal_measureReal, ← ofReal_measureReal, measureReal_singleton ha hb,
    measureReal_singleton (by omega) (by omega)]
  congr 1
  have hden : nzRangeDen (-b) (-a) m = nzRangeDen a b m := by
    rw [nzRangeDen, nzRangeDen, neg_neg]; ring
  by_cases h : a ≤ -x ∧ -x ≤ b
  · rw [ite_eq_left h, ite_eq_left (by omega), nzRangeProb, nzRangeProb, hden, Int.natAbs_neg]
    simp
  · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem isMedian_map_neg (μ : Measure ℤ) (t : ℝ) :
    IsMedian intVal (μ.map fun x => -x) t ↔ IsMedian intVal μ (-t) := by
  rw [IsMedian, IsMedian,
    Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
    Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
    show (fun x : ℤ => -x) ⁻¹' {x | intVal x ≤ t} = {x | -t ≤ intVal x} by
      ext; simp only [Set.mem_preimage, Set.mem_ofPred_eq, intVal, Int.cast_neg]
      constructor <;> intro h <;> linarith,
    show (fun x : ℤ => -x) ⁻¹' {x | t ≤ intVal x} = {x | intVal x ≤ -t} by
      ext; simp only [Set.mem_preimage, Set.mem_ofPred_eq, intVal, Int.cast_neg]
      constructor <;> intro h <;> linarith]
  exact and_comm

theorem two_inv_le_iff (s : Set ℤ) :
    (2⁻¹ : ℝ≥0∞) ≤ geometricNonzeroSignedRange a b m s
      ↔ 1 / 2 ≤ (geometricNonzeroSignedRange a b m).real s := by
  rw [← ofReal_measureReal, show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp,
    ENNReal.ofReal_le_ofReal_iff measureReal_nonneg]

/-- The median threshold `log(1/c)/log(1/ρ)` with `c = 1 − (ρ^(−a) − ρ^b)/2`. -/
noncomputable def medianThreshold (a b : ℤ) (m : ℝ≥0) : ℝ :=
  Real.log (1 - (ratio (m - 1) ^ (-a).toNat - ratio (m - 1) ^ b.toNat) / 2)⁻¹
    / Real.log (1 + ((m - 1 : ℝ≥0) : ℝ)⁻¹)

/-- **The medians, positive side heavier** (`ρ^b < ρ^(−a)`, i.e. `−a < b` and `m > 1`): exactly
the reals in `[⌈t⌉, ⌊t⌋ + 1]`, `t = log(1/c)/log(1/ρ)`, `c = 1 − (ρ^(−a) − ρ^b)/2`. -/
theorem isMedian_iff_of_pos (ha : a ≤ -1) (hb : 1 ≤ b)
    (hw : ratio (m - 1) ^ b.toNat < ratio (m - 1) ^ (-a).toNat) (x : ℝ) :
    IsMedian intVal (geometricNonzeroSignedRange a b m) x ↔
      (⌈medianThreshold a b m⌉₊ : ℝ) ≤ x ∧ x ≤ ⌊medianThreshold a b m⌋₊ + 1 := by
  have hD := den_pos (m := m) ha hb
  have h0 := ratio_nonneg (m - 1)
  have hρ := ratio_lt_one (m - 1)
  have hA1 : ratio (m - 1) ^ (-a).toNat ≤ 1 := pow_le_one₀ h0 hρ.le
  have hB0 : 0 ≤ ratio (m - 1) ^ b.toNat := pow_nonneg h0 _
  have hρpos : 0 < ratio (m - 1) := by
    by_contra h; push Not at h
    have : ratio (m - 1) = 0 := le_antisymm h h0
    rw [this, zero_pow (by omega), zero_pow (by omega)] at hw; exact lt_irrefl _ hw
  have hμ : 0 < m - 1 := by
    by_contra h; push Not at h
    have : m - 1 = 0 := le_antisymm h (by positivity)
    rw [this, ratio] at hρpos; simp at hρpos
  set c := 1 - (ratio (m - 1) ^ (-a).toNat - ratio (m - 1) ^ b.toNat) / 2 with hcdef
  have hc0 : 0 < c := by rw [hcdef]; linarith
  have hc1 : c < 1 := by rw [hcdef]; linarith
  have hcb : ratio (m - 1) ^ b.toNat < c := by rw [hcdef]; linarith
  have hth : 0 < medianThreshold a b m := by
    unfold medianThreshold
    refine div_pos (Real.log_pos ?_) (log_pos' hμ)
    rw [← hcdef]; exact (one_lt_inv₀ hc0).mpr hc1
  have hceil : 1 ≤ ⌈medianThreshold a b m⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hth).ne'
  have hwneg : negWeight a b m < 1 / 2 := by
    rw [negWeight, div_lt_iff₀ hD, nzRangeDen]; linarith
  have hwpos : 1 / 2 < posWeight a b m := by
    have := posWeight_add_negWeight (m := m) ha hb; linarith
  have hle_iff : ∀ K : ℕ, ratio (m - 1) ^ min K b.toNat ≤ c
      ↔ ⌈medianThreshold a b m⌉₊ ≤ K := by
    intro K
    rw [Nat.ceil_le, medianThreshold, ← hcdef, ← ratio_pow_le_iff hμ hc0]
    rcases le_total K b.toNat with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]
      exact ⟨fun _ => (pow_le_pow_of_le_one h0 hρ.le h).trans hcb.le, fun _ => hcb.le⟩
  have hge_iff : ∀ K : ℕ, c ≤ ratio (m - 1) ^ min K b.toNat
      ↔ K ≤ ⌊medianThreshold a b m⌋₊ := by
    intro K
    rw [Nat.le_floor_iff hth.le, medianThreshold, ← hcdef, ← le_ratio_pow_iff hμ hc0]
    rcases le_total K b.toNat with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]
      constructor
      · intro h'; linarith
      · intro h'; linarith [pow_le_pow_of_le_one h0 hρ.le h]
  rw [IsMedian, two_inv_le_iff, two_inv_le_iff]
  have hA : 1 / 2 ≤ (geometricNonzeroSignedRange a b m).real {y | intVal y ≤ x}
      ↔ (⌈medianThreshold a b m⌉₊ : ℝ) ≤ x := by
    rcases lt_or_ge x 0 with hx | hx
    · have hsub := measureReal_mono (μ := geometricNonzeroSignedRange a b m)
        (s₁ := {y | intVal y ≤ x}) (s₂ := {n | n ≤ -1}) fun y hy => by
          simp only [Set.mem_ofPred_eq, intVal] at hy ⊢
          have : (y : ℝ) < 0 := hy.trans_lt hx
          have : y < 0 := by exact_mod_cast this
          omega
      rw [measureReal_neg ha hb] at hsub
      have : (1 : ℝ) ≤ ⌈medianThreshold a b m⌉₊ := by exact_mod_cast hceil
      constructor <;> intro h <;> linarith
    · rw [measureReal_le_of_nonneg ha hb hx, negWeight, ← add_div, le_div_iff₀ hD,
        show 1 / 2 * nzRangeDen a b m
            ≤ 1 - ratio (m - 1) ^ (-a).toNat + (1 - ratio (m - 1) ^ min ⌊x⌋₊ b.toNat)
          ↔ ratio (m - 1) ^ min ⌊x⌋₊ b.toNat ≤ c by
          rw [hcdef, nzRangeDen]; constructor <;> intro h <;> linarith,
        hle_iff, ← Nat.le_floor_iff hx]
  have hB : 1 / 2 ≤ (geometricNonzeroSignedRange a b m).real {y | x ≤ intVal y}
      ↔ x ≤ ⌊medianThreshold a b m⌋₊ + 1 := by
    rcases le_or_gt x 0 with hx | hx
    · have hsup := measureReal_mono (μ := geometricNonzeroSignedRange a b m)
        (s₁ := {n | 1 ≤ n}) (s₂ := {y | x ≤ intVal y}) fun y hy => by
          simp only [Set.mem_ofPred_eq, intVal] at hy ⊢
          have : (1 : ℝ) ≤ y := by exact_mod_cast hy
          linarith
      rw [measureReal_pos ha hb] at hsup
      have : (0 : ℝ) ≤ ⌊medianThreshold a b m⌋₊ := Nat.cast_nonneg _
      constructor <;> intro h <;> linarith
    · rw [measureReal_ge_of_pos ha hb hx, le_div_iff₀ hD,
        show 1 / 2 * nzRangeDen a b m
            ≤ ratio (m - 1) ^ min (⌈x⌉₊ - 1) b.toNat - ratio (m - 1) ^ b.toNat
          ↔ c ≤ ratio (m - 1) ^ min (⌈x⌉₊ - 1) b.toNat by
          rw [hcdef, nzRangeDen]; constructor <;> intro h <;> linarith,
        hge_iff]
      constructor
      · intro h
        have := (Nat.ceil_le (a := x) (n := ⌊medianThreshold a b m⌋₊ + 1)).mp (by omega)
        push_cast at this; exact this
      · intro h
        have := (Nat.ceil_le (a := x) (n := ⌊medianThreshold a b m⌋₊ + 1)).mpr
          (by push_cast; exact h)
        omega
  rw [hA, hB]

/-- **The medians, negative side heavier** (`ρ^(−a) < ρ^b`): the reflections of the positive
case for `[−b, −a]`, i.e. exactly the reals in `[−(⌊t⌋ + 1), −⌈t⌉]`, `t` the threshold of
`[−b, −a]`. -/
theorem isMedian_iff_of_neg (ha : a ≤ -1) (hb : 1 ≤ b)
    (hw : ratio (m - 1) ^ (-a).toNat < ratio (m - 1) ^ b.toNat) (x : ℝ) :
    IsMedian intVal (geometricNonzeroSignedRange a b m) x ↔
      (⌈medianThreshold (-b) (-a) m⌉₊ : ℝ) ≤ -x ∧ -x ≤ ⌊medianThreshold (-b) (-a) m⌋₊ + 1 := by
  have e := map_neg (m := m) (a := -b) (b := -a) (by omega) (by omega)
  rw [neg_neg, neg_neg] at e
  rw [← e, isMedian_map_neg,
    isMedian_iff_of_pos (by omega) (by omega) (by rwa [neg_neg])]

/-- **The medians, equal weights** (`ρ^b = ρ^(−a)`, e.g. `b = −a` or `m = 1`): exactly the
reals in `[−1, 1]`. -/
theorem isMedian_iff_of_eq (ha : a ≤ -1) (hb : 1 ≤ b)
    (hw : ratio (m - 1) ^ b.toNat = ratio (m - 1) ^ (-a).toNat) (x : ℝ) :
    IsMedian intVal (geometricNonzeroSignedRange a b m) x ↔ -1 ≤ x ∧ x ≤ 1 := by
  have hD := den_pos (m := m) ha hb
  have h1 := one_add_pos (m - 1)
  have hpw : posWeight a b m = 1 / 2 := by
    have := posWeight_add_negWeight (m := m) ha hb
    have : posWeight a b m = negWeight a b m := by rw [posWeight, negWeight, hw]
    linarith
  have hnw : negWeight a b m = 1 / 2 := by
    have := posWeight_add_negWeight (m := m) ha hb; linarith
  have hp1 : 0 < (geometricNonzeroSignedRange a b m).real {1} := by
    rw [measureReal_singleton ha hb, ite_eq_left (by omega)]
    simp only [nzRangeProb]; norm_num; positivity
  have hm1 : 0 < (geometricNonzeroSignedRange a b m).real {-1} := by
    rw [measureReal_singleton ha hb, ite_eq_left (by omega)]
    simp only [nzRangeProb]; norm_num; positivity
  have hge2 : (geometricNonzeroSignedRange a b m).real {n | 2 ≤ n} < 1 / 2 := by
    have hu := measureReal_union (μ := geometricNonzeroSignedRange a b m)
      (s₁ := {n | 2 ≤ n}) (s₂ := {1}) (by simp) (measurableSet_singleton 1)
    rw [show {n : ℤ | 2 ≤ n} ∪ {1} = {n | 1 ≤ n} by ext; simp; omega,
      measureReal_pos ha hb, hpw] at hu
    linarith
  have hle2 : (geometricNonzeroSignedRange a b m).real {n | n ≤ -2} < 1 / 2 := by
    have hu := measureReal_union (μ := geometricNonzeroSignedRange a b m)
      (s₁ := {n | n ≤ -2}) (s₂ := {-1}) (by simp) (measurableSet_singleton (-1))
    rw [show {n : ℤ | n ≤ -2} ∪ {-1} = {n | n ≤ -1} by ext; simp; omega,
      measureReal_neg ha hb, hnw] at hu
    linarith
  rw [IsMedian, two_inv_le_iff, two_inv_le_iff]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hx
    rcases not_and_or.mp hx with hx | hx <;> push Not at hx
    · have := measureReal_mono (μ := geometricNonzeroSignedRange a b m)
        (s₁ := {y | intVal y ≤ x}) (s₂ := {n | n ≤ -2}) fun y hy => by
          simp only [Set.mem_ofPred_eq, intVal] at hy ⊢
          have : (y : ℝ) < -1 := hy.trans_lt hx
          have : y < -1 := by exact_mod_cast this
          omega
      linarith
    · have := measureReal_mono (μ := geometricNonzeroSignedRange a b m)
        (s₁ := {y | x ≤ intVal y}) (s₂ := {n | 2 ≤ n}) fun y hy => by
          simp only [Set.mem_ofPred_eq, intVal] at hy ⊢
          have : (1 : ℝ) < y := hx.trans_le hy
          have : 1 < y := by exact_mod_cast this
          omega
      linarith
  · rintro ⟨h1, h2⟩
    constructor
    · have := measureReal_mono (μ := geometricNonzeroSignedRange a b m)
        (s₁ := {n | n ≤ -1}) (s₂ := {y | intVal y ≤ x}) fun y hy => by
          simp only [Set.mem_ofPred_eq, intVal] at hy ⊢
          have : (y : ℝ) ≤ -1 := by exact_mod_cast hy
          linarith
      rw [measureReal_neg ha hb, hnw] at this; exact this
    · have := measureReal_mono (μ := geometricNonzeroSignedRange a b m)
        (s₁ := {n | 1 ≤ n}) (s₂ := {y | x ≤ intVal y}) fun y hy => by
          simp only [Set.mem_ofPred_eq, intVal] at hy ⊢
          have : (1 : ℝ) ≤ y := by exact_mod_cast hy
          linarith
      rw [measureReal_pos ha hb, hpw] at this; exact this

end GeometricNonzeroSignedRange

end Azurite.Probability
