/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.GeometricNonzeroSignedRange

@[expose] public section

/-!
# The truncated nonzero geometric distribution on `W`-bit signed integers

`geometricNonzeroSigneds W m = geometricNonzeroSignedRange (−2^(W−1)) (2^(W−1) − 1) m` is the
distribution of Malachite's `geometric_random_nonzero_signeds` on a signed type of width `W ≥ 2`
(unadjusted mean `m ≥ 1`; its untruncated limit is `geometricNonzeroSigned m`). Write
`K = 2^(W−1)`, `ρ = 1 − 1/m` and `D = 2 − ρ^(K−1) − ρ^K`. Then, with `X` the identity:

* `P(n) = ρ^(|n| − 1)/(mD)` for `−K ≤ n ≤ K − 1`, `n ≠ 0` (`measureReal_singleton`);
* the modes are exactly `±1` (`isMode_iff`);
* `P(X ≥ 1) = (1 − ρ^(K−1))/D` and `P(X ≤ −1) = (1 − ρ^K)/D` (`measureReal_pos`,
  `measureReal_neg`): the negative side, with one more value, is heavier;
* the only median is `−1` for `m > 1` (`isMedian_iff`), and the medians are `[−1, 1]` for `m = 1`
  (`isMedian_iff_of_one`, where `X = ±1`);
* the raw moments are those of the mixture of the unsigned ranges `[1, K − 1]` and `−[1, K]`
  (`integral_pow`), the mean is
  `w₊ (m − (K − 1)ν₊) − w₋ (m − Kν₋)` (`mean_eq`), and the variance is `E[X²] − E[X]²`
  (`variance_eq`).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Azurite.Probability

open GeometricZero GeometricUnsignedRange GeometricNonzeroSignedRange

/-- Malachite's `geometric_random_nonzero_signeds` on a signed type of width `W`. -/
noncomputable def geometricNonzeroSigneds (W : ℕ) (m : ℝ≥0) : Measure ℤ :=
  geometricNonzeroSignedRange (-2 ^ (W - 1)) (2 ^ (W - 1) - 1) m

namespace GeometricNonzeroSigneds

variable {W : ℕ} {m : ℝ≥0}

theorem two_le (hW : 2 ≤ W) : (2 : ℤ) ≤ 2 ^ (W - 1) :=
  calc (2 : ℤ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (W - 1) := pow_le_pow_right₀ (by norm_num) (by omega)

theorem ha (hW : 2 ≤ W) : -(2 : ℤ) ^ (W - 1) ≤ -1 := by have := two_le hW; omega
theorem hb (hW : 2 ≤ W) : (1 : ℤ) ≤ 2 ^ (W - 1) - 1 := by have := two_le hW; omega

theorem toNat_neg_a : (-(-(2 : ℤ) ^ (W - 1))).toNat = 2 ^ (W - 1) := by
  rw [neg_neg, show (2 : ℤ) ^ (W - 1) = ((2 ^ (W - 1) : ℕ) : ℤ) by push_cast; rfl,
    Int.toNat_natCast]

theorem toNat_b : ((2 : ℤ) ^ (W - 1) - 1).toNat = 2 ^ (W - 1) - 1 := by
  have : 1 ≤ 2 ^ (W - 1) := Nat.one_le_two_pow
  rw [show (2 : ℤ) ^ (W - 1) - 1 = ((2 ^ (W - 1) - 1 : ℕ) : ℤ) by
      push_cast [Nat.cast_sub this]; rfl,
    Int.toNat_natCast]

/-- `D = 2 − ρ^(K−1) − ρ^K`. -/
theorem den_eq :
    nzRangeDen (-2 ^ (W - 1)) (2 ^ (W - 1) - 1) m
      = 2 - ratio (m - 1) ^ (2 ^ (W - 1) - 1) - ratio (m - 1) ^ 2 ^ (W - 1) := by
  rw [nzRangeDen, toNat_b, toNat_neg_a]

theorem isProbabilityMeasure (hW : 2 ≤ W) : IsProbabilityMeasure (geometricNonzeroSigneds W m) :=
  GeometricNonzeroSignedRange.isProbabilityMeasure (ha hW) (hb hW)

/-- **The point probabilities** `ρ^(|n| − 1)/(mD)` for `−K ≤ n ≤ K − 1`, `n ≠ 0`. -/
theorem measureReal_singleton (hW : 2 ≤ W) (hm : 1 ≤ m) (n : ℤ) :
    (geometricNonzeroSigneds W m).real {n}
      = if -2 ^ (W - 1) ≤ n ∧ n ≤ 2 ^ (W - 1) - 1 ∧ n ≠ 0 then
          ratio (m - 1) ^ (n.natAbs - 1)
            / (m * (2 - ratio (m - 1) ^ (2 ^ (W - 1) - 1) - ratio (m - 1) ^ 2 ^ (W - 1)))
        else 0 := by
  rw [geometricNonzeroSigneds, GeometricNonzeroSignedRange.measureReal_singleton (ha hW) (hb hW)]
  have hm1 : 1 + ((m - 1 : ℝ≥0) : ℝ) = m := by rw [NNReal.coe_sub hm]; simp
  by_cases hn : n = 0
  · subst hn; simp [nzRangeProb]
  · by_cases hr : -2 ^ (W - 1) ≤ n ∧ n ≤ 2 ^ (W - 1) - 1
    · rw [ite_eq_left hr, ite_eq_left ⟨hr.1, hr.2, hn⟩, nzRangeProb, ite_eq_right hn, hm1,
        den_eq]
    · rw [ite_eq_right hr, ite_eq_right (by tauto)]

/-- **The modes** are exactly `±1`. -/
theorem isMode_iff (hW : 2 ≤ W) (x : ℤ) :
    IsMode (geometricNonzeroSigneds W m) x ↔ x = 1 ∨ x = -1 :=
  GeometricNonzeroSignedRange.isMode_iff (ha hW) (hb hW) x

/-- `P(X ≥ 1) = (1 − ρ^(K−1))/D`. -/
theorem measureReal_pos (hW : 2 ≤ W) :
    (geometricNonzeroSigneds W m).real {n | 1 ≤ n}
      = (1 - ratio (m - 1) ^ (2 ^ (W - 1) - 1))
        / (2 - ratio (m - 1) ^ (2 ^ (W - 1) - 1) - ratio (m - 1) ^ 2 ^ (W - 1)) := by
  rw [geometricNonzeroSigneds, GeometricNonzeroSignedRange.measureReal_pos (ha hW) (hb hW),
    posWeight, den_eq, toNat_b]

/-- `P(X ≤ −1) = (1 − ρ^K)/D`. -/
theorem measureReal_neg (hW : 2 ≤ W) :
    (geometricNonzeroSigneds W m).real {n | n ≤ -1}
      = (1 - ratio (m - 1) ^ 2 ^ (W - 1))
        / (2 - ratio (m - 1) ^ (2 ^ (W - 1) - 1) - ratio (m - 1) ^ 2 ^ (W - 1)) := by
  rw [geometricNonzeroSigneds, GeometricNonzeroSignedRange.measureReal_neg (ha hW) (hb hW),
    negWeight, den_eq, toNat_neg_a]

/-- **The raw moments**: the mixture of the unsigned ranges `[1, K − 1]` and `−[1, K]`. -/
theorem integral_pow (hW : 2 ≤ W) (k : ℕ) :
    ∫ x, intVal x ^ k ∂(geometricNonzeroSigneds W m)
      = posWeight (-2 ^ (W - 1)) (2 ^ (W - 1) - 1) m
          * ∫ n, natVal n ^ k ∂(geometricUnsignedRange 1 (2 ^ (W - 1)) m)
        + (-1) ^ k * negWeight (-2 ^ (W - 1)) (2 ^ (W - 1) - 1) m
          * ∫ n, natVal n ^ k ∂(geometricUnsignedRange 1 (2 ^ (W - 1) + 1) m) := by
  have h1 : 1 ≤ 2 ^ (W - 1) := Nat.one_le_two_pow
  rw [geometricNonzeroSigneds, GeometricNonzeroSignedRange.integral_pow (ha hW) (hb hW)]
  unfold GeometricNonzeroSignedRange.posPart GeometricNonzeroSignedRange.negPart
  rw [toNat_b, toNat_neg_a, Nat.sub_add_cancel h1]

/-- **The mean** is `w₊ (m − (K − 1)ν₊) − w₋ (m − Kν₋)` for `m ≥ 1`. -/
theorem mean_eq (hW : 2 ≤ W) (hm : 1 ≤ m) :
    ∫ x, intVal x ∂(geometricNonzeroSigneds W m)
      = posWeight (-2 ^ (W - 1)) (2 ^ (W - 1) - 1) m
          * (m - ((2 ^ (W - 1) - 1 : ℕ) : ℝ) * wrapMean 1 (2 ^ (W - 1)) m)
        - negWeight (-2 ^ (W - 1)) (2 ^ (W - 1) - 1) m
          * (m - ((2 ^ (W - 1) : ℕ) : ℝ) * wrapMean 1 (2 ^ (W - 1) + 1) m) := by
  have h1 : 1 ≤ 2 ^ (W - 1) := Nat.one_le_two_pow
  rw [geometricNonzeroSigneds, GeometricNonzeroSignedRange.mean_eq (ha hW) (hb hW) hm, toNat_b,
    toNat_neg_a, Nat.sub_add_cancel h1]

/-- **The variance** is `E[X²] − E[X]²`. -/
theorem variance_eq (hW : 2 ≤ W) :
    variance intVal (geometricNonzeroSigneds W m)
      = ∫ x, intVal x ^ 2 ∂(geometricNonzeroSigneds W m)
        - (∫ x, intVal x ∂(geometricNonzeroSigneds W m)) ^ 2 :=
  GeometricNonzeroSignedRange.variance_eq (ha hW) (hb hW)

/-- **The only median** is `−1` for `m > 1`: `P(X ≤ −1) > 1/2`, while `P(X ≤ −2) < 1/2` and
`P(X ≥ 0) = P(X ≥ 1) < 1/2`. -/
theorem isMedian_iff (hW : 2 ≤ W) (hm : 1 < m) (x : ℝ) :
    IsMedian intVal (geometricNonzeroSigneds W m) x ↔ x = -1 := by
  have := isProbabilityMeasure (m := m) hW
  have hD := den_pos (m := m) (ha hW) (hb hW)
  rw [den_eq] at hD
  have h0 := ratio_nonneg (m - 1)
  have hρ := ratio_lt_one (m - 1)
  have hρpos : 0 < ratio (m - 1) := by
    rw [ratio]; have : (0 : ℝ) < ((m - 1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_pos]; exact tsub_pos_of_lt hm
    positivity
  set K := 2 ^ (W - 1) with hK
  have hK1 : 1 ≤ K := Nat.one_le_two_pow
  have hpow : ratio (m - 1) ^ K = ratio (m - 1) * ratio (m - 1) ^ (K - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hK1]
  have hP0 : 0 < ratio (m - 1) ^ (K - 1) := pow_pos hρpos _
  have hP1 : ratio (m - 1) ^ (K - 1) ≤ 1 := pow_le_one₀ h0 hρ.le
  have hpos : (geometricNonzeroSigneds W m).real {n | 1 ≤ n} < 1 / 2 := by
    rw [measureReal_pos hW, div_lt_iff₀ hD, hpow]; nlinarith
  have hneg : 1 / 2 ≤ (geometricNonzeroSigneds W m).real {n | n ≤ -1} := by
    rw [measureReal_neg hW, le_div_iff₀ hD, hpow]; nlinarith
  have hr1 : -(2 : ℤ) ^ (W - 1) ≤ -1 ∧ (-1 : ℤ) ≤ 2 ^ (W - 1) - 1 :=
    ⟨ha hW, by have := hb hW; omega⟩
  have hval : (geometricNonzeroSigneds W m).real {-1}
      = (1 - ratio (m - 1)) / (2 - ratio (m - 1) ^ (K - 1) - ratio (m - 1) ^ K) := by
    rw [geometricNonzeroSigneds, GeometricNonzeroSignedRange.measureReal_singleton (ha hW)
      (hb hW), ite_eq_left hr1, nzRangeProb, ite_eq_right (by norm_num), den_eq, one_sub_ratio]
    simp only [Int.reduceNeg, Int.natAbs_neg, Int.natAbs_one, Nat.sub_self, pow_zero]
    rw [div_div]
  have hle2 : (geometricNonzeroSigneds W m).real {n | n ≤ -2} < 1 / 2 := by
    have hu := measureReal_union (μ := geometricNonzeroSigneds W m)
      (s₁ := {n | n ≤ -2}) (s₂ := {-1}) (by simp) (measurableSet_singleton (-1))
    rw [show {n : ℤ | n ≤ -2} ∪ {-1} = {n | n ≤ -1} by ext; simp; omega] at hu
    rw [eq_sub_of_add_eq hu.symm, measureReal_neg hW, hval, ← sub_div, div_lt_iff₀ hD, hpow]
    nlinarith
  have h0 : (geometricNonzeroSigneds W m).real {0} = 0 := by
    rw [geometricNonzeroSigneds, GeometricNonzeroSignedRange.measureReal_singleton (ha hW)
      (hb hW)]
    split_ifs <;> simp [nzRangeProb]
  have hge0 : (geometricNonzeroSigneds W m).real {n | 0 ≤ n} < 1 / 2 := by
    have hu := measureReal_union (μ := geometricNonzeroSigneds W m)
      (s₁ := {n | 1 ≤ n}) (s₂ := {0}) (by simp) (measurableSet_singleton 0)
    rw [show {n : ℤ | 1 ≤ n} ∪ {0} = {n | 0 ≤ n} by ext; simp; omega, h0, add_zero] at hu
    rw [hu]; exact hpos
  rw [IsMedian, GeometricSignedRange.two_inv_le_iff_mixed,
    GeometricSignedRange.two_inv_le_iff_mixed]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hx
    rcases lt_or_gt_of_ne hx with hx | hx
    · have := measureReal_mono (μ := geometricNonzeroSigneds W m)
        (s₁ := {y | intVal y ≤ x}) (s₂ := {n | n ≤ -2}) fun y hy => by
          simp only [Set.mem_ofPred_eq, intVal] at hy ⊢
          have : (y : ℝ) < -1 := hy.trans_lt hx
          have : y < -1 := by exact_mod_cast this
          omega
      exact absurd (h1.trans this) (not_le.mpr hle2)
    · have := measureReal_mono (μ := geometricNonzeroSigneds W m)
        (s₁ := {y | x ≤ intVal y}) (s₂ := {n | 0 ≤ n}) fun y hy => by
          simp only [Set.mem_ofPred_eq, intVal] at hy ⊢
          have : (-1 : ℝ) < y := hx.trans_le hy
          have : -1 < y := by exact_mod_cast this
          omega
      exact absurd (h2.trans this) (not_le.mpr hge0)
  · rintro rfl
    constructor
    · rw [show {y : ℤ | intVal y ≤ -1} = {n | n ≤ -1} by
          ext y; simp only [Set.mem_ofPred_eq, intVal]; norm_cast]
      exact hneg
    · rw [show {y : ℤ | -1 ≤ intVal y} = {n | n ≤ -2}ᶜ by
          ext y; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, intVal, not_le]
          constructor
          · intro h; have : (-1 : ℤ) ≤ y := by exact_mod_cast h
            omega
          · intro h; exact_mod_cast (show (-1 : ℤ) ≤ y by omega),
        probReal_compl_eq_one_sub MeasurableSet.of_discrete]
      exact le_sub_comm.mpr (by norm_num; exact hle2.le)

/-- For `m = 1` the distribution is uniform on `±1`, and the medians are exactly `[−1, 1]`. -/
theorem isMedian_iff_of_one (hW : 2 ≤ W) (x : ℝ) :
    IsMedian intVal (geometricNonzeroSigneds W 1) x ↔ -1 ≤ x ∧ x ≤ 1 := by
  have hK : 2 ≤ 2 ^ (W - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine GeometricNonzeroSignedRange.isMedian_iff_of_eq (ha hW) (hb hW) ?_ x
  rw [toNat_b, toNat_neg_a, show ((1 : ℝ≥0) - 1) = 0 by simp]
  simp only [ratio, NNReal.coe_zero, zero_div]
  rw [zero_pow (by omega), zero_pow (by omega)]

end GeometricNonzeroSigneds

end Azurite.Probability
