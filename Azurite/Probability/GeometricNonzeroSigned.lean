/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.GeometricSymmetric

@[expose] public section

/-!
# The nonzero symmetric geometric distribution

`geometricNonzeroSigned m` is the distribution on the nonzero integers with
`P(±k) = (1 − 1/m)^(k − 1)/(2m)` for `k ≥ 1`, for a parameter `m ≥ 1`: the limit, as the width of
the type grows, of the distribution of Malachite's `geometric_random_nonzero_signeds` with
unadjusted mean `m_u = m`. Its generator draws a fair sign and a magnitude `k ≥ 1` with
probability `(1 − p)^(k − 1) p`, `p = 1/m`; untruncated, it never restarts. So `X = ±Y` with
`Y ∼ geometricPos m`.

Write `μ = m − 1` and `ρ = μ/(1 + μ) = 1 − 1/m`. With `X` the identity (as a real):

* `P(n) = ρ^(|n| − 1)/(2m)` for `n ≠ 0` and `P(0) = 0` (`measure_singleton`), symmetric about `0`;
* `|X|` has the distribution `geometricPos m` (`map_natAbs_eq`), so `E|X| = m` (`mean_abs_eq`):
  here the parameter is the mean of the absolute value;
* the modes are exactly `±1` (`isMode_iff`); the medians are exactly the reals in `[−1, 1]`
  (`isMedian_iff`), since `P(X ≥ 1) = P(X ≤ −1) = 1/2`;
* `P(X ≥ j + 1) = P(X ≤ −(j + 1)) = ρ^j/2` (`measureReal_ge`, `measureReal_le`);
* the odd moments vanish: the mean is `0` (`mean_eq`) and the skewness is `0` (`skewness_eq`);
* the variance is `m(2m − 1)` (`variance_eq`);
* the fourth central moment is `m(2m − 1)(12m² − 12m + 1)` (`centralMoment_four_eq`), and the
  excess kurtosis is `(6m² − 9m + 1)/(m(2m − 1))` (`excessKurtosis_eq`): `−2` at `m = 1` (the
  two-point distribution on `±1`), tending to `3` (the Laplace value).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Azurite.Probability

open GeometricZero

/-- The point probabilities `ρ^(|n| − 1)/(2(1 + μ))` (`0` at `n = 0`), `μ = m − 1`,
`ρ = μ/(1 + μ)`. -/
noncomputable def nonzeroSignedProb (m : ℝ≥0) (n : ℤ) : ℝ :=
  if n = 0 then 0 else ratio (m - 1) ^ (n.natAbs - 1) / (2 * (1 + ((m - 1 : ℝ≥0) : ℝ)))

/-- The nonzero symmetric geometric distribution on `ℤ` with `E|X| = m` (meant for `m ≥ 1`). -/
noncomputable def geometricNonzeroSigned (m : ℝ≥0) : Measure ℤ :=
  Measure.sum fun n => ENNReal.ofReal (nonzeroSignedProb m n) • Measure.dirac n

namespace GeometricNonzeroSigned

variable {m : ℝ≥0}

theorem den_pos (m : ℝ≥0) : (0 : ℝ) < 2 * (1 + ((m - 1 : ℝ≥0) : ℝ)) := by
  have := one_add_pos (m - 1); linarith

theorem prob_nonneg (n : ℤ) : 0 ≤ nonzeroSignedProb m n := by
  unfold nonzeroSignedProb
  split_ifs
  · exact le_rfl
  · exact div_nonneg (pow_nonneg (ratio_nonneg _) _) (den_pos m).le

/-- The point probabilities are symmetric. -/
theorem prob_neg (n : ℤ) : nonzeroSignedProb m (-n) = nonzeroSignedProb m n := by
  simp [nonzeroSignedProb, Int.natAbs_neg]

/-- `E[(Z + 1)^j]` for `Z ∼ geometricZero μ`, i.e. the `j`-th raw moment of `geometricPos`. -/
noncomputable def posMoment (μ : ℝ≥0) (j : ℕ) : ℝ :=
  ∑ i ∈ range (j + 1), (j.choose i : ℝ) * moment μ i

theorem hasSum_succ_pow (μ : ℝ≥0) (j : ℕ) :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) ^ j * ratio μ ^ k) ((1 + μ) * posMoment μ j) := by
  have := hasSum_sum fun i (_ : i ∈ range (j + 1)) =>
    (GeometricSymm.hasSum_nat (u := μ) i).mul_left (j.choose i : ℝ)
  convert this using 1
  · funext k
    rw [add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_pow, mul_one]; ring
  · rw [posMoment, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- **The power sums** `∑ P(n) n^j = (1 + (−1)^j)/2 · E[Y^j]`, `Y ∼ geometricPos m`. -/
theorem hasSum_pow (j : ℕ) :
    HasSum (fun n : ℤ => nonzeroSignedProb m n * (n : ℝ) ^ j)
      ((1 + (-1) ^ j) / 2 * posMoment (m - 1) j) := by
  have hD := den_pos m
  have h1 := one_add_pos (m - 1)
  have hsum := (hasSum_succ_pow (m - 1) j).div_const (2 * (1 + ((m - 1 : ℝ≥0) : ℝ)))
  have hpos : HasSum (fun k : ℕ => nonzeroSignedProb m (k : ℤ) * ((k : ℤ) : ℝ) ^ j)
      (posMoment (m - 1) j / 2) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    rw [sum_range_one]
    convert hsum using 1
    · funext k
      simp only [nonzeroSignedProb, Int.natAbs_natCast]
      rw [ite_eq_right (by omega)]
      push_cast
      ring
    · simp only [nonzeroSignedProb, Nat.cast_zero, ↓reduceIte, zero_mul, sub_zero]
      field_simp
  have hneg : HasSum
      (fun k : ℕ => nonzeroSignedProb m (-((k : ℤ) + 1)) * ((-((k : ℤ) + 1) : ℤ) : ℝ) ^ j)
      ((-1) ^ j * (posMoment (m - 1) j / 2)) := by
    convert hsum.mul_left ((-1) ^ j) using 1
    · funext k
      simp only [nonzeroSignedProb, GeometricSymm.natAbs_neg_succ]
      rw [ite_eq_right (by omega), Nat.add_sub_cancel,
        show ((-((k : ℤ) + 1) : ℤ) : ℝ) = (-1) * ((k : ℝ) + 1) by push_cast; ring, mul_pow]
      ring
    · field_simp
  rw [show (1 + (-1) ^ j) / 2 * posMoment (m - 1) j
      = posMoment (m - 1) j / 2 + (-1) ^ j * (posMoment (m - 1) j / 2) by ring]
  exact HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => nonzeroSignedProb m n * (n : ℝ) ^ j)
    hpos hneg

theorem hasSum_one : HasSum (fun n : ℤ => nonzeroSignedProb m n) 1 := by
  have := hasSum_pow (m := m) 0
  simp only [pow_zero, mul_one] at this
  convert this using 1
  simp [posMoment, GeometricZero.moment_zero]

instance : IsProbabilityMeasure (geometricNonzeroSigned m) :=
  hasSum_one.isProbabilityMeasure_sum_dirac prob_nonneg

/-- Integrals are sums weighted by the point probabilities. -/
theorem integral_eq (f : ℤ → ℝ) :
    ∫ n, f n ∂(geometricNonzeroSigned m) = ∑' n : ℤ, nonzeroSignedProb m n * f n := by
  rw [geometricNonzeroSigned, integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
  congr 1; funext n
  rw [ENNReal.toReal_ofReal (prob_nonneg n), smul_eq_mul]

/-- **The point probabilities** `ρ^(|n| − 1)/(2m)` for `n ≠ 0`, and `0` at `0`. -/
theorem measure_singleton (n : ℤ) :
    geometricNonzeroSigned m {n} = ENNReal.ofReal (nonzeroSignedProb m n) := by
  rw [geometricNonzeroSigned, Measure.sum_smul_dirac_singleton]

/-! ### The absolute value -/

/-- **The law of `|X|`** is `geometricPos m`, the geometric distribution on `1, 2, …` with
mean `m`. -/
theorem map_natAbs_eq : (geometricNonzeroSigned m).map Int.natAbs = geometricPos m := by
  have hD := den_pos m
  have h1 := one_add_pos (m - 1)
  refine Measure.ext_iff_singleton.mpr fun n => ?_
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  rcases n with _ | j
  · rw [GeometricPos.measure_singleton_zero,
      show Int.natAbs ⁻¹' {0} = ({0} : Set ℤ) by ext k; simp,
      measure_singleton]
    simp [nonzeroSignedProb]
  · rw [GeometricPos.measure_singleton_succ, GeometricZero.measure_singleton,
      show Int.natAbs ⁻¹' {j + 1} = ({((j : ℤ) + 1)} : Set ℤ) ∪ {-((j : ℤ) + 1)} by
        ext k; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union]; omega,
      measure_union (Set.disjoint_singleton.mpr (by omega)) (measurableSet_singleton _),
      measure_singleton, measure_singleton, ← ENNReal.ofReal_add (prob_nonneg _) (prob_nonneg _)]
    congr 1
    simp only [nonzeroSignedProb, GeometricSymm.natAbs_neg_succ]
    rw [ite_eq_right (by omega), ite_eq_right (by omega),
      show ((j : ℤ) + 1).natAbs = j + 1 by omega, Nat.add_sub_cancel]
    field_simp
    ring

/-- **The mean of `|X|`** is `m`, for `m ≥ 1`. -/
theorem mean_abs_eq (hm : 1 ≤ m) : ∫ n, |intVal n| ∂(geometricNonzeroSigned m) = m := by
  rw [← GeometricPos.mean_eq hm, ← map_natAbs_eq,
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  congr 1; funext n
  simp [natVal, intVal, Nat.cast_natAbs]

/-! ### Moments -/

theorem integral_pow (j : ℕ) :
    ∫ n, intVal n ^ j ∂(geometricNonzeroSigned m) = (1 + (-1) ^ j) / 2 * posMoment (m - 1) j := by
  rw [integral_eq]; exact (hasSum_pow j).tsum_eq

theorem posMoment_two (μ : ℝ≥0) : posMoment μ 2 = (1 + μ) * (1 + 2 * μ) := by
  simp only [posMoment, sum_range_succ, sum_range_zero]
  norm_num [Nat.choose]
  rw [GeometricZero.moment_zero, GeometricZero.moment_one, GeometricZero.moment_two]
  ring

theorem posMoment_four (μ : ℝ≥0) :
    posMoment μ 4 = (1 + μ) * (1 + 2 * μ) * (12 * (1 + μ) ^ 2 - 12 * (1 + μ) + 1) := by
  simp only [posMoment, sum_range_succ, sum_range_zero]
  norm_num [Nat.choose]
  rw [GeometricZero.moment_zero, GeometricZero.moment_one, GeometricZero.moment_two,
    GeometricZero.moment_three, GeometricZero.moment_four]
  ring

/-- **The mean** is `0`. -/
theorem mean_eq : ∫ n, intVal n ∂(geometricNonzeroSigned m) = 0 := by
  have := integral_pow (m := m) 1
  simp only [pow_one] at this
  rw [this]; ring

theorem centralMoment_eq (p : ℕ) :
    centralMoment intVal p (geometricNonzeroSigned m)
      = ∫ n, intVal n ^ p ∂(geometricNonzeroSigned m) := by
  unfold centralMoment
  congr 1; funext n; simp [mean_eq]

/-- **The variance** is `m(2m − 1)` for `m ≥ 1`. -/
theorem variance_eq (hm : 1 ≤ m) :
    variance intVal (geometricNonzeroSigned m) = m * (2 * m - 1) := by
  rw [← centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable, centralMoment_eq,
    integral_pow, posMoment_two, GeometricPos.coe_sub_one hm]
  ring

/-- **The standard deviation** is `√(m(2m − 1))` for `m ≥ 1`. -/
theorem stdDev_eq (hm : 1 ≤ m) :
    stdDev intVal (geometricNonzeroSigned m) = Real.sqrt (m * (2 * m - 1)) := by
  rw [stdDev, variance_eq hm]

/-- The third central moment vanishes. -/
theorem centralMoment_three_eq : centralMoment intVal 3 (geometricNonzeroSigned m) = 0 := by
  rw [centralMoment_eq, integral_pow]; ring

/-- **The skewness** is `0`. -/
theorem skewness_eq : skewness intVal (geometricNonzeroSigned m) = 0 := by
  rw [skewness, centralMoment_three_eq, zero_div]

/-- The fourth central moment is `m(2m − 1)(12m² − 12m + 1)` for `m ≥ 1`. -/
theorem centralMoment_four_eq (hm : 1 ≤ m) :
    centralMoment intVal 4 (geometricNonzeroSigned m)
      = m * (2 * m - 1) * (12 * m ^ 2 - 12 * m + 1) := by
  rw [centralMoment_eq, integral_pow, posMoment_four, GeometricPos.coe_sub_one hm]
  ring

/-- **The excess kurtosis** is `(6m² − 9m + 1)/(m(2m − 1))` for `m ≥ 1`. -/
theorem excessKurtosis_eq (hm : 1 ≤ m) :
    excessKurtosis intVal (geometricNonzeroSigned m)
      = (6 * m ^ 2 - 9 * m + 1) / (m * (2 * m - 1)) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hv : (0 : ℝ) < m * (2 * m - 1) := by nlinarith
  have hσ : Real.sqrt (m * (2 * m - 1)) ^ 4 = ((m : ℝ) * (2 * m - 1)) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hv.le]
  have h2 : (2 : ℝ) * m - 1 ≠ 0 := by linarith
  have h3 : (m : ℝ) ≠ 0 := by linarith
  rw [excessKurtosis, centralMoment_four_eq hm, stdDev_eq hm, hσ,
    show (m : ℝ) * (2 * m - 1) * (12 * m ^ 2 - 12 * m + 1) / ((m : ℝ) * (2 * m - 1)) ^ 2
      = (12 * m ^ 2 - 12 * m + 1) / (m * (2 * m - 1)) by
        rw [div_eq_div_iff (pow_ne_zero 2 hv.ne') hv.ne']; ring,
    eq_div_iff hv.ne', sub_mul, div_mul_cancel₀ _ hv.ne']
  ring

/-! ### Tails, modes and medians -/

/-- `P(X ≥ j + 1) = ρ^j/2`. -/
theorem measureReal_ge (j : ℕ) :
    (geometricNonzeroSigned m).real {n | (j : ℤ) + 1 ≤ n} = ratio (m - 1) ^ j / 2 := by
  have hD := den_pos m
  have h1 := one_add_pos (m - 1)
  rw [← integral_indicator_one MeasurableSet.of_discrete, integral_eq]
  refine HasSum.tsum_eq ?_
  set F : ℤ → ℝ := fun n => nonzeroSignedProb m n * ({n | (j : ℤ) + 1 ≤ n} : Set ℤ).indicator 1 n
    with hF
  have hpos : HasSum (fun k : ℕ => F k) (ratio (m - 1) ^ j / 2) := by
    refine (hasSum_nat_add_iff' (j + 1)).mp ?_
    have hz : ∑ i ∈ range (j + 1), F i = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have := mem_range.mp hi
        simp only [hF]
        rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq]; omega), mul_zero]
    rw [hz, sub_zero]
    have hg := (hasSum_geometric_of_lt_one (ratio_nonneg (m - 1)) (ratio_lt_one (m - 1))).mul_left
      (ratio (m - 1) ^ j / (2 * (1 + ((m - 1 : ℝ≥0) : ℝ))))
    convert hg using 1
    · funext k
      simp only [hF, nonzeroSignedProb, Int.natAbs_natCast]
      rw [Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq]; omega), ite_eq_right (by omega),
        show k + (j + 1) - 1 = k + j by omega, Pi.one_apply, pow_add]
      ring
    · simp only [ratio] at *
      field_simp
      ring
  have hneg : HasSum (fun k : ℕ => F (-((k : ℤ) + 1))) 0 :=
    hasSum_zero.congr_fun fun k => by
      simp only [hF]
      rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq]; omega), mul_zero]
  have := hpos.of_nat_of_neg_add_one hneg
  rwa [add_zero] at this

/-- `P(X ≤ −(j + 1)) = ρ^j/2`. -/
theorem measureReal_le (j : ℕ) :
    (geometricNonzeroSigned m).real {n | n ≤ -((j : ℤ) + 1)} = ratio (m - 1) ^ j / 2 := by
  have hD := den_pos m
  have h1 := one_add_pos (m - 1)
  rw [← integral_indicator_one MeasurableSet.of_discrete, integral_eq]
  refine HasSum.tsum_eq ?_
  set F : ℤ → ℝ := fun n =>
    nonzeroSignedProb m n * ({n | n ≤ -((j : ℤ) + 1)} : Set ℤ).indicator 1 n with hF
  have hpos : HasSum (fun k : ℕ => F k) 0 :=
    hasSum_zero.congr_fun fun k => by
      simp only [hF]
      rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq]; omega), mul_zero]
  have hneg : HasSum (fun k : ℕ => F (-((k : ℤ) + 1))) (ratio (m - 1) ^ j / 2) := by
    refine (hasSum_nat_add_iff' j).mp ?_
    have hz : ∑ i ∈ range j, F (-((i : ℤ) + 1)) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have := mem_range.mp hi
        simp only [hF]
        rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq]; omega), mul_zero]
    rw [hz, sub_zero]
    have hg := (hasSum_geometric_of_lt_one (ratio_nonneg (m - 1)) (ratio_lt_one (m - 1))).mul_left
      (ratio (m - 1) ^ j / (2 * (1 + ((m - 1 : ℝ≥0) : ℝ))))
    convert hg using 1
    · funext k
      simp only [hF, nonzeroSignedProb]
      rw [Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq]; push_cast; omega),
        ite_eq_right (by push_cast; omega),
        show (-(((k + j : ℕ) : ℤ) + 1)).natAbs - 1 = k + j by omega, Pi.one_apply, pow_add]
      ring
    · simp only [ratio] at *
      field_simp
      ring
  have := hpos.of_nat_of_neg_add_one hneg
  rwa [zero_add] at this

theorem two_inv_le_iff (s : Set ℤ) :
    (2⁻¹ : ℝ≥0∞) ≤ geometricNonzeroSigned m s ↔ 1 / 2 ≤ (geometricNonzeroSigned m).real s := by
  rw [← ofReal_measureReal, show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp,
    ENNReal.ofReal_le_ofReal_iff measureReal_nonneg]

/-- **The medians** are exactly the reals in `[−1, 1]`. -/
theorem isMedian_iff (t : ℝ) :
    IsMedian intVal (geometricNonzeroSigned m) t ↔ -1 ≤ t ∧ t ≤ 1 := by
  have hρ := ratio_lt_one (m - 1)
  have hge1 := measureReal_ge (m := m) 0
  have hge2 := measureReal_ge (m := m) 1
  have hle1 := measureReal_le (m := m) 0
  have hle2 := measureReal_le (m := m) 1
  rw [pow_zero] at hge1 hle1
  rw [pow_one] at hge2 hle2
  rw [IsMedian, two_inv_le_iff, two_inv_le_iff]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra ht
    rcases not_and_or.mp ht with ht | ht <;> push Not at ht
    · have := measureReal_mono (μ := geometricNonzeroSigned m)
        (s₁ := {n | intVal n ≤ t}) (s₂ := {n | n ≤ -(((1 : ℕ) : ℤ) + 1)}) fun n hn => by
          simp only [Set.mem_ofPred_eq, intVal] at hn ⊢
          have : (n : ℝ) < -1 := hn.trans_lt ht
          have : n < -1 := by exact_mod_cast this
          push_cast; omega
      rw [hle2] at this
      linarith
    · have := measureReal_mono (μ := geometricNonzeroSigned m)
        (s₁ := {n | t ≤ intVal n}) (s₂ := {n | ((1 : ℕ) : ℤ) + 1 ≤ n}) fun n hn => by
          simp only [Set.mem_ofPred_eq, intVal] at hn ⊢
          have : (1 : ℝ) < n := ht.trans_le hn
          have : 1 < n := by exact_mod_cast this
          push_cast; omega
      rw [hge2] at this
      linarith
  · rintro ⟨h1, h2⟩
    constructor
    · have := measureReal_mono (μ := geometricNonzeroSigned m)
        (s₁ := {n | n ≤ -(((0 : ℕ) : ℤ) + 1)}) (s₂ := {n | intVal n ≤ t}) fun n hn => by
          simp only [Set.mem_ofPred_eq, intVal] at hn ⊢
          have : n ≤ -1 := by push_cast at hn; omega
          have : (n : ℝ) ≤ -1 := by exact_mod_cast this
          linarith
      rw [hle1] at this
      linarith
    · have := measureReal_mono (μ := geometricNonzeroSigned m)
        (s₁ := {n | ((0 : ℕ) : ℤ) + 1 ≤ n}) (s₂ := {n | t ≤ intVal n}) fun n hn => by
          simp only [Set.mem_ofPred_eq, intVal] at hn ⊢
          have : 1 ≤ n := by push_cast at hn; omega
          have : (1 : ℝ) ≤ n := by exact_mod_cast this
          linarith
      rw [hge1] at this
      linarith

/-- **The modes** are exactly `±1`. -/
theorem isMode_iff (n : ℤ) : IsMode (geometricNonzeroSigned m) n ↔ n = 1 ∨ n = -1 := by
  have hD := den_pos m
  have h0 := ratio_nonneg (m - 1)
  have h1 := ratio_lt_one (m - 1)
  have hone : nonzeroSignedProb m 1 = 1 / (2 * (1 + ((m - 1 : ℝ≥0) : ℝ))) := by
    simp [nonzeroSignedProb]
  have hle : ∀ y, nonzeroSignedProb m y ≤ nonzeroSignedProb m 1 := by
    intro y
    rw [hone]
    unfold nonzeroSignedProb
    split_ifs
    · positivity
    · exact div_le_div_of_nonneg_right (pow_le_one₀ h0 h1.le) hD.le
  simp only [IsMode, measure_singleton]
  constructor
  · intro h
    by_contra hn
    have := h 1
    rw [ENNReal.ofReal_le_ofReal_iff (prob_nonneg _), hone] at this
    unfold nonzeroSignedProb at this
    split_ifs at this with hz
    · have : (0 : ℝ) < 1 / (2 * (1 + ((m - 1 : ℝ≥0) : ℝ))) := by positivity
      linarith
    · rw [div_le_div_iff_of_pos_right hD] at this
      exact absurd (pow_lt_one₀ h0 h1 (by omega)) (not_lt.mpr this)
  · intro hn y
    rw [ENNReal.ofReal_le_ofReal_iff (prob_nonneg _)]
    rcases hn with rfl | rfl
    · exact hle y
    · rw [show (-1 : ℤ) = -1 from rfl, prob_neg]; exact hle y

end GeometricNonzeroSigned

end Azurite.Probability
