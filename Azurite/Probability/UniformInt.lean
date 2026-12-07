/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.Moments
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Moments.Basic

@[expose] public section

/-!
# The discrete uniform distribution on an integer range

`uniformIcc a b` is the uniform probability measure on the integers `a, a + 1, …, b`
(`a ≤ b`), the distribution of Malachite's `random_unsigned_inclusive_range(a, b)` and
`random_signed_inclusive_range(a, b)`; with `b − 1` for `b`, of `random_unsigned_range` and
`random_signed_range`; and `uniformIcc 0 (n − 1)` is that of `random_unsigneds_less_than(n)`.
With `n = b − a + 1` values, `X` the identity (as a real):

* each of the `n` values has probability `1/n`, every other integer `0` (`measure_singleton`);
* the modes are exactly the values `a, …, b` (`isMode_iff`);
* the medians are exactly the reals in `[a + ⌊(n − 1)/2⌋, a + ⌊n/2⌋]` (`isMedian_iff`), a single
  point `(a + b)/2` for odd `n` and the middle unit interval for even `n`; `(a + b)/2` is always
  one (`isMedian_mid`);
* the mean is `(a + b)/2` (`mean_eq`);
* the variance is `(n² − 1)/12` (`variance_eq`), so the standard deviation is `√((n² − 1)/12)`;
* the skewness is `0` (`skewness_eq`);
* the excess kurtosis is `−6(n² + 1)/(5(n² − 1))` for `n ≥ 2` (`excessKurtosis_eq`).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Azurite.Probability

/-- The uniform distribution on the integers `a, a + 1, …, b`. -/
noncomputable def uniformIcc (a b : ℤ) : Measure ℤ := Measure.uniformOfFinset (Icc a b)

/-- The value of an integer, as a real random variable. -/
def intVal (k : ℤ) : ℝ := k

namespace UniformIcc

variable {a b : ℤ}

/-- The number of values, `b − a + 1`. -/
def count (a b : ℤ) : ℕ := (b + 1 - a).toNat

theorem card_Icc : (Icc a b).card = count a b := Int.card_Icc a b

/-- Integrals against the uniform distribution are averages over the range. -/
theorem integral_eq (f : ℤ → ℝ) :
    ∫ k, f k ∂(uniformIcc a b) = (∑ k ∈ Icc a b, f k) / count a b := by
  unfold uniformIcc Measure.uniformOfFinset
  rw [integral_finsetSum_measure (fun k hk => (integrable_dirac (by simp)).smul_measure
    (by have := Finset.mem_Icc.mp hk; simp; omega))]
  simp only [integral_smul_measure, integral_dirac, card_Icc, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul]
  rw [← Finset.mul_sum, inv_mul_eq_div]

/-- With `a ≤ b`, the number of values as a real is `b − a + 1`. -/
theorem count_cast (h : a ≤ b) : (count a b : ℝ) = b - a + 1 := by
  unfold count
  rw [show ((b + 1 - a).toNat : ℝ) = ((b + 1 - a).toNat : ℤ) by norm_cast,
    Int.toNat_of_nonneg (by omega)]
  push_cast; ring

theorem count_pos (h : a ≤ b) : 0 < count a b := by unfold count; omega

/-- The range `a, …, b` is `a + i` for `i < b − a + 1`. -/
theorem sum_Icc_eq (h : a ≤ b) (f : ℤ → ℝ) :
    ∑ k ∈ Icc a b, f k = ∑ i ∈ range (count a b), f (a + i) := by
  refine Finset.sum_nbij' (fun k => (k - a).toNat) (fun i => a + i) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [mem_Icc, mem_range, count] at hk ⊢; omega
  · intro i hi; simp only [mem_Icc, mem_range, count] at hi ⊢; omega
  · intro k hk; simp only [mem_Icc] at hk; show a + ((k - a).toNat : ℤ) = k; omega
  · intro i _; show (a + (i : ℤ) - a).toNat = i; omega
  · intro k hk; simp only [mem_Icc] at hk; congr 1; omega

/-! ### Power sums about a centre -/

theorem sum_range_sub (n : ℕ) (c : ℝ) :
    ∑ i ∈ range n, ((i : ℝ) - c) = n * (n - 1) / 2 - c * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

theorem sum_range_sub_sq (n : ℕ) (c : ℝ) :
    ∑ i ∈ range n, ((i : ℝ) - c) ^ 2
      = (n - 1) * n * (2 * n - 1) / 6 - c * n * (n - 1) + c ^ 2 * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

theorem sum_range_sub_cube (n : ℕ) (c : ℝ) :
    ∑ i ∈ range n, ((i : ℝ) - c) ^ 3
      = (n * (n - 1) / 2) ^ 2 - c * (n - 1) * n * (2 * n - 1) / 2
        + 3 * c ^ 2 * n * (n - 1) / 2 - c ^ 3 * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

theorem sum_range_sub_pow_four (n : ℕ) (c : ℝ) :
    ∑ i ∈ range n, ((i : ℝ) - c) ^ 4
      = (n - 1) * n * (2 * n - 1) * (3 * n ^ 2 - 3 * n - 1) / 30
        - 4 * c * (n * (n - 1) / 2) ^ 2 + c ^ 2 * (n - 1) * n * (2 * n - 1)
        - 2 * c ^ 3 * n * (n - 1) + c ^ 4 * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-! ### Mean and central moments -/

/-- **The mean** is `(a + b)/2`. -/
theorem mean_eq (h : a ≤ b) : ∫ k, intVal k ∂(uniformIcc a b) = (a + b) / 2 := by
  have hn := count_pos h
  have hc := count_cast h
  rw [integral_eq, sum_Icc_eq h]
  simp only [intVal]
  push_cast
  rw [show ∑ i ∈ range (count a b), ((a : ℝ) + i)
      = ∑ i ∈ range (count a b), ((i : ℝ) - (-a)) by simp only [sub_neg_eq_add, add_comm],
    sum_range_sub]
  have : (count a b : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  rw [hc]
  ring

/-- The `p`-th central moment is the `p`-th power sum of `i − (n − 1)/2` over `i < n`, divided by
`n`. -/
theorem centralMoment_eq (h : a ≤ b) (p : ℕ) :
    centralMoment intVal p (uniformIcc a b)
      = (∑ i ∈ range (count a b), ((i : ℝ) - (count a b - 1) / 2) ^ p) / count a b := by
  have hc := count_cast h
  unfold centralMoment
  rw [show (intVal - fun _ => ∫ k, intVal k ∂(uniformIcc a b)) ^ p
      = fun k => (intVal k - (a + b) / 2) ^ p by
    funext k; simp [mean_eq h]]
  rw [integral_eq, sum_Icc_eq h]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [intVal]
  push_cast
  rw [hc]
  ring_nf

theorem aemeasurable_intVal (μ : Measure ℤ) : AEMeasurable intVal μ :=
  (measurable_of_countable _).aemeasurable

/-- **The variance** is `(n² − 1)/12`. -/
theorem variance_eq (h : a ≤ b) :
    variance intVal (uniformIcc a b) = ((count a b : ℝ) ^ 2 - 1) / 12 := by
  have hn : (count a b : ℝ) ≠ 0 := by exact_mod_cast (count_pos h).ne'
  rw [← centralMoment_two_eq_variance (aemeasurable_intVal _), centralMoment_eq h,
    sum_range_sub_sq]
  field_simp
  ring

/-- **The standard deviation** is `√((n² − 1)/12)`. -/
theorem stdDev_eq (h : a ≤ b) :
    stdDev intVal (uniformIcc a b) = Real.sqrt (((count a b : ℝ) ^ 2 - 1) / 12) := by
  rw [stdDev, variance_eq h]

/-- The third central moment vanishes. -/
theorem centralMoment_three_eq (h : a ≤ b) : centralMoment intVal 3 (uniformIcc a b) = 0 := by
  rw [centralMoment_eq h, sum_range_sub_cube]
  ring

/-- The fourth central moment is `(n² − 1)(3n² − 7)/240`. -/
theorem centralMoment_four_eq (h : a ≤ b) :
    centralMoment intVal 4 (uniformIcc a b)
      = ((count a b : ℝ) ^ 2 - 1) * (3 * (count a b : ℝ) ^ 2 - 7) / 240 := by
  have hn : (count a b : ℝ) ≠ 0 := by exact_mod_cast (count_pos h).ne'
  rw [centralMoment_eq h, sum_range_sub_pow_four]
  field_simp
  ring

/-- **The skewness** is `0`. -/
theorem skewness_eq (h : a ≤ b) : skewness intVal (uniformIcc a b) = 0 := by
  rw [skewness, centralMoment_three_eq h, zero_div]

/-- **The excess kurtosis** is `−6(n² + 1)/(5(n² − 1))` when there are at least two values. -/
theorem excessKurtosis_eq (h : a < b) :
    excessKurtosis intVal (uniformIcc a b)
      = -6 * ((count a b : ℝ) ^ 2 + 1) / (5 * ((count a b : ℝ) ^ 2 - 1)) := by
  have hc := count_cast h.le
  have hn2 : (2 : ℝ) ≤ count a b := by
    rw [hc]; have : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
    linarith
  have hv : 0 < ((count a b : ℝ) ^ 2 - 1) / 12 := by nlinarith
  have hσ : stdDev intVal (uniformIcc a b) ^ 4 = (((count a b : ℝ) ^ 2 - 1) / 12) ^ 2 := by
    rw [stdDev_eq h.le, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hv.le]
  have hne : (count a b : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  rw [excessKurtosis, centralMoment_four_eq h.le, hσ]
  field_simp
  ring

/-! ### Point probabilities and modes -/

/-- **Each value has probability `1/n`**, every other integer `0`. -/
theorem measure_singleton (k : ℤ) :
    uniformIcc a b {k} = if a ≤ k ∧ k ≤ b then ((count a b : ℝ≥0∞))⁻¹ else 0 := by
  rw [uniformIcc, Measure.uniformOfFinset_apply_singleton, card_Icc]
  simp only [mem_Icc]

/-- **The modes** are exactly the values `a, …, b`: all of them have the largest mass `1/n`. -/
theorem isMode_iff (h : a ≤ b) (k : ℤ) : IsMode (uniformIcc a b) k ↔ a ≤ k ∧ k ≤ b := by
  have hn : (count a b : ℝ≥0∞)⁻¹ ≠ 0 := by simp
  constructor
  · intro hk
    by_contra hout
    have := hk a
    rw [measure_singleton, measure_singleton, ite_eq_left ⟨le_refl a, h⟩, ite_eq_right hout] at this
    exact hn (le_zero_iff.mp this)
  · intro hk y
    rw [measure_singleton, measure_singleton, ite_eq_left hk]
    split_ifs <;> simp

/-! ### Medians -/

theorem two_inv_le_div_iff {c N : ℕ} (hN : 0 < N) :
    (2⁻¹ : ℝ≥0∞) ≤ (c : ℝ≥0∞) / N ↔ N ≤ 2 * c := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hN.ne')) (Or.inl (by simp)),
    ENNReal.inv_mul_le_iff (by norm_num) (by norm_num)]
  norm_cast

theorem measure_le (m : ℝ) :
    uniformIcc a b {k | intVal k ≤ m}
      = ((min b ⌊m⌋ + 1 - a).toNat : ℝ≥0∞) / count a b := by
  classical
  rw [uniformIcc, Measure.uniformOfFinset_apply, card_Icc]
  congr 2
  rw [show ({x ∈ Icc a b | x ∈ {k | intVal k ≤ m}} : Finset ℤ) = Icc a (min b ⌊m⌋) by
    ext k; rw [Finset.mem_filter]; simp only [mem_Icc, Set.mem_ofPred_eq, intVal, le_min_iff,
      Int.le_floor]
    tauto]
  rw [Int.card_Icc]

theorem measure_ge (m : ℝ) :
    uniformIcc a b {k | m ≤ intVal k}
      = ((b + 1 - max a ⌈m⌉).toNat : ℝ≥0∞) / count a b := by
  classical
  rw [uniformIcc, Measure.uniformOfFinset_apply, card_Icc]
  congr 2
  rw [show ({x ∈ Icc a b | x ∈ {k | m ≤ intVal k}} : Finset ℤ) = Icc (max a ⌈m⌉) b by
    ext k; rw [Finset.mem_filter]; simp only [mem_Icc, Set.mem_ofPred_eq, intVal, max_le_iff,
      Int.ceil_le]
    tauto]
  rw [Int.card_Icc]

/-- **The medians** are exactly the reals in `[a + ⌊(n − 1)/2⌋, a + ⌊n/2⌋]`: a single point for
odd `n`, the middle unit interval for even `n`. -/
theorem isMedian_iff (h : a ≤ b) (m : ℝ) :
    IsMedian intVal (uniformIcc a b) m ↔
      ((a + ((count a b - 1) / 2 : ℕ) : ℤ) : ℝ) ≤ m ∧ m ≤ ((a + (count a b / 2 : ℕ) : ℤ) : ℝ) := by
  have hn := count_pos h
  rw [IsMedian, measure_le, measure_ge, two_inv_le_div_iff hn, two_inv_le_div_iff hn,
    ← Int.le_floor, ← Int.ceil_le]
  unfold count at *
  omega

/-- `(a + b)/2` is always a median. -/
theorem isMedian_mid (h : a ≤ b) : IsMedian intVal (uniformIcc a b) ((a + b) / 2) := by
  rw [isMedian_iff h]
  have hc := count_cast h
  have e1 : (((count a b - 1) / 2 : ℕ) : ℝ) ≤ ((count a b : ℝ) - 1) / 2 := by
    have := Nat.div_mul_le_self (count a b - 1) 2
    have h1 : ((count a b - 1 : ℕ) : ℝ) = (count a b : ℝ) - 1 := by
      have := count_pos h; push_cast [Nat.cast_sub (by omega : 1 ≤ count a b)]; ring
    rw [← h1, le_div_iff₀ (by norm_num)]; exact_mod_cast this
  have e2 : ((count a b : ℝ) - 1) / 2 ≤ ((count a b / 2 : ℕ) : ℝ) := by
    have h2 : count a b ≤ count a b / 2 * 2 + 1 := by omega
    rw [div_le_iff₀ (by norm_num)]
    have : (count a b : ℝ) ≤ ((count a b / 2 : ℕ) : ℝ) * 2 + 1 := by exact_mod_cast h2
    linarith
  rw [hc] at e1 e2
  simp only [Int.cast_add, Int.cast_natCast]
  constructor <;> linarith

end UniformIcc

end Azurite.Probability
