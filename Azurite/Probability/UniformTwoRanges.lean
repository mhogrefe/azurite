/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.UniformInt

@[expose] public section

/-!
# The uniform distribution on two disjoint integer ranges

`uniformTwoRanges a b c d` is the uniform probability measure on `[a, b] ∪ [c, d]`, for integers
`a ≤ b < c ≤ d`. Write `n₁ = b − a + 1` and `n₂ = d − c + 1` for the sizes of the two ranges,
`N = n₁ + n₂`, `w₁ = n₁/N` and `w₂ = n₂/N` for their weights, `Δ = (c + d)/2 − (a + b)/2` for the
distance between their midpoints, and `V(n) = (n² − 1)/12`, `K(n) = (n² − 1)(3n² − 7)/240` for the
variance and the fourth central moment of a single range of `n` values (`UniformIcc`). The
distribution is the mixture of the two single-range distributions with weights `w₁`, `w₂`, so
with `X` the identity (as a real):

* each of the `N` values has probability `1/N`, every other integer `0` (`measure_singleton`);
* the modes are exactly the values (`isMode_iff`);
* with `x₀ < x₁ < ⋯ < x_{N−1}` the values in order (`orderStat`), the medians are exactly the
  reals in `[x_{⌊(N−1)/2⌋}, x_{⌊N/2⌋}]` (`isMedian_iff`); when `n₁ = n₂` this is the gap `[b, c]`;
* the mean is `w₁ (a + b)/2 + w₂ (c + d)/2` (`mean_eq`);
* the variance is `w₁ V(n₁) + w₂ V(n₂) + w₁ w₂ Δ²` (`variance_eq`), and the standard deviation
  its square root (`stdDev_eq`);
* the third central moment is `w₁ w₂ Δ (3 (V(n₂) − V(n₁)) + (w₁ − w₂) Δ²)`
  (`centralMoment_three_eq`), which gives the skewness (`skewness_eq`);
* the fourth central moment is
  `w₁ K(n₁) + w₂ K(n₂) + 6 w₁ w₂ Δ² (w₂ V(n₁) + w₁ V(n₂)) + w₁ w₂ (1 − 3 w₁ w₂) Δ⁴`
  (`centralMoment_four_eq`), which gives the excess kurtosis (`excessKurtosis_eq`).

In terms of the gap `h = c − b − 1` (the number of integers skipped) and the span
`L = d − a + 1 = N + h`, each moment is that of a single range of `N` values plus a correction with
the factor `E = n₁ n₂ h L / N²`, which vanishes when the ranges touch:

* the mean is `(a + d)/2 − h (n₁ − n₂)/(2N)` (`mean_eq_span`);
* the variance is `(N² − 1)/12 + E` (`variance_eq_span`);
* the third central moment is `n₁ n₂ h L (n₁ − n₂)(c + d − a − b)/(2N³)`
  (`centralMoment_three_eq_span`), so the skewness vanishes exactly when `n₁ = n₂` or `c = b + 1`
  (`skewness_eq_zero_iff`) and is positive exactly when `n₂ < n₁` and `b + 1 < c`
  (`skewness_pos_iff`);
* the fourth central moment is
  `(N² − 1)(3N² − 7)/240 + (E/2)(2 h L (n₁² − n₁ n₂ + n₂²)/N² + n₁² + n₂² − 1)`
  (`centralMoment_four_eq_span`).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Azurite.Probability

/-- The uniform distribution on `[a, b] ∪ [c, d]`. -/
noncomputable def uniformTwoRanges (a b c d : ℤ) : Measure ℤ :=
  Measure.uniformOfFinset (Icc a b ∪ Icc c d)

/-- Integrals against a uniform distribution on a finite set of integers are averages. -/
theorem integral_uniformOfFinset (s : Finset ℤ) (f : ℤ → ℝ) :
    ∫ k, f k ∂(Measure.uniformOfFinset s) = (∑ k ∈ s, f k) / #s := by
  unfold Measure.uniformOfFinset
  rw [integral_finsetSum_measure (fun k hk => (integrable_dirac (by simp)).smul_measure
    (ENNReal.inv_ne_top.mpr (by exact_mod_cast (Finset.card_pos.mpr ⟨k, hk⟩).ne')))]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul]
  rw [← Finset.mul_sum, inv_mul_eq_div]

namespace UniformTwoRanges

open UniformIcc

variable {a b c d : ℤ}

/-- The number of values, `n₁ + n₂`. -/
def total (a b c d : ℤ) : ℕ := count a b + count c d

/-- The weight `n₁/N` of the first range. -/
noncomputable def w₁ (a b c d : ℤ) : ℝ := count a b / total a b c d

/-- The weight `n₂/N` of the second range. -/
noncomputable def w₂ (a b c d : ℤ) : ℝ := count c d / total a b c d

/-- The distance `(c + d)/2 − (a + b)/2` between the midpoints of the ranges. -/
noncomputable def gap (a b c d : ℤ) : ℝ := ((c : ℝ) + d) / 2 - ((a : ℝ) + b) / 2

/-- The variance `(n² − 1)/12` of the uniform distribution on `n` consecutive integers. -/
noncomputable def rangeVar (n : ℕ) : ℝ := ((n : ℝ) ^ 2 - 1) / 12

/-- The fourth central moment `(n² − 1)(3n² − 7)/240` of the uniform distribution on `n`
consecutive integers. -/
noncomputable def rangeM4 (n : ℕ) : ℝ := ((n : ℝ) ^ 2 - 1) * (3 * (n : ℝ) ^ 2 - 7) / 240

/-- The `j`-th smallest value (from `0`): `a + j` in the first range, then `c, c + 1, …`. -/
def orderStat (a b c : ℤ) (j : ℕ) : ℤ :=
  if j < count a b then a + j else c + (j - count a b : ℕ)

theorem disjoint (h : b < c) : Disjoint (Icc a b) (Icc c d) :=
  Finset.disjoint_left.mpr fun x hx hy => by simp only [mem_Icc] at hx hy; omega

theorem card_eq (h : b < c) : #(Icc a b ∪ Icc c d) = total a b c d := by
  rw [card_union_of_disjoint (disjoint h), card_Icc, card_Icc, total]

theorem total_pos (hab : a ≤ b) : 0 < total a b c d := by
  have := count_pos hab; unfold total; omega

/-- Integrals are averages over the two ranges. -/
theorem integral_eq (h : b < c) (f : ℤ → ℝ) :
    ∫ k, f k ∂(uniformTwoRanges a b c d)
      = (∑ k ∈ Icc a b, f k + ∑ k ∈ Icc c d, f k) / total a b c d := by
  rw [uniformTwoRanges, integral_uniformOfFinset, sum_union (disjoint h), card_eq h]

/-! ### Point probabilities and modes -/

/-- **Each value has probability `1/N`**, every other integer `0`. -/
theorem measure_singleton (h : b < c) (k : ℤ) :
    uniformTwoRanges a b c d {k}
      = if (a ≤ k ∧ k ≤ b) ∨ (c ≤ k ∧ k ≤ d) then ((total a b c d : ℝ≥0∞))⁻¹ else 0 := by
  rw [uniformTwoRanges, Measure.uniformOfFinset_apply_singleton, card_eq h]
  simp only [mem_union, mem_Icc]

/-- **The modes** are exactly the values in `[a, b] ∪ [c, d]`. -/
theorem isMode_iff (hab : a ≤ b) (h : b < c) (k : ℤ) :
    IsMode (uniformTwoRanges a b c d) k ↔ (a ≤ k ∧ k ≤ b) ∨ (c ≤ k ∧ k ≤ d) := by
  have hn : (total a b c d : ℝ≥0∞)⁻¹ ≠ 0 := by simp
  constructor
  · intro hk
    by_contra hout
    have := hk a
    rw [measure_singleton h, measure_singleton h, ite_eq_left (Or.inl ⟨le_refl a, hab⟩),
      ite_eq_right hout] at this
    exact hn (nonpos_iff_eq_zero.mp this)
  · intro hk y
    rw [measure_singleton h, measure_singleton h, ite_eq_left hk]
    split_ifs <;> simp

/-! ### Mean and central moments -/

/-- A sum of powers of `k − μ` over `[a, b]` as a power sum of `i − (μ − a)` over `i < n₁`. -/
theorem sum_Icc_sub_pow (hab : a ≤ b) (μ : ℝ) (p : ℕ) :
    ∑ k ∈ Icc a b, ((k : ℝ) - μ) ^ p = ∑ i ∈ range (count a b), ((i : ℝ) - (μ - a)) ^ p := by
  rw [sum_Icc_eq hab (fun k => ((k : ℝ) - μ) ^ p)]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast; ring_nf

/-- **The mean** is `w₁ (a + b)/2 + w₂ (c + d)/2`. -/
theorem mean_eq (hab : a ≤ b) (h : b < c) (hcd : c ≤ d) :
    ∫ k, intVal k ∂(uniformTwoRanges a b c d)
      = w₁ a b c d * ((a + b) / 2) + w₂ a b c d * ((c + d) / 2) := by
  have h1 := count_cast hab
  have h2 := count_cast hcd
  have hN : (total a b c d : ℝ) ≠ 0 := by exact_mod_cast (total_pos (d := d) (c := c) hab).ne'
  have hT : (total a b c d : ℝ) = count a b + count c d := by unfold total; push_cast; ring
  have s1 := sum_Icc_sub_pow hab 0 1
  have s2 := sum_Icc_sub_pow hcd 0 1
  simp only [sub_zero, pow_one, zero_sub] at s1 s2
  rw [integral_eq h]
  simp only [intVal]
  rw [s1, s2, sum_range_sub, sum_range_sub, w₁, w₂]
  rw [hT] at hN ⊢
  field_simp
  have hb : (b : ℝ) = a + count a b - 1 := by rw [h1]; ring
  have hd : (d : ℝ) = c + count c d - 1 := by rw [h2]; ring
  rw [hb, hd]
  ring

/-- The `p`-th central moment, as power sums over the two ranges. -/
theorem centralMoment_eq (hab : a ≤ b) (h : b < c) (hcd : c ≤ d) (p : ℕ) :
    centralMoment intVal p (uniformTwoRanges a b c d)
      = (∑ i ∈ range (count a b), ((i : ℝ) - (w₁ a b c d * ((a + b) / 2)
            + w₂ a b c d * ((c + d) / 2) - a)) ^ p
          + ∑ i ∈ range (count c d), ((i : ℝ) - (w₁ a b c d * ((a + b) / 2)
            + w₂ a b c d * ((c + d) / 2) - c)) ^ p) / total a b c d := by
  unfold centralMoment
  rw [show (intVal - fun _ => ∫ k, intVal k ∂(uniformTwoRanges a b c d)) ^ p
      = fun k : ℤ => ((k : ℝ) - (w₁ a b c d * ((a + b) / 2) + w₂ a b c d * ((c + d) / 2))) ^ p by
    funext k; rw [Pi.pow_apply, Pi.sub_apply, mean_eq hab h hcd]; rfl]
  rw [integral_eq h, sum_Icc_sub_pow hab, sum_Icc_sub_pow hcd]

theorem aemeasurable_intVal' (μ : Measure ℤ) : AEMeasurable intVal μ :=
  (measurable_of_countable _).aemeasurable

/-- Common setup for the moment computations: the sizes, total and the ends `b`, `d` in terms
of `a`, `c` and the sizes. -/
theorem facts (hab : a ≤ b) (hcd : c ≤ d) :
    (total a b c d : ℝ) = count a b + count c d ∧ (total a b c d : ℝ) ≠ 0 ∧
      (b : ℝ) = a + count a b - 1 ∧ (d : ℝ) = c + count c d - 1 := by
  have h1 := count_cast hab
  have h2 := count_cast hcd
  refine ⟨by unfold total; push_cast; ring,
    by exact_mod_cast (total_pos (d := d) (c := c) hab).ne', by rw [h1]; ring, by rw [h2]; ring⟩

/-- **The variance** is `w₁ V(n₁) + w₂ V(n₂) + w₁ w₂ Δ²`. -/
theorem variance_eq (hab : a ≤ b) (h : b < c) (hcd : c ≤ d) :
    variance intVal (uniformTwoRanges a b c d)
      = w₁ a b c d * rangeVar (count a b) + w₂ a b c d * rangeVar (count c d)
        + w₁ a b c d * w₂ a b c d * gap a b c d ^ 2 := by
  obtain ⟨hT, hN, hb, hd⟩ := facts hab hcd
  rw [← centralMoment_two_eq_variance (aemeasurable_intVal' _), centralMoment_eq hab h hcd,
    sum_range_sub_sq, sum_range_sub_sq]
  simp only [w₁, w₂, gap, rangeVar]
  rw [hb, hd, hT] at *
  field_simp
  ring

/-- **The standard deviation** is `√(w₁ V(n₁) + w₂ V(n₂) + w₁ w₂ Δ²)`. -/
theorem stdDev_eq (hab : a ≤ b) (h : b < c) (hcd : c ≤ d) :
    stdDev intVal (uniformTwoRanges a b c d)
      = Real.sqrt (w₁ a b c d * rangeVar (count a b) + w₂ a b c d * rangeVar (count c d)
        + w₁ a b c d * w₂ a b c d * gap a b c d ^ 2) := by
  rw [stdDev, variance_eq hab h hcd]

/-- The third central moment is `w₁ w₂ Δ (3 (V(n₂) − V(n₁)) + (w₁ − w₂) Δ²)`. -/
theorem centralMoment_three_eq (hab : a ≤ b) (h : b < c) (hcd : c ≤ d) :
    centralMoment intVal 3 (uniformTwoRanges a b c d)
      = w₁ a b c d * w₂ a b c d * gap a b c d
        * (3 * (rangeVar (count c d) - rangeVar (count a b))
          + (w₁ a b c d - w₂ a b c d) * gap a b c d ^ 2) := by
  obtain ⟨hT, hN, hb, hd⟩ := facts hab hcd
  rw [centralMoment_eq hab h hcd, sum_range_sub_cube, sum_range_sub_cube]
  simp only [w₁, w₂, gap, rangeVar]
  rw [hb, hd, hT] at *
  field_simp
  ring

/-- The fourth central moment is
`w₁ K(n₁) + w₂ K(n₂) + 6 w₁ w₂ Δ² (w₂ V(n₁) + w₁ V(n₂)) + w₁ w₂ (1 − 3 w₁ w₂) Δ⁴`. -/
theorem centralMoment_four_eq (hab : a ≤ b) (h : b < c) (hcd : c ≤ d) :
    centralMoment intVal 4 (uniformTwoRanges a b c d)
      = w₁ a b c d * rangeM4 (count a b) + w₂ a b c d * rangeM4 (count c d)
        + 6 * w₁ a b c d * w₂ a b c d * gap a b c d ^ 2
          * (w₂ a b c d * rangeVar (count a b) + w₁ a b c d * rangeVar (count c d))
        + w₁ a b c d * w₂ a b c d * (1 - 3 * w₁ a b c d * w₂ a b c d) * gap a b c d ^ 4 := by
  obtain ⟨hT, hN, hb, hd⟩ := facts hab hcd
  rw [centralMoment_eq hab h hcd, sum_range_sub_pow_four, sum_range_sub_pow_four]
  simp only [w₁, w₂, gap, rangeVar, rangeM4]
  rw [hb, hd, hT] at *
  field_simp
  ring

/-- **The skewness** is `w₁ w₂ Δ (3 (V(n₂) − V(n₁)) + (w₁ − w₂) Δ²) / σ³`, with `σ` the standard
deviation (`stdDev_eq`). -/
theorem skewness_eq (hab : a ≤ b) (h : b < c) (hcd : c ≤ d) :
    skewness intVal (uniformTwoRanges a b c d)
      = w₁ a b c d * w₂ a b c d * gap a b c d
          * (3 * (rangeVar (count c d) - rangeVar (count a b))
            + (w₁ a b c d - w₂ a b c d) * gap a b c d ^ 2)
        / Real.sqrt (w₁ a b c d * rangeVar (count a b) + w₂ a b c d * rangeVar (count c d)
            + w₁ a b c d * w₂ a b c d * gap a b c d ^ 2) ^ 3 := by
  rw [skewness, centralMoment_three_eq hab h hcd, stdDev_eq hab h hcd]

/-- **The excess kurtosis** is `M₄ / σ⁴ − 3`, with `M₄` the fourth central moment
(`centralMoment_four_eq`) and `σ²` the variance (`variance_eq`). -/
theorem excessKurtosis_eq (hab : a ≤ b) (h : b < c) (hcd : c ≤ d) :
    excessKurtosis intVal (uniformTwoRanges a b c d)
      = (w₁ a b c d * rangeM4 (count a b) + w₂ a b c d * rangeM4 (count c d)
          + 6 * w₁ a b c d * w₂ a b c d * gap a b c d ^ 2
            * (w₂ a b c d * rangeVar (count a b) + w₁ a b c d * rangeVar (count c d))
          + w₁ a b c d * w₂ a b c d * (1 - 3 * w₁ a b c d * w₂ a b c d) * gap a b c d ^ 4)
        / (w₁ a b c d * rangeVar (count a b) + w₂ a b c d * rangeVar (count c d)
            + w₁ a b c d * w₂ a b c d * gap a b c d ^ 2) ^ 2 - 3 := by
  have hv : 0 ≤ variance intVal (uniformTwoRanges a b c d) := variance_nonneg _ _
  have hσ : stdDev intVal (uniformTwoRanges a b c d) ^ 4
      = variance intVal (uniformTwoRanges a b c d) ^ 2 := by
    rw [stdDev, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hv]
  rw [excessKurtosis, centralMoment_four_eq hab h hcd, hσ, variance_eq hab h hcd]

/-! ### The moments in terms of the gap and the span

With `h = c − b − 1` the number of integers skipped between the ranges and `L = d − a + 1` the
length of the whole span (`L = N + h`), each moment is that of a single range of `N` values plus
a correction with the factor `E = n₁ n₂ h L / N²`, which vanishes when the ranges touch. -/

/-- **The mean** is `(a + d)/2 − h (n₁ − n₂)/(2N)`. -/
theorem mean_eq_span (hab : a ≤ b) (h : b < c) (hcd : c ≤ d) :
    ∫ k, intVal k ∂(uniformTwoRanges a b c d)
      = ((a : ℝ) + d) / 2
        - ((c : ℝ) - b - 1) * ((count a b : ℝ) - count c d) / (2 * total a b c d) := by
  obtain ⟨hT, hN, hb, hd⟩ := facts hab hcd
  rw [mean_eq hab h hcd]
  simp only [w₁, w₂]
  rw [hb, hd, hT] at *
  field_simp
  ring

/-- **The variance** is `(N² − 1)/12 + E` with `E = n₁ n₂ h L / N²`. -/
theorem variance_eq_span (hab : a ≤ b) (h : b < c) (hcd : c ≤ d) :
    variance intVal (uniformTwoRanges a b c d)
      = ((total a b c d : ℝ) ^ 2 - 1) / 12
        + (count a b : ℝ) * count c d * ((c : ℝ) - b - 1) * ((d : ℝ) - a + 1)
          / (total a b c d : ℝ) ^ 2 := by
  obtain ⟨hT, hN, hb, hd⟩ := facts hab hcd
  rw [variance_eq hab h hcd]
  simp only [w₁, w₂, gap, rangeVar]
  rw [hb, hd, hT] at *
  field_simp
  ring

/-- The third central moment is `n₁ n₂ h L (n₁ − n₂)(c + d − a − b)/(2N³)`. -/
theorem centralMoment_three_eq_span (hab : a ≤ b) (h : b < c) (hcd : c ≤ d) :
    centralMoment intVal 3 (uniformTwoRanges a b c d)
      = (count a b : ℝ) * count c d * ((c : ℝ) - b - 1) * ((d : ℝ) - a + 1)
          * ((count a b : ℝ) - count c d) * ((c : ℝ) + d - a - b)
        / (2 * (total a b c d : ℝ) ^ 3) := by
  obtain ⟨hT, hN, hb, hd⟩ := facts hab hcd
  rw [centralMoment_three_eq hab h hcd]
  simp only [w₁, w₂, gap, rangeVar]
  rw [hb, hd, hT] at *
  field_simp
  ring

/-- The fourth central moment is
`(N² − 1)(3N² − 7)/240 + (E/2)(2 h L (n₁² − n₁ n₂ + n₂²)/N² + n₁² + n₂² − 1)`. -/
theorem centralMoment_four_eq_span (hab : a ≤ b) (h : b < c) (hcd : c ≤ d) :
    centralMoment intVal 4 (uniformTwoRanges a b c d)
      = ((total a b c d : ℝ) ^ 2 - 1) * (3 * (total a b c d : ℝ) ^ 2 - 7) / 240
        + (count a b : ℝ) * count c d * ((c : ℝ) - b - 1) * ((d : ℝ) - a + 1)
            / (total a b c d : ℝ) ^ 2 / 2
          * (2 * ((c : ℝ) - b - 1) * ((d : ℝ) - a + 1)
                * ((count a b : ℝ) ^ 2 - count a b * count c d + (count c d : ℝ) ^ 2)
                / (total a b c d : ℝ) ^ 2
              + (count a b : ℝ) ^ 2 + (count c d : ℝ) ^ 2 - 1) := by
  obtain ⟨hT, hN, hb, hd⟩ := facts hab hcd
  rw [centralMoment_four_eq hab h hcd]
  simp only [w₁, w₂, gap, rangeVar, rangeM4]
  rw [hb, hd, hT] at *
  field_simp
  ring

/-- The variance is positive (there are at least two values). -/
theorem variance_pos (hab : a ≤ b) (h : b < c) (hcd : c ≤ d) :
    0 < variance intVal (uniformTwoRanges a b c d) := by
  rw [variance_eq_span hab h hcd]
  have hN : (2 : ℝ) ≤ total a b c d := by
    have := count_pos hab; have := count_pos hcd
    exact_mod_cast (by unfold total; omega : 2 ≤ total a b c d)
  have h1 : (0 : ℝ) ≤ count a b := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ count c d := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ (c : ℝ) - b - 1 := by
    have : (b : ℝ) + 1 ≤ c := by exact_mod_cast h
    linarith
  have h4 : (0 : ℝ) ≤ (d : ℝ) - a + 1 := by
    have : (a : ℝ) ≤ d := by exact_mod_cast hab.trans (h.le.trans hcd)
    linarith
  have : 0 ≤ (count a b : ℝ) * count c d * ((c : ℝ) - b - 1) * ((d : ℝ) - a + 1)
      / (total a b c d : ℝ) ^ 2 := by positivity
  nlinarith

/-- **The skewness vanishes** exactly when the ranges have the same size or touch (`c = b + 1`,
when the distribution is uniform on the single range `[a, d]`); its sign is that of `n₁ − n₂`. -/
theorem skewness_eq_zero_iff (hab : a ≤ b) (h : b < c) (hcd : c ≤ d) :
    skewness intVal (uniformTwoRanges a b c d) = 0 ↔ count a b = count c d ∨ c = b + 1 := by
  have hσ : 0 < stdDev intVal (uniformTwoRanges a b c d) :=
    Real.sqrt_pos.mpr (variance_pos hab h hcd)
  obtain ⟨hT, hN, -, -⟩ := facts hab hcd
  have h1 : (0 : ℝ) < count a b := by exact_mod_cast count_pos hab
  have h2 : (0 : ℝ) < count c d := by exact_mod_cast count_pos hcd
  have hL : (0 : ℝ) < (d : ℝ) - a + 1 := by
    have : (a : ℝ) ≤ d := by exact_mod_cast hab.trans (h.le.trans hcd)
    linarith
  have hM : (0 : ℝ) < (c : ℝ) + d - a - b := by
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    have : (b : ℝ) < c := by exact_mod_cast h
    have : (c : ℝ) ≤ d := by exact_mod_cast hcd
    linarith
  rw [skewness, div_eq_zero_iff, or_iff_left (pow_ne_zero 3 hσ.ne'),
    centralMoment_three_eq_span hab h hcd, div_eq_zero_iff,
    or_iff_left (by positivity : (2 * (total a b c d : ℝ) ^ 3) ≠ 0)]
  simp only [mul_eq_zero, h1.ne', h2.ne', hL.ne', hM.ne', false_or, or_false, sub_eq_zero,
    Nat.cast_inj]
  have : (c : ℝ) - b = 1 ↔ c = b + 1 := by
    rw [sub_eq_iff_eq_add']; exact_mod_cast Iff.rfl
  rw [this, or_comm]

/-- **The sign of the skewness** is that of `n₁ − n₂`: positive (a longer right tail) exactly
when the left range is larger and the ranges do not touch. -/
theorem skewness_pos_iff (hab : a ≤ b) (h : b < c) (hcd : c ≤ d) :
    0 < skewness intVal (uniformTwoRanges a b c d) ↔ count c d < count a b ∧ b + 1 < c := by
  have hσ : 0 < stdDev intVal (uniformTwoRanges a b c d) :=
    Real.sqrt_pos.mpr (variance_pos hab h hcd)
  obtain ⟨hT, hN, -, -⟩ := facts hab hcd
  have hT0 : (0 : ℝ) < total a b c d := by
    exact_mod_cast total_pos (c := c) (d := d) hab
  have h1 : (0 : ℝ) < count a b := by exact_mod_cast count_pos hab
  have h2 : (0 : ℝ) < count c d := by exact_mod_cast count_pos hcd
  have hL : (0 : ℝ) < (d : ℝ) - a + 1 := by
    have : (a : ℝ) ≤ d := by exact_mod_cast hab.trans (h.le.trans hcd)
    linarith
  have hM : (0 : ℝ) < (c : ℝ) + d - a - b := by
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    have : (b : ℝ) < c := by exact_mod_cast h
    have : (c : ℝ) ≤ d := by exact_mod_cast hcd
    linarith
  have hg : (0 : ℝ) ≤ (c : ℝ) - b - 1 := by
    have : (b : ℝ) + 1 ≤ c := by exact_mod_cast h
    linarith
  rw [skewness, div_pos_iff_of_pos_right (pow_pos hσ 3), centralMoment_three_eq_span hab h hcd,
    div_pos_iff_of_pos_right (by positivity)]
  constructor
  · intro hp
    have hg' : (c : ℝ) - b - 1 ≠ 0 := by
      intro h0; rw [h0] at hp; simp at hp
    have hd' : (0 : ℝ) < (count a b : ℝ) - count c d := by
      by_contra hn; push Not at hn
      have : (count a b : ℝ) * count c d * ((c : ℝ) - b - 1) * ((d : ℝ) - a + 1)
          * ((count a b : ℝ) - count c d) * ((c : ℝ) + d - a - b) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn) hM.le
      linarith
    refine ⟨by exact_mod_cast sub_pos.mp hd', ?_⟩
    have : (b : ℝ) + 1 < c := by
      rcases lt_or_eq_of_le hg with hlt | heq
      · linarith
      · exact absurd heq.symm hg'
    exact_mod_cast this
  · rintro ⟨hlt, hbc⟩
    have hd' : (0 : ℝ) < (count a b : ℝ) - count c d := sub_pos.mpr (by exact_mod_cast hlt)
    have hg' : (0 : ℝ) < (c : ℝ) - b - 1 := by
      have : (b : ℝ) + 1 < c := by exact_mod_cast hbc
      linarith
    positivity

/-! ### Medians -/

theorem measure_le (h : b < c) (m : ℝ) :
    uniformTwoRanges a b c d {k | intVal k ≤ m}
      = (((min b ⌊m⌋ + 1 - a).toNat + (min d ⌊m⌋ + 1 - c).toNat : ℕ) : ℝ≥0∞)
        / total a b c d := by
  classical
  rw [uniformTwoRanges, Measure.uniformOfFinset_apply, card_eq h]
  congr 2
  rw [show ({x ∈ Icc a b ∪ Icc c d | x ∈ {k | intVal k ≤ m}} : Finset ℤ)
      = Icc a (min b ⌊m⌋) ∪ Icc c (min d ⌊m⌋) by
    ext k; rw [Finset.mem_filter]; simp only [mem_union, mem_Icc, Set.mem_ofPred_eq, intVal,
      le_min_iff, Int.le_floor]
    tauto]
  rw [card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx hy => by
    simp only [mem_Icc, le_min_iff] at hx hy; omega), Int.card_Icc, Int.card_Icc]

theorem measure_ge (h : b < c) (m : ℝ) :
    uniformTwoRanges a b c d {k | m ≤ intVal k}
      = (((b + 1 - max a ⌈m⌉).toNat + (d + 1 - max c ⌈m⌉).toNat : ℕ) : ℝ≥0∞)
        / total a b c d := by
  classical
  rw [uniformTwoRanges, Measure.uniformOfFinset_apply, card_eq h]
  congr 2
  rw [show ({x ∈ Icc a b ∪ Icc c d | x ∈ {k | m ≤ intVal k}} : Finset ℤ)
      = Icc (max a ⌈m⌉) b ∪ Icc (max c ⌈m⌉) d by
    ext k; rw [Finset.mem_filter]; simp only [mem_union, mem_Icc, Set.mem_ofPred_eq, intVal,
      max_le_iff, Int.ceil_le]
    tauto]
  rw [card_union_of_disjoint (Finset.disjoint_left.mpr fun x hx hy => by
    simp only [mem_Icc, max_le_iff] at hx hy; omega), Int.card_Icc, Int.card_Icc]

/-- **The medians** are exactly the reals in `[x_{⌊(N−1)/2⌋}, x_{⌊N/2⌋}]`, with `x_j` the `j`-th
smallest value (`orderStat`). -/
theorem isMedian_iff (hab : a ≤ b) (h : b < c) (hcd : c ≤ d) (m : ℝ) :
    IsMedian intVal (uniformTwoRanges a b c d) m ↔
      (orderStat a b c ((total a b c d - 1) / 2) : ℝ) ≤ m
        ∧ m ≤ (orderStat a b c (total a b c d / 2) : ℝ) := by
  have hn := total_pos (c := c) (d := d) hab
  rw [IsMedian, measure_le h, measure_ge h, two_inv_le_div_iff hn, two_inv_le_div_iff hn,
    ← Int.le_floor, ← Int.ceil_le]
  have := count_pos hab
  have := count_pos hcd
  unfold orderStat total count at *
  split_ifs <;> omega

/-- When the ranges have the same size, the medians are exactly the reals in the gap `[b, c]`. -/
theorem isMedian_iff_of_count_eq (hab : a ≤ b) (h : b < c) (hcd : c ≤ d)
    (he : count a b = count c d) (m : ℝ) :
    IsMedian intVal (uniformTwoRanges a b c d) m ↔ (b : ℝ) ≤ m ∧ m ≤ c := by
  rw [isMedian_iff hab h hcd]
  have e1 : orderStat a b c ((total a b c d - 1) / 2) = b := by
    have := count_pos hab
    unfold orderStat total count at *; split_ifs <;> omega
  have e2 : orderStat a b c (total a b c d / 2) = c := by
    have := count_pos hab
    unfold orderStat total count at *; split_ifs <;> omega
  rw [e1, e2]

end UniformTwoRanges

end Azurite.Probability
