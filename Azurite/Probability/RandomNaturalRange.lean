/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.GeometricUnsignedRange
public import Azurite.Probability.RandomNaturalRangeToInfinity

@[expose] public section

/-!
# Random naturals in a range

Malachite's `random_natural_inclusive_range(a, b, m)` and `random_natural_range(a, b, m)`
(`malachite-nz`). With `A` and `B` the bit lengths of `a ≤ b`, a bit length is drawn from the
truncated geometric distribution on `[A, B]` with parameter `m > A`
(`geometricUnsignedRange A (B + 1) m`), and then a natural is chosen uniformly among those in
`[a, b]` with that bit length. This is `randomNaturalInclusiveRange a b m`;
`randomNaturalRange a b m` is `randomNaturalInclusiveRange a (b − 1) m`.

Write `μ = m − A`, `ρ = μ/(1 + μ)`, `L = B + 1 − A` (`natRangeOrders`) and `Q = ρ^L`. The
naturals of `[a, b]` with bit length `A + j` form the block `[lo_j, hi_j]` (`natRangeBlock`),
where `lo_0 = a`, `lo_j = 2^(A+j−1)` for `j ≥ 1`, and `hi_j = min(b, 2^(A+j) − 1)`. The block
has probability `p_j = ρ^j/((1 + μ)(1 − Q))` (`natRangeBitsProb`).

* **Probabilities** (`real_singleton`): `P(n) = p_j/(hi_j + 1 − lo_j)` for `n` in block `j`.
* **A single bit length** (`eq_uniform`): if `A = B` the distribution is uniform on `[a, b]`.
* **The bit length** (`map_size`) has the distribution `geometricUnsignedRange A (B + 1) m`, so
  its mean is `A + μ − L Q/(1 − Q)` (`mean_bits`): `m` less `L Q/(1 − Q)`, not `m`.
* **The distribution function** is piecewise linear: `P(X < lo_j) = (1 − ρ^j)/(1 − Q)`
  (`real_lt_lo`, `natRangeBitsCdf`), linear inside each block (`real_lt_block`).
* **The mean** (`mean_eq_sum`): `∑_j p_j (lo_j + hi_j)/2`.
* **Medians** (`isMedian_iff`): if `F_j < 1/2 ≤ F_(j+1)`, with `F_j = (1 − ρ^j)/(1 − Q)`, the
  medians are the reals in `[lo_j + ⌈c⌉ − 1, lo_j + ⌊c⌋]`, with
  `c = (1/2 − F_j)(hi_j + 1 − lo_j)/p_j` (`natRangeMedianOffset`). Such a `j` exists
  (`exists_median_block`), and for `m > A` it is `⌈log(2/(1 + Q))/log(1 + 1/μ)⌉ − 1`
  (`natRangeMedianBits`, `isMedian_iff_of_lt`).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Azurite.Probability

open GeometricZero

/-- Uniform distributions on a finite set agree on sets with the same trace on it. -/
theorem uniformOfFinset_congr {S : Finset ℕ} {s t : Set ℕ} (h : ∀ n ∈ S, n ∈ s ↔ n ∈ t) :
    Measure.uniformOfFinset S s = Measure.uniformOfFinset S t := by
  rw [← lintegral_indicator_one MeasurableSet.of_discrete,
    ← lintegral_indicator_one MeasurableSet.of_discrete, lintegral_uniformOfFinset,
    lintegral_uniformOfFinset]
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  by_cases hs : n ∈ s
  · rw [Set.indicator_of_mem hs, Set.indicator_of_mem ((h n hn).mp hs)]
  · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (mt (h n hn).mpr hs)]

/-- The sum of the naturals in `[lo, hi]`. -/
theorem sum_Icc_cast {lo hi : ℕ} (h : lo ≤ hi) :
    ∑ n ∈ Finset.Icc lo hi, (n : ℝ) = ((hi : ℝ) + 1 - lo) * (lo + hi) / 2 := by
  induction hi, h using Nat.le_induction with
  | base => simp
  | succ hi h ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

/-- The number of bit lengths of the naturals in `[a, b]`: `L = B + 1 − A`. -/
def natRangeOrders (a b : ℕ) : ℕ := Nat.size b + 1 - Nat.size a

/-- The least natural of `[a, ∞)` with bit length `A + j`. -/
def natRangeLo (a : ℕ) : ℕ → ℕ
  | 0 => a
  | j + 1 => 2 ^ (Nat.size a + j)

/-- The greatest natural of `[0, b]` with bit length at most `A + j`. -/
def natRangeHi (a b j : ℕ) : ℕ := min b (2 ^ (Nat.size a + j) - 1)

/-- The naturals of `[a, b]` with bit length `A + j`. -/
def natRangeBlock (a b j : ℕ) : Finset ℕ := Finset.Icc (natRangeLo a j) (natRangeHi a b j)

/-- The probability `p_j = ρ^j/((1 + μ)(1 − Q))` of the bit length `A + j`. -/
noncomputable def natRangeBitsProb (a b : ℕ) (m : ℝ≥0) (j : ℕ) : ℝ :=
  truncProb (Nat.size a) (Nat.size b + 1) m j

/-- The probability `F_j = (1 − ρ^j)/(1 − Q)` of a bit length below `A + j`. -/
noncomputable def natRangeBitsCdf (a b : ℕ) (m : ℝ≥0) (j : ℕ) : ℝ :=
  (1 - ratio (rangeOffset (Nat.size a) m) ^ j) / (1 - wrapRatio (Nat.size a) (Nat.size b + 1) m)

/-- Malachite's `random_natural_inclusive_range(a, b, m)`, `a ≤ b`: the bit length has the
truncated geometric distribution on `[A, B]` with parameter `m`, and the natural is uniform
among those of `[a, b]` with that bit length. -/
noncomputable def randomNaturalInclusiveRange (a b : ℕ) (m : ℝ≥0) : Measure ℕ :=
  ∑ j ∈ range (natRangeOrders a b),
    ENNReal.ofReal (natRangeBitsProb a b m j) • Measure.uniformOfFinset (natRangeBlock a b j)

/-- Malachite's `random_natural_range(a, b, m)`, `a < b`: `random_natural_inclusive_range` on
`[a, b − 1]`. -/
noncomputable def randomNaturalRange (a b : ℕ) (m : ℝ≥0) : Measure ℕ :=
  randomNaturalInclusiveRange a (b - 1) m

theorem mem_natRangeBlock {a b j n : ℕ} :
    n ∈ natRangeBlock a b j ↔ (a ≤ n ∧ n ≤ b) ∧ Nat.size n = Nat.size a + j := by
  unfold natRangeBlock natRangeHi
  rw [Finset.mem_Icc, le_min_iff]
  have ha := Nat.lt_size_self a
  rcases j with _ | j
  · simp only [natRangeLo, Nat.add_zero]
    have hp : 0 < 2 ^ Nat.size a := Nat.two_pow_pos _
    constructor
    · rintro ⟨h1, h2, h3⟩
      have := Nat.size_le_size h1
      have := Nat.size_le.mpr (show n < 2 ^ Nat.size a by omega)
      exact ⟨⟨h1, h2⟩, by omega⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have := Nat.lt_size_self n
      rw [h3] at this
      exact ⟨h1, h2, by omega⟩
  · simp only [natRangeLo]
    have hp : 0 < 2 ^ (Nat.size a + (j + 1)) := Nat.two_pow_pos _
    have hmono : 2 ^ Nat.size a ≤ 2 ^ (Nat.size a + j) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    constructor
    · rintro ⟨h1, h2, h3⟩
      have := Nat.lt_size.mpr h1
      have := Nat.size_le.mpr (show n < 2 ^ (Nat.size a + (j + 1)) by omega)
      exact ⟨⟨by omega, h2⟩, by omega⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have := Nat.lt_size_self n
      rw [h3] at this
      exact ⟨Nat.lt_size.mp (by omega), h2, by omega⟩

theorem natRangeBlock_nonempty {a b j : ℕ} (h : a ≤ b) (hj : j < natRangeOrders a b) :
    (natRangeBlock a b j).Nonempty := by
  unfold natRangeOrders at hj
  rcases j with _ | j
  · exact ⟨a, mem_natRangeBlock.mpr ⟨⟨le_rfl, h⟩, rfl⟩⟩
  · refine ⟨2 ^ (Nat.size a + j), mem_natRangeBlock.mpr ⟨⟨?_, Nat.lt_size.mp (by omega)⟩, ?_⟩⟩
    · exact (Nat.lt_size_self a).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    · rw [Nat.size_pow]; omega

theorem card_natRangeBlock (a b j : ℕ) :
    #(natRangeBlock a b j) = natRangeHi a b j + 1 - natRangeLo a j := by
  rw [natRangeBlock, Nat.card_Icc]

theorem natRangeBitsProb_nonneg (a b : ℕ) (m : ℝ≥0) (j : ℕ) : 0 ≤ natRangeBitsProb a b m j :=
  GeometricUnsignedRange.truncProb_nonneg j

/-- The block probabilities add up to the distribution function of the bit length. -/
theorem sum_natRangeBitsProb {a b : ℕ} (h : a ≤ b) (m : ℝ≥0) (j : ℕ) :
    ∑ i ∈ range j, natRangeBitsProb a b m i = natRangeBitsCdf a b m j := by
  have h1 := one_add_pos (rangeOffset (Nat.size a) m)
  have hQ := GeometricUnsignedRange.wrapRatio_lt_one (m := m)
    (show Nat.size a < Nat.size b + 1 by have := Nat.size_le_size h; omega)
  have hρ := ratio_lt_one (rangeOffset (Nat.size a) m)
  have e : (1 + (rangeOffset (Nat.size a) m : ℝ)) * (1 - ratio (rangeOffset (Nat.size a) m))
      = 1 := by
    rw [GeometricUnsignedRange.one_sub_ratio]; field_simp
  have hne : ratio (rangeOffset (Nat.size a) m) - 1 ≠ 0 := by linarith
  have hQ' : 1 - wrapRatio (Nat.size a) (Nat.size b + 1) m ≠ 0 := by linarith
  simp only [natRangeBitsProb, natRangeBitsCdf, truncProb]
  rw [← Finset.sum_div, geom_sum_eq hρ.ne, div_div, div_eq_div_iff (by positivity) hQ']
  linear_combination (1 - ratio (rangeOffset (Nat.size a) m) ^ j)
    * (1 - wrapRatio (Nat.size a) (Nat.size b + 1) m) * e

theorem natRangeBitsCdf_succ {a b : ℕ} (h : a ≤ b) (m : ℝ≥0) (j : ℕ) :
    natRangeBitsCdf a b m (j + 1) = natRangeBitsCdf a b m j + natRangeBitsProb a b m j := by
  rw [← sum_natRangeBitsProb h, ← sum_natRangeBitsProb h, Finset.sum_range_succ]

theorem natRangeBitsCdf_zero (a b : ℕ) (m : ℝ≥0) : natRangeBitsCdf a b m 0 = 0 := by
  simp [natRangeBitsCdf]

theorem natRangeBitsCdf_orders {a b : ℕ} (h : a ≤ b) (m : ℝ≥0) :
    natRangeBitsCdf a b m (natRangeOrders a b) = 1 := by
  have hQ := GeometricUnsignedRange.wrapRatio_lt_one (m := m)
    (show Nat.size a < Nat.size b + 1 by have := Nat.size_le_size h; omega)
  unfold natRangeBitsCdf natRangeOrders
  exact div_self (by unfold wrapRatio at hQ; linarith)

namespace RandomNaturalInclusiveRange

variable {a b : ℕ} {m : ℝ≥0}

/-- Expectations of a non-negative function: the mean over the blocks of the block averages. -/
theorem lintegral_eq (f : ℕ → ℝ≥0∞) :
    ∫⁻ n, f n ∂(randomNaturalInclusiveRange a b m)
      = ∑ j ∈ range (natRangeOrders a b), ENNReal.ofReal (natRangeBitsProb a b m j)
          * ((∑ n ∈ natRangeBlock a b j, f n) / #(natRangeBlock a b j)) := by
  unfold randomNaturalInclusiveRange
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lintegral_smul_measure, lintegral_uniformOfFinset, smul_eq_mul]

theorem measure_apply (s : Set ℕ) :
    randomNaturalInclusiveRange a b m s
      = ∑ j ∈ range (natRangeOrders a b), ENNReal.ofReal (natRangeBitsProb a b m j)
          * Measure.uniformOfFinset (natRangeBlock a b j) s := by
  rw [← lintegral_indicator_one MeasurableSet.of_discrete]
  unfold randomNaturalInclusiveRange
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lintegral_smul_measure, lintegral_indicator_one MeasurableSet.of_discrete, smul_eq_mul]

/-- Sets with the same trace on `[a, b]` have the same probability. -/
theorem measure_congr {s t : Set ℕ} (h : ∀ n, a ≤ n → n ≤ b → (n ∈ s ↔ n ∈ t)) :
    randomNaturalInclusiveRange a b m s = randomNaturalInclusiveRange a b m t := by
  rw [measure_apply, measure_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [uniformOfFinset_congr fun n hn =>
    h n (mem_natRangeBlock.mp hn).1.1 (mem_natRangeBlock.mp hn).1.2]

theorem size_lt (h : a ≤ b) : Nat.size a < Nat.size b + 1 := by
  have := Nat.size_le_size h; omega

theorem isProbabilityMeasure (h : a ≤ b) :
    IsProbabilityMeasure (randomNaturalInclusiveRange a b m) := by
  constructor
  rw [measure_apply, Finset.sum_congr rfl fun j hj => by
    rw [uniformOfFinset_eq_one (natRangeBlock_nonempty h (mem_range.mp hj))
      fun _ _ => Set.mem_univ _, mul_one],
    ← ENNReal.ofReal_sum_of_nonneg fun j _ => natRangeBitsProb_nonneg a b m j]
  have := GeometricUnsignedRange.sum_truncProb (m := m) (size_lt h)
  unfold natRangeOrders natRangeBitsProb
  rw [this, ENNReal.ofReal_one]

/-- **A single bit length**: if `a` and `b` have the same bit length, the distribution is
uniform on `[a, b]`. -/
theorem eq_uniform (h : a ≤ b) (hs : Nat.size a = Nat.size b) :
    randomNaturalInclusiveRange a b m = Measure.uniformOfFinset (Finset.Icc a b) := by
  have hp := GeometricUnsignedRange.sum_truncProb (m := m) (size_lt h)
  rw [show Nat.size b + 1 - Nat.size a = 1 by omega, Finset.sum_range_one] at hp
  have hb := Nat.lt_size_self b
  unfold randomNaturalInclusiveRange natRangeOrders natRangeBitsProb
  rw [show Nat.size b + 1 - Nat.size a = 1 by omega, Finset.sum_range_one, hp,
    ENNReal.ofReal_one, one_smul, natRangeBlock, natRangeHi, natRangeLo, Nat.add_zero, hs,
    min_eq_left (by omega)]

/-- **The probability of `n` in block `j`**: `p_j/(hi_j + 1 − lo_j)`. -/
theorem real_singleton {j n : ℕ} (hj : j < natRangeOrders a b) (hn : n ∈ natRangeBlock a b j) :
    (randomNaturalInclusiveRange a b m).real {n}
      = natRangeBitsProb a b m j / #(natRangeBlock a b j) := by
  rw [measureReal_def, measure_apply, Finset.sum_eq_single j]
  · rw [Measure.uniformOfFinset_apply_singleton_of_mem hn, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (natRangeBitsProb_nonneg a b m j)]
    rfl
  · intro i _ hi
    rw [Measure.uniformOfFinset_apply_singleton_of_notMem (fun h' => hi (by
      have := (mem_natRangeBlock.mp hn).2
      have := (mem_natRangeBlock.mp h').2
      omega)), mul_zero]
  · intro h'
    exact absurd (mem_range.mpr hj) h'

/-- **Nothing outside `[a, b]` is generated.** -/
theorem measure_compl (h : a ≤ b) :
    randomNaturalInclusiveRange a b m {n | a ≤ n ∧ n ≤ b} = 1 := by
  have := isProbabilityMeasure (m := m) h
  rw [measure_congr (t := Set.univ) fun n h1 h2 => by simp [h1, h2], measure_univ]

/-- **The distribution function at the start of a block**: `P(X < lo_j) = (1 − ρ^j)/(1 − Q)`. -/
theorem real_lt_lo (h : a ≤ b) {j : ℕ} (hj : j ≤ natRangeOrders a b) :
    (randomNaturalInclusiveRange a b m).real {n | n < natRangeLo a j}
      = natRangeBitsCdf a b m j := by
  have hk : ∀ i ∈ range (natRangeOrders a b), ENNReal.ofReal (natRangeBitsProb a b m i)
      * Measure.uniformOfFinset (natRangeBlock a b i) {n | n < natRangeLo a j}
      = if i < j then ENNReal.ofReal (natRangeBitsProb a b m i) else 0 := by
    intro i hi
    have hiff : ∀ n ∈ natRangeBlock a b i, n < natRangeLo a j ↔ i < j := by
      intro n hn
      obtain ⟨⟨h1, _⟩, h3⟩ := mem_natRangeBlock.mp hn
      rcases j with _ | j
      · simp only [natRangeLo]; omega
      · simp only [natRangeLo]
        rw [← Nat.size_le, h3]; omega
    by_cases hij : i < j
    · rw [ite_eq_left hij, uniformOfFinset_eq_one (natRangeBlock_nonempty h (mem_range.mp hi))
        fun n hn => (hiff n hn).mpr hij, mul_one]
    · rw [ite_eq_right hij, uniformOfFinset_eq_zero fun n hn => mt (hiff n hn).mp hij, mul_zero]
  rw [measureReal_def, measure_apply, Finset.sum_congr rfl hk, ← Finset.sum_filter,
    show (range (natRangeOrders a b)).filter (· < j) = range j by
      ext i; simp only [Finset.mem_filter, mem_range]; omega,
    ← ENNReal.ofReal_sum_of_nonneg fun i _ => natRangeBitsProb_nonneg a b m i,
    sum_natRangeBitsProb h, ENNReal.toReal_ofReal]
  rw [← sum_natRangeBitsProb h]
  exact Finset.sum_nonneg fun i _ => natRangeBitsProb_nonneg a b m i

/-- **The distribution function inside a block** is linear: for `0 ≤ i ≤ hi_j + 1 − lo_j`,
`P(X < lo_j + i) = F_j + i p_j/(hi_j + 1 − lo_j)`. -/
theorem real_lt_block (h : a ≤ b) {j : ℕ} (hj : j < natRangeOrders a b) :
    ∀ i : ℕ, i ≤ #(natRangeBlock a b j) →
      (randomNaturalInclusiveRange a b m).real {n | n < natRangeLo a j + i}
        = natRangeBitsCdf a b m j + i * (natRangeBitsProb a b m j / #(natRangeBlock a b j))
  | 0, _ => by
    rw [Nat.add_zero, real_lt_lo h hj.le]; simp
  | i + 1, hi => by
    have := isProbabilityMeasure (m := m) h
    rw [card_natRangeBlock] at hi
    rw [show {n : ℕ | n < natRangeLo a j + (i + 1)}
        = {n | n < natRangeLo a j + i} ∪ {natRangeLo a j + i} by
      ext n; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]; omega,
      measureReal_union (by simp) (measurableSet_singleton _),
      real_lt_block h hj i (by rw [card_natRangeBlock]; omega),
      real_singleton hj (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
    push_cast
    ring

/-! ### The bit length -/

/-- **The bit length** has the truncated geometric distribution on `[A, B]`. -/
theorem map_size (h : a ≤ b) :
    (randomNaturalInclusiveRange a b m).map Nat.size
      = geometricUnsignedRange (Nat.size a) (Nat.size b + 1) m := by
  refine Measure.ext fun t ht => ?_
  rw [Measure.map_apply (measurable_of_countable _) ht, measure_apply,
    ← lintegral_indicator_one ht]
  unfold geometricUnsignedRange
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  congr 1
  by_cases hmem : Nat.size a + j ∈ t
  · rw [Set.indicator_of_mem hmem, Pi.one_apply]
    refine uniformOfFinset_eq_one (natRangeBlock_nonempty h (mem_range.mp hj)) fun n hn => ?_
    rw [Set.mem_preimage, (mem_natRangeBlock.mp hn).2]
    exact hmem
  · rw [Set.indicator_of_notMem hmem]
    refine uniformOfFinset_eq_zero fun n hn => ?_
    rw [Set.mem_preimage, (mem_natRangeBlock.mp hn).2]
    exact hmem

/-- **The mean bit length** is `m − L Q/(1 − Q)`, not `m`. -/
theorem mean_bits (h : a ≤ b) :
    ∫ n, natVal (Nat.size n) ∂(randomNaturalInclusiveRange a b m)
      = Nat.size a + rangeOffset (Nat.size a) m
        - (Nat.size b + 1 - Nat.size a : ℕ) * wrapMean (Nat.size a) (Nat.size b + 1) m := by
  rw [← GeometricUnsignedRange.mean_eq (size_lt h), ← map_size h,
    integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]

/-! ### The mean -/

/-- **The mean**: `∑_j p_j (lo_j + hi_j)/2`. -/
theorem mean_eq_sum (h : a ≤ b) :
    ∫ n, natVal n ∂(randomNaturalInclusiveRange a b m)
      = ∑ j ∈ range (natRangeOrders a b),
          natRangeBitsProb a b m j * (((natRangeLo a j : ℝ) + natRangeHi a b j) / 2) := by
  have havg : ∀ j ∈ range (natRangeOrders a b),
      ENNReal.ofReal (natRangeBitsProb a b m j)
        * ((∑ n ∈ natRangeBlock a b j, ENNReal.ofReal (natVal n)) / #(natRangeBlock a b j))
      = ENNReal.ofReal (natRangeBitsProb a b m j
        * (((natRangeLo a j : ℝ) + natRangeHi a b j) / 2)) := by
    intro j hj
    have hne := natRangeBlock_nonempty h (mem_range.mp hj)
    have hle : natRangeLo a j ≤ natRangeHi a b j := by
      unfold natRangeBlock at hne; exact Finset.nonempty_Icc.mp hne
    have hpos : (0 : ℝ) < (#(natRangeBlock a b j) : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hne
    have hcard : (#(natRangeBlock a b j) : ℝ) = (natRangeHi a b j : ℝ) + 1 - natRangeLo a j := by
      rw [card_natRangeBlock, Nat.cast_sub (by omega)]; push_cast; rfl
    rw [ENNReal.ofReal_mul (natRangeBitsProb_nonneg a b m j),
      ← ENNReal.ofReal_sum_of_nonneg (f := natVal) fun n _ => Nat.cast_nonneg n,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hpos]
    congr 2
    simp only [natVal]
    unfold natRangeBlock at hcard hpos ⊢
    rw [sum_Icc_cast hle, hcard]
    rw [hcard] at hpos
    have hne' := hpos.ne'
    field_simp
  rw [integral_eq_lintegral_of_nonneg_ae (f := natVal)
      (Filter.Eventually.of_forall fun n => Nat.cast_nonneg n)
      (measurable_of_countable _).aestronglyMeasurable,
    lintegral_eq, Finset.sum_congr rfl havg, ← ENNReal.ofReal_sum_of_nonneg, ENNReal.toReal_ofReal]
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (natRangeBitsProb_nonneg a b m j) (by positivity)
  · exact fun j _ => mul_nonneg (natRangeBitsProb_nonneg a b m j) (by positivity)

/-! ### Medians -/

/-- The offset of the median inside block `j`: `c = (1/2 − F_j)(hi_j + 1 − lo_j)/p_j`. -/
noncomputable def _root_.Azurite.Probability.natRangeMedianOffset (a b : ℕ) (m : ℝ≥0) (j : ℕ) :
    ℝ :=
  (1 / 2 - natRangeBitsCdf a b m j) * #(natRangeBlock a b j) / natRangeBitsProb a b m j

/-- **The medians**: if block `j` contains the level `1/2` (`F_j < 1/2 ≤ F_(j+1)`), the medians
are exactly the reals in `[lo_j + ⌈c⌉ − 1, lo_j + ⌊c⌋]`, with `c` the `natRangeMedianOffset`. -/
theorem isMedian_iff (h : a ≤ b) {j : ℕ} (hj : j < natRangeOrders a b)
    (h1 : natRangeBitsCdf a b m j < 1 / 2) (h2 : 1 / 2 ≤ natRangeBitsCdf a b m (j + 1)) (t : ℝ) :
    IsMedian natVal (randomNaturalInclusiveRange a b m) t ↔
      (natRangeLo a j : ℝ) + ⌈natRangeMedianOffset a b m j⌉ - 1 ≤ t ∧
        t ≤ natRangeLo a j + ⌊natRangeMedianOffset a b m j⌋ := by
  have := isProbabilityMeasure (m := m) h
  have hsucc := natRangeBitsCdf_succ h m j
  have hp : 0 < natRangeBitsProb a b m j := by linarith
  have hne := natRangeBlock_nonempty h hj
  have hle : natRangeLo a j ≤ natRangeHi a b j := by
    unfold natRangeBlock at hne; exact Finset.nonempty_Icc.mp hne
  have hN : (0 : ℝ) < (#(natRangeBlock a b j) : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hne
  have hcard := card_natRangeBlock a b j
  refine isMedian_iff_of_linear (natRangeLo a j) #(natRangeBlock a b j)
    (natRangeBitsCdf a b m j) (natRangeBitsProb a b m j / #(natRangeBlock a b j))
    (natRangeMedianOffset a b m j) (by positivity) ?_ ?_ ?_ (real_lt_block h hj) ?_ t
  · unfold natRangeMedianOffset
    exact div_pos (mul_pos (by linarith) hN) hp
  · unfold natRangeMedianOffset
    rw [div_le_iff₀ hp]
    have := mul_le_mul_of_nonneg_right
      (show 1 / 2 - natRangeBitsCdf a b m j ≤ natRangeBitsProb a b m j by linarith) hN.le
    linarith
  · unfold natRangeMedianOffset
    field_simp
    ring
  · unfold natRangeOrders at hj
    rcases Nat.lt_or_ge (j + 1) (natRangeOrders a b) with hj1 | hj1
    · -- the next block starts right after this one
      unfold natRangeOrders at hj1
      have hb : 2 ^ (Nat.size a + j) ≤ b := Nat.lt_size.mp (by omega)
      have hpos : 0 < 2 ^ (Nat.size a + j) := Nat.two_pow_pos _
      have hhi : natRangeHi a b j = 2 ^ (Nat.size a + j) - 1 := by
        unfold natRangeHi; exact min_eq_right (by omega)
      have hnext : natRangeLo a j + #(natRangeBlock a b j) + 1 = natRangeLo a (j + 1) + 1 := by
        have e1 : natRangeLo a (j + 1) = 2 ^ (Nat.size a + j) := rfl
        rw [hcard, hhi, e1]; rw [hhi] at hle; omega
      have hj1' : j + 1 < natRangeOrders a b := by unfold natRangeOrders; exact hj1
      have hne1 := natRangeBlock_nonempty h hj1'
      have hN1 : (0 : ℝ) < (#(natRangeBlock a b (j + 1)) : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr hne1
      rw [hnext, real_lt_block h hj1' 1 (Finset.card_pos.mpr hne1)]
      have h0 := ratio_nonneg (rangeOffset (Nat.size a) m)
      rcases h0.lt_or_eq with hρ | hρ
      · have hQ := GeometricUnsignedRange.wrapRatio_lt_one (m := m) (size_lt h)
        have : 0 < natRangeBitsProb a b m (j + 1) := by
          unfold natRangeBitsProb truncProb
          have := one_add_pos (rangeOffset (Nat.size a) m)
          exact div_pos (pow_pos hρ _) (mul_pos this (by linarith))
        have : 0 < natRangeBitsProb a b m (j + 1) / #(natRangeBlock a b (j + 1)) :=
          div_pos this hN1
        push_cast
        linarith
      · have hT := natRangeBitsProb_nonneg a b m (j + 1)
        have hc1 : natRangeBitsCdf a b m (j + 1) = 1 := by
          unfold natRangeBitsCdf wrapRatio
          rw [← hρ, zero_pow (by omega), zero_pow (by omega)]
          norm_num
        have : 0 ≤ natRangeBitsProb a b m (j + 1) / #(natRangeBlock a b (j + 1)) :=
          div_nonneg hT hN1.le
        push_cast
        linarith
    · -- this is the last block
      unfold natRangeOrders at hj1
      have hb := Nat.lt_size_self b
      have hhi : natRangeHi a b j = b := by
        unfold natRangeHi
        refine min_eq_left ?_
        have : 2 ^ Nat.size b ≤ 2 ^ (Nat.size a + j) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      rw [measureReal_def, measure_congr (t := Set.univ) fun n h1 h2 => by
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        rw [hcard, hhi]; rw [hhi] at hle; omega, measure_univ]
      norm_num

/-- **A median block exists.** -/
theorem exists_median_block (h : a ≤ b) :
    ∃ j, j < natRangeOrders a b ∧ natRangeBitsCdf a b m j < 1 / 2
      ∧ 1 / 2 ≤ natRangeBitsCdf a b m (j + 1) := by
  classical
  have hex : ∃ k, 1 / 2 ≤ natRangeBitsCdf a b m k :=
    ⟨natRangeOrders a b, by rw [natRangeBitsCdf_orders h]; norm_num⟩
  have hk0 : Nat.find hex ≠ 0 := by
    intro h0
    have := Nat.find_spec hex
    rw [h0, natRangeBitsCdf_zero] at this
    norm_num at this
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  refine ⟨j, ?_, ?_, ?_⟩
  · have := Nat.find_min' hex (show 1 / 2 ≤ natRangeBitsCdf a b m (natRangeOrders a b) by
      rw [natRangeBitsCdf_orders h]; norm_num)
    omega
  · exact not_le.mp (Nat.find_min hex (show j < Nat.find hex by omega))
  · have := Nat.find_spec hex
    rwa [hj] at this

/-- `F_k ≥ 1/2` exactly when `ρ^k ≤ (1 + Q)/2`. -/
theorem half_le_cdf_iff (h : a ≤ b) (k : ℕ) :
    1 / 2 ≤ natRangeBitsCdf a b m k
      ↔ ratio (rangeOffset (Nat.size a) m) ^ k
        ≤ (1 + wrapRatio (Nat.size a) (Nat.size b + 1) m) / 2 := by
  have hQ := GeometricUnsignedRange.wrapRatio_lt_one (m := m) (size_lt h)
  unfold natRangeBitsCdf
  rw [le_div_iff₀ (by linarith)]
  constructor <;> intro h' <;> linarith

/-- The index of the median block for `m > A`: `⌈log(2/(1 + Q))/log(1 + 1/μ)⌉ − 1`. -/
noncomputable def _root_.Azurite.Probability.natRangeMedianBits (a b : ℕ) (m : ℝ≥0) : ℕ :=
  ⌈GeometricUnsignedRange.medianThreshold (Nat.size a) (Nat.size b + 1) m⌉₊ - 1

theorem medianBits_spec (h : a ≤ b) (hm : (Nat.size a : ℝ≥0) < m) :
    natRangeMedianBits a b m < natRangeOrders a b
      ∧ natRangeBitsCdf a b m (natRangeMedianBits a b m) < 1 / 2
      ∧ 1 / 2 ≤ natRangeBitsCdf a b m (natRangeMedianBits a b m + 1) := by
  have hμ : 0 < rangeOffset (Nat.size a) m := tsub_pos_of_lt hm
  have hQ := GeometricUnsignedRange.wrapRatio_lt_one (m := m) (size_lt h)
  have hQ0 := GeometricUnsignedRange.wrapRatio_nonneg
    (a := Nat.size a) (b := Nat.size b + 1) (m := m)
  have hc0 : 0 < (1 + wrapRatio (Nat.size a) (Nat.size b + 1) m) / 2 := by linarith
  have hiff : ∀ k : ℕ, 1 / 2 ≤ natRangeBitsCdf a b m k
      ↔ GeometricUnsignedRange.medianThreshold (Nat.size a) (Nat.size b + 1) m ≤ k := fun k => by
    rw [half_le_cdf_iff h, GeometricUnsignedRange.ratio_pow_le_iff hμ hc0]
    rfl
  have hpos : 0 < ⌈GeometricUnsignedRange.medianThreshold (Nat.size a) (Nat.size b + 1) m⌉₊ := by
    by_contra h0
    have : GeometricUnsignedRange.medianThreshold (Nat.size a) (Nat.size b + 1) m ≤ (0 : ℕ) := by
      have := Nat.le_ceil (GeometricUnsignedRange.medianThreshold (Nat.size a) (Nat.size b + 1) m)
      rwa [show ⌈GeometricUnsignedRange.medianThreshold (Nat.size a) (Nat.size b + 1) m⌉₊ = 0
        by omega] at this
    have := (hiff 0).mpr this
    rw [natRangeBitsCdf_zero] at this
    norm_num at this
  have hL : ⌈GeometricUnsignedRange.medianThreshold (Nat.size a) (Nat.size b + 1) m⌉₊
      ≤ natRangeOrders a b :=
    Nat.ceil_le.mpr ((hiff _).mp (by rw [natRangeBitsCdf_orders h]; norm_num))
  unfold natRangeMedianBits
  refine ⟨by omega, ?_, ?_⟩
  · refine not_le.mp fun hle => ?_
    have := (hiff _).mp hle
    exact absurd (Nat.lt_ceil.mp (show
      ⌈GeometricUnsignedRange.medianThreshold (Nat.size a) (Nat.size b + 1) m⌉₊ - 1
        < ⌈GeometricUnsignedRange.medianThreshold (Nat.size a) (Nat.size b + 1) m⌉₊ by omega))
      (not_lt.mpr this)
  · rw [show ⌈GeometricUnsignedRange.medianThreshold (Nat.size a) (Nat.size b + 1) m⌉₊ - 1 + 1
      = ⌈GeometricUnsignedRange.medianThreshold (Nat.size a) (Nat.size b + 1) m⌉₊ by omega]
    exact (hiff _).mpr (Nat.le_ceil _)

/-- **The medians, for `m > A`**: with `j = ⌈log(2/(1 + Q))/log(1 + 1/μ)⌉ − 1`, the reals in
`[lo_j + ⌈c⌉ − 1, lo_j + ⌊c⌋]`. -/
theorem isMedian_iff_of_lt (h : a ≤ b) (hm : (Nat.size a : ℝ≥0) < m) (t : ℝ) :
    IsMedian natVal (randomNaturalInclusiveRange a b m) t ↔
      (natRangeLo a (natRangeMedianBits a b m) : ℝ)
          + ⌈natRangeMedianOffset a b m (natRangeMedianBits a b m)⌉ - 1 ≤ t ∧
        t ≤ natRangeLo a (natRangeMedianBits a b m)
          + ⌊natRangeMedianOffset a b m (natRangeMedianBits a b m)⌋ :=
  isMedian_iff h (medianBits_spec h hm).1 (medianBits_spec h hm).2.1 (medianBits_spec h hm).2.2 t

end RandomNaturalInclusiveRange

theorem RandomNaturalRange.isProbabilityMeasure {a b : ℕ} {m : ℝ≥0} (h : a < b) :
    IsProbabilityMeasure (randomNaturalRange a b m) :=
  RandomNaturalInclusiveRange.isProbabilityMeasure (by omega)

end Azurite.Probability
