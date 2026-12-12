/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.NatCast
public import Mathlib.Probability.CDF

@[expose] public section

/-!
# Cumulative distribution functions of distributions on `ℕ` and `ℤ`

Mathlib's CDF `ProbabilityTheory.cdf ν` is defined for measures `ν` on `ℝ`.  For a distribution
`μ` on `ℤ` (on `ℕ`) it is the CDF of the image `μ.map intVal` (`μ.map natVal`), which is a step
function determined by its values at the integers:

* `intCdf μ n = P(X ≤ n)` and `natCdf μ n = P(X ≤ n)`;
* `cdf_map_intVal`: `cdf (μ.map intVal) x = intCdf μ ⌊x⌋`, and `cdf_map_natVal`:
  `cdf (μ.map natVal) x` is `0` for `x < 0` and `natCdf μ ⌊x⌋₊` otherwise.

The closed forms for the individual distributions (`Probability/Cdf/*.lean`) are stated for
`intCdf` and `natCdf`.  This file has the transfer lemmas they use: the cast `ℕ → ℤ`
(`intCdf_map_natCast`), negation (`intCdf_map_neg`, `intCdf_map_neg_natCast`), translation
(`intCdf_map_add`, `natCdf_map_add`), sums and multiples of measures, finite sums of point
masses (`natCdf_eq_sum`, `intCdf_eq_sum`), and the values below and above the support.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Azurite.Probability

/-- **The CDF of a distribution on `ℤ`** at an integer: `P(X ≤ n)`. -/
noncomputable def intCdf (μ : Measure ℤ) (n : ℤ) : ℝ := μ.real (Set.Iic n)

/-- **The CDF of a distribution on `ℕ`** at a natural number: `P(X ≤ n)`. -/
noncomputable def natCdf (μ : Measure ℕ) (n : ℕ) : ℝ := μ.real (Set.Iic n)

namespace Cdf

theorem measurable_intVal : Measurable intVal := measurable_of_countable _

theorem measurable_natVal : Measurable natVal := measurable_of_countable _

instance isProbabilityMeasure_map_intVal (μ : Measure ℤ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.map intVal) :=
  (Measure.isProbabilityMeasure_map_iff measurable_intVal.aemeasurable).mpr inferInstance

instance isProbabilityMeasure_map_natVal (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.map natVal) :=
  (Measure.isProbabilityMeasure_map_iff measurable_natVal.aemeasurable).mpr inferInstance

/-- **Mathlib's CDF of the real random variable `intVal`** is `intCdf` at the floor. -/
theorem cdf_map_intVal (μ : Measure ℤ) [IsProbabilityMeasure μ] (x : ℝ) :
    cdf (μ.map intVal) x = intCdf μ ⌊x⌋ := by
  rw [cdf_eq_real, measureReal_def, Measure.map_apply measurable_intVal measurableSet_Iic, intCdf,
    measureReal_def]
  congr 2
  ext k
  simp [intVal, Int.le_floor]

/-- **Mathlib's CDF of the real random variable `natVal`**: `0` below `0`, else `natCdf` at the
floor. -/
theorem cdf_map_natVal (μ : Measure ℕ) [IsProbabilityMeasure μ] (x : ℝ) :
    cdf (μ.map natVal) x = if x < 0 then 0 else natCdf μ ⌊x⌋₊ := by
  rw [cdf_eq_real, measureReal_def, Measure.map_apply measurable_natVal measurableSet_Iic]
  split_ifs with hx
  · have : natVal ⁻¹' Set.Iic x = ∅ := by
      ext k
      simp only [Set.mem_preimage, Set.mem_Iic, natVal, Set.mem_empty_iff_false, iff_false,
        not_le]
      exact hx.trans_le (Nat.cast_nonneg k)
    rw [this, measure_empty, ENNReal.toReal_zero]
  · rw [natCdf, measureReal_def]
    congr 2
    ext k
    simp [natVal, Nat.le_floor_iff (not_lt.1 hx)]

variable {μ ν : Measure ℕ} {η ζ : Measure ℤ}

theorem intCdf_nonneg (n : ℤ) : 0 ≤ intCdf η n := measureReal_nonneg

theorem natCdf_nonneg (n : ℕ) : 0 ≤ natCdf μ n := measureReal_nonneg

theorem intCdf_le_one [IsProbabilityMeasure η] (n : ℤ) : intCdf η n ≤ 1 := measureReal_le_one

theorem natCdf_le_one [IsProbabilityMeasure μ] (n : ℕ) : natCdf μ n ≤ 1 := measureReal_le_one

theorem intCdf_mono [IsFiniteMeasure η] {m n : ℤ} (h : m ≤ n) : intCdf η m ≤ intCdf η n :=
  measureReal_mono (Set.Iic_subset_Iic.2 h)

theorem natCdf_mono [IsFiniteMeasure μ] {m n : ℕ} (h : m ≤ n) : natCdf μ m ≤ natCdf μ n :=
  measureReal_mono (Set.Iic_subset_Iic.2 h)

/-- `P(X > n) = 1 − P(X ≤ n)`. -/
theorem measureReal_Ioi_int [IsProbabilityMeasure η] (n : ℤ) :
    η.real (Set.Ioi n) = 1 - intCdf η n := by
  rw [intCdf, ← probReal_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic]

theorem measureReal_Ioi_nat [IsProbabilityMeasure μ] (n : ℕ) :
    μ.real (Set.Ioi n) = 1 - natCdf μ n := by
  rw [natCdf, ← probReal_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic]

/-- `P(X < n) = P(X ≤ n − 1)`. -/
theorem measureReal_Iio_int (n : ℤ) : η.real (Set.Iio n) = intCdf η (n - 1) := by
  rw [intCdf]
  congr 1
  ext k
  simp only [Set.mem_Iio, Set.mem_Iic]
  omega

/-- The CDF is `0` below a lower bound of the support. -/
theorem intCdf_eq_zero {a n : ℤ} (hs : η (Set.Iio a) = 0) (hn : n < a) : intCdf η n = 0 := by
  rw [intCdf, measureReal_def, measure_mono_null (Set.Iic_subset_Iio.2 hn) hs,
    ENNReal.toReal_zero]

/-- The CDF is `1` above an upper bound of the support. -/
theorem intCdf_eq_one [IsProbabilityMeasure η] {b n : ℤ} (hs : η (Set.Ioi b) = 0) (hn : b ≤ n) :
    intCdf η n = 1 := by
  have h := measureReal_Ioi_int (η := η) n
  rw [measureReal_def, measure_mono_null (Set.Ioi_subset_Ioi hn) hs, ENNReal.toReal_zero] at h
  linarith

theorem natCdf_eq_zero {a n : ℕ} (hs : μ (Set.Iio a) = 0) (hn : n < a) : natCdf μ n = 0 := by
  rw [natCdf, measureReal_def, measure_mono_null (Set.Iic_subset_Iio.2 hn) hs,
    ENNReal.toReal_zero]

theorem natCdf_eq_one [IsProbabilityMeasure μ] {b n : ℕ} (hs : μ (Set.Ioi b) = 0) (hn : b ≤ n) :
    natCdf μ n = 1 := by
  have h := measureReal_Ioi_nat (μ := μ) n
  rw [measureReal_def, measure_mono_null (Set.Ioi_subset_Ioi hn) hs, ENNReal.toReal_zero] at h
  linarith

/-! ### Transfers -/

/-- **The cast `ℕ → ℤ`**: `0` at negative integers, the CDF of `μ` elsewhere. -/
theorem intCdf_map_natCast (μ : Measure ℕ) (n : ℤ) :
    intCdf (μ.map (Nat.cast : ℕ → ℤ)) n = if n < 0 then 0 else natCdf μ n.toNat := by
  rw [intCdf, NatCast.real_map]
  split_ifs with h
  · have : {k : ℕ | (k : ℤ) ∈ Set.Iic n} = ∅ := by
      ext k
      simp only [Set.mem_Iic, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      omega
    rw [this, measureReal_empty]
  · rw [natCdf]
    congr 1
    ext k
    simp only [Set.mem_Iic, Set.mem_ofPred_eq]
    omega

/-- **Negation**: `P(−X ≤ n) = 1 − P(X ≤ −n − 1)`. -/
theorem intCdf_map_neg (η : Measure ℤ) [IsProbabilityMeasure η] (n : ℤ) :
    intCdf (η.map fun k => -k) n = 1 - intCdf η (-n - 1) := by
  rw [intCdf, measureReal_def, Measure.map_apply (measurable_of_countable _) measurableSet_Iic,
    ← measureReal_def, ← measureReal_Ioi_int]
  congr 1
  ext k
  simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ioi]
  omega

/-- **Negation of a distribution on `ℕ`**: `1` at non-negative integers, `1 − P(X ≤ −n − 1)`
below. -/
theorem intCdf_map_neg_natCast (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℤ) :
    intCdf (μ.map fun k : ℕ => -(k : ℤ)) n =
      if 0 ≤ n then 1 else 1 - natCdf μ (-n - 1).toNat := by
  have hc : (μ.map fun k : ℕ => -(k : ℤ)) = (μ.map (Nat.cast : ℕ → ℤ)).map fun k => -k := by
    rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    rfl
  have : IsProbabilityMeasure (μ.map (Nat.cast : ℕ → ℤ)) := inferInstance
  rw [hc, intCdf_map_neg, intCdf_map_natCast]
  split_ifs <;> first | omega | ring

/-- **Translation on `ℤ`**: `P(X + c ≤ n) = P(X ≤ n − c)`. -/
theorem intCdf_map_add (η : Measure ℤ) (c n : ℤ) :
    intCdf (η.map (· + c)) n = intCdf η (n - c) := by
  rw [intCdf, measureReal_def, Measure.map_apply (measurable_of_countable _) measurableSet_Iic,
    intCdf, measureReal_def]
  congr 2
  ext k
  simp only [Set.mem_preimage, Set.mem_Iic]
  omega

/-- **Translation on `ℕ`**: `0` below `c`, `P(X ≤ n − c)` from `c` on. -/
theorem natCdf_map_add (μ : Measure ℕ) (c n : ℕ) :
    natCdf (μ.map (· + c)) n = if n < c then 0 else natCdf μ (n - c) := by
  rw [natCdf, measureReal_def, Measure.map_apply (measurable_of_countable _) measurableSet_Iic]
  split_ifs with h
  · have : (· + c) ⁻¹' Set.Iic n = ∅ := by
      ext k
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      omega
    rw [this, measure_empty, ENNReal.toReal_zero]
  · rw [natCdf, measureReal_def]
    congr 2
    ext k
    simp only [Set.mem_preimage, Set.mem_Iic]
    omega

theorem intCdf_add [IsFiniteMeasure η] [IsFiniteMeasure ζ] (n : ℤ) :
    intCdf (η + ζ) n = intCdf η n + intCdf ζ n := by
  simp only [intCdf, measureReal_def, add_apply]
  exact ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)

theorem natCdf_add [IsFiniteMeasure μ] [IsFiniteMeasure ν] (n : ℕ) :
    natCdf (μ + ν) n = natCdf μ n + natCdf ν n := by
  simp only [natCdf, measureReal_def, add_apply]
  exact ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)

theorem intCdf_smul (c : ℝ≥0∞) (n : ℤ) : intCdf (c • η) n = c.toReal * intCdf η n := by
  simp only [intCdf, measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul]

theorem natCdf_smul (c : ℝ≥0∞) (n : ℕ) : natCdf (c • μ) n = c.toReal * natCdf μ n := by
  simp only [natCdf, measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul]

/-! ### Sums of point masses -/

/-- **On `ℕ` the CDF is the sum of the point probabilities.** -/
theorem natCdf_eq_sum (μ : Measure ℕ) [IsFiniteMeasure μ] (n : ℕ) :
    natCdf μ n = ∑ k ∈ Finset.range (n + 1), μ.real {k} := by
  rw [natCdf, ← measureReal_biUnion_finset (fun _ _ _ _ h => Set.disjoint_singleton.2 h)
    (fun _ _ => MeasurableSet.of_discrete)]
  congr 1
  ext k
  simp

/-- **On `ℤ`, above a lower bound `a` of the support, the CDF is the sum of the point
probabilities from `a`.** -/
theorem intCdf_eq_sum (η : Measure ℤ) [IsFiniteMeasure η] {a : ℤ} (hs : η (Set.Iio a) = 0)
    (n : ℤ) : intCdf η n = ∑ k ∈ Finset.Icc a n, η.real {k} := by
  have hsplit : Set.Iic n = (Set.Iic n ∩ Set.Iio a) ∪ ↑(Finset.Icc a n) := by
    ext k
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_inter_iff, Set.mem_Iio, Finset.coe_Icc,
      Set.mem_Icc]
    omega
  have hd : Disjoint (Set.Iic n ∩ Set.Iio a) (↑(Finset.Icc a n) : Set ℤ) :=
    Set.disjoint_left.2 fun k hk hk' => by
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Iio, Finset.coe_Icc, Set.mem_Icc] at hk hk'
      omega
  rw [intCdf, hsplit, measureReal_union hd (Finset.measurableSet _),
    measureReal_def η (Set.Iic n ∩ Set.Iio a), measure_mono_null Set.inter_subset_right hs,
    ENNReal.toReal_zero, zero_add,
    ← measureReal_biUnion_finset (fun _ _ _ _ h => Set.disjoint_singleton.2 h)
      (fun _ _ => MeasurableSet.of_discrete)]
  congr 1
  ext k
  simp

end Cdf

end Azurite.Probability
