/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.UniformFloatSpecialCases
public import Azurite.Probability.UniformTwoRanges

@[expose] public section

/-!
# Uniform nonzero floats

Malachite's `random_nonzero_primitive_floats` is `random_primitive_floats` with the zeros
rejected. `random_primitive_floats` draws one of `2Z + 3` slots uniformly: the `2Z + 2` floats in
their ordered representation `0, …, 2Z + 1` and one more slot, `2Z + 2` (`F.nanOrd`), for `NaN`
(`allFloats F`). Rejecting a value equal to zero removes both `−0` and `+0`, **but not `NaN`**,
which is not equal to zero. So:

* `nonzeroFloats F` is the uniform distribution on the `2Z + 1` slots
  `[0, Z − 1] ∪ [Z + 2, 2Z + 2]`: `−∞`, the `Z − 1` negative finite floats, the `Z − 1` positive
  finite floats, `+∞`, and `NaN`. It is `allFloats F` conditioned on a nonzero value
  (`NonzeroFloats.eq_cond`), each slot has probability `1/(2Z + 1)` (`measure_slot`), and in
  particular `NaN` has probability `1/(2Z + 1)` (`measure_nan`): about `2.3 · 10^-10` for `f32`.
* **There is no median.** `NaN` is comparable with nothing, and without it the negative and the
  positive floats are equally many (`Z` each), so for every `t` fewer than half of the slots are
  floats `≤ t`, or fewer than half are floats `≥ t` (`no_median`).
* The mean and the higher moments do not exist either (infinities and `NaN`). Conditioned on a
  finite value the distribution is `nonzeroFiniteFloats F` (`cond_finite`).

`nonzeroFiniteFloats F` is Malachite's `random_nonzero_finite_primitive_floats`: uniform on the
`2(Z − 1)` nonzero finite floats, the finite floats conditioned on a nonzero value
(`NonzeroFiniteFloats.eq_cond_nonzero`). With `m_p` the raw moments of the positive finite floats
(`F.positiveFiniteMoment`):

* the raw moments are `m_p` for even `p` and `0` for odd `p` (`moment_eq`); so the mean is `0`,
  the variance `m₂`, the skewness `0`, and the excess kurtosis `m₄/m₂² − 3`;
* the two middle floats are the least negative and the least positive float, so the medians are
  exactly the reals in `[−u, u]`, `u` the least positive float (`isMedian_iff`).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Azurite.Probability

open FloatFormat UniformIcc

/-! ### Uniform distributions on a finite set of integers -/

/-- Conditioning a uniform distribution on an event gives the uniform distribution on the values
in the event. -/
theorem cond_uniformOfFinset (s t : Finset ℤ) (S : Set ℤ) (ht : ∀ k, k ∈ t ↔ k ∈ s ∧ k ∈ S)
    (hne : t.Nonempty) :
    (Measure.uniformOfFinset s)[|S] = Measure.uniformOfFinset t := by
  classical
  have hts : t = s.filter (· ∈ S) := by ext k; rw [mem_filter]; exact ht k
  have hSm : Measure.uniformOfFinset s S = (#t : ℝ≥0∞) / #s := by
    rw [Measure.uniformOfFinset_apply, hts]
  obtain ⟨k₀, hk₀⟩ := hne
  have hs0 : (#s : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (card_pos.mpr ⟨k₀, ((ht k₀).mp hk₀).1⟩).ne'
  refine Measure.ext_of_singleton fun k => ?_
  rw [cond_apply MeasurableSet.of_discrete, hSm, Measure.uniformOfFinset_apply_singleton]
  by_cases hk : k ∈ t
  · obtain ⟨hks, hkS⟩ := (ht k).mp hk
    rw [Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hkS),
      Measure.uniformOfFinset_apply_singleton, ite_eq_left hks, ite_eq_left hk,
      ENNReal.inv_div (Or.inl (by simp)) (Or.inl hs0), div_eq_mul_inv, mul_comm (#s : ℝ≥0∞),
      mul_assoc, ENNReal.mul_inv_cancel hs0 (by simp), mul_one]
  · rw [ite_eq_right hk]
    have h0 : Measure.uniformOfFinset s (S ∩ {k}) = 0 := by
      by_cases hks : k ∈ s
      · have hkS : k ∉ S := fun hmem => hk ((ht k).mpr ⟨hks, hmem⟩)
        rw [Set.inter_singleton_eq_empty.mpr hkS, measure_empty]
      · exact measure_mono_null Set.inter_subset_right (by
          rw [Measure.uniformOfFinset_apply_singleton, ite_eq_right hks])
    rw [h0, mul_zero]

/-- An event containing at least half of the values has probability at least `1/2`. -/
theorem half_le_uniformOfFinset {s T : Finset ℤ} {S : Set ℤ} (hTs : T ⊆ s)
    (hTS : ∀ k ∈ T, k ∈ S) (h : #s ≤ 2 * #T) (hs : 0 < #s) :
    (2⁻¹ : ℝ≥0∞) ≤ Measure.uniformOfFinset s S := by
  classical
  rw [Measure.uniformOfFinset_apply, two_inv_le_div_iff hs]
  have : #T ≤ #(s.filter (· ∈ S)) :=
    card_le_card fun k hk => mem_filter.mpr ⟨hTs hk, hTS k hk⟩
  omega

/-- An event containing fewer than half of the values has probability less than `1/2`. -/
theorem not_half_le_uniformOfFinset {s T : Finset ℤ} {S : Set ℤ}
    (hST : ∀ k ∈ s, k ∈ S → k ∈ T) (h : 2 * #T < #s) :
    ¬(2⁻¹ : ℝ≥0∞) ≤ Measure.uniformOfFinset s S := by
  classical
  rw [Measure.uniformOfFinset_apply, two_inv_le_div_iff (by omega)]
  have : #(s.filter (· ∈ S)) ≤ #T :=
    card_le_card fun k hk => by rw [mem_filter] at hk; exact hST k hk.1 hk.2
  omega

/-! ### The distributions -/

/-- The slot of `NaN` in `random_primitive_floats`: one past the ordered representation of
`+∞`. -/
def FloatFormat.nanOrd (F : FloatFormat) : ℤ := 2 * F.zeroExp + 2

/-- Malachite's `random_primitive_floats`: uniform on the `2Z + 2` floats and `NaN`. -/
noncomputable def allFloats (F : FloatFormat) : Measure ℤ := uniformIcc 0 F.nanOrd

/-- Malachite's `random_nonzero_primitive_floats`: uniform on the nonzero floats, both infinities
and `NaN`. -/
noncomputable def nonzeroFloats (F : FloatFormat) : Measure ℤ :=
  uniformTwoRanges 0 (F.zeroExp - 1) (F.zeroExp + 2) F.nanOrd

/-- Malachite's `random_nonzero_finite_primitive_floats`: uniform on the nonzero finite floats. -/
noncomputable def nonzeroFiniteFloats (F : FloatFormat) : Measure ℤ :=
  uniformTwoRanges 1 (F.zeroExp - 1) (F.zeroExp + 2) (2 * F.zeroExp)

namespace FloatFormat

variable (F : FloatFormat)

theorem nanOrd_eq : F.nanOrd = F.largestOrd + 1 := by
  unfold nanOrd largestOrd; push_cast; ring

theorem magUnits_one : F.magUnits 1 = 1 := by
  by_cases h : 1 < F.radix
  · exact F.magUnits_of_lt h
  · have h1 : F.radix = 1 := by have := F.radix_pos; omega
    simp [magUnits, h1]

theorem mag_one : F.mag 1 = F.unit := by rw [mag, magUnits_one, Nat.cast_one, mul_one]

/-- The least negative float is `−u`. -/
theorem ordVal_pred_zero : F.ordVal (F.zeroExp - 1) = -F.unit := by
  have := F.ordVal_negOrd 1
  rw [mag_one] at this
  rw [← this]
  unfold negOrd
  push_cast
  rfl

/-- The least positive float is `u`. -/
theorem ordVal_succ_zero : F.ordVal (F.zeroExp + 2) = F.unit := by
  have := F.ordVal_posOrd 1
  rw [mag_one] at this
  rw [← this]
  unfold posOrd
  push_cast
  ring_nf

end FloatFormat

/-! ### Nonzero floats, with the infinities and `NaN` -/

namespace NonzeroFloats

variable (F : FloatFormat)

theorem total_eq (hZ : 2 ≤ F.zeroExp) :
    UniformTwoRanges.total 0 (F.zeroExp - 1) (F.zeroExp + 2) F.nanOrd = 2 * F.zeroExp + 1 := by
  unfold UniformTwoRanges.total count nanOrd; omega

/-- `random_nonzero_primitive_floats` is `random_primitive_floats` conditioned on a nonzero
value. -/
theorem eq_cond (hZ : 2 ≤ F.zeroExp) :
    nonzeroFloats F = (allFloats F)[|{n | n ≠ F.zeroExp ∧ n ≠ (F.zeroExp : ℤ) + 1}] := by
  unfold nonzeroFloats allFloats uniformTwoRanges uniformIcc
  refine (cond_uniformOfFinset _ _ _ (fun k => ?_) ⟨0, ?_⟩).symm
  · simp only [mem_union, mem_Icc, Set.mem_ofPred_eq, nanOrd]; omega
  · simp only [mem_union, mem_Icc]; omega

/-- **Every slot has probability `1/(2Z + 1)`.** -/
theorem measure_slot (hZ : 2 ≤ F.zeroExp) {k : ℤ}
    (hk : (0 ≤ k ∧ k ≤ F.zeroExp - 1) ∨ ((F.zeroExp : ℤ) + 2 ≤ k ∧ k ≤ F.nanOrd)) :
    nonzeroFloats F {k} = ((2 * F.zeroExp + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  unfold nonzeroFloats
  rw [UniformTwoRanges.measure_singleton (by omega), ite_eq_left hk, total_eq F hZ]

/-- **`NaN` is generated**, with probability `1/(2Z + 1)`. -/
theorem measure_nan (hZ : 2 ≤ F.zeroExp) :
    nonzeroFloats F {F.nanOrd} = ((2 * F.zeroExp + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
  measure_slot F hZ (Or.inr ⟨by unfold nanOrd; omega, le_rfl⟩)

/-- The zeros are not generated. -/
theorem measure_zero : nonzeroFloats F {n | F.ordVal n = 0} = 0 := by
  have h1 : nonzeroFloats F {(F.zeroExp : ℤ)} = 0 := by
    unfold nonzeroFloats
    rw [UniformTwoRanges.measure_singleton (by omega), ite_eq_right (by omega)]
  have h2 : nonzeroFloats F {(F.zeroExp : ℤ) + 1} = 0 := by
    unfold nonzeroFloats
    rw [UniformTwoRanges.measure_singleton (by omega), ite_eq_right (by omega)]
  rw [show {n : ℤ | F.ordVal n = 0} = {(F.zeroExp : ℤ)} ∪ {(F.zeroExp : ℤ) + 1} by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
    exact F.ordVal_eq_zero_iff n]
  exact measure_union_null h1 h2

/-- **There is no median**: `NaN` is comparable with nothing, and the negative and the positive
floats are equally many, so for every `t` either fewer than half of the slots are floats `≤ t`
or fewer than half are floats `≥ t`. -/
theorem no_median (hZ : 2 ≤ F.zeroExp) (t : EReal) :
    ¬((2⁻¹ : ℝ≥0∞) ≤ nonzeroFloats F {n | n ≤ F.largestOrd ∧ F.ordEVal n ≤ t} ∧
      (2⁻¹ : ℝ≥0∞) ≤ nonzeroFloats F {n | n ≤ F.largestOrd ∧ t ≤ F.ordEVal n}) := by
  have hcard : #(Icc (0 : ℤ) (F.zeroExp - 1) ∪ Icc ((F.zeroExp : ℤ) + 2) F.nanOrd)
      = 2 * F.zeroExp + 1 := by
    rw [UniformTwoRanges.card_eq (by omega), total_eq F hZ]
  have hlt : F.ordEVal ((F.zeroExp : ℤ) + 1) < F.ordEVal ((F.zeroExp : ℤ) + 2) := by
    rw [F.ordEVal_of_finite (by omega) (by unfold largestOrd; push_cast; omega),
      F.ordEVal_of_finite (by omega) (by unfold largestOrd; push_cast; omega),
      EReal.coe_lt_coe_iff, (F.ordVal_eq_zero_iff _).mpr (Or.inr rfl), F.ordVal_succ_zero]
    exact F.unit_pos
  rintro ⟨h1, h2⟩
  unfold nonzeroFloats uniformTwoRanges at h1 h2
  by_cases ht : t < F.ordEVal ((F.zeroExp : ℤ) + 2)
  · refine not_half_le_uniformOfFinset (T := Icc 0 ((F.zeroExp : ℤ) - 1)) (fun k hk hkS => ?_)
      (by rw [hcard, Int.card_Icc]; omega) h1
    simp only [mem_union, mem_Icc] at hk ⊢
    obtain ⟨-, hkt⟩ := hkS
    rcases hk with hk | hk
    · exact hk
    · exact absurd ((F.ordEVal_monotone hk.1).trans hkt) (not_le.mpr ht)
  · refine not_half_le_uniformOfFinset (T := Icc ((F.zeroExp : ℤ) + 2) F.largestOrd)
      (fun k hk hkS => ?_)
      (by rw [hcard, Int.card_Icc]; unfold largestOrd; push_cast; omega) h2
    simp only [mem_union, mem_Icc] at hk ⊢
    obtain ⟨hkL, hkt⟩ := hkS
    rcases hk with hk | hk
    · exact absurd (((not_lt.mp ht).trans hkt).trans
        (F.ordEVal_monotone (show k ≤ (F.zeroExp : ℤ) + 1 by omega))) (not_le.mpr hlt)
    · exact ⟨hk.1, hkL⟩

/-- **Conditioned on a finite value**, the distribution is uniform on the nonzero finite
floats. -/
theorem cond_finite (hZ : 2 ≤ F.zeroExp) :
    (nonzeroFloats F)[|{n | 1 ≤ n ∧ n ≤ (F.largestOrd : ℤ) - 1}] = nonzeroFiniteFloats F := by
  unfold nonzeroFloats nonzeroFiniteFloats uniformTwoRanges
  refine cond_uniformOfFinset _ _ _ (fun k => ?_) ⟨1, ?_⟩
  · simp only [mem_union, mem_Icc, Set.mem_ofPred_eq, nanOrd, largestOrd]; push_cast; omega
  · simp only [mem_union, mem_Icc]; omega

end NonzeroFloats

/-! ### Nonzero finite floats -/

namespace NonzeroFiniteFloats

variable (F : FloatFormat)

/-- `random_nonzero_finite_primitive_floats` is `random_finite_primitive_floats` conditioned on
a nonzero value. -/
theorem eq_cond_nonzero (hZ : 2 ≤ F.zeroExp) :
    nonzeroFiniteFloats F = (finiteFloats F)[|{n | n ≠ F.zeroExp ∧ n ≠ (F.zeroExp : ℤ) + 1}] := by
  obtain ⟨h1, h2, -, -⟩ := FiniteFloats.ends_eq F hZ
  unfold nonzeroFiniteFloats finiteFloats uniformFloatInclusiveRange uniformTwoRanges uniformIcc
  rw [h1, h2]
  refine (cond_uniformOfFinset _ _ _ (fun k => ?_) ⟨1, ?_⟩).symm
  · simp only [mem_union, mem_Icc, Set.mem_ofPred_eq]; omega
  · simp only [mem_union, mem_Icc]; omega

/-- **The raw moments**: `m_p` for even `p`, `0` for odd `p`. -/
theorem moment_eq (hZ : 2 ≤ F.zeroExp) {p : ℕ} (hp : p ≠ 0) :
    ∫ n, F.ordVal n ^ p ∂(nonzeroFiniteFloats F)
      = (1 + (-1) ^ p) / 2 * F.positiveFiniteMoment p := by
  have hZ1 : (F.zeroExp : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ F.zeroExp := by exact_mod_cast hZ
    linarith
  have htot : (UniformTwoRanges.total 1 ((F.zeroExp : ℤ) - 1) (F.zeroExp + 2) (2 * F.zeroExp) : ℝ)
      = 2 * ((F.zeroExp : ℝ) - 1) := by
    rw [show UniformTwoRanges.total 1 ((F.zeroExp : ℤ) - 1) (F.zeroExp + 2) (2 * F.zeroExp)
      = 2 * (F.zeroExp - 1) by unfold UniformTwoRanges.total count; omega]
    push_cast [Nat.cast_sub (show 1 ≤ F.zeroExp by omega)]
    ring
  unfold nonzeroFiniteFloats positiveFiniteMoment
  rw [UniformTwoRanges.integral_eq (by omega), F.sum_ordVal_pow (by omega),
    F.sum_ordVal_pow (by omega), htot]
  unfold ordPowSum
  rw [show ((F.zeroExp : ℤ) - 1 + 1 - F.zeroExp - 1).natAbs = 1 by omega,
    show ((1 : ℤ) - F.zeroExp - 1).natAbs = F.zeroExp by omega,
    show ((2 : ℤ) * F.zeroExp + 1 - F.zeroExp - 1).natAbs = F.zeroExp by omega,
    show ((F.zeroExp : ℤ) + 2 - F.zeroExp - 1).natAbs = 1 by omega,
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    ite_eq_left (by omega), F.magPowSum_at_one hp]
  field_simp
  ring

/-- **The mean is `0`.** -/
theorem mean_eq (hZ : 2 ≤ F.zeroExp) : ∫ n, F.ordVal n ∂(nonzeroFiniteFloats F) = 0 := by
  have := moment_eq F hZ one_ne_zero
  simpa using this

/-- The central moments are the raw moments. -/
theorem centralMoment_eq (hZ : 2 ≤ F.zeroExp) {p : ℕ} (hp : p ≠ 0) :
    centralMoment F.ordVal p (nonzeroFiniteFloats F)
      = (1 + (-1) ^ p) / 2 * F.positiveFiniteMoment p := by
  unfold centralMoment
  simp only [Pi.pow_apply, Pi.sub_apply]
  rw [mean_eq F hZ]
  simp only [sub_zero]
  exact moment_eq F hZ hp

/-- **The variance** is `m₂`, the second moment of the positive finite floats. -/
theorem variance_eq (hZ : 2 ≤ F.zeroExp) :
    variance F.ordVal (nonzeroFiniteFloats F) = F.positiveFiniteMoment 2 := by
  rw [← centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable,
    centralMoment_eq F hZ two_ne_zero]
  norm_num

/-- **The skewness is `0`.** -/
theorem skewness_eq (hZ : 2 ≤ F.zeroExp) : skewness F.ordVal (nonzeroFiniteFloats F) = 0 := by
  rw [skewness, centralMoment_eq F hZ three_ne_zero]
  norm_num

/-- **The excess kurtosis** is `m₄/m₂² − 3`. -/
theorem excessKurtosis_eq (hZ : 2 ≤ F.zeroExp) :
    excessKurtosis F.ordVal (nonzeroFiniteFloats F)
      = F.positiveFiniteMoment 4 / F.positiveFiniteMoment 2 ^ 2 - 3 := by
  rw [excessKurtosis, stdDev_pow_four, centralMoment_eq F hZ four_ne_zero, variance_eq F hZ]
  norm_num

/-- **The medians** are exactly the reals in `[−u, u]`: the two middle floats are the least
negative and the least positive one. -/
theorem isMedian_iff (hZ : 2 ≤ F.zeroExp) (t : ℝ) :
    IsMedian F.ordVal (nonzeroFiniteFloats F) t ↔ -F.unit ≤ t ∧ t ≤ F.unit := by
  have hcard : #(Icc (1 : ℤ) (F.zeroExp - 1) ∪ Icc ((F.zeroExp : ℤ) + 2) (2 * F.zeroExp))
      = 2 * (F.zeroExp - 1) := by
    rw [UniformTwoRanges.card_eq (by omega)]
    unfold UniformTwoRanges.total count; omega
  unfold IsMedian nonzeroFiniteFloats uniformTwoRanges
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · by_contra hlt
      push Not at hlt
      refine not_half_le_uniformOfFinset (T := Icc 1 ((F.zeroExp : ℤ) - 2)) (fun k hk hkS => ?_)
        (by rw [hcard, Int.card_Icc]; omega) h1
      simp only [mem_union, mem_Icc] at hk ⊢
      have hkt : F.ordVal k ≤ t := hkS
      have hk' : k < (F.zeroExp : ℤ) - 1 := by
        by_contra hge
        have := F.ordVal_monotone (not_lt.mp hge)
        rw [F.ordVal_pred_zero] at this
        linarith
      omega
    · by_contra hlt
      push Not at hlt
      refine not_half_le_uniformOfFinset
        (T := Icc ((F.zeroExp : ℤ) + 3) (2 * F.zeroExp)) (fun k hk hkS => ?_)
        (by rw [hcard, Int.card_Icc]; omega) h2
      simp only [mem_union, mem_Icc] at hk ⊢
      have hkt : t ≤ F.ordVal k := hkS
      have hk' : (F.zeroExp : ℤ) + 2 < k := by
        by_contra hge
        have := F.ordVal_monotone (not_lt.mp hge)
        rw [F.ordVal_succ_zero] at this
        linarith
      omega
  · rintro ⟨h1, h2⟩
    constructor
    · refine half_le_uniformOfFinset (T := Icc 1 ((F.zeroExp : ℤ) - 1)) subset_union_left
        (fun k hk => ?_) (by rw [hcard, Int.card_Icc]; omega) (by rw [hcard]; omega)
      have := F.ordVal_monotone (mem_Icc.mp hk).2
      rw [F.ordVal_pred_zero] at this
      exact this.trans h1
    · refine half_le_uniformOfFinset (T := Icc ((F.zeroExp : ℤ) + 2) (2 * F.zeroExp))
        subset_union_right (fun k hk => ?_) (by rw [hcard, Int.card_Icc]; omega)
        (by rw [hcard]; omega)
      have := F.ordVal_monotone (mem_Icc.mp hk).1
      rw [F.ordVal_succ_zero] at this
      exact h2.trans this

end NonzeroFiniteFloats

end Azurite.Probability
