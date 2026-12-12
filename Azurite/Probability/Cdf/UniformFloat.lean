/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.Cdf.Uniform
public import Azurite.Probability.UniformFloatInfinite

@[expose] public section

/-!
# CDFs of the uniform float distributions

The float distributions live on Malachite's ordered representations `0, …, 2Z + 1` (and the
`NaN` slot `2Z + 2` of `random_primitive_floats`).  The CDF of the value is

  `floatCdf F μ t = P(the float is not NaN and its value is ≤ t)`, for `t : EReal`

(`NaN` is not `≤` anything).  Since the values are in order, this is the CDF of the ordered
representation at `F.floorOrd t`, the ordered representation of the largest float `≤ t` (`+0`
for `t = 0`; `−∞` for `t = ⊥`): **`floatCdf_eq`**, `floatCdf F μ t = intCdf μ (F.floorOrd t)`,
for every distribution `μ`.  At the value of a float `n` other than `−0`, `F.floorOrd` is `n`
itself (`floorOrd_ordEVal`).  For a distribution on finite floats, Mathlib's CDF of the real value
is `floatCdf` (`cdf_map_ordVal`).

With the CDFs of `Cdf/Uniform.lean`, for each generator (`floatCdf_uniformFloatInclusiveRange`,
`floatCdf_uniformFloatRange`, `floatCdf_positiveFiniteFloats`, `floatCdf_negativeFiniteFloats`,
`floatCdf_finiteFloats`, `floatCdf_positiveFloats`, `floatCdf_negativeFloats`, `floatCdf_allFloats`,
`floatCdf_nonzeroFloats`, `floatCdf_nonzeroFiniteFloats`): the number of floats of the range up to
`F.floorOrd t` over the number of floats of the range.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Azurite.Probability

namespace FloatFormat

variable (F : FloatFormat)

/-- The ordered representation of the largest non-`NaN` float with value `≤ t`; `+0` (not
`−0`) for `t = 0`. -/
noncomputable def floorOrd (t : EReal) : ℤ :=
  Nat.findGreatest (fun k => F.ordEVal k ≤ t) F.largestOrd

/-- **The CDF of the value of a float distribution**: the probability that the float is not
`NaN` and its value is at most `t`. -/
noncomputable def floatCdf (μ : Measure ℤ) (t : EReal) : ℝ :=
  μ.real {n | n ≤ F.largestOrd ∧ F.ordEVal n ≤ t}

theorem ordEVal_of_nonpos {n : ℤ} (h : n ≤ 0) : F.ordEVal n = ⊥ := by
  unfold ordEVal
  exact ite_eq_left_of_eq_true _ _ (eq_true h)

theorem floorOrd_nonneg (t : EReal) : 0 ≤ F.floorOrd t := Nat.cast_nonneg _

theorem floorOrd_le (t : EReal) : F.floorOrd t ≤ F.largestOrd := by
  unfold floorOrd
  exact_mod_cast Nat.findGreatest_le _

/-- `F.floorOrd t` is the threshold: a float is `≤ t` iff it is at most `F.floorOrd t`. -/
theorem ordEVal_le_iff (t : EReal) {n : ℤ} (h0 : 0 ≤ n) (hL : n ≤ F.largestOrd) :
    F.ordEVal n ≤ t ↔ n ≤ F.floorOrd t := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hk : k ≤ F.largestOrd := by exact_mod_cast hL
  unfold floorOrd
  constructor
  · intro h
    exact_mod_cast Nat.le_findGreatest hk h
  · intro h
    have hs : F.ordEVal (Nat.findGreatest (fun k => F.ordEVal k ≤ t) F.largestOrd) ≤ t :=
      Nat.findGreatest_spec (P := fun k : ℕ => F.ordEVal k ≤ t) (m := 0) (Nat.zero_le _)
        (by show F.ordEVal ((0 : ℕ) : ℤ) ≤ t; rw [Nat.cast_zero, F.ordEVal_zero]; exact bot_le)
    exact (F.ordEVal_monotone h).trans hs

/-- **The CDF of the value is the CDF of the ordered representation at `F.floorOrd t`.** -/
theorem floatCdf_eq (μ : Measure ℤ) (t : EReal) : F.floatCdf μ t = intCdf μ (F.floorOrd t) := by
  unfold floatCdf intCdf
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_Iic]
  by_cases h0 : n < 0
  · rw [F.ordEVal_of_nonpos h0.le]
    have := F.floorOrd_nonneg t
    exact ⟨fun _ => by omega, fun _ => ⟨by omega, bot_le⟩⟩
  by_cases hL : n ≤ F.largestOrd
  · rw [F.ordEVal_le_iff t (by omega) hL]
    exact ⟨fun h => h.2, fun h => ⟨hL, h⟩⟩
  · have := F.floorOrd_le t
    exact ⟨fun h => absurd h.1 hL, fun h => by omega⟩

/-- Distinct floats have distinct values, except `−0` and `+0`. -/
theorem ordVal_lt {n m : ℤ} (h : n < m) (hz : ¬(n = F.zeroExp ∧ m = F.zeroExp + 1)) :
    F.ordVal n < F.ordVal m := by
  have hmag : ∀ {k k' : ℕ}, k < k' → F.mag k < F.mag k' := fun hk =>
    mul_lt_mul_of_pos_left (by exact_mod_cast F.magUnits_strictMono hk) F.unit_pos
  unfold ordVal
  by_cases h1 : n ≤ F.zeroExp <;> by_cases h2 : m ≤ F.zeroExp
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
      neg_lt_neg_iff]
    exact hmag (by omega)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
    by_cases hn : n = F.zeroExp
    · have hm : (0 : ℕ) < (m - F.zeroExp - 1).toNat := by omega
      rw [hn, sub_self, Int.toNat_zero, (F.mag_eq_zero_iff 0).2 rfl, neg_zero]
      exact (F.mag_eq_zero_iff 0).2 rfl ▸ hmag hm
    · have hn' : (0 : ℕ) < (F.zeroExp - n).toNat := by omega
      have := hmag hn'
      rw [(F.mag_eq_zero_iff 0).2 rfl] at this
      linarith [F.mag_nonneg (m - F.zeroExp - 1).toNat]
  · omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
    exact hmag (by omega)

/-- **At the value of a float other than `−0`, `F.floorOrd` is the float itself.** -/
theorem floorOrd_ordEVal {n : ℤ} (h0 : 0 ≤ n) (hL : n ≤ F.largestOrd) (hz : n ≠ F.zeroExp) :
    F.floorOrd (F.ordEVal n) = n := by
  have h1 := (F.ordEVal_le_iff (F.ordEVal n) h0 hL).1 le_rfl
  refine le_antisymm ?_ h1
  by_contra hc
  push Not at hc
  have hm := (F.ordEVal_le_iff (F.ordEVal n) (by omega) (F.floorOrd_le _)).2 le_rfl
  set m := F.floorOrd (F.ordEVal n)
  have hmL := F.floorOrd_le (F.ordEVal n)
  -- `n < m`, both in range: the value of `m` is larger unless `n = 0` or `m` is `+∞`
  have hn0 : 0 < n := by
    rcases eq_or_lt_of_le h0 with h | h
    · exfalso
      rw [← h, F.ordEVal_zero] at hm
      rcases eq_or_lt_of_le (show m ≤ F.largestOrd from hmL) with hm' | hm'
      · rw [hm', F.ordEVal_largestOrd] at hm; exact absurd hm (by simp)
      · rw [F.ordEVal_of_finite (by omega) hm'] at hm; exact absurd hm (by simp)
    · exact h
  have hnL : n < F.largestOrd := by omega
  rcases eq_or_lt_of_le (show m ≤ F.largestOrd from hmL) with hm' | hm'
  · rw [hm', F.ordEVal_largestOrd, F.ordEVal_of_finite hn0 hnL] at hm
    exact absurd hm (by simp)
  · rw [F.ordEVal_of_finite (by omega) hm', F.ordEVal_of_finite hn0 hnL, EReal.coe_le_coe_iff]
      at hm
    exact absurd hm (not_le.2 (F.ordVal_lt hc (fun h => hz h.1)))

/-- **Mathlib's CDF of the real value**, for a distribution on finite floats. -/
theorem cdf_map_ordVal (μ : Measure ℤ) [IsProbabilityMeasure μ]
    (hs : μ {n | n ≤ 0 ∨ (F.largestOrd : ℤ) ≤ n} = 0) (x : ℝ) :
    cdf (μ.map F.ordVal) x = F.floatCdf μ x := by
  set S : Set ℤ := {n | n ≤ 0 ∨ (F.largestOrd : ℤ) ≤ n}
  have hS : μ Sᶜᶜ = 0 := by rwa [compl_compl]
  rw [cdf_eq_real, measureReal_def, Measure.map_apply (measurable_of_countable _)
    measurableSet_Iic, floatCdf, measureReal_def, ← measure_inter_conull hS,
    ← measure_inter_conull (μ := μ)
      (s := ({n | n ≤ (F.largestOrd : ℤ) ∧ F.ordEVal n ≤ (x : EReal)} : Set ℤ)) hS]
  congr 2
  ext n
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, Set.mem_compl_iff,
    S, not_or, not_le]
  constructor
  · rintro ⟨h, h1, h2⟩
    exact ⟨⟨h2.le, by rw [F.ordEVal_of_finite h1 h2]; exact_mod_cast h⟩, h1, h2⟩
  · rintro ⟨⟨_, h⟩, h1, h2⟩
    rw [F.ordEVal_of_finite h1 h2] at h
    exact ⟨by exact_mod_cast h, h1, h2⟩

/-! ### The generators -/

open UniformIcc Cdf

/-- **`random_primitive_float_inclusive_range`**: the floats of `[α, β]` up to `F.floorOrd t`. -/
theorem floatCdf_uniformFloatInclusiveRange (α β : ℤ) (t : EReal) :
    F.floatCdf (uniformFloatInclusiveRange α β) t =
      ((min (F.floorOrd t) β + 1 - α).toNat : ℝ) / count α β := by
  rw [floatCdf_eq, uniformFloatInclusiveRange, intCdf_uniformIcc]

/-- **`random_primitive_float_range`**: the floats of `[α, β)` up to `F.floorOrd t`. -/
theorem floatCdf_uniformFloatRange (α β : ℤ) (t : EReal) :
    F.floatCdf (uniformFloatRange α β) t =
      ((min (F.floorOrd t) (β - 1) + 1 - α).toNat : ℝ) / count α (β - 1) :=
  F.floatCdf_uniformFloatInclusiveRange α (β - 1) t

/-- **`random_positive_finite_primitive_floats`** (`Z ≥ 2`): `(min f (2Z) − Z − 1)⁺/(Z − 1)` for
`f = F.floorOrd t`. -/
theorem floatCdf_positiveFiniteFloats (hZ : 2 ≤ F.zeroExp) (t : EReal) :
    F.floatCdf (positiveFiniteFloats F) t =
      ((min (F.floorOrd t) (2 * F.zeroExp) - F.zeroExp - 1).toNat : ℝ) / ((F.zeroExp : ℝ) - 1) := by
  obtain ⟨h1, h2, -⟩ := PositiveFiniteFloats.ends_eq F hZ
  rw [positiveFiniteFloats, floatCdf_uniformFloatInclusiveRange,
    PositiveFiniteFloats.count_eq F hZ, h1, h2, Nat.cast_sub (by omega), Nat.cast_one]
  congr 3
  ring

/-- **`random_negative_finite_primitive_floats`** (`Z ≥ 2`): `min f (Z − 1)/(Z − 1)`. -/
theorem floatCdf_negativeFiniteFloats (hZ : 2 ≤ F.zeroExp) (t : EReal) :
    F.floatCdf (negativeFiniteFloats F) t =
      ((min (F.floorOrd t) (F.zeroExp - 1) : ℤ) : ℝ) / ((F.zeroExp : ℝ) - 1) := by
  obtain ⟨h1, h2, -⟩ := NegativeFiniteFloats.ends_eq F hZ
  have hf := F.floorOrd_nonneg t
  rw [negativeFiniteFloats, floatCdf_uniformFloatInclusiveRange,
    NegativeFiniteFloats.count_eq F hZ, h1, h2, Nat.cast_sub (by omega), Nat.cast_one,
    toNat_real, show max (min (F.floorOrd t) (F.zeroExp - 1) + 1 - 1) 0 =
      min (F.floorOrd t) (F.zeroExp - 1) by omega]

/-- **`random_primitive_floats`**: `(f + 1)/(2Z + 3)` (the `NaN` slot is never counted). -/
theorem floatCdf_allFloats (t : EReal) :
    F.floatCdf (allFloats F) t = ((F.floorOrd t : ℝ) + 1) / (2 * F.zeroExp + 3) := by
  have hf := F.floorOrd_nonneg t
  have hL := F.floorOrd_le t
  unfold largestOrd at hL
  rw [floatCdf_eq, allFloats, intCdf_uniformIcc, AllFloats.count_eq, toNat_real,
    show max (min (F.floorOrd t) F.nanOrd + 1 - 0) 0 = F.floorOrd t + 1 by unfold nanOrd; omega]
  push_cast
  ring

/-- **`random_positive_primitive_floats`** (`Z ≥ 2`): `(f − Z − 1)⁺/Z`. -/
theorem floatCdf_positiveFloats (t : EReal) :
    F.floatCdf (positiveFloats F) t =
      ((F.floorOrd t - F.zeroExp - 1).toNat : ℝ) / F.zeroExp := by
  have hL := F.floorOrd_le t
  rw [positiveFloats, floatCdf_uniformFloatInclusiveRange, PositiveFloats.count_eq,
    min_eq_left hL]
  unfold posOrd
  congr 3
  ring

/-- **`random_negative_primitive_floats`** (`Z ≥ 2`): `(min f (Z − 1) + 1)/Z`. -/
theorem floatCdf_negativeFloats (hZ : 2 ≤ F.zeroExp) (t : EReal) :
    F.floatCdf (negativeFloats F) t =
      ((min (F.floorOrd t) (F.zeroExp - 1) : ℤ) + 1 : ℝ) / F.zeroExp := by
  have hf := F.floorOrd_nonneg t
  rw [negativeFloats, floatCdf_uniformFloatInclusiveRange, NegativeFloats.count_eq F hZ,
    toNat_real, show max (min (F.floorOrd t) (F.negOrd 1) + 1 - 0) 0 =
      min (F.floorOrd t) (F.zeroExp - 1) + 1 by unfold negOrd; omega]
  push_cast
  ring

/-- **`random_finite_primitive_floats`** (`Z ≥ 2`): `min f (2Z)/(2Z)`. -/
theorem floatCdf_finiteFloats (hZ : 2 ≤ F.zeroExp) (t : EReal) :
    F.floatCdf (finiteFloats F) t =
      ((min (F.floorOrd t) (2 * F.zeroExp) : ℤ) : ℝ) / (2 * F.zeroExp) := by
  have hf := F.floorOrd_nonneg t
  rw [finiteFloats, floatCdf_uniformFloatInclusiveRange, toNat_real,
    show max (min (F.floorOrd t) (F.posOrd (F.zeroExp - 1)) + 1 - F.negOrd (F.zeroExp - 1)) 0 =
      min (F.floorOrd t) (2 * F.zeroExp) by unfold posOrd negOrd; omega,
    show count (F.negOrd (F.zeroExp - 1)) (F.posOrd (F.zeroExp - 1)) = 2 * F.zeroExp by
      unfold count posOrd negOrd; omega]
  push_cast
  ring

/-- **`random_nonzero_primitive_floats`** (`Z ≥ 1`): `(min f (Z − 1) + 1 + (f − Z − 1)⁺)/(2Z + 1)`
(the `NaN` slot is never counted). -/
theorem floatCdf_nonzeroFloats (hZ : 1 ≤ F.zeroExp) (t : EReal) :
    F.floatCdf (nonzeroFloats F) t =
      ((min (F.floorOrd t) (F.zeroExp - 1) : ℤ) + 1 + ((F.floorOrd t - F.zeroExp - 1).toNat : ℝ)) /
        (2 * F.zeroExp + 1) := by
  have hf := F.floorOrd_nonneg t
  have hL := F.floorOrd_le t
  unfold largestOrd at hL
  rw [floatCdf_eq, nonzeroFloats, intCdf_uniformTwoRanges (by omega), UniformTwoRanges.total,
    show count 0 (F.zeroExp - 1) = F.zeroExp by unfold count; omega,
    show count (F.zeroExp + 2) F.nanOrd = F.zeroExp + 1 by unfold count nanOrd; omega,
    Nat.cast_add, toNat_real, toNat_real, toNat_real,
    show max (min (F.floorOrd t) (F.zeroExp - 1) + 1 - 0) 0 =
      min (F.floorOrd t) (F.zeroExp - 1) + 1 by omega,
    show min (F.floorOrd t) F.nanOrd + 1 - (F.zeroExp + 2) = F.floorOrd t - F.zeroExp - 1 by
      unfold nanOrd; omega]
  push_cast
  ring

/-- **`random_nonzero_finite_primitive_floats`** (`Z ≥ 2`):
`(min f (Z − 1) + (min f (2Z) − Z − 1)⁺)/(2Z − 2)`. -/
theorem floatCdf_nonzeroFiniteFloats (hZ : 2 ≤ F.zeroExp) (t : EReal) :
    F.floatCdf (nonzeroFiniteFloats F) t =
      ((min (F.floorOrd t) (F.zeroExp - 1) : ℤ) +
        ((min (F.floorOrd t) (2 * F.zeroExp) - F.zeroExp - 1).toNat : ℝ)) /
          (2 * F.zeroExp - 2) := by
  have hf := F.floorOrd_nonneg t
  rw [floatCdf_eq, nonzeroFiniteFloats, intCdf_uniformTwoRanges (by omega),
    UniformTwoRanges.total,
    show count 1 (F.zeroExp - 1) = F.zeroExp - 1 by unfold count; omega,
    show count (F.zeroExp + 2) (2 * F.zeroExp) = F.zeroExp - 1 by unfold count; omega,
    Nat.cast_add, toNat_real, toNat_real, toNat_real,
    show max (min (F.floorOrd t) (F.zeroExp - 1) + 1 - 1) 0 =
      min (F.floorOrd t) (F.zeroExp - 1) by omega,
    show ((F.zeroExp - 1 + (F.zeroExp - 1) : ℕ) : ℝ) = 2 * F.zeroExp - 2 by
      rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring,
    show min (F.floorOrd t) (2 * (F.zeroExp : ℤ)) + 1 - (F.zeroExp + 2) =
      min (F.floorOrd t) (2 * (F.zeroExp : ℤ)) - F.zeroExp - 1 by ring]

end FloatFormat

end Azurite.Probability
