/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.Cdf.Geometric
public import Azurite.Probability.SpecialFloats
public import Mathlib.Data.Int.Log

@[expose] public section

/-!
# CDFs of the special float generators

**Positive finite floats.**  A float of `special_random_positive_finite_primitive_floats` with
sci-exponent `s` has its value in `[2^s, 2^(s+1))` (`value_bounds`).  So for `t > 0` in the
binade `e = ⌊log₂ t⌋` (`Int.log 2 t`),

  `P(V ≤ t) = ∑_{eₘᵢₙ ≤ s < e} P(s) + P(e) ∑_{j < P(e)} P(p = j + 1 | e) N_j(t)/2^(j−1)`

(`real_value_le`): the exponent law below `e` (the truncated two-sided geometric distribution,
whose CDF is in `Cdf/Geometric.lean`), plus, inside the binade, for each precision the fraction
of its `2^(j−1)` mantissas whose value is `≤ t`.  That count is `N_j(t) = specialCountLe e j t`,
in closed form `[2^e ≤ t]` for `p = 1` and `min(2^(j−1), ⌊(t 2^(j−e) − 2^j + 1)/2⌋₊)` for
`p = j + 1 ≥ 2` (`specialCountLe_eq`).  The strict version (`real_value_lt`, `specialCountLt`,
`min(2^(j−1), ⌈(t 2^(j−e) − 2^j − 1)/2⌉₊)`) gives `P(V < t)`.  Both come from one decomposition
for any down-set of values (`real_value_pred`).

**Signed generators.**  The value CDF of a distribution on the signed sample space is
`specialCdf μ t = P(not NaN and value ≤ t)` for `t : EReal`.  The negative generator is the
reflection (`1 − P(V < −t)`), the nonzero one the fair mixture, the finite one adds the zeros with
probability `z`, and the generators with infinities and `NaN` (`withSpecials`) add their special
values (`specialCdf_*`).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Azurite.Probability

open GeometricZero GeometricUnsignedRange GeometricSignedRange

/-- The number of the mantissas of precision `j + 1` with sci-exponent `e` whose value is at
most `t`. -/
noncomputable def specialCountLe (e : ℤ) (j : ℕ) (t : ℝ) : ℕ :=
  #{x ∈ range (2 ^ (j - 1)) | specialFloatValue (e, j + 1, x) ≤ t}

/-- The number of the mantissas of precision `j + 1` with sci-exponent `e` whose value is below
`t`. -/
noncomputable def specialCountLt (e : ℤ) (j : ℕ) (t : ℝ) : ℕ :=
  #{x ∈ range (2 ^ (j - 1)) | specialFloatValue (e, j + 1, x) < t}

namespace SpecialPositiveFiniteFloats

variable (F : FloatFormat) (mₑ mₚ : ℝ≥0)

/-- The value of a float of precision `j + 1`: `2^e` for `j = 0`, `(2^j + 2x + 1) 2^(e − j)`
otherwise. -/
theorem value_eq (e : ℤ) (j x : ℕ) :
    specialFloatValue (e, j + 1, x) =
      (if j = 0 then 1 else (2 : ℝ) ^ j + 2 * x + 1) * (2 : ℝ) ^ (e - j) := by
  unfold specialFloatValue specialMantissa
  simp only [Nat.add_sub_cancel, add_eq_right]
  rw [show e - ((j + 1 : ℕ) : ℤ) + 1 = e - j by push_cast; ring]
  split_ifs <;> push_cast <;> rfl

/-- **The values with sci-exponent `e` lie in `[2^e, 2^(e+1))`.** -/
theorem value_bounds (e : ℤ) (j x : ℕ) (hx : x < 2 ^ (j - 1)) :
    (2 : ℝ) ^ e ≤ specialFloatValue (e, j + 1, x) ∧
      specialFloatValue (e, j + 1, x) < (2 : ℝ) ^ (e + 1) := by
  rw [value_eq]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (e - j) := zpow_pos (by norm_num) _
  have he : (2 : ℝ) ^ e = (2 : ℝ) ^ j * (2 : ℝ) ^ (e - j) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; ring
  have he1 : (2 : ℝ) ^ (e + 1) = 2 * (2 : ℝ) ^ j * (2 : ℝ) ^ (e - j) := by
    rw [zpow_add_one₀ (by norm_num), he]; ring
  split_ifs with hj
  · subst hj
    rw [he, he1]
    constructor <;> nlinarith
  · have hx' : (x : ℝ) + 1 ≤ (2 : ℝ) ^ (j - 1) := by exact_mod_cast hx
    have hj2 : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by rw [← pow_succ']; congr 1; omega
    rw [he, he1]
    constructor <;> nlinarith

/-- **The probability of a down-set of values**, for a down-set `Q` that contains everything
below `2^e` and nothing from `2^(e+1)` on. -/
theorem real_value_pred (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (Q : ℝ → Prop)
    [DecidablePred Q] (e : ℤ) (hlow : ∀ v, v < (2 : ℝ) ^ e → Q v)
    (hhigh : ∀ v, (2 : ℝ) ^ (e + 1) ≤ v → ¬Q v) :
    (specialPositiveFiniteFloats F mₑ mₚ).real {ω | Q (specialFloatValue ω)} =
      ∑ s ∈ Finset.Ico F.minExp (min e (F.maxExp + 1)), mixedProb F.minExp (F.maxExp + 1) mₑ s +
        if F.minExp ≤ e ∧ e ≤ F.maxExp then
          mixedProb F.minExp (F.maxExp + 1) mₑ e *
            ∑ j ∈ range (F.maxPrecision e), truncProb 1 (F.maxPrecision e + 1) mₚ j *
              (#{x ∈ range (2 ^ (j - 1)) | Q (specialFloatValue (e, j + 1, x))} : ℝ) / 2 ^ (j - 1)
        else 0 := by
  classical
  rw [← integral_indicator_one MeasurableSet.of_discrete, integral_eq F mₑ mₚ hE hM]
  -- the contribution of each sci-exponent
  have hT : ∀ s ∈ Finset.Ico F.minExp (F.maxExp + 1),
      ∑ j ∈ range (F.maxPrecision s), ∑ x ∈ range (2 ^ (j - 1)),
        F.specialWeight mₑ mₚ s j *
          ({ω | Q (specialFloatValue ω)} : Set SpecialFloatIndex).indicator 1 (s, j + 1, x) =
      if s < e then mixedProb F.minExp (F.maxExp + 1) mₑ s
      else if s = e then mixedProb F.minExp (F.maxExp + 1) mₑ e *
        ∑ j ∈ range (F.maxPrecision e), truncProb 1 (F.maxPrecision e + 1) mₚ j *
          (#{x ∈ range (2 ^ (j - 1)) | Q (specialFloatValue (e, j + 1, x))} : ℝ) / 2 ^ (j - 1)
      else 0 := by
    intro s _
    split_ifs with h1 h2
    · -- every value is below `2^e`
      have : ∀ j ∈ range (F.maxPrecision s), ∑ x ∈ range (2 ^ (j - 1)),
          F.specialWeight mₑ mₚ s j *
            ({ω | Q (specialFloatValue ω)} : Set SpecialFloatIndex).indicator 1 (s, j + 1, x) =
          mixedProb F.minExp (F.maxExp + 1) mₑ s * truncProb 1 (F.maxPrecision s + 1) mₚ j := by
        intro j _
        rw [sum_congr rfl fun x hx => by
          rw [Set.indicator_of_mem (show (s, j + 1, x) ∈ {ω | Q (specialFloatValue ω)} from
            hlow _ ((value_bounds s j x (mem_range.1 hx)).2.trans_le
              (zpow_le_zpow_right₀ (by norm_num) (by omega)))), Pi.one_apply, mul_one]]
        rw [sum_const, card_range, nsmul_eq_mul, FloatFormat.specialWeight]
        push_cast
        field_simp
      rw [sum_congr rfl this, ← mul_sum, sum_truncProb_prec, mul_one]
    · subst h2
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [show ∑ x ∈ range (2 ^ (j - 1)), F.specialWeight mₑ mₚ s j *
          ({ω | Q (specialFloatValue ω)} : Set SpecialFloatIndex).indicator 1 (s, j + 1, x) =
          ∑ x ∈ range (2 ^ (j - 1)),
            if Q (specialFloatValue (s, j + 1, x)) then F.specialWeight mₑ mₚ s j else 0 from
          sum_congr rfl fun x _ => by
            by_cases hq : Q (specialFloatValue (s, j + 1, x))
            · rw [Set.indicator_of_mem (show (s, j + 1, x) ∈ {ω | Q (specialFloatValue ω)} from hq),
                Pi.one_apply, mul_one, ite_eq_left_of_eq_true _ _ (eq_true hq)]
            · rw [Set.indicator_of_notMem (show (s, j + 1, x) ∉ {ω | Q (specialFloatValue ω)} from
                hq), mul_zero, ite_eq_right_of_eq_false _ _ (eq_false hq)],
        ← sum_filter, sum_const, nsmul_eq_mul, FloatFormat.specialWeight]
      ring
    · -- every value is at least `2^(e+1)`
      refine sum_eq_zero fun j _ => sum_eq_zero fun x hx => ?_
      rw [Set.indicator_of_notMem (show (s, j + 1, x) ∉ {ω | Q (specialFloatValue ω)} from
        hhigh _ ((zpow_le_zpow_right₀ (by norm_num) (by omega)).trans
          (value_bounds s j x (mem_range.1 hx)).1)), mul_zero]
  rw [sum_congr rfl hT, sum_ite, sum_ite, sum_const_zero, add_zero]
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext s
    simp only [mem_filter, Finset.mem_Ico, lt_min_iff]
    omega
  · split_ifs with he
    · rw [show (filter (fun s => s = e) (filter (fun s => ¬s < e) (Finset.Ico F.minExp
          (F.maxExp + 1)))) = {e} by
        ext s; simp only [mem_filter, Finset.mem_Ico, mem_singleton]; omega, sum_singleton]
    · rw [show (filter (fun s => s = e) (filter (fun s => ¬s < e) (Finset.Ico F.minExp
          (F.maxExp + 1)))) = ∅ by
        ext s; simp only [mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false]; omega,
        sum_empty]

/-- `2^⌊log₂ t⌋ ≤ t < 2^(⌊log₂ t⌋ + 1)` for `t > 0`. -/
theorem log_bounds {t : ℝ} (ht : 0 < t) :
    (2 : ℝ) ^ Int.log 2 t ≤ t ∧ t < (2 : ℝ) ^ (Int.log 2 t + 1) :=
  ⟨by exact_mod_cast Int.zpow_log_le_self (b := 2) (by norm_num) ht,
    by exact_mod_cast Int.lt_zpow_succ_log_self (b := 2) (by norm_num) t⟩

/-- **The CDF of the value** of `special_random_positive_finite_primitive_floats` at `t > 0`,
`e = ⌊log₂ t⌋`: the exponent law below `e`, plus the mantissas `≤ t` in the binade `e`. -/
theorem real_value_le (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) {t : ℝ} (ht : 0 < t) :
    (specialPositiveFiniteFloats F mₑ mₚ).real {ω | specialFloatValue ω ≤ t} =
      ∑ s ∈ Finset.Ico F.minExp (min (Int.log 2 t) (F.maxExp + 1)),
        mixedProb F.minExp (F.maxExp + 1) mₑ s +
      if F.minExp ≤ Int.log 2 t ∧ Int.log 2 t ≤ F.maxExp then
        mixedProb F.minExp (F.maxExp + 1) mₑ (Int.log 2 t) *
          ∑ j ∈ range (F.maxPrecision (Int.log 2 t)),
            truncProb 1 (F.maxPrecision (Int.log 2 t) + 1) mₚ j *
              (specialCountLe (Int.log 2 t) j t : ℝ) / 2 ^ (j - 1)
      else 0 := by
  obtain ⟨h1, h2⟩ := log_bounds ht
  exact real_value_pred F mₑ mₚ hE hM (· ≤ t) (Int.log 2 t) (fun v hv => by linarith)
    (fun v hv => by simp only [not_le]; linarith)

/-- **The strict CDF** `P(V < t)` at `t > 0`, `e = ⌊log₂ t⌋`. -/
theorem real_value_lt (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) {t : ℝ} (ht : 0 < t) :
    (specialPositiveFiniteFloats F mₑ mₚ).real {ω | specialFloatValue ω < t} =
      ∑ s ∈ Finset.Ico F.minExp (min (Int.log 2 t) (F.maxExp + 1)),
        mixedProb F.minExp (F.maxExp + 1) mₑ s +
      if F.minExp ≤ Int.log 2 t ∧ Int.log 2 t ≤ F.maxExp then
        mixedProb F.minExp (F.maxExp + 1) mₑ (Int.log 2 t) *
          ∑ j ∈ range (F.maxPrecision (Int.log 2 t)),
            truncProb 1 (F.maxPrecision (Int.log 2 t) + 1) mₚ j *
              (specialCountLt (Int.log 2 t) j t : ℝ) / 2 ^ (j - 1)
      else 0 := by
  obtain ⟨h1, h2⟩ := log_bounds ht
  exact real_value_pred F mₑ mₚ hE hM (· < t) (Int.log 2 t) (fun v hv => by linarith)
    (fun v hv => by simp only [not_lt]; linarith)

/-- Nothing is at or below `0`. -/
theorem real_value_le_of_nonpos (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) {t : ℝ}
    (ht : t ≤ 0) :
    (specialPositiveFiniteFloats F mₑ mₚ).real {ω | specialFloatValue ω ≤ t} = 0 := by
  rw [← integral_indicator_one MeasurableSet.of_discrete, integral_eq F mₑ mₚ hE hM]
  refine sum_eq_zero fun s _ => sum_eq_zero fun j _ => sum_eq_zero fun x hx => ?_
  have := (value_bounds s j x (mem_range.1 hx)).1
  have : (0 : ℝ) < (2 : ℝ) ^ s := zpow_pos (by norm_num) _
  rw [Set.indicator_of_notMem (show (s, j + 1, x) ∉ {ω | specialFloatValue ω ≤ t} by
    simp only [Set.mem_ofPred_eq, not_le]; linarith), mul_zero]

/-- The strict CDF vanishes at and below `0`. -/
theorem real_value_lt_of_nonpos (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) {t : ℝ}
    (ht : t ≤ 0) : (specialPositiveFiniteFloats F mₑ mₚ).real {ω | specialFloatValue ω < t} = 0 :=
  le_antisymm ((measureReal_mono (s₁ := {ω | specialFloatValue ω < t})
    (s₂ := {ω | specialFloatValue ω ≤ t}) fun ω h => by
      simp only [Set.mem_ofPred_eq] at h ⊢; exact h.le).trans
      (real_value_le_of_nonpos F mₑ mₚ hE hM ht).le) measureReal_nonneg

/-! ### The mantissa counts in closed form -/

/-- At precision `1` the only mantissa is `1`, of value `2^e`. -/
theorem specialCountLe_zero (e : ℤ) (t : ℝ) :
    specialCountLe e 0 t = if (2 : ℝ) ^ e ≤ t then 1 else 0 := by
  unfold specialCountLe
  rw [show 2 ^ (0 - 1) = 1 from rfl, range_one, filter_singleton, value_eq]
  simp only [↓reduceIte, one_mul, CharP.cast_eq_zero, sub_zero]
  split_ifs <;> rfl

theorem specialCountLt_zero (e : ℤ) (t : ℝ) :
    specialCountLt e 0 t = if (2 : ℝ) ^ e < t then 1 else 0 := by
  unfold specialCountLt
  rw [show 2 ^ (0 - 1) = 1 from rfl, range_one, filter_singleton, value_eq]
  simp only [↓reduceIte, one_mul, CharP.cast_eq_zero, sub_zero]
  split_ifs <;> rfl

/-- The condition on a mantissa of precision `j + 1 ≥ 2`, scaled to the integers. -/
theorem value_le_iff {e : ℤ} {j : ℕ} (hj : j ≠ 0) (x : ℕ) (t : ℝ) :
    specialFloatValue (e, j + 1, x) ≤ t ↔
      (2 : ℝ) ^ j + 2 * x + 1 ≤ t * (2 : ℝ) ^ ((j : ℤ) - e) := by
  rw [value_eq, ite_eq_right_of_eq_false _ _ (eq_false hj)]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (e - j) := zpow_pos (by norm_num) _
  have hinv : (2 : ℝ) ^ ((j : ℤ) - e) = ((2 : ℝ) ^ (e - j))⁻¹ := by
    rw [← zpow_neg]; congr 1; ring
  rw [hinv, ← div_eq_mul_inv, le_div_iff₀ h2]

theorem value_lt_iff {e : ℤ} {j : ℕ} (hj : j ≠ 0) (x : ℕ) (t : ℝ) :
    specialFloatValue (e, j + 1, x) < t ↔
      (2 : ℝ) ^ j + 2 * x + 1 < t * (2 : ℝ) ^ ((j : ℤ) - e) := by
  rw [value_eq, ite_eq_right_of_eq_false _ _ (eq_false hj)]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (e - j) := zpow_pos (by norm_num) _
  have hinv : (2 : ℝ) ^ ((j : ℤ) - e) = ((2 : ℝ) ^ (e - j))⁻¹ := by
    rw [← zpow_neg]; congr 1; ring
  rw [hinv, ← div_eq_mul_inv, lt_div_iff₀ h2]

/-- **The mantissas `≤ t`** at precision `j + 1 ≥ 2`:
`min(2^(j−1), ⌊(t 2^(j−e) − 2^j + 1)/2⌋₊)`. -/
theorem specialCountLe_eq {e : ℤ} {j : ℕ} (hj : j ≠ 0) (t : ℝ) :
    specialCountLe e j t =
      min (2 ^ (j - 1)) ⌊(t * (2 : ℝ) ^ ((j : ℤ) - e) - 2 ^ j + 1) / 2⌋₊ := by
  unfold specialCountLe
  rw [← card_range (min _ _)]
  congr 1
  ext x
  simp only [mem_filter, mem_range, lt_min_iff, value_le_iff hj]
  refine and_congr_right fun _ => ?_
  set y := (t * (2 : ℝ) ^ ((j : ℤ) - e) - 2 ^ j + 1) / 2
  have key : (2 : ℝ) ^ j + 2 * x + 1 ≤ t * (2 : ℝ) ^ ((j : ℤ) - e) ↔ (x : ℝ) + 1 ≤ y := by
    simp only [y]; constructor <;> intro h <;> linarith
  rw [key, Nat.lt_iff_add_one_le]
  by_cases hy : 0 ≤ y
  · rw [Nat.le_floor_iff hy]; push_cast; rfl
  · rw [Nat.floor_of_nonpos (by linarith)]
    constructor
    · intro h; have := Nat.cast_nonneg (α := ℝ) x; linarith
    · intro h; omega

/-- **The mantissas `< t`** at precision `j + 1 ≥ 2`:
`min(2^(j−1), ⌈(t 2^(j−e) − 2^j − 1)/2⌉₊)`. -/
theorem specialCountLt_eq {e : ℤ} {j : ℕ} (hj : j ≠ 0) (t : ℝ) :
    specialCountLt e j t =
      min (2 ^ (j - 1)) ⌈(t * (2 : ℝ) ^ ((j : ℤ) - e) - 2 ^ j - 1) / 2⌉₊ := by
  unfold specialCountLt
  rw [← card_range (min _ _)]
  congr 1
  ext x
  simp only [mem_filter, mem_range, lt_min_iff, value_lt_iff hj, Nat.lt_ceil]
  refine and_congr_right fun _ => ?_
  constructor <;> intro h <;> linarith

end SpecialPositiveFiniteFloats

/-! ### Signed generators -/

/-- **The CDF of the value of a special float distribution** at a real `t`: the probability that
the float is not `NaN` and its value (`±∞` for the infinities) is at most `t`. -/
noncomputable def specialCdf (μ : Measure SpecialSignedFloatIndex) (t : ℝ) : ℝ :=
  μ.real {ω | ¬specialIsNaN ω ∧ specialSignedFloatEVal ω ≤ (t : EReal)}

namespace SpecialSignedCdf

variable (F : FloatFormat) (mₑ mₚ : ℝ≥0)

/-- `c • μ + d • ν` on a set, in real terms. -/
theorem real_smul_add {Ω : Type*} [MeasurableSpace Ω] {c d : ℝ≥0∞} (hc : c ≠ ⊤) (hd : d ≠ ⊤)
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (S : Set Ω) :
    (c • μ + d • ν).real S = c.toReal * μ.real S + d.toReal * ν.real S := by
  simp only [measureReal_def, add_apply, smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hc (measure_ne_top _ _))
    (ENNReal.mul_ne_top hd (measure_ne_top _ _)), ENNReal.toReal_mul, ENNReal.toReal_mul]

/-- The probability of a set under the image `(σ, ·)` of the positive generator depends only on
the triples of precision at least `1`. -/
theorem real_signedFinite (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (σ : Bool)
    (S : Set SpecialSignedFloatIndex) (S' : Set SpecialFloatIndex)
    (h : ∀ (s : ℤ) (j x : ℕ), ((σ, s, j + 1, x) ∈ S ↔ (s, j + 1, x) ∈ S')) :
    (specialSignedFiniteFloats F mₑ mₚ σ).real S =
      (specialPositiveFiniteFloats F mₑ mₚ).real S' := by
  rw [← integral_indicator_one MeasurableSet.of_discrete,
    ← integral_indicator_one (μ := specialPositiveFiniteFloats F mₑ mₚ) MeasurableSet.of_discrete,
    SpecialSignedFiniteFloats.integral_eq]
  refine SpecialPositiveFiniteFloats.integral_congr_support F mₑ mₚ hE hM fun ω hω => ?_
  obtain ⟨s, p, x⟩ := ω
  obtain ⟨j, rfl⟩ : ∃ j, p = j + 1 := ⟨p - 1, by simp only at hω; omega⟩
  by_cases hm : (σ, s, j + 1, x) ∈ S
  · rw [Set.indicator_of_mem hm, Set.indicator_of_mem ((h s j x).1 hm), Pi.one_apply,
      Pi.one_apply]
  · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt (h s j x).2 hm)]

/-- At a triple of precision `j + 1` the value is `±` the positive value, and it is not `NaN`. -/
theorem mem_cdfSet (σ : Bool) (s : ℤ) (j x : ℕ) (t : ℝ) :
    (σ, s, j + 1, x) ∈ {ω : SpecialSignedFloatIndex |
        ¬specialIsNaN ω ∧ specialSignedFloatEVal ω ≤ (t : EReal)} ↔
      (if σ then 1 else -1) * specialFloatValue (s, j + 1, x) ≤ t := by
  simp only [Set.mem_ofPred_eq, specialIsNaN, specialSignedFloatEVal, specialSignedFloatValue,
    Nat.succ_ne_zero, false_and, not_false_eq_true, true_and, ↓reduceIte, EReal.coe_le_coe_iff]

/-- **`special_random_positive_finite_primitive_floats`** on the signed sample space: the positive
CDF `P(V ≤ t)` (`real_value_le`). -/
theorem specialCdf_signedFinite_true (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (t : ℝ) :
    specialCdf (specialSignedFiniteFloats F mₑ mₚ true) t =
      (specialPositiveFiniteFloats F mₑ mₚ).real {ω | specialFloatValue ω ≤ t} :=
  real_signedFinite F mₑ mₚ hE hM true _ _ fun s j x => by
    rw [mem_cdfSet]; simp

/-- **`special_random_negative_finite_primitive_floats`**: `1 − P(V < −t)` (`real_value_lt`). -/
theorem specialCdf_negativeFinite (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (t : ℝ) :
    specialCdf (specialNegativeFiniteFloats F mₑ mₚ) t =
      1 - (specialPositiveFiniteFloats F mₑ mₚ).real {ω | specialFloatValue ω < -t} := by
  have := SpecialPositiveFiniteFloats.isProbabilityMeasure F mₑ mₚ hE hM
  rw [specialNegativeFiniteFloats_eq, specialCdf,
    real_signedFinite F mₑ mₚ hE hM false _ {ω | specialFloatValue ω < -t}ᶜ fun s j x => by
      rw [mem_cdfSet]
      simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, Set.mem_compl_iff,
        Set.mem_ofPred_eq, not_lt]
      constructor <;> intro h <;> linarith,
    probReal_compl_eq_one_sub MeasurableSet.of_discrete]

/-- **`special_random_nonzero_finite_primitive_floats`**: the fair mixture
`(P(V ≤ t) + 1 − P(V < −t))/2`. -/
theorem specialCdf_nonzeroFinite (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) (t : ℝ) :
    specialCdf (specialNonzeroFiniteFloats F mₑ mₚ) t =
      ((specialPositiveFiniteFloats F mₑ mₚ).real {ω | specialFloatValue ω ≤ t} + 1 -
        (specialPositiveFiniteFloats F mₑ mₚ).real {ω | specialFloatValue ω < -t}) / 2 := by
  have := SpecialSignedFiniteFloats.isProbabilityMeasure F mₑ mₚ hE hM true
  have := SpecialSignedFiniteFloats.isProbabilityMeasure F mₑ mₚ hE hM false
  have h1 := specialCdf_signedFinite_true F mₑ mₚ hE hM t
  have h2 := specialCdf_negativeFinite F mₑ mₚ hE hM t
  rw [specialNegativeFiniteFloats_eq] at h2
  unfold specialCdf at h1 h2 ⊢
  rw [specialNonzeroFiniteFloats, real_smul_add (by simp) (by simp)]
  change (2⁻¹ : ℝ≥0∞).toReal * (specialSignedFiniteFloats F mₑ mₚ true).real _ +
    (2⁻¹ : ℝ≥0∞).toReal * (specialSignedFiniteFloats F mₑ mₚ false).real _ = _
  rw [h1, h2, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

/-- **`special_random_finite_primitive_floats`** with zero probability `z ∈ [0, 1]`:
`(1 − z) F_nonzero(t) + z [0 ≤ t]`. -/
theorem specialCdf_finite (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) {z : ℝ} (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) (t : ℝ) :
    specialCdf (specialFiniteFloats F mₑ mₚ z) t =
      (1 - z) * specialCdf (specialNonzeroFiniteFloats F mₑ mₚ) t + if 0 ≤ t then z else 0 := by
  have := SpecialNonzeroFiniteFloats.isProbabilityMeasure F mₑ mₚ hE hM
  have hzero : ∀ σ, (specialZero σ ∈ {ω : SpecialSignedFloatIndex |
      ¬specialIsNaN ω ∧ specialSignedFloatEVal ω ≤ (t : EReal)}) ↔ 0 ≤ t := by
    intro σ
    simp only [Set.mem_ofPred_eq, specialZero, specialIsNaN, specialSignedFloatEVal, ↓reduceIte,
      nonpos_iff_eq_zero, OfNat.ofNat_ne_zero, and_false, not_false_eq_true, true_and]
    exact_mod_cast Iff.rfl
  unfold specialCdf
  set S := {ω : SpecialSignedFloatIndex | ¬specialIsNaN ω ∧ specialSignedFloatEVal ω ≤ (t : EReal)}
  have hfin : ∀ (c : ℝ) (μ : Measure SpecialSignedFloatIndex) [IsFiniteMeasure μ],
      ENNReal.ofReal c * μ S ≠ ⊤ := fun c μ _ =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [specialFiniteFloats, measureReal_def, add_apply, add_apply, smul_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hfin _ _, hfin _ _⟩) (hfin _ _),
    ENNReal.toReal_add (hfin _ _) (hfin _ _), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith),
    ← measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Measure.dirac_apply' _ MeasurableSet.of_discrete]
  by_cases ht : 0 ≤ t
  · rw [Set.indicator_of_mem ((hzero true).2 ht), Set.indicator_of_mem ((hzero false).2 ht),
      ite_eq_left_of_eq_true _ _ (eq_true ht)]
    simp only [Pi.one_apply, ENNReal.toReal_one]
    ring
  · rw [Set.indicator_of_notMem (mt (hzero true).1 ht),
      Set.indicator_of_notMem (mt (hzero false).1 ht), ite_eq_right_of_eq_false _ _ (eq_false ht)]
    simp

/-! ### With infinities and `NaN` -/

/-- Which special values are counted: `−∞` always, the zeros from `0` on, never `+∞` or `NaN`. -/
theorem mem_cdfSet_special (t : ℝ) :
    (specialInfinity true ∉ {ω : SpecialSignedFloatIndex |
        ¬specialIsNaN ω ∧ specialSignedFloatEVal ω ≤ (t : EReal)}) ∧
    (specialInfinity false ∈ {ω : SpecialSignedFloatIndex |
        ¬specialIsNaN ω ∧ specialSignedFloatEVal ω ≤ (t : EReal)}) ∧
    (specialNaN ∉ {ω : SpecialSignedFloatIndex |
        ¬specialIsNaN ω ∧ specialSignedFloatEVal ω ≤ (t : EReal)}) ∧
    ∀ σ, (specialZero σ ∈ {ω : SpecialSignedFloatIndex |
        ¬specialIsNaN ω ∧ specialSignedFloatEVal ω ≤ (t : EReal)} ↔ 0 ≤ t) := by
  refine ⟨?_, ?_, ?_, fun σ => ?_⟩
  · simp [specialInfinity, specialIsNaN, specialSignedFloatEVal]
  · simp [specialInfinity, specialIsNaN, specialSignedFloatEVal]
  · simp [specialNaN, specialIsNaN]
  · simp only [Set.mem_ofPred_eq, specialZero, specialIsNaN, specialSignedFloatEVal, ↓reduceIte,
      nonpos_iff_eq_zero, OfNat.ofNat_ne_zero, and_false, not_false_eq_true, true_and]
    exact_mod_cast Iff.rfl

/-- **`special_random_positive_primitive_floats`** with probability `q ∈ [0, 1]` of `+∞`:
`(1 − q) P(V ≤ t)`. -/
theorem specialCdf_positive (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (t : ℝ) :
    specialCdf (specialPositiveFloats F mₑ mₚ q) t =
      (1 - q) * (specialPositiveFiniteFloats F mₑ mₚ).real {ω | specialFloatValue ω ≤ t} := by
  have := SpecialSignedFiniteFloats.isProbabilityMeasure F mₑ mₚ hE hM true
  have h1 := specialCdf_signedFinite_true F mₑ mₚ hE hM t
  unfold specialCdf at h1 ⊢
  rw [specialPositiveFloats, WithSpecials.real_eq hq0 hq1 MeasurableSet.of_discrete, h1,
    sum_singleton, Set.indicator_of_notMem (mem_cdfSet_special t).1]
  simp

/-- **`special_random_negative_primitive_floats`** with probability `q ∈ [0, 1]` of `−∞`:
`(1 − q)(1 − P(V < −t)) + q`. -/
theorem specialCdf_negative (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (t : ℝ) :
    specialCdf (specialNegativeFloats F mₑ mₚ q) t =
      (1 - q) * (1 - (specialPositiveFiniteFloats F mₑ mₚ).real {ω | specialFloatValue ω < -t}) +
        q := by
  have := SpecialSignedFiniteFloats.isProbabilityMeasure F mₑ mₚ hE hM false
  have h1 := specialCdf_negativeFinite F mₑ mₚ hE hM t
  rw [specialNegativeFiniteFloats_eq] at h1
  unfold specialCdf at h1 ⊢
  rw [specialNegativeFloats, WithSpecials.real_eq hq0 hq1 MeasurableSet.of_discrete, h1,
    sum_singleton, Set.indicator_of_mem (mem_cdfSet_special t).2.1]
  simp

/-- **`special_random_nonzero_primitive_floats`** with probability `q ∈ [0, 1]` of an infinity:
`(1 − q) F_nonzero(t) + q/2`. -/
theorem specialCdf_nonzero (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (t : ℝ) :
    specialCdf (specialNonzeroFloats F mₑ mₚ q) t =
      (1 - q) * specialCdf (specialNonzeroFiniteFloats F mₑ mₚ) t + q / 2 := by
  have := SpecialNonzeroFiniteFloats.isProbabilityMeasure F mₑ mₚ hE hM
  unfold specialCdf
  rw [specialNonzeroFloats, WithSpecials.real_eq hq0 hq1 MeasurableSet.of_discrete,
    sum_pair (by decide), Set.indicator_of_notMem (mem_cdfSet_special t).1,
    Set.indicator_of_mem (mem_cdfSet_special t).2.1,
    show #({specialInfinity true, specialInfinity false} : Finset SpecialSignedFloatIndex) = 2 by
      decide]
  simp only [Pi.one_apply, zero_add, mul_one, Nat.cast_ofNat]

/-- **`special_random_primitive_floats`** with probability `q ∈ [0, 1]` of a special value (each
of `±0`, `±∞`, `NaN` with probability `q/5`): `(1 − q) F_nonzero(t) + q (1 + 2[0 ≤ t])/5`. -/
theorem specialCdf_all (hE : 2 ≤ F.expWidth) (hM : 1 ≤ F.mantWidth) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (t : ℝ) :
    specialCdf (specialFloats F mₑ mₚ q) t =
      (1 - q) * specialCdf (specialNonzeroFiniteFloats F mₑ mₚ) t +
        q * (1 + if 0 ≤ t then 2 else 0) / 5 := by
  have := SpecialNonzeroFiniteFloats.isProbabilityMeasure F mₑ mₚ hE hM
  obtain ⟨hpi, hni, hnan, hz⟩ := mem_cdfSet_special t
  unfold specialCdf
  rw [specialFloats, WithSpecials.real_eq hq0 hq1 MeasurableSet.of_discrete, sum_allSpecials,
    card_allSpecials, Set.indicator_of_notMem hpi, Set.indicator_of_mem hni,
    Set.indicator_of_notMem hnan]
  by_cases ht : 0 ≤ t
  · rw [Set.indicator_of_mem ((hz true).2 ht), Set.indicator_of_mem ((hz false).2 ht),
      ite_eq_left_of_eq_true _ _ (eq_true ht)]
    simp only [Pi.one_apply, Nat.cast_ofNat]
    ring
  · rw [Set.indicator_of_notMem (mt (hz true).1 ht), Set.indicator_of_notMem (mt (hz false).1 ht),
      ite_eq_right_of_eq_false _ _ (eq_false ht)]
    simp only [Pi.one_apply, Nat.cast_ofNat]
    ring

end SpecialSignedCdf

end Azurite.Probability
