/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzFloat.FitFar
public import Azurite.AzFloat.Equiv.Basic
public import Azurite.AzBigExpFloat.Equiv.InfiniteToNaN
public import Azurite.AzBigExpFloat.Equiv.Ziv

@[expose] public section

/-!
# Correctness of `fitFar`

`fitFar_over`, `fitFar_under`: when `r'` and `r` are the roundings of `v'` and `v`, and `v` has the sign
of `v'` and lies farther out (respectively nearer zero), `fitFar` is the fitted `r`.
-/

namespace Azurite.AzFloat

open AzBigExpFloat RoundingTarget

theorem compareInt64_farOver_iff (e : AzInt) :
    e.compareInt64 1073741824 = .gt ↔ 1073741824 < e.toInt := by
  rw [AzInt.compareInt64_eq, compare_gt_iff_gt]
  have : (1073741824 : Int64).toInt = 1073741824 := by decide
  rw [this]

theorem compareInt64_farUnder_iff (e : AzInt) :
    e.compareInt64 (-1073741826) = .lt ↔ e.toInt < -1073741826 := by
  rw [AzInt.compareInt64_eq, compare_lt_iff_lt]
  have : (-1073741826 : Int64).toInt = -1073741826 := by decide
  rw [this]

theorem zpow_mem_floatSet (p : ℕ) [NeZero p] (k : ℤ) : (((2 : ℝ) ^ k : ℝ) : EReal) ∈ floatSet p := by
  have h := mem_floatSet_mul_zpow p 1 k (by rw [abs_one]; exact one_le_pow₀ (by norm_num))
  rwa [Int.cast_one, one_mul] at h

theorem neg_zpow_mem_floatSet (p : ℕ) [NeZero p] (k : ℤ) :
    ((-(2 : ℝ) ^ k : ℝ) : EReal) ∈ floatSet p := by
  have h := mem_floatSet_mul_zpow p (-1) k
    (by rw [abs_neg, abs_one]; exact one_le_pow₀ (by norm_num))
  rwa [Int.cast_neg, Int.cast_one, neg_one_mul] at h

/-- The rounding of a real is a finite float whose value respects the elements of the target. -/
theorem roundVal_real_cases (p : ℕ) [NeZero p] (mode : RoundingMode) (v : ℝ) :
    ∃ f : ℝ, (roundVal p mode (some (v : EReal))).1.toVal = some (f : EReal) ∧
      (∀ c : ℝ, ((c : ℝ) : EReal) ∈ floatSet p → c ≤ v → c ≤ f) ∧
      (∀ c : ℝ, ((c : ℝ) : EReal) ∈ floatSet p → v ≤ c → f ≤ c) := by
  have hv := (roundVal_coe p mode v).1
  obtain ⟨f, hf⟩ : ∃ f : ℝ, ((f : ℝ) : EReal) = (RoundingTarget.round (floatSet p) mode v).val := by
    rw [val_round_floatSet]; exact precisionSet_exists_real _
  refine ⟨f, by rw [hv, hf], fun c hc h => ?_, fun c hc h => ?_⟩
  · have := le_round_of_le (floatSet p) mode hc (EReal.coe_le_coe_iff.mpr h)
    rw [← hf] at this
    exact EReal.coe_le_coe_iff.mp this
  · have := round_le_of_le (floatSet p) mode hc (EReal.coe_le_coe_iff.mpr h)
    rw [← hf] at this
    exact EReal.coe_le_coe_iff.mp this

/-- A float with a nonzero real value is finite and nonzero, with that value. -/
theorem exists_finite_of_toVal {x : AzBigExpFloat} {f : ℝ} (hx : x.toVal = some (f : EReal))
    (hf : f ≠ 0) : ∃ s e q m, ∃ hv : FiniteValid q m, x = .finite s e q m hv ∧ finiteVal s e m = f := by
  cases x with
  | nan => simp at hx
  | infinity s => cases s <;> simp at hx
  | zero =>
    rw [toVal_zero, Option.some.injEq, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at hx
    exact absurd hx.symm hf
  | finite s e q m hv =>
    rw [toVal_finite, Option.some.injEq, EReal.coe_eq_coe_iff] at hx
    exact ⟨s, e, q, m, hv, rfl, hx⟩

theorem sign_of_finiteVal {s : Bool} {e : AzInt} {q : ℕ} {m : AzNat} (hv : FiniteValid q m) :
    s = decide (0 < finiteVal s e m) := by
  cases s
  · have := finiteVal_neg_of_valid (e := e) hv
    simp [this.le]
  · have := finiteVal_pos_of_valid (e := e) hv
    simp [this]

/-- What an overflowing value of sign `s` is fitted to. -/
def overResult (p : ℕ) (mode : RoundingMode) (s : Bool) : AzFloat × Ordering :=
  if overflowsToInfinity s mode then (infinity s, tagAway s true)
  else (⟨maxFiniteBig s p, false, AzBigExpFloat.inRange_mkFinite _ _ _ _ (by decide +kernel)
    (by decide +kernel), fun h => nomatch h⟩, tagAway s false)

/-- What a value of sign `s` far below the smallest positive one is fitted to. -/
def underResult (p : ℕ) (mode : RoundingMode) (s : Bool) : AzFloat × Ordering :=
  if (match mode with | .Nearest => false | _ => underflowsAway s mode) = true then
    (⟨minPositiveBig s p, false, AzBigExpFloat.inRange_mkFinite _ _ _ _ (by decide +kernel)
      (by decide +kernel), fun h => nomatch h⟩, tagAway s true)
  else (zero s, tagAway s false)

variable (p : ℕ) [NeZero p] (mode : RoundingMode)

theorem fitRange_of_over {v : ℝ} (h : overflowBound ≤ |v|) :
    fitRange (roundVal p mode (some (v : EReal))) p mode true = overResult p mode (decide (0 < v)) := by
  have hO : (0 : ℝ) < overflowBound := zpow_pos (by norm_num) _
  obtain ⟨f, hf, h1, h2⟩ := roundVal_real_cases p mode v
  have hfb : overflowBound ≤ |f| ∧ (0 < f ↔ 0 < v) := by
    rcases le_abs.mp h with h | h
    · have : overflowBound ≤ f := h1 _ (zpow_mem_floatSet p _) h
      exact ⟨le_abs.mpr (Or.inl this), by constructor <;> intro <;> linarith⟩
    · have := h2 _ (neg_zpow_mem_floatSet p 1073741823)
        (by show v ≤ -overflowBound; linarith)
      have h3 : f ≤ -overflowBound := this
      clear this
      exact ⟨le_abs.mpr (Or.inr (by linarith)), by constructor <;> intro <;> linarith⟩
  have hf0 : f ≠ 0 := by rintro rfl; rw [abs_zero] at hfb; linarith [hfb.1]
  rcases hr : roundVal p mode (some (v : EReal)) with ⟨b, o⟩
  rw [hr] at hf
  obtain ⟨s, e, q, m, hv, rfl, hval⟩ := exists_finite_of_toVal hf hf0
  have he : e.compareInt64 1073741823 = .gt := by
    rw [compareInt64_max_gt_iff]
    by_contra hc
    have := abs_lt_overflowBound (s := s) hv (not_lt.mp hc)
    rw [hval] at this
    linarith [hfb.1]
  have hs : s = decide (0 < v) := by
    rw [sign_of_finiteVal (s := s) (e := e) hv, hval]
    exact decide_eq_decide.mpr hfb.2
  subst hs
  simp only [fitRange, he, ↓reduceDIte, overResult]

/-- A bound far below the smallest positive value. -/
noncomputable def tinyBound : ℝ := (2 : ℝ) ^ (-1073741826 : ℤ)

theorem fitRange_of_under {v : ℝ} (hv0 : v ≠ 0) (h : |v| ≤ tinyBound) :
    fitRange (roundVal p mode (some (v : EReal))) p mode true
      = underResult p mode (decide (0 < v)) := by
  obtain ⟨f, hf, h1, h2⟩ := roundVal_real_cases p mode v
  obtain ⟨a1, a2⟩ := abs_le.mp h
  have hfb : |f| ≤ tinyBound ∧ f ≠ 0 ∧ (0 < f ↔ 0 < v) := by
    have b1 := h2 _ (zpow_mem_floatSet p (-1073741826)) a2
    have b2 := h1 _ (neg_zpow_mem_floatSet p (-1073741826)) a1
    refine ⟨abs_le.mpr ⟨b2, b1⟩, ?_⟩
    rcases lt_or_gt_of_ne hv0 with hv | hv
    · have h3 := Int.zpow_log_le_self (b := 2) (by norm_num) (neg_pos.mpr hv)
      push_cast at h3
      have h4 := h2 _ (neg_zpow_mem_floatSet p (Int.log 2 (-v))) (by linarith)
      have h5 : (0 : ℝ) < 2 ^ (Int.log 2 (-v)) := zpow_pos (by norm_num) _
      exact ⟨by linarith, by constructor <;> intro <;> linarith⟩
    · have h3 := Int.zpow_log_le_self (b := 2) (by norm_num) hv
      push_cast at h3
      have h4 := h1 _ (zpow_mem_floatSet p (Int.log 2 v)) h3
      have h5 : (0 : ℝ) < 2 ^ (Int.log 2 v) := zpow_pos (by norm_num) _
      exact ⟨by linarith, by constructor <;> intro <;> linarith⟩
  obtain ⟨hfb1, hf0, hfs⟩ := hfb
  rcases hr : roundVal p mode (some (v : EReal)) with ⟨b, o⟩
  rw [hr] at hf
  obtain ⟨s, e, q, m, hv, rfl, hval⟩ := exists_finite_of_toVal hf hf0
  have he : e.toInt ≤ -1073741825 := by
    have h3 := (abs_finiteVal_bounds s e hv).1
    rw [hval] at h3
    have h4 := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (h3.trans hfb1)
    omega
  have e1 : ¬ e.compareInt64 1073741823 = .gt := by rw [compareInt64_max_gt_iff]; omega
  have e2 : e.compareInt64 (-1073741823) = .lt := by rw [compareInt64_min_lt_iff]; omega
  have e3 : (e.compareInt64 (-1073741824) == .eq) = false := by
    rw [beq_eq_false_iff_ne, Ne, compareInt64_eq_iff]; omega
  have hs : s = decide (0 < v) := by
    rw [sign_of_finiteVal (s := s) (e := e) hv, hval]
    exact decide_eq_decide.mpr hfs
  subst hs
  simp only [fitRange, e1, e2, e3, ↓reduceDIte, Bool.false_and, underResult]
  cases mode <;> rfl

theorem overflowBound_le_of_farOver {v : ℝ}
    (h : farOver (roundVal p mode (some (v : EReal))).1 = true) : overflowBound ≤ |v| := by
  obtain ⟨f, hf, h1, h2⟩ := roundVal_real_cases p mode v
  rcases hr : (roundVal p mode (some (v : EReal))).1 with _ | _ | _ | ⟨s, e, q, m, hv⟩ <;>
    rw [hr] at h hf
  · exact absurd h (by simp [farOver])
  · exact absurd h (by simp [farOver])
  · exact absurd h (by simp [farOver])
  rw [toVal_finite, Option.some.injEq, EReal.coe_eq_coe_iff] at hf
  have he : 1073741824 < e.toInt := (compareInt64_farOver_iff e).mp (by simpa [farOver] using h)
  have h3 := (abs_finiteVal_bounds s e hv).1
  rw [hf] at h3
  have h4 : overflowBound < |f| := lt_of_lt_of_le
    (zpow_lt_zpow_right₀ (by norm_num) (by omega)) h3
  by_contra hc
  obtain ⟨c1, c2⟩ := abs_lt.mp (not_le.mp hc)
  exact absurd (abs_le.mpr ⟨h1 _ (neg_zpow_mem_floatSet p 1073741823) c1.le,
    h2 _ (zpow_mem_floatSet p 1073741823) c2.le⟩) (not_le.mpr h4)

theorem le_tinyBound_of_farUnder {v : ℝ}
    (h : farUnder (roundVal p mode (some (v : EReal))).1 = true) : |v| ≤ tinyBound := by
  obtain ⟨f, hf, h1, h2⟩ := roundVal_real_cases p mode v
  rcases hr : (roundVal p mode (some (v : EReal))).1 with _ | _ | _ | ⟨s, e, q, m, hv⟩ <;>
    rw [hr] at h hf
  · exact absurd h (by simp [farUnder])
  · exact absurd h (by simp [farUnder])
  · exact absurd h (by simp [farUnder])
  rw [toVal_finite, Option.some.injEq, EReal.coe_eq_coe_iff] at hf
  have he : e.toInt < -1073741826 := (compareInt64_farUnder_iff e).mp (by simpa [farUnder] using h)
  have h3 := (abs_finiteVal_bounds s e hv).2
  rw [hf] at h3
  have h4 : |f| < tinyBound := lt_of_lt_of_le h3 (zpow_le_zpow_right₀ (by norm_num) (by omega))
  obtain ⟨c1, c2⟩ := abs_lt.mp h4
  by_contra hc
  rcases lt_abs.mp (not_le.mp hc) with hc | hc
  · exact absurd (h1 _ (zpow_mem_floatSet p (-1073741826)) hc.le) (not_le.mpr c2)
  · exact absurd (h2 _ (neg_zpow_mem_floatSet p (-1073741826))
      (by show v ≤ -tinyBound; linarith)) (not_le.mpr c1)

/-- The sign given for a zero does not matter for a nonzero value. -/
theorem fitRange_roundVal_sign {v : ℝ} (hv : v ≠ 0) (s : Bool) :
    fitRange (roundVal p mode (some (v : EReal))) p mode s
      = fitRange (roundVal p mode (some (v : EReal))) p mode true := by
  obtain ⟨f, hf, h1, h2⟩ := roundVal_real_cases p mode v
  have hf0 : f ≠ 0 := by
    rcases lt_or_gt_of_ne hv with hv | hv
    · have h3 := Int.zpow_log_le_self (b := 2) (by norm_num) (neg_pos.mpr hv)
      push_cast at h3
      have h4 := h2 _ (neg_zpow_mem_floatSet p (Int.log 2 (-v))) (by linarith)
      have h5 : (0 : ℝ) < 2 ^ (Int.log 2 (-v)) := zpow_pos (by norm_num) _
      linarith
    · have h3 := Int.zpow_log_le_self (b := 2) (by norm_num) hv
      push_cast at h3
      have h4 := h1 _ (zpow_mem_floatSet p (Int.log 2 v)) h3
      have h5 : (0 : ℝ) < 2 ^ (Int.log 2 v) := zpow_pos (by norm_num) _
      linarith
  rcases hr : roundVal p mode (some (v : EReal)) with ⟨b, o⟩
  rw [hr] at hf
  obtain ⟨s', e, q, m, hv', rfl, -⟩ := exists_finite_of_toVal hf hf0
  rfl

/-- **`fitFar` with `farOver`**: if `v'` overflows, `v` lies beyond it on the same side. -/
theorem fitFar_over {v v' : ℝ} (h : (overflowBound ≤ v' → v' ≤ v) ∧ (v' ≤ -overflowBound → v ≤ v'))
    {r' : AzBigExpFloat × Ordering} {r : Unit → AzBigExpFloat × Ordering}
    (hr' : r' = roundVal p mode (some (v' : EReal))) (hr : r () = roundVal p mode (some (v : EReal))) :
    fitFar farOver r' r p mode = fitRange (roundVal p mode (some (v : EReal))) p mode true := by
  have hO : (0 : ℝ) < overflowBound := zpow_pos (by norm_num) _
  subst hr'
  unfold fitFar
  split_ifs with hf
  · have h1 := overflowBound_le_of_farOver p mode hf
    rcases le_abs.mp h1 with h2 | h2
    · have h3 := h.1 h2
      rw [fitRange_of_over p mode h1, fitRange_of_over p mode (le_abs.mpr (Or.inl (h2.trans h3))),
        decide_eq_true (by linarith : 0 < v'), decide_eq_true (by linarith : 0 < v)]
    · have h3 := h.2 (by linarith)
      rw [fitRange_of_over p mode h1, fitRange_of_over p mode (le_abs.mpr (Or.inr (by linarith))),
        decide_eq_false (by linarith : ¬ 0 < v'), decide_eq_false (by linarith : ¬ 0 < v)]
  · rw [hr]

/-- **`fitFar` with `farUnder`**: `v ≠ 0` has the sign of `v'` and is at most as large in magnitude. -/
theorem fitFar_under {v v' : ℝ} (h : (0 < v ∧ v ≤ v') ∨ (v < 0 ∧ v' ≤ v))
    {r' : AzBigExpFloat × Ordering} {r : Unit → AzBigExpFloat × Ordering}
    (hr' : r' = roundVal p mode (some (v' : EReal))) (hr : r () = roundVal p mode (some (v : EReal))) :
    fitFar farUnder r' r p mode = fitRange (roundVal p mode (some (v : EReal))) p mode true := by
  subst hr'
  unfold fitFar
  split_ifs with hf
  · have h1 := le_tinyBound_of_farUnder p mode hf
    obtain ⟨b1, b2⟩ := abs_le.mp h1
    rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [fitRange_of_under p mode (by linarith) h1, fitRange_of_under p mode h2.ne'
        (abs_le.mpr ⟨by linarith, by linarith⟩), decide_eq_true (by linarith : 0 < v'),
        decide_eq_true h2]
    · rw [fitRange_of_under p mode (by linarith) h1, fitRange_of_under p mode h2.ne
        (abs_le.mpr ⟨by linarith, by linarith⟩), decide_eq_false (by linarith : ¬ 0 < v'),
        decide_eq_false (by linarith : ¬ 0 < v)]
  · rw [hr]

end Azurite.AzFloat
