/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.SumDiv
public import Azurite.AzBigExpFloat.Equiv.Sum
public import Azurite.AzBigExpFloat.Equiv.Div

@[expose] public section

/-!
# Correct rounding of the quotient of a sum

`sumDivPrecRound_eq`: for a positive finite `y`, `sumDivPrecRound xs y p mode` is the rounding of the
quotient of `Spec.sum xs` by the value of `y`.
-/

namespace Azurite.AzBigExpFloat

open RoundingTarget

/-- Rounding down gives the greatest `w`-bit number that is at most `r`. -/
theorem roundVal_floor_isGreatest (w : ℕ) [NeZero w] (r : ℝ) :
    ∃ v : ℝ, (roundVal w .Floor (some (r : EReal))).1.toVal = some (v : EReal) ∧ v ≤ r ∧
      ∀ c : ℝ, ((c : ℝ) : EReal) ∈ floatSet w → c ≤ r → c ≤ v := by
  obtain ⟨v, hv⟩ : ∃ v : ℝ, ((v : ℝ) : EReal) = (roundFloor (floatSet w) r).val := by
    rw [val_roundFloor_floatSet]; exact precisionSet_exists_real _
  refine ⟨v, ?_, ?_, fun c hc hcr => ?_⟩
  · rw [(roundVal_coe w .Floor r).1]; exact congrArg some hv.symm
  · have := (isGreatest_roundFloor (floatSet w) r).1.2
    rw [← hv] at this
    exact EReal.coe_le_coe_iff.mp this
  · have := (isGreatest_roundFloor (floatSet w) r).2 ⟨hc, EReal.coe_le_coe_iff.mpr hcr⟩
    rw [← hv] at this
    exact EReal.coe_le_coe_iff.mp this

/-- Rounding up gives the least `w`-bit number that is at least `r`. -/
theorem roundVal_ceiling_isLeast (w : ℕ) [NeZero w] (r : ℝ) :
    ∃ v : ℝ, (roundVal w .Ceiling (some (r : EReal))).1.toVal = some (v : EReal) ∧ r ≤ v ∧
      ((v : ℝ) : EReal) ∈ floatSet w ∧
      ∀ c : ℝ, ((c : ℝ) : EReal) ∈ floatSet w → r ≤ c → v ≤ c := by
  obtain ⟨v, hv⟩ : ∃ v : ℝ, ((v : ℝ) : EReal) = (roundCeiling (floatSet w) r).val := by
    rw [val_roundCeiling_floatSet]; exact precisionSet_exists_real _
  refine ⟨v, ?_, ?_, hv ▸ (roundCeiling _ _).property, fun c hc hcr => ?_⟩
  · rw [(roundVal_coe w .Ceiling r).1]; exact congrArg some hv.symm
  · have := (isLeast_roundCeiling (floatSet w) r).1.2
    rw [← hv] at this
    exact EReal.coe_le_coe_iff.mp this
  · have := (isLeast_roundCeiling (floatSet w) r).2 ⟨hc, EReal.coe_le_coe_iff.mpr hcr⟩
    rw [← hv] at this
    exact EReal.coe_le_coe_iff.mp this

/-- A real `w`-bit number is an integer of at most `w` bits times a power of two. -/
theorem exists_int_mul_zpow_of_mem_floatSet {w : ℕ} {c : ℝ} (hc : ((c : ℝ) : EReal) ∈ floatSet w) :
    ∃ k j : ℤ, |k| ≤ 2 ^ w ∧ c = (k : ℝ) * 2 ^ j := by
  obtain ⟨x, hp, hx⟩ := hc
  cases x with
  | nan => simp at hx
  | infinity s => cases s <;> simp at hx
  | zero =>
    rw [toVal_zero, Option.some.injEq, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at hx
    exact ⟨0, 0, by simp, by simp [← hx]⟩
  | finite s e q m hv =>
    rw [toVal_finite, Option.some.injEq, EReal.coe_eq_coe_iff] at hx
    obtain rfl : q = w := by simpa [precision?] using hp
    obtain ⟨k, h, hk⟩ := finiteVal_eq_int_mul_prec s e hv
    exact ⟨k, _, hk.le, hx ▸ h⟩

/-- The product of a number of `w` bits and a finite float of precision `q` has `w + q` bits. -/
theorem mul_fval_mem_floatSet {w : ℕ} [NeZero w] {c : ℝ} (hc : ((c : ℝ) : EReal) ∈ floatSet w)
    {y : AzBigExpFloat} (hy : y.isFinite = true) :
    ((c * fval y : ℝ) : EReal) ∈ floatSet (w + y.precision?.getD 0) := by
  obtain ⟨k, j, hk, rfl⟩ := exists_int_mul_zpow_of_mem_floatSet hc
  have : NeZero (w + y.precision?.getD 0) := ⟨by have := NeZero.ne w; omega⟩
  obtain ⟨k', j', hk', h'⟩ : ∃ k' j' : ℤ, |k'| ≤ 2 ^ (y.precision?.getD 0)
      ∧ fval y = (k' : ℝ) * 2 ^ j' := by
    cases y with
    | nan => simp [isFinite] at hy
    | infinity s => simp [isFinite] at hy
    | zero => exact ⟨0, 0, by simp, by simp [fval]⟩
    | finite s e q m hv =>
      obtain ⟨k', h, hk'⟩ := finiteVal_eq_int_mul_prec s e hv
      exact ⟨k', _, hk'.le, h⟩
  have h2 : ((k : ℝ) * 2 ^ j * fval y) = ((k * k' : ℤ) : ℝ) * 2 ^ (j + j') := by
    rw [h', zpow_add₀ (by norm_num)]; push_cast; ring
  rw [h2]
  refine mem_floatSet_mul_zpow _ _ _ ?_
  rw [abs_mul, pow_add]
  exact mul_le_mul hk hk' (abs_nonneg _) (by positivity)

/-- **The quotient of a sum is correctly rounded.** -/
theorem sumDivPrecRound_eq (xs : List AzBigExpFloat) {y : AzBigExpFloat} (hy : y.isFinite = true)
    (hy0 : 0 < fval y) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    sumDivPrecRound xs y p mode
      = roundVal p mode ((Spec.sum xs).bind fun s => Spec.div s ((fval y : ℝ) : EReal)) := by
  have hyv := toVal_of_isFinite hy
  have : NeZero (p + 1) := ⟨Nat.succ_ne_zero p⟩
  have : NeZero (p + 1 + y.precision?.getD 0) := ⟨by omega⟩
  have hdiv : ∀ (x : AzBigExpFloat), divPrecRound x y p mode
      = roundVal p mode (x.toVal.bind fun s => Spec.div s ((fval y : ℝ) : EReal)) := fun x => by
    rw [divPrecRound_eq_liftVal₂]
    unfold liftVal₂
    rw [hyv]
    rfl
  unfold sumDivPrecRound
  dsimp only
  rw [sumPrecRound_eq, sumPrecRound_eq]
  generalize Spec.sum xs = v
  cases v with
  | none =>
    rw [roundVal_none, ite_eq_left rfl, hdiv]
    rfl
  | some a =>
    induction a using EReal.rec with
    | bot =>
      rw [show (some ⊥ : Option EReal) = some (if false then ⊤ else ⊥) from rfl, roundVal_inf,
        ite_eq_left rfl, hdiv]
      rfl
    | top =>
      rw [show (some ⊤ : Option EReal) = some (if true then ⊤ else ⊥) from rfl, roundVal_inf,
        ite_eq_left rfl, hdiv]
      rfl
    | coe r =>
      set w := p + 1 + y.precision?.getD 0 with hw
      obtain ⟨l, hl, hlr, hlmax⟩ := roundVal_floor_isGreatest w r
      obtain ⟨h, hh, hrh, -, hhmin⟩ := roundVal_ceiling_isLeast w r
      have htag : (roundVal w .Floor (some (r : EReal))).2 = .eq ↔ l = r := by
        have h1 := (roundVal_coe w .Floor r).1
        rw [hl, Option.some.injEq] at h1
        rw [(roundVal_coe w .Floor r).2, ← h1, compare_eq_iff_eq, EReal.coe_eq_coe_iff]
      split_ifs with heq
      · rw [hdiv, hl, htag.mp heq]
      · have hlr' : l < r := lt_of_le_of_ne hlr fun h => heq (htag.mpr h)
        have hrh' : r < h := by
          refine lt_of_le_of_ne hrh fun hr => ?_
          have hmem : ((r : ℝ) : EReal) ∈ floatSet w := by
            obtain ⟨h', hh', -, hm, -⟩ := roundVal_ceiling_isLeast w r
            rw [hh, Option.some.injEq, EReal.coe_eq_coe_iff] at hh'
            rw [hr, hh']; exact hm
          exact absurd (hlmax r hmem le_rfl) (not_le.mpr hlr')
        have hfl := isFinite_of_toVal_coe hl
        have hfh := isFinite_of_toVal_coe hh
        have hmid : (exactAdd (roundVal w .Floor (some (r : EReal))).1
            (roundVal w .Ceiling (some (r : EReal))).1 >>> (1 : ℕ)).toVal
              = some (((l + h) / 2 : ℝ) : EReal) := by
          rw [toVal_shiftRight_one (isFinite_exactAdd hfl hfh), fval_exactAdd hfl hfh,
            fval_of_toVal_coe hl, fval_of_toVal_coe hh]
        rw [hdiv, hmid, Option.bind_some, Option.bind_some, Spec.div_coe_coe _ _ hy0.ne',
          Spec.div_coe_coe _ _ hy0.ne']
        refine roundVal_congr_of_no_boundary_Ioo p mode _ _ (l / fval y) (h / fval y)
          (by gcongr; linarith) (by gcongr; linarith) (by gcongr) (by gcongr) ?_
        rintro c hc ⟨h1, h2⟩
        rw [div_lt_iff₀ hy0] at h1
        rw [lt_div_iff₀ hy0] at h2
        have hm := mul_fval_mem_floatSet hc hy
        rcases le_total (c * fval y) r with h3 | h3
        · exact absurd (hlmax _ hm h3) (not_le.mpr h1)
        · exact absurd (hhmin _ hm h3) (not_le.mpr h2)

end Azurite.AzBigExpFloat
