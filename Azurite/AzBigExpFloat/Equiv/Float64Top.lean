/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Equiv.Float64
public import Azurite.AzBigExpFloat.Equiv.Compare
public import Azurite.AzBigExpFloat.Equiv.Conversion
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux

@[expose] public section

/-!
# `toFloat64` at and above the top binade

`toVal_toUnpacked_normal` covers `|x| < 2^1023`. Here the whole range `|x| ≥ 2^-1022`: the result
is the rounding `R` of `x` to 53 bits when `|R| < 2^1024`, and otherwise the overflow value
`overflowVal64` (`±∞`, or `±` the largest finite value, following `overflowToInfinity`).
-/

namespace Azurite.AzBigExpFloat

open Float.Model (UnpackedFloat Format)
open Float.Model.UnpackedFloat (Sign)
open RoundingTarget

/-- The binary64 overflow value of sign `s` in `mode`: `±∞`, or `±(2^53 − 1) · 2^971`. -/
noncomputable def overflowVal64 (s : Bool) (mode : RoundingMode) : EReal :=
  if overflowToInfinity s mode then (if s then ⊤ else ⊥)
  else (((if s then (1 : ℝ) else -1) * ((2 ^ 53 - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (971 : ℤ) : ℝ) : EReal)

theorem toVal_finishUnpacked_overflowVal (s : Bool) (r t : AzInt) (mode : RoundingMode)
    (hr : r.abs.toNat ≤ 2 ^ 53) (h0 : r.abs ≠ 0)
    (hov : 971 < t.toInt + (if r.abs.toNat = 2 ^ 53 then 1 else 0)) :
    (finishUnpacked s r t mode).toVal = some (overflowVal64 s mode) := by
  unfold finishUnpacked
  simp only []
  rw [ite_eq_right h0]
  have h1 : (1 : AzInt).toInt = 1 := rfl
  have hov' : azIntOfInt 971 <
      (if r.abs.size = 54 then t + 1 else t) := by
    by_cases hc : r.abs.size = 54
    · have h53 : r.abs.toNat = 2 ^ 53 := (size_eq_54_iff r.abs hr).mp hc
      rw [ite_eq_left h53] at hov
      rw [ite_eq_left hc, AzInt.lt_iff_toInt_lt, toInt_azIntOfInt, AzInt.toInt_add, h1]; omega
    · have hne : r.abs.toNat ≠ 2 ^ 53 := fun h => hc ((size_eq_54_iff r.abs hr).mpr h)
      rw [ite_eq_right hne] at hov
      rw [ite_eq_right hc, AzInt.lt_iff_toInt_lt, toInt_azIntOfInt]; omega
  rw [ite_eq_left hov']
  unfold overflowVal64
  cases s <;> cases mode <;>
    simp [overflowToInfinity, UnpackedFloat.toVal, maxFinite64, signOfBool]

/-- **`toUnpacked` from the bottom of the normal range up**: for `|x| ≥ 2^-1022` (`e ≥ −1021`)
the result is the 53-bit rounding `R` of `x` when `|R| < 2^1024`, and the overflow value
otherwise. -/
theorem toVal_toUnpacked_of_normal (s : Bool) (e : AzInt) {p : ℕ} {m : AzNat}
    (hv : FiniteValid p m) (hlo : -1021 ≤ e.toInt) (mode : RoundingMode) :
    (toUnpacked (finite s e p m hv) mode).toVal =
      if |(round (precisionSet 2 53) mode (finiteVal s e m)).val.toReal| < 2 ^ 1024
      then some (round (precisionSet 2 53) mode (finiteVal s e m)).val
      else some (overflowVal64 s mode) := by
  obtain ⟨r, t, hx, htI, hr, hsign⟩ := toUnpacked_finite s e hv mode
  rw [hx]
  have hv0 : finiteVal s e m ≠ 0 := by
    rw [finiteVal_eq_core s e hv]
    exact finiteVal_ne_zero' s e _ (coreSignificand_ne_zero hv)
  have habs : (r.abs.toNat : ℤ) = |r.toInt| := AzInt.abs_toNat_eq r
  have ht : t.toInt = e.toInt - 53 := by rw [htI]; exact max_eq_left (by omega)
  have hscale : precScale 2 53 (finiteVal s e m) = (2 : ℝ) ^ t.toInt := by
    rw [precScale_finiteVal s e hv 53, ht]; rfl
  obtain ⟨hlo', hhi'⟩ := abs_div_precScale_bounds (b := 2) (p := 53) (finiteVal s e m) hv0
  rw [hscale] at hlo' hhi'
  obtain ⟨hb1, hb2⟩ := abs_toInt_round_bounds 53 (by norm_num) mode _ (by simpa using hlo')
    (by simpa using hhi')
  rw [← hr] at hb1 hb2
  have hr53 : r.abs.toNat ≤ 2 ^ 53 := by
    have : (r.abs.toNat : ℤ) ≤ ((2 ^ 53 : ℕ) : ℤ) := by rw [habs]; exact hb2
    exact_mod_cast this
  have hr52 : 2 ^ 52 ≤ r.abs.toNat := by
    have : ((2 ^ 52 : ℕ) : ℤ) ≤ (r.abs.toNat : ℤ) := by rw [habs]; exact hb1
    exact_mod_cast this
  have hR : (round (precisionSet 2 53) mode (finiteVal s e m)).val
      = (((r.toInt : ℝ) * (2 : ℝ) ^ t.toInt : ℝ) : EReal) := by
    rw [val_round_precisionSet mode _ hv0, hscale, ← hr]
  rw [hR, EReal.toReal_coe]
  have hRabs : |(r.toInt : ℝ) * (2 : ℝ) ^ t.toInt| = (r.abs.toNat : ℝ) * (2 : ℝ) ^ t.toInt := by
    rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
    congr 1
    rw [← Int.cast_abs, ← habs, Int.cast_natCast]
  rw [hRabs]
  have hrR53 : (r.abs.toNat : ℝ) ≤ 2 ^ 53 := by exact_mod_cast hr53
  have hrR52 : (2 : ℝ) ^ 52 ≤ (r.abs.toNat : ℝ) := by exact_mod_cast hr52
  by_cases hfit : t.toInt + (if r.abs.toNat = 2 ^ 53 then 1 else 0) ≤ 971
  · have hlt : (r.abs.toNat : ℝ) * (2 : ℝ) ^ t.toInt < 2 ^ 1024 := by
      by_cases hT : t.toInt ≤ 970
      · calc (r.abs.toNat : ℝ) * (2 : ℝ) ^ t.toInt ≤ 2 ^ 53 * (2 : ℝ) ^ (970 : ℤ) :=
              mul_le_mul hrR53 (zpow_le_zpow_right₀ (by norm_num) hT) (by positivity)
                (by positivity)
          _ < 2 ^ 1024 := by
            rw [show (970 : ℤ) = ((970 : ℕ) : ℤ) from rfl, zpow_natCast, ← pow_add]
            exact pow_lt_pow_right₀ (by norm_num) (by norm_num)
      · have hT' : t.toInt = 971 := by split_ifs at hfit <;> omega
        have hne : r.abs.toNat ≠ 2 ^ 53 := by
          intro h; rw [ite_eq_left h] at hfit; omega
        have hle : r.abs.toNat ≤ 2 ^ 53 - 1 := by omega
        have hleR : (r.abs.toNat : ℝ) ≤ 9007199254740991 := by
          exact_mod_cast (by omega : r.abs.toNat ≤ 9007199254740991)
        rw [hT']
        calc (r.abs.toNat : ℝ) * (2 : ℝ) ^ (971 : ℤ) ≤ 9007199254740991 * (2 : ℝ) ^ (971 : ℤ) :=
              mul_le_mul_of_nonneg_right hleR (by positivity)
          _ < 2 ^ 53 * (2 : ℝ) ^ (971 : ℤ) :=
            mul_lt_mul_of_pos_right (by norm_num) (by positivity)
          _ = 2 ^ 1024 := by
            rw [show (971 : ℤ) = ((971 : ℕ) : ℤ) from rfl, zpow_natCast, ← pow_add]
    rw [ite_eq_left hlt, toVal_finishUnpacked s r t mode hr53 hsign hfit]
  · have h0 : r.abs ≠ 0 := fun h => by
      rw [h, AzNat.toNat_zero] at hr52; norm_num at hr52
    have hge : ¬ (r.abs.toNat : ℝ) * (2 : ℝ) ^ t.toInt < 2 ^ 1024 := by
      rw [not_lt]
      by_cases hT : 972 ≤ t.toInt
      · have h1024 : (2 : ℝ) ^ 1024 = 2 ^ 52 * (2 : ℝ) ^ (972 : ℤ) := by
          rw [show (972 : ℤ) = ((972 : ℕ) : ℤ) from rfl, zpow_natCast, ← pow_add]
        calc (2 : ℝ) ^ 1024 = 2 ^ 52 * (2 : ℝ) ^ (972 : ℤ) := h1024
          _ ≤ (r.abs.toNat : ℝ) * (2 : ℝ) ^ t.toInt :=
            mul_le_mul hrR52 (zpow_le_zpow_right₀ (by norm_num) hT) (by positivity)
              (by positivity)
      · have h53 : r.abs.toNat = 2 ^ 53 := by
          by_contra h; rw [ite_eq_right h] at hfit; omega
        have hT' : t.toInt = 971 := by rw [ite_eq_left h53] at hfit; omega
        rw [h53, hT', show (971 : ℤ) = ((971 : ℕ) : ℤ) from rfl, zpow_natCast, Nat.cast_pow,
          Nat.cast_ofNat, ← pow_add]
    rw [ite_eq_right hge, toVal_finishUnpacked_overflowVal s r t mode hr53 h0 (by omega)]

/-- **A positive value at least `2^-1022`**, from any float representing it. -/
theorem toVal_toUnpacked_of_pos (x : AzBigExpFloat) (v : ℝ) (hx : toVal x = some (v : EReal))
    (hv : (2 : ℝ) ^ (-1022 : ℤ) ≤ v) (mode : RoundingMode) :
    (toUnpacked x mode).toVal =
      if |(round (precisionSet 2 53) mode v).val.toReal| < 2 ^ 1024
      then some (round (precisionSet 2 53) mode v).val
      else some (overflowVal64 true mode) := by
  have hvpos : 0 < v := lt_of_lt_of_le (zpow_pos (by norm_num) _) hv
  cases x with
  | nan => simp [toVal] at hx
  | infinity s => cases s <;> simp [toVal] at hx
  | zero =>
    simp [toVal] at hx
    have : (v : EReal) = 0 := hx.symm
    simp at this; linarith
  | finite s e p m hfv =>
    rw [toVal_finite, Option.some.injEq, EReal.coe_eq_coe_iff] at hx
    subst hx
    have hm0 : m ≠ 0 := ne_zero_of_size_pos (by
      rw [hfv.size_eq]; exact lt_of_lt_of_le hfv.pos (le_alignedBits p))
    have hs : s = true := (finiteVal_pos_iff s e m hm0).mp hvpos
    subst hs
    obtain ⟨-, hhi⟩ := abs_finiteVal_bounds true e hfv
    rw [abs_of_pos hvpos] at hhi
    have he : -1021 ≤ e.toInt := by
      by_contra h
      have : (2 : ℝ) ^ e.toInt ≤ (2 : ℝ) ^ (-1022 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith
    exact toVal_toUnpacked_of_normal true e hfv he mode

end Azurite.AzBigExpFloat
