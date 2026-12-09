/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Rounding.Int
public import Azurite.Rounding.NatDivPow
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-!
# Bridge between `natBotSet` and `intSet` rounding

For nonnegative reals, `(round natBotSet mode x).val = (round intSet mode x).val`
as elements of `EReal`. Both targets agree pointwise on the ⌊·⌋ and ⌈·⌉ values
(via `Int.natCast_floor_eq_floor` and `Int.natCast_ceil_eq_ceil`), and both
tiebreakers prefer the even integer at midpoints — adjacent integers always
have different parity, so this resolves uniquely and consistently.

This bridge lets results proved against `natBotSet` (e.g. `AzNat.shiftRightRound`)
extend to `intSet` for nonnegative inputs without re-running the case analysis.
-/

namespace Azurite
open RoundingTarget

/-- Floor agrees on `natBotSet` and `intSet` for `x ≥ 0`. -/
lemma val_roundFloor_natBotSet_eq_intSet (x : ℝ) (hx : 0 ≤ x) :
    (roundFloor natBotSet x).val = (roundFloor intSet x).val := by
  rw [roundFloor_natBotSet_nonneg x hx, val_roundFloor_intSet]
  have h : ((⌊x⌋₊ : ℤ) : ℝ) = ((⌊x⌋ : ℤ) : ℝ) := by
    exact_mod_cast Int.natCast_floor_eq_floor hx
  push_cast at h
  rw [h]

/-- Ceiling agrees on `natBotSet` and `intSet` for `x ≥ 0`. -/
lemma val_roundCeiling_natBotSet_eq_intSet (x : ℝ) (hx : 0 ≤ x) :
    (roundCeiling natBotSet x).val = (roundCeiling intSet x).val := by
  rw [roundCeiling_natBotSet, val_roundCeiling_intSet]
  have h : ((⌈x⌉₊ : ℤ) : ℝ) = ((⌈x⌉ : ℤ) : ℝ) := by
    exact_mod_cast Int.natCast_ceil_eq_ceil hx
  push_cast at h
  rw [h]

/-- Tie agreement: for `x ≥ 0` the two tie choices have the same value.  Either the floor and
ceiling coincide, or they are the neighbors `(⌊x⌋, ⌈x⌉)` in both sets, where both tiebreaks pick
the even one. -/
private lemma natBot_int_tieChoice_agree {x : ℝ} (hx : 0 ≤ x) :
    (tieChoice natBotSet (roundFloor natBotSet x) (roundCeiling natBotSet x)).val
      = (tieChoice intSet (roundFloor intSet x) (roundCeiling intSet x)).val := by
  have hFn : (roundFloor natBotSet x).val = ((⌊x⌋ : ℝ) : EReal) := by
    rw [val_roundFloor_natBotSet_eq_intSet x hx, val_roundFloor_intSet]
  have hCn : (roundCeiling natBotSet x).val = ((⌈x⌉ : ℝ) : EReal) := by
    rw [val_roundCeiling_natBotSet_eq_intSet x hx, val_roundCeiling_intSet]
  rcases eq_or_lt_of_le (Int.floor_le_ceil x) with heq | hlt
  · rw [tieChoice_of_val_eq _ _ _ (by rw [hFn, hCn, heq]),
      tieChoice_of_val_eq _ _ _ (by rw [val_roundFloor_intSet, val_roundCeiling_intSet, heq]),
      hFn, val_roundFloor_intSet]
  · have hab : (⌊x⌋ : ℝ) < (⌈x⌉ : ℝ) := by exact_mod_cast hlt
    rw [val_tieChoice_floor_ceil _ x hFn hCn hab,
      val_tieChoice_floor_ceil _ x (val_roundFloor_intSet x) (val_roundCeiling_intSet x) hab]
    rfl

/-- For `x ≥ 0`, rounding against `natBotSet` and `intSet` give the same value. -/
theorem val_round_natBotSet_eq_intSet (mode : RoundingMode) (x : ℝ) (hx : 0 ≤ x) :
    (round natBotSet mode x).val = (round intSet mode x).val := by
  have hF := val_roundFloor_natBotSet_eq_intSet x hx
  have hC := val_roundCeiling_natBotSet_eq_intSet x hx
  cases mode with
  | Floor => exact hF
  | Ceiling => exact hC
  | Down =>
    show (if 0 ≤ x then roundFloor natBotSet x else roundCeiling natBotSet x).val =
         (if 0 ≤ x then roundFloor intSet x else roundCeiling intSet x).val
    rw [ite_eq_left hx, ite_eq_left hx]; exact hF
  | Up =>
    show (if 0 ≤ x then roundCeiling natBotSet x else roundFloor natBotSet x).val =
         (if 0 ≤ x then roundCeiling intSet x else roundFloor intSet x).val
    rw [ite_eq_left hx, ite_eq_left hx]; exact hC
  | Nearest =>
    show (let F := roundFloor natBotSet x
          let C := roundCeiling natBotSet x
          let dF : EReal := ((x : ℝ) : EReal) - F.val
          let dC : EReal := C.val - ((x : ℝ) : EReal)
          match compare dF dC with
          | .lt => F
          | .gt => C
          | .eq => tieChoice _ F C).val =
         (let F := roundFloor intSet x
          let C := roundCeiling intSet x
          let dF : EReal := ((x : ℝ) : EReal) - F.val
          let dC : EReal := C.val - ((x : ℝ) : EReal)
          match compare dF dC with
          | .lt => F
          | .gt => C
          | .eq => tieChoice _ F C).val
    simp only
    set Fn : ↥natBotSet := roundFloor natBotSet x
    set Cn : ↥natBotSet := roundCeiling natBotSet x
    set Fi : ↥intSet := roundFloor intSet x
    set Ci : ↥intSet := roundCeiling intSet x
    have hFn_val : Fn.val = ((⌊x⌋ : ℝ) : EReal) := by
      change (roundFloor natBotSet x).val = _
      rw [hF, val_roundFloor_intSet]
    have hCn_val : Cn.val = ((⌈x⌉ : ℝ) : EReal) := by
      change (roundCeiling natBotSet x).val = _
      rw [hC, val_roundCeiling_intSet]
    have hFi_val : Fi.val = ((⌊x⌋ : ℝ) : EReal) := val_roundFloor_intSet x
    have hCi_val : Ci.val = ((⌈x⌉ : ℝ) : EReal) := val_roundCeiling_intSet x
    have hFn_eq_Fi : Fn.val = Fi.val := hFn_val.trans hFi_val.symm
    have hCn_eq_Ci : Cn.val = Ci.val := hCn_val.trans hCi_val.symm
    rw [hFn_eq_Fi, hCn_eq_Ci]
    rcases lt_trichotomy (((x : ℝ) : EReal) - Fi.val) (Ci.val - ((x : ℝ) : EReal))
      with h1 | h1 | h1
    · rw [show compare (((x : ℝ) : EReal) - Fi.val) (Ci.val - ((x : ℝ) : EReal)) = .lt
            from compare_lt_iff_lt.mpr h1]
      exact hFn_eq_Fi
    · rw [show compare (((x : ℝ) : EReal) - Fi.val) (Ci.val - ((x : ℝ) : EReal)) = .eq
            from compare_eq_iff_eq.mpr h1]
      exact natBot_int_tieChoice_agree hx
    · rw [show compare (((x : ℝ) : EReal) - Fi.val) (Ci.val - ((x : ℝ) : EReal)) = .gt
            from compare_gt_iff_gt.mpr h1]
      exact hCn_eq_Ci

end Azurite
