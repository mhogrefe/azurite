/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.InfiniteToNaN
public import Azurite.AzBigExpFloat.Equiv.RoundScaled

@[expose] public section

/-!
# Correctness of `infiniteToNaN`

`finiteOrNone v` replaces the infinities of a specification value by `NaN` (`none`).
`infiniteToNaN_roundVal`: rounding `v` and then applying `infiniteToNaN` is rounding
`finiteOrNone v`, since rounding a real never gives an infinity; `infiniteToNaN_liftVal` and
`infiniteToNaN_liftVal₂` restate it for lifted functions.
-/

namespace Azurite.AzBigExpFloat

open RoundingTarget

open Classical in
/-- A specification value with its infinities replaced by `NaN`. -/
noncomputable def finiteOrNone (v : Option EReal) : Option EReal :=
  v.bind fun w => if w = ⊤ ∨ w = ⊥ then none else some w

@[simp] theorem finiteOrNone_coe (r : ℝ) : finiteOrNone (some (r : EReal)) = some (r : EReal) := by
  simp [finiteOrNone]

@[simp] theorem finiteOrNone_none : finiteOrNone none = none := rfl

@[simp] theorem finiteOrNone_top : finiteOrNone (some ⊤) = none := by simp [finiteOrNone]

@[simp] theorem finiteOrNone_bot : finiteOrNone (some ⊥) = none := by simp [finiteOrNone]

/-- Rounding a real never gives an infinity. -/
theorem roundVal_coe_not_infinity (p : ℕ) [NeZero p] (mode : RoundingMode) (r : ℝ) (s : Bool) :
    (roundVal p mode (some (r : EReal))).1 ≠ infinity s := by
  intro h
  have hv := (roundVal_coe p mode r).1
  rw [h, val_round_floatSet] at hv
  have hmem := (RoundingTarget.round (precisionSet 2 p) mode r).2
  rcases hmem with h0 | ⟨m, k, -, -, hk⟩
  · rw [h0] at hv; cases s <;> simp [toVal] at hv
  · rw [← hk] at hv
    cases s
    · exact EReal.bot_ne_coe _ (Option.some.inj hv)
    · exact EReal.top_ne_coe _ (Option.some.inj hv)

theorem infiniteToNaN_roundVal (p : ℕ) [NeZero p] (mode : RoundingMode) (v : Option EReal) :
    infiniteToNaN (roundVal p mode v) = roundVal p mode (finiteOrNone v) := by
  rcases v with _ | w
  · rfl
  induction w using EReal.rec with
  | bot => rw [roundVal_bot, finiteOrNone_bot]; rfl
  | top => rw [roundVal_top, finiteOrNone_top]; rfl
  | coe r =>
    rw [finiteOrNone_coe]
    unfold infiniteToNaN
    split
    · rename_i s h; exact absurd h (roundVal_coe_not_infinity p mode r s)
    · rfl

theorem infiniteToNaN_liftVal (f : EReal → Option EReal) (x : AzBigExpFloat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) :
    infiniteToNaN (liftVal f x p mode) = liftVal (fun v => finiteOrNone (f v)) x p mode := by
  unfold liftVal
  rw [infiniteToNaN_roundVal]
  cases x.toVal <;> rfl

theorem infiniteToNaN_liftVal₂ (f : EReal → EReal → Option EReal) (x y : AzBigExpFloat) (p : ℕ)
    [NeZero p] (mode : RoundingMode) :
    infiniteToNaN (liftVal₂ f x y p mode)
      = liftVal₂ (fun a b => finiteOrNone (f a b)) x y p mode := by
  unfold liftVal₂
  rw [infiniteToNaN_roundVal]
  cases x.toVal <;> cases y.toVal <;> rfl

end Azurite.AzBigExpFloat
