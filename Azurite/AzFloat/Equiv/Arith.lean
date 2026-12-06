/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzFloat.Equiv.Basic
public import Azurite.AzFloat.Arith
public import Azurite.AzFloat.Conversion
public import Azurite.AzBigExpFloat.Equiv.Add
public import Azurite.AzBigExpFloat.Equiv.Mul
public import Azurite.AzBigExpFloat.Equiv.Div
public import Azurite.AzBigExpFloat.Equiv.Sqrt
public import Azurite.AzBigExpFloat.Equiv.Ziv

@[expose] public section

/-!
# Correctness of the core `AzFloat` operations

Each operation is `fitRange` applied to the correctly rounded unbounded-exponent result, which
the `AzBigExpFloat` theorems identify with `roundVal` of the exact value; with
`toVal_fitRange_finite` (the value is Malachite's overflow/underflow table) and
`tag_fitRange_roundVal` (the `Ordering` compares the result with the exact value) this is the
full specification. The sign of every nonzero rounded result survives `fitRange`, also when it
underflows to `±0`; an exact zero gets the sign given by each operation's rule.
-/

namespace Azurite.AzFloat

open AzBigExpFloat

/-! ### Signs -/

/-- A finite nonzero rounded result keeps its sign through `fitRange` (so an underflow to zero
gives `+0` or `−0` by the sign of the value). -/
theorem signBit?_fitRange_finite (p : ℕ) [NeZero p] (mode : RoundingMode) (zs s : Bool)
    (e : AzInt) (q : ℕ) (m : AzNat) (hv : FiniteValid q m) (o : Ordering) :
    (fitRange (.finite s e q m hv, o) p mode zs).1.signBit? = some s := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  simp only [fitRange]
  split_ifs
  · rfl
  · have hm : AzNat.ofNat (2 ^ p - 1) ≠ 0 := by
      intro h
      have := congrArg AzNat.toNat h
      rw [AzNat.toNat_ofNat, AzNat.toNat_zero] at this
      have := Nat.one_lt_two_pow (Nat.pos_iff_ne_zero.mp hp)
      omega
    show (match maxFiniteBig s p with
      | .nan => none | .infinity s => some s | .zero => some (!false)
      | .finite s _ _ _ _ => some s) = some s
    unfold maxFiniteBig mkFinite
    rw [dite_eq_right hm]
  · show (match minPositiveBig s p with
      | .nan => none | .infinity s => some s | .zero => some (!false)
      | .finite s _ _ _ _ => some s) = some s
    unfold minPositiveBig mkFinite
    rw [dite_eq_right (by decide)]
  · cases s <;> rfl
  · rfl

/-- An exact zero gets the sign `zs` (`true` for `+0`). -/
theorem signBit?_fitRange_zero (p : ℕ) (mode : RoundingMode) (zs : Bool) (o : Ordering) :
    (fitRange (.zero, o) p mode zs).1.signBit? = some zs := by
  cases zs <;> rfl

/-! ### The operations are clamped correct roundings -/

theorem addPrecRound_eq (x y : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    addPrecRound x y p mode
      = fitRange (liftVal₂ Spec.add x.big y.big p mode) p mode (addZeroSign x y mode) := by
  rw [addPrecRound, addPrecRound_eq_liftVal₂]

theorem subPrecRound_eq (x y : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    subPrecRound x y p mode
      = fitRange (liftVal₂ Spec.sub x.big y.big p mode) p mode (addZeroSign x (-y) mode) := by
  rw [subPrecRound, subPrecRound_eq_liftVal₂]

theorem mulPrecRound_eq (x y : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    mulPrecRound x y p mode
      = fitRange (liftVal₂ Spec.mul x.big y.big p mode) p mode (x.signBit == y.signBit) := by
  rw [mulPrecRound, mulPrecRound_eq_liftVal₂]

theorem sqrPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    sqrPrecRound x p mode = fitRange (liftE (fun v => v * v) x.big p mode) p mode true := by
  rw [sqrPrecRound, sqrPrecRound_eq_liftE]

theorem divPrecRound_eq (x y : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode)
    (hy : y.isZero = false) : divPrecRound x y p mode
      = fitRange (liftVal₂ Spec.div x.big y.big p mode) p mode (x.signBit == y.signBit) := by
  rw [divPrecRound, hy, ← divPrecRound_eq_liftVal₂]
  rfl

/-- Division by `±0`: `NaN` for a `NaN` or zero dividend, otherwise `±∞` with the exclusive-or of
the signs. -/
theorem divPrecRound_of_isZero (x y : AzFloat) (p : ℕ) (mode : RoundingMode)
    (hy : y.isZero = true) : divPrecRound x y p mode = divByZero x y := by
  rw [divPrecRound, hy]
  rfl

theorem sqrtPrecRound_eq (x : AzFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    sqrtPrecRound x p mode = fitRange (liftVal Spec.sqrt x.big p mode) p mode (!x.negZero) := by
  rw [sqrtPrecRound, sqrtPrecRound_eq_liftVal]

theorem ofAzRatRound_eq (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    ofAzRatRound q p mode
      = fitRange (roundVal p mode (some ((AzRat.toRat q : ℝ) : EReal))) p mode true := by
  rw [ofAzRatRound, ofAzRatRound_eq_roundVal]

/-- **Rounding a rational** gives a value and tag as specified: the tag compares the result with
`q`, and the value is Malachite's table applied to the correctly rounded value. -/
theorem tag_ofAzRatRound (q : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    ∃ w, (ofAzRatRound q p mode).1.toVal = some w ∧
      (ofAzRatRound q p mode).2 = compare w ((AzRat.toRat q : ℝ) : EReal) := by
  rw [ofAzRatRound_eq]; exact tag_fitRange_roundVal p mode true _

/-! ### Negation and absolute value -/

theorem toVal_neg (x : AzFloat) : (-x).toVal = x.toVal.map (fun v => -v) := by
  show (neg x).big.toVal = _
  unfold neg
  split
  · rename_i h
    cases hx : x.big <;> simp_all [AzBigExpFloat.isZero, toVal, AzFloat.zero]
  · show x.big.neg.toVal = _
    cases hx : x.big <;> simp_all [toVal, AzBigExpFloat.toVal, AzBigExpFloat.neg,
      AzBigExpFloat.isZero, finiteVal_not]
    rename_i s
    cases s <;> simp

/-! ### Comparisons -/

theorem partialCompare_eq (x y : AzFloat) :
    partialCompare x y = match x.toVal, y.toVal with
      | some a, some b => some (compare a b)
      | _, _ => none :=
  AzBigExpFloat.partialCompare_eq x.big y.big

theorem eqIEEE_iff (x y : AzFloat) :
    eqIEEE x y = true ↔ ∃ v, x.toVal = some v ∧ y.toVal = some v :=
  AzBigExpFloat.eqIEEE_iff x.big y.big

end Azurite.AzFloat
