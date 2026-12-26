/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.GaussianRat
public import Azurite.AzBigExpFloat.Hypot
public import Azurite.AzBigExpFloat.Atan2Pi
public import Azurite.AzBigExpFloat.Atan2RatWithPeriod
public import Azurite.AzBigExpFloat.MulTrig

@[expose] public section

/-!
# Absolute value, argument and polar form on `AzComplexBigExpFloat`

* `absPrecRound`: `|z|`, the real function `hypot` of the parts, except that an infinity has absolute value
  `+∞` even if its other part is `NaN` (Annex G of the C99 standard).
* `argPrecRound`, `argWithPeriodPrecRound`, `argPiPrecRound`: the argument, `atan2` of the parts, in
  radians, in `u`ths of a turn and in half turns.  The branch cut is the negative real axis, which goes with
  the upper side: the argument is in `(−π, π]`.  The argument of `0` is `0`.
* `polarFormPrecRound` and its variants: both, rounded independently.
* `fromPolarFormPrecRound`, `fromPolarFormWithPeriodPrecRound`, `fromPolarFormPiPrecRound`:
  `r cos θ + (r sin θ) i` with each part rounded once (`AzBigExpFloat/MulTrig.lean`), and the same for
  rational `r` and `θ`.  The factor `r` may be negative.  The special values are those of `cexp` in Annex G
  with `r` for `e^x`: a zero `r` gives `0`, even for an undefined angle; an infinite `r` and an undefined
  angle give `r + NaN i`; and a part whose cosine or sine is zero is `0`, even if `r` is infinite or `NaN`.
  An angle is undefined if it is infinite or `NaN`, or if the period is `0`.

The forms for a Gaussian rational are here too, those in radians in `GaussianRat.lean`.
-/

namespace Azurite.AzComplexBigExpFloat

/-- An absolute value, an argument, and the comparisons of each with the exact value. -/
abbrev RoundedPolar : Type := AzBigExpFloat × AzBigExpFloat × Ordering × Ordering

/-- Pair a rounded absolute value and a rounded argument. -/
def pairPolar (r t : AzBigExpFloat × Ordering) : RoundedPolar := (r.1, t.1, r.2, t.2)

/-! ### Absolute value and argument -/

/-- `|z|`, rounded once to precision `p` with `mode`; `+∞` for an infinity. -/
def absPrecRound (z : AzComplexBigExpFloat) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if z.isInfinite then (.infinity true, .eq) else AzBigExpFloat.hypotPrecRound z.re z.im p mode

/-- The argument of `z` in `(−π, π]`, rounded once. -/
def argPrecRound (z : AzComplexBigExpFloat) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  AzBigExpFloat.atan2PrecRound z.im z.re p mode

/-- The argument of `z` in `u`ths of a turn, in `(−u/2, u/2]`, rounded once. -/
def argWithPeriodPrecRound (z : AzComplexBigExpFloat) (u : UInt64) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  AzBigExpFloat.atan2WithPeriodPrecRound z.im z.re u p mode

/-- The argument of `z` in half turns, in `(−1, 1]`, rounded once. -/
def argPiPrecRound (z : AzComplexBigExpFloat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  AzBigExpFloat.atan2PiPrecRound z.im z.re p mode

/-- `|z|` and the argument of `z`, rounded independently. -/
def polarFormPrecRound (z : AzComplexBigExpFloat) (pAbs pArg : Nat) (mAbs mArg : RoundingMode) :
    RoundedPolar := pairPolar (absPrecRound z pAbs mAbs) (argPrecRound z pArg mArg)

/-- `|z|` and the argument of `z` in `u`ths of a turn, rounded independently. -/
def polarFormWithPeriodPrecRound (z : AzComplexBigExpFloat) (u : UInt64) (pAbs pArg : Nat)
    (mAbs mArg : RoundingMode) : RoundedPolar :=
  pairPolar (absPrecRound z pAbs mAbs) (argWithPeriodPrecRound z u pArg mArg)

/-- `|z|` and the argument of `z` in half turns, rounded independently. -/
def polarFormPiPrecRound (z : AzComplexBigExpFloat) (pAbs pArg : Nat) (mAbs mArg : RoundingMode) :
    RoundedPolar := pairPolar (absPrecRound z pAbs mAbs) (argPiPrecRound z pArg mArg)

/-! ### Gaussian rationals -/

/-- The argument of `w` in `u`ths of a turn, rounded once. -/
def argWithPeriodGaussianRatPrecRound (w : AzGaussianRat) (u : UInt64) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  AzBigExpFloat.atan2RatWithPeriodPrecRound w.im w.re u p mode

/-- The argument of `w` in half turns, rounded once. -/
def argPiGaussianRatPrecRound (w : AzGaussianRat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  AzBigExpFloat.atan2PiRatPrecRound w.im w.re p mode

/-- `|w|` and the argument of `w` in `u`ths of a turn, rounded independently. -/
def polarFormWithPeriodGaussianRatPrecRound (w : AzGaussianRat) (u : UInt64) (pAbs pArg : Nat)
    (mAbs mArg : RoundingMode) : RoundedPolar :=
  pairPolar (absGaussianRatPrecRound w pAbs mAbs) (argWithPeriodGaussianRatPrecRound w u pArg mArg)

/-- `|w|` and the argument of `w` in half turns, rounded independently. -/
def polarFormPiGaussianRatPrecRound (w : AzGaussianRat) (pAbs pArg : Nat) (mAbs mArg : RoundingMode) :
    RoundedPolar :=
  pairPolar (absGaussianRatPrecRound w pAbs mAbs) (argPiGaussianRatPrecRound w pArg mArg)

/-! ### From polar form -/

/-- The unit of an angle: `none` for radians, `some u` for `u`ths of a turn. -/
abbrev AngleUnit : Type := Option UInt64

/-- The number of units in a turn, `1` for radians. -/
def AngleUnit.den (κ : AngleUnit) : AzNat :=
  match κ with
  | none => 1
  | some u => AzNat.ofNat u.toNat

/-- A part of `r cos θ + (r sin θ) i` for an undefined angle: `sn` for the imaginary part. -/
def polarUndefined (sn : Bool) (r : AzBigExpFloat) : AzBigExpFloat :=
  match r with
  | .zero => .zero
  | .infinity b => if sn then .nan else .infinity b
  | _ => .nan

/-- `r v` for an `r` that is not a finite nonzero number and an approximation `v` of a cosine or sine with
the right sign: `0` for `v = 0`. -/
def polarSpecial (r v : AzBigExpFloat) : AzBigExpFloat :=
  if v.isZero then .zero else
    match r with
    | .zero => .zero
    | .infinity b => .infinity (b == v.isPositive)
    | _ => .nan

theorem isNormal_neg_iff (x : AzBigExpFloat) : (-x).isNormal = x.isNormal := by cases x <;> rfl

theorem finiteValid_ne_zero {q : ℕ} {m : AzNat} (h : AzBigExpFloat.FiniteValid q m) : m ≠ 0 :=
  AzBigExpFloat.ne_zero_of_size_pos (by
    rw [h.size_eq]; exact lt_of_lt_of_le h.pos (AzBigExpFloat.le_alignedBits q))

theorem isNormal_one : AzBigExpFloat.one.isNormal = true := by decide

theorem isPositive_one : AzBigExpFloat.one.isPositive = true ∧ AzBigExpFloat.one.isFinite = true := by
  decide

/-- `r cos θ`, or `r sin θ` for `sn`, rounded to precision `p` with `mode`. -/
def fromPolarPart (κ : AngleUnit) (sn : Bool) (r θ : AzBigExpFloat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if hu : κ.den = 0 then (polarUndefined sn r, .eq)
  else match θ with
    | .zero => if sn then (.zero, .eq) else AzBigExpFloat.setPrecRound r p mode
    | .finite s e _ m hv =>
      let n := if sn && !s then -r else r
      let E := e - (AzNat.ofNat m.size).toAzInt
      if n.isZero then (.zero, .eq)
      else if hn : n.isNormal = true then
        AzBigExpFloat.mulTrigPrecRound κ.isSome sn n .one m E κ.den hn isPositive_one
          (finiteValid_ne_zero hv) hu p mode
      else (polarSpecial n (AzBigExpFloat.mulTrigPrecRound κ.isSome sn .one .one m E κ.den isNormal_one
        isPositive_one (finiteValid_ne_zero hv) hu 2 .Nearest).1, .eq)
    | _ => (polarUndefined sn r, .eq)

/-- `r cos θ + (r sin θ) i` for an angle `θ` in the unit `κ`, each part rounded once (`NaN` for a zero
precision). -/
def fromPolarFormUnitPrecRound (κ : AngleUnit) (r θ : AzBigExpFloat) (pRe pIm : Nat)
    (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (fromPolarPart κ false r θ pRe mRe) (fromPolarPart κ true r θ pIm mIm)

/-- `r cos θ + (r sin θ) i`, each part rounded once. -/
def fromPolarFormPrecRound (r θ : AzBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fromPolarFormUnitPrecRound none r θ pRe pIm mRe mIm

/-- `r cos (2πθ/u) + (r sin (2πθ/u)) i`, each part rounded once. -/
def fromPolarFormWithPeriodPrecRound (r θ : AzBigExpFloat) (u : UInt64) (pRe pIm : Nat)
    (mRe mIm : RoundingMode) : Rounded := fromPolarFormUnitPrecRound (some u) r θ pRe pIm mRe mIm

/-- `r cos (πθ) + (r sin (πθ)) i`, each part rounded once. -/
def fromPolarFormPiPrecRound (r θ : AzBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fromPolarFormUnitPrecRound (some 2) r θ pRe pIm mRe mIm

theorem ofSignAzNat_isNormal (s : Bool) {n : AzNat} (hn : n ≠ 0) :
    (AzBigExpFloat.ofSignAzNat s n).isNormal = true := by
  have h := AzBigExpFloat.toVal_ofSignAzNat s n
  refine (AzBigExpFloat.isNormal_iff_isFinite_ne_zero _).mpr
    ⟨AzBigExpFloat.isFinite_of_toVal_coe h, fun h0 => ?_⟩
  rw [h0, AzBigExpFloat.toVal_zero, Option.some.injEq, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at h
  have := AzBigExpFloat.toNat_ne_zero_of_ne_zero hn
  cases s <;> simp at h <;> first | exact this h | exact this (by exact_mod_cast h.symm)

theorem ofAzNat_isPositive {n : AzNat} (hn : n ≠ 0) :
    (AzBigExpFloat.ofAzNat n).isPositive = true ∧ (AzBigExpFloat.ofAzNat n).isFinite = true := by
  have h := AzBigExpFloat.toVal_ofAzNat n
  refine ⟨?_, AzBigExpFloat.isFinite_of_toVal_coe h⟩
  by_contra hc
  have h0 := (AzBigExpFloat.toVal_sign_of_isPositive h).2 (by simpa using hc)
  have : 0 < n.toNat := Nat.pos_of_ne_zero (AzBigExpFloat.toNat_ne_zero_of_ne_zero hn)
  exact absurd h0 (not_le.mpr (by exact_mod_cast this))

/-- `r cos θ`, or `r sin θ` for `sn`, for rationals `r` and `θ`, rounded to precision `p` with `mode`. -/
def fromPolarPartRat (κ : AngleUnit) (sn : Bool) (r θ : AzRat) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if hr : r.num = 0 then (.zero, .eq)
  else if hu : κ.den = 0 then (.nan, .eq)
  else if hθ : θ.num = 0 then
    if sn then (.zero, .eq) else AzBigExpFloat.ofAzRatRound r p mode
  else AzBigExpFloat.mulTrigPrecRound κ.isSome sn
    (AzBigExpFloat.ofSignAzNat (r.sign == (!sn || θ.sign)) r.num) (AzBigExpFloat.ofAzNat r.den) θ.num
    (AzInt.ofInt 0) (θ.den * κ.den) (ofSignAzNat_isNormal _ hr)
    (ofAzNat_isPositive (fun h => (AzRat.den_toNat_pos r).ne' (by rw [h, AzNat.toNat_zero])))
    hθ (fun h => by
      have h' : θ.den.toNat * κ.den.toNat = 0 := by rw [← AzNat.toNat_mul, h, AzNat.toNat_zero]
      rcases Nat.mul_eq_zero.mp h' with h1 | h1
      · exact absurd h1 (AzRat.den_toNat_pos θ).ne'
      · exact AzBigExpFloat.toNat_ne_zero_of_ne_zero hu h1) p mode

/-- `r cos θ + (r sin θ) i` for rationals `r` and `θ`, the angle in the unit `κ`, each part rounded once
(`NaN` for a zero precision). -/
def fromPolarFormUnitRatPrecRound (κ : AngleUnit) (r θ : AzRat) (pRe pIm : Nat)
    (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (fromPolarPartRat κ false r θ pRe mRe) (fromPolarPartRat κ true r θ pIm mIm)

/-- `r cos θ + (r sin θ) i` for rationals, each part rounded once. -/
def fromPolarFormRatPrecRound (r θ : AzRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fromPolarFormUnitRatPrecRound none r θ pRe pIm mRe mIm

/-- `r cos (2πθ/u) + (r sin (2πθ/u)) i` for rationals, each part rounded once. -/
def fromPolarFormWithPeriodRatPrecRound (r θ : AzRat) (u : UInt64) (pRe pIm : Nat)
    (mRe mIm : RoundingMode) : Rounded := fromPolarFormUnitRatPrecRound (some u) r θ pRe pIm mRe mIm

/-- `r cos (πθ) + (r sin (πθ)) i` for rationals, each part rounded once. -/
def fromPolarFormPiRatPrecRound (r θ : AzRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fromPolarFormUnitRatPrecRound (some 2) r θ pRe pIm mRe mIm

end Azurite.AzComplexBigExpFloat
