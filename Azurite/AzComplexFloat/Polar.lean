/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.GaussianRat
public import Azurite.AzFloat.Trig
public import Azurite.AzComplexBigExpFloat.Polar

@[expose] public section

/-!
# Absolute value, argument and polar form on `AzComplexFloat`

The functions of `AzComplexBigExpFloat/Polar.lean` fitted into the exponent range.  The argument is the
real function `atan2` with its signed zeros, as C's `carg`: the sign of a zero imaginary part chooses the
side of the branch cut, so the argument of `−1 ± 0i` is `±π`.

In `fromPolarForm` a zero part has the sign of the product: of `r` times the cosine or sine, where a zero
cosine counts as positive and a zero sine has the sign of the angle; for an undefined angle it is the sign
of `r`.
-/

namespace Azurite.AzComplexFloat

/-- An absolute value, an argument, and the comparisons of each with the exact value. -/
abbrev RoundedPolar : Type := AzFloat × AzFloat × Ordering × Ordering

/-- Pair a rounded absolute value and a rounded argument. -/
def pairPolar (r t : AzFloat × Ordering) : RoundedPolar := (r.1, t.1, r.2, t.2)

/-! ### Absolute value and argument -/

/-- `|z|`, rounded once; `+∞` for an infinity, even if the other part is `NaN`. -/
def absPrecRound (z : AzComplexFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  AzFloat.fitRange (z.toBig.absPrecRound p mode) p mode true

/-- `|z|` at the larger precision of the parts, to nearest. -/
def abs (z : AzComplexFloat) : AzFloat := (absPrecRound z z.maxPrecision .Nearest).1

/-- The argument of `z`, `atan2` of the imaginary and the real part, rounded once. -/
def argPrecRound (z : AzComplexFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  AzFloat.atan2PrecRound z.im z.re p mode

/-- The argument of `z` at the larger precision of the parts, to nearest. -/
def arg (z : AzComplexFloat) : AzFloat := (argPrecRound z z.maxPrecision .Nearest).1

/-- The argument of `z` in `u`ths of a turn, rounded once. -/
def argWithPeriodPrecRound (z : AzComplexFloat) (u : UInt64) (p : Nat) (mode : RoundingMode) :
    AzFloat × Ordering :=
  AzFloat.atan2WithPeriodPrecRound z.im z.re u p mode

/-- The argument of `z` in half turns, rounded once. -/
def argPiPrecRound (z : AzComplexFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  AzFloat.atan2PiPrecRound z.im z.re p mode

/-- `|z|` and the argument of `z`, rounded independently. -/
def polarFormPrecRound (z : AzComplexFloat) (pAbs pArg : Nat) (mAbs mArg : RoundingMode) :
    RoundedPolar := pairPolar (absPrecRound z pAbs mAbs) (argPrecRound z pArg mArg)

/-- `|z|` and the argument of `z` at the larger precision of the parts, to nearest. -/
def polarForm (z : AzComplexFloat) : AzFloat × AzFloat := (abs z, arg z)

/-- `|z|` and the argument of `z` in `u`ths of a turn, rounded independently. -/
def polarFormWithPeriodPrecRound (z : AzComplexFloat) (u : UInt64) (pAbs pArg : Nat)
    (mAbs mArg : RoundingMode) : RoundedPolar :=
  pairPolar (absPrecRound z pAbs mAbs) (argWithPeriodPrecRound z u pArg mArg)

/-- `|z|` and the argument of `z` in half turns, rounded independently. -/
def polarFormPiPrecRound (z : AzComplexFloat) (pAbs pArg : Nat) (mAbs mArg : RoundingMode) :
    RoundedPolar := pairPolar (absPrecRound z pAbs mAbs) (argPiPrecRound z pArg mArg)

/-! ### Gaussian rationals -/

/-- The argument of `w` in `u`ths of a turn, rounded once. -/
def argWithPeriodGaussianRatPrecRound (w : AzGaussianRat) (u : UInt64) (p : Nat) (mode : RoundingMode) :
    AzFloat × Ordering :=
  AzFloat.atan2RatWithPeriodPrecRound w.im w.re u p mode

/-- The argument of `w` in half turns, rounded once. -/
def argPiGaussianRatPrecRound (w : AzGaussianRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  AzFloat.atan2PiRatPrecRound w.im w.re p mode

/-- `|w|` and the argument of `w` in `u`ths of a turn, rounded independently. -/
def polarFormWithPeriodGaussianRatPrecRound (w : AzGaussianRat) (u : UInt64) (pAbs pArg : Nat)
    (mAbs mArg : RoundingMode) : RoundedPolar :=
  pairPolar (absGaussianRatPrecRound w pAbs mAbs) (argWithPeriodGaussianRatPrecRound w u pArg mArg)

/-- `|w|` and the argument of `w` in half turns, rounded independently. -/
def polarFormPiGaussianRatPrecRound (w : AzGaussianRat) (pAbs pArg : Nat) (mAbs mArg : RoundingMode) :
    RoundedPolar :=
  pairPolar (absGaussianRatPrecRound w pAbs mAbs) (argPiGaussianRatPrecRound w pArg mArg)

/-! ### From polar form -/

open AzComplexBigExpFloat (AngleUnit)

/-- The sign (`true` = positive) of `cos θ`, or of `sin θ` for `sn`: a zero cosine is positive, and a zero
sine has the sign of `θ`. -/
def trigSign (κ : AngleUnit) (sn : Bool) (θ : AzFloat) : Bool :=
  let v := (AzComplexBigExpFloat.fromPolarPart κ sn .one θ.big 2 .Nearest).1
  if v.isZero then !sn || θ.signBit else v.isPositive

/-- The signs of zero parts of `r cos θ + (r sin θ) i`. -/
def polarZeroSigns (κ : AngleUnit) (r θ : AzFloat) : Bool × Bool :=
  if !θ.isFinite || decide (κ.den = 0) then (r.signBit, r.signBit)
  else if r.isZero then (r.signBit == trigSign κ false θ, r.signBit == trigSign κ true θ)
  else (r.signBit, r.signBit == θ.signBit)

/-- `r cos θ + (r sin θ) i` for an angle `θ` in the unit `κ`, each part rounded once. -/
def fromPolarFormUnitPrecRound (κ : AngleUnit) (r θ : AzFloat) (pRe pIm : Nat)
    (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.fromPolarFormUnitPrecRound κ r.big θ.big pRe pIm mRe mIm) pRe pIm mRe mIm
    (polarZeroSigns κ r θ).1 (polarZeroSigns κ r θ).2

/-- `r cos θ + (r sin θ) i`, each part rounded once. -/
def fromPolarFormPrecRound (r θ : AzFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fromPolarFormUnitPrecRound none r θ pRe pIm mRe mIm

/-- `r cos θ + (r sin θ) i` at the larger precision of `r` and `θ`, to nearest. -/
def fromPolarForm (r θ : AzFloat) : AzComplexFloat :=
  (fromPolarFormPrecRound r θ (AzFloat.combinedPrecision r θ) (AzFloat.combinedPrecision r θ)
    .Nearest .Nearest).1

/-- `r cos (2πθ/u) + (r sin (2πθ/u)) i`, each part rounded once. -/
def fromPolarFormWithPeriodPrecRound (r θ : AzFloat) (u : UInt64) (pRe pIm : Nat)
    (mRe mIm : RoundingMode) : Rounded := fromPolarFormUnitPrecRound (some u) r θ pRe pIm mRe mIm

/-- `r cos (πθ) + (r sin (πθ)) i`, each part rounded once. -/
def fromPolarFormPiPrecRound (r θ : AzFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fromPolarFormUnitPrecRound (some 2) r θ pRe pIm mRe mIm

/-- The signs of zero parts of `r cos θ + (r sin θ) i` for rationals: positive if `r = 0`, and for the
imaginary part also if `θ = 0`. -/
def polarZeroSignsRat (r θ : AzRat) : Bool × Bool :=
  (r.sign, decide (r.num = 0) || decide (θ.num = 0) || r.sign == θ.sign)

/-- `r cos θ + (r sin θ) i` for rationals, the angle in the unit `κ`, each part rounded once. -/
def fromPolarFormUnitRatPrecRound (κ : AngleUnit) (r θ : AzRat) (pRe pIm : Nat)
    (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.fromPolarFormUnitRatPrecRound κ r θ pRe pIm mRe mIm) pRe pIm mRe mIm
    (polarZeroSignsRat r θ).1 (polarZeroSignsRat r θ).2

/-- `r cos θ + (r sin θ) i` for rationals, each part rounded once. -/
def fromPolarFormRatPrecRound (r θ : AzRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fromPolarFormUnitRatPrecRound none r θ pRe pIm mRe mIm

/-- `r cos (2πθ/u) + (r sin (2πθ/u)) i` for rationals, each part rounded once. -/
def fromPolarFormWithPeriodRatPrecRound (r θ : AzRat) (u : UInt64) (pRe pIm : Nat)
    (mRe mIm : RoundingMode) : Rounded := fromPolarFormUnitRatPrecRound (some u) r θ pRe pIm mRe mIm

/-- `r cos (πθ) + (r sin (πθ)) i` for rationals, each part rounded once. -/
def fromPolarFormPiRatPrecRound (r θ : AzRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fromPolarFormUnitRatPrecRound (some 2) r θ pRe pIm mRe mIm

end Azurite.AzComplexFloat
