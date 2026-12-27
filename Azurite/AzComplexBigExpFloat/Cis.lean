/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Arith
public import Azurite.AzBigExpFloat.SinCosRat
public import Azurite.AzBigExpFloat.CosRat
public import Azurite.AzBigExpFloat.SinRat
public import Azurite.AzBigExpFloat.SinCosPi
public import Azurite.AzBigExpFloat.CosPi
public import Azurite.AzBigExpFloat.SinPi
public import Azurite.AzBigExpFloat.SinCosWithPeriod
public import Azurite.AzBigExpFloat.CosWithPeriod
public import Azurite.AzBigExpFloat.SinWithPeriod
public import Azurite.AzBigExpFloat.SinCosRatWithPeriod
public import Azurite.AzBigExpFloat.CosRatWithPeriod
public import Azurite.AzBigExpFloat.SinRatWithPeriod

@[expose] public section

/-!
# `e^(iθ)` for rational angles, multiples of `π`, and angles with a period

`cisRatPrecRound`, `cisPiPrecRound`, `cisPiRatPrecRound`, `cisWithPeriodPrecRound` and `cisRatWithPeriodPrecRound`: `e^(iθ)`
for a rational `θ`, for `θ = πx`, and for `θ = 2πx/u` with a period `u`, where `x` is a float or a rational.  `cisPrecRound` (`Arith.lean`) is for a float
`θ`.  The parts are the real functions; the result is `NaN` in both parts for an infinite or undefined `x` and for `u = 0`.

`Equiv/Cis.lean` proves the results correctly rounded.
-/

namespace Azurite.AzComplexBigExpFloat

/-- `e^(iq) = cos q + i sin q` for a rational `q`: the cosine rounded to `(pRe, mRe)`, the sine to `(pIm, mIm)` (one computation when
precisions and modes agree). -/
def cisRatPrecRound (q : AzRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = pIm ∧ mRe = mIm then
    let sc := AzBigExpFloat.sinCosRatPrecRound q pRe mRe
    pair sc.2 sc.1
  else pair (AzBigExpFloat.cosRatPrecRound q pRe mRe) (AzBigExpFloat.sinRatPrecRound q pIm mIm)

/-- `e^(iπx) = cos πx + i sin πx` for a float `x`: the cosine rounded to `(pRe, mRe)`, the sine to `(pIm, mIm)` (one computation when
precisions and modes agree). -/
def cisPiPrecRound (x : AzBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = pIm ∧ mRe = mIm then
    let sc := AzBigExpFloat.sinCosPiPrecRound x pRe mRe
    pair sc.2 sc.1
  else pair (AzBigExpFloat.cosPiPrecRound x pRe mRe) (AzBigExpFloat.sinPiPrecRound x pIm mIm)

/-- `e^(iπq) = cos πq + i sin πq` for a rational `q`: the cosine rounded to `(pRe, mRe)`, the sine to `(pIm, mIm)` (one computation when
precisions and modes agree). -/
def cisPiRatPrecRound (q : AzRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = pIm ∧ mRe = mIm then
    let sc := AzBigExpFloat.sinCosPiRatPrecRound q pRe mRe
    pair sc.2 sc.1
  else pair (AzBigExpFloat.cosPiRatPrecRound q pRe mRe) (AzBigExpFloat.sinPiRatPrecRound q pIm mIm)

/-- `e^(2πix/u) = cos (2πx/u) + i sin (2πx/u)` for a float `x`: the cosine rounded to `(pRe, mRe)`, the sine to `(pIm, mIm)` (one computation when
precisions and modes agree). -/
def cisWithPeriodPrecRound (x : AzBigExpFloat) (u : UInt64) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = pIm ∧ mRe = mIm then
    let sc := AzBigExpFloat.sinCosWithPeriodPrecRound x u pRe mRe
    pair sc.2 sc.1
  else pair (AzBigExpFloat.cosWithPeriodPrecRound x u pRe mRe) (AzBigExpFloat.sinWithPeriodPrecRound x u pIm mIm)

/-- `e^(2πiq/u) = cos (2πq/u) + i sin (2πq/u)` for a rational `q`: the cosine rounded to `(pRe, mRe)`, the sine to `(pIm, mIm)` (one computation when
precisions and modes agree). -/
def cisRatWithPeriodPrecRound (q : AzRat) (u : UInt64) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = pIm ∧ mRe = mIm then
    let sc := AzBigExpFloat.sinCosRatWithPeriodPrecRound q u pRe mRe
    pair sc.2 sc.1
  else pair (AzBigExpFloat.cosRatWithPeriodPrecRound q u pRe mRe) (AzBigExpFloat.sinRatWithPeriodPrecRound q u pIm mIm)

end Azurite.AzComplexBigExpFloat
