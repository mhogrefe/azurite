/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Arith
public import Azurite.AzComplexBigExpFloat.Cis

@[expose] public section

/-!
# `e^(iθ)` for rational angles, multiples of `π`, and angles with a period, as an `AzComplexFloat`

`cisRatPrecRound`, `cisPiPrecRound`, `cisPiRatPrecRound`, `cisWithPeriodPrecRound` and `cisRatWithPeriodPrecRound`: `e^(iθ)`
for a rational `θ`, for `θ = πx`, and for `θ = 2πx/u` with a period `u`, where `x` is a float or a rational.  The parts are the real functions for `AzFloat`, with their
signs of zeros.
-/

namespace Azurite.AzComplexFloat

/-- `e^(iq) = cos q + i sin q` for a rational `q`; a zero sine has the sign of the angle. -/
def cisRatPrecRound (q : AzRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.cisRatPrecRound q pRe pIm mRe mIm) pRe pIm mRe mIm true q.sign

/-- `e^(iπx) = cos πx + i sin πx` for a float `x`; a zero sine has the sign of the angle. -/
def cisPiPrecRound (x : AzFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.cisPiPrecRound x.big pRe pIm mRe mIm) pRe pIm mRe mIm true x.signBit

/-- `e^(iπq) = cos πq + i sin πq` for a rational `q`; a zero sine has the sign of the angle. -/
def cisPiRatPrecRound (q : AzRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.cisPiRatPrecRound q pRe pIm mRe mIm) pRe pIm mRe mIm true q.sign

/-- `e^(2πix/u) = cos (2πx/u) + i sin (2πx/u)` for a float `x`; a zero sine has the sign of the angle. -/
def cisWithPeriodPrecRound (x : AzFloat) (u : UInt64) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.cisWithPeriodPrecRound x.big u pRe pIm mRe mIm) pRe pIm mRe mIm true x.signBit

/-- `e^(2πiq/u) = cos (2πq/u) + i sin (2πq/u)` for a rational `q`; a zero sine has the sign of the angle. -/
def cisRatWithPeriodPrecRound (q : AzRat) (u : UInt64) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.cisRatWithPeriodPrecRound q u pRe pIm mRe mIm) pRe pIm mRe mIm true q.sign

end Azurite.AzComplexFloat
