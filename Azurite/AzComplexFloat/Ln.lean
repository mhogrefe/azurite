/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Arith
public import Azurite.AzFloat.Trig
public import Azurite.AzComplexBigExpFloat.Ln

@[expose] public section

/-!
# `ln z` and `ln(1 + z)` on `AzComplexFloat`

The functions of `AzComplexBigExpFloat/Ln.lean` fitted into the exponent range, with the signs of zeros of
C's `clog`: the imaginary part is `atan2` with signed zeros, so the sign of a zero imaginary part of the
argument chooses the side of the branch cut (`ln(−1 ± 0i) = ±πi`) and is kept right of it.  In
`ln(1 + z)` the real part `1 + a` is `+0` for `a = −1`.  A real part that is an exact zero is `+0`, except
that `ln(1 + z) = z` for the four zeros `z`.
-/

namespace Azurite.AzComplexFloat

/-- `ln z`, each part rounded once (`NaN` for a zero precision). -/
def lnPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    pair (AzFloat.fitRange (AzComplexBigExpFloat.lnAbsPrecRound false z.toBig pRe mRe) pRe mRe true)
      (AzFloat.atan2PrecRound z.im z.re pIm mIm)

/-- A float with the sign of `1 + a`: `±1` or `+0`. -/
def signOnePlus (a : AzFloat) : AzFloat :=
  if AzBigExpFloat.lt a.big (-.one) then -.ofBig .one
  else if AzBigExpFloat.lt (-.one) a.big then .ofBig .one else .posZero

/-- `ln(1 + z)`, each part rounded once (`NaN` for a zero precision). -/
def lnP1PrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    pair (AzFloat.fitRange (AzComplexBigExpFloat.lnAbsPrecRound true z.toBig pRe mRe) pRe mRe
        (!z.isZero || z.re.signBit))
      (if !z.re.isFinite then AzFloat.atan2PrecRound z.im z.re pIm mIm
      else if z.im.isZero then AzFloat.atan2PrecRound z.im (signOnePlus z.re) pIm mIm
      else AzFloat.fitRange (AzComplexBigExpFloat.argOnePlusPrecRound z.toBig pIm mIm) pIm mIm
        z.im.signBit)

/-- `ln z` at the larger precision of the parts, to nearest. -/
def ln (z : AzComplexFloat) : AzComplexFloat :=
  (lnPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- `ln(1 + z)` at the larger precision of the parts, to nearest. -/
def lnP1 (z : AzComplexFloat) : AzComplexFloat :=
  (lnP1PrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- `ln w` for a Gaussian rational `w`, each part rounded once. -/
def lnGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.lnGaussianRatPrecRound w pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- `ln(1 + w)` for a Gaussian rational `w`, each part rounded once. -/
def lnP1GaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.lnP1GaussianRatPrecRound w pRe pIm mRe mIm) pRe pIm mRe mIm true true

end Azurite.AzComplexFloat
