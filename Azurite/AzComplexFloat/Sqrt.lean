/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Arith
public import Azurite.AzFloat.Trig
public import Azurite.AzComplexBigExpFloat.Sqrt

@[expose] public section

/-!
# The square root on `AzComplexFloat`

The square root of `AzComplexBigExpFloat/Sqrt.lean` fitted into the exponent range, with the signed zeros of
C's `csqrt`: the imaginary part of the result always has the sign of that of the argument, so
`√(−1 ± 0i) = ±i`.  For the imaginary part `−0` this is the reflection `√(conj z) = conj (√z)` of the case
`+0`.
-/

namespace Azurite.AzComplexFloat

/-- `√z` for an imaginary part that is not `−0`. -/
def sqrtCore (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (z.toBig.sqrtPrecRound pRe pIm mRe mIm) pRe pIm mRe mIm true z.im.signBit

/-- `√z`, each part rounded once (`NaN` for a zero precision). -/
def sqrtPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if z.im.negZero then
    let r := sqrtCore z.conj pRe pIm mRe (-mIm)
    (r.1.conj, r.2.1, r.2.2.swap)
  else sqrtCore z pRe pIm mRe mIm

/-- `√z` at the larger precision of the parts, to nearest. -/
def sqrt (z : AzComplexFloat) : AzComplexFloat :=
  (sqrtPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- `√w` for a Gaussian rational `w`, each part rounded once. -/
def sqrtGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.sqrtGaussianRatPrecRound w pRe pIm mRe mIm) pRe pIm mRe mIm true true

end Azurite.AzComplexFloat
