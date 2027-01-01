/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.PowFloatGaussianRat
public import Azurite.AzComplexFloat.PowGaussianRat
public import Azurite.AzComplexBigExpFloat.Root

@[expose] public section

/-!
# Principal roots on `AzComplexFloat`

The principal values of `z^(1/n)` and `z^(1/3)`: the powers of `PowFloatGaussianRat.lean` and `PowGaussianRat.lean` with the exact
exponent `1/n`, with their special values and signs of zeros.

* The sign of a zero imaginary part chooses the side of the cut: `cbrt (−8 ± 0i) = 1 ± √3 i`.  The real function `AzFloat.cbrtPrecRound` has the
  value `−2` at `−8`.
* The root for `n = 0` is `NaN` in both parts, for every `z`.
* `0^(1/n)` is `0` for `n > 0` and has an infinite part for `n < 0`, as `0 ^ (−1)`.
-/

namespace Azurite.AzComplexFloat

open AzComplexBigExpFloat (rootExponent)

/-- The principal value of `z^(1/n)`, each part rounded once (`NaN` for a zero precision and for `n = 0`). -/
def rootPrecRound (z : AzComplexFloat) (n : AzInt) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if n = 0 then (nan, .eq, .eq) else powGaussianRatPrecRound z (rootExponent n) pRe pIm mRe mIm

/-- The principal cube root, each part rounded once. -/
def cbrtPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  rootPrecRound z 3 pRe pIm mRe mIm

/-- The principal value of `z^(1/n)` at the larger precision of the parts, to nearest. -/
def root (z : AzComplexFloat) (n : AzInt) : AzComplexFloat :=
  (rootPrecRound z n z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- The principal cube root at the larger precision of the parts, to nearest. -/
def cbrt (z : AzComplexFloat) : AzComplexFloat := root z 3

/-- The principal value of `w^(1/n)` for a Gaussian rational `w`. -/
def rootGaussianRatPrecRound (w : AzGaussianRat) (n : AzInt) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if n = 0 then (nan, .eq, .eq) else gaussianRatPowGaussianRatPrecRound w (rootExponent n) pRe pIm mRe mIm

/-- The principal cube root of a Gaussian rational. -/
def cbrtGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  rootGaussianRatPrecRound w 3 pRe pIm mRe mIm

end Azurite.AzComplexFloat
