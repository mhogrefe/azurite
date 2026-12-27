/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.PowFloatGaussianRat
public import Azurite.AzComplexBigExpFloat.PowGaussianRat

@[expose] public section

/-!
# Principal roots

`rootPrecRound z n` is the principal value of `z^(1/n)` for an integer `n`, each part rounded once, independently, and
`cbrtPrecRound z` that of `z^(1/3)`.  The exponent is exact, so these are the powers of `PowFloatGaussianRat.lean`; for a Gaussian
rational `w` they are those of `PowGaussianRat.lean`.

* The principal root has its argument in `(−π/n, π/n]` for `n > 0`: `cbrt (−8) = 1 + √3 i`, and not `−2`, the value of the real function
  `AzBigExpFloat.cbrt`.  The negative real numbers belong to the upper side of the cut.
* A negative `n` gives the reciprocal of the principal root, `z^(−1/|n|)`.
* The root for `n = 0` is `NaN` in both parts, for every `z`.
* The other special values are those of `z ^ w`: `0^(1/n)` is `0` for `n > 0` and `NaN` for `n < 0`, since the zero has no sign here.

`Equiv/Root.lean` proves the specifications.
-/

namespace Azurite.AzComplexBigExpFloat

/-- The exponent `1/n`. -/
def rootExponent (n : AzInt) : AzGaussianRat := .ofParts (.ofAzInts 1 n) 0

/-- The principal value of `z^(1/n)`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero
precision and for `n = 0`). -/
def rootPrecRound (z : AzComplexBigExpFloat) (n : AzInt) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if n = 0 then (nan, .eq, .eq) else powGaussianRatPrecRound z (rootExponent n) pRe pIm mRe mIm

/-- The principal cube root, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)`. -/
def cbrtPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  rootPrecRound z 3 pRe pIm mRe mIm

/-- The principal value of `w^(1/n)` for a Gaussian rational `w`. -/
def rootGaussianRatPrecRound (w : AzGaussianRat) (n : AzInt) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if n = 0 then (nan, .eq, .eq) else gaussianRatPowGaussianRatPrecRound w (rootExponent n) pRe pIm mRe mIm

/-- The principal cube root of a Gaussian rational. -/
def cbrtGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  rootGaussianRatPrecRound w 3 pRe pIm mRe mIm

end Azurite.AzComplexBigExpFloat
