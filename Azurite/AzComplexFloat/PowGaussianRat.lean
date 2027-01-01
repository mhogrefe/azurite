/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Pow
public import Azurite.AzComplexBigExpFloat.PowGaussianRat

@[expose] public section

/-!
# `z ^ w` for Gaussian rationals, on `AzComplexFloat`

The parts are those of `AzComplexBigExpFloat/PowGaussianRat.lean`, fitted into the exponent range.  A zero part of a rational
operand is exactly `0`, so it does not choose the sign of a zero, and every zero part of the result is `+0`.  The base `0` counts
as `+0 + 0i`: `0 ^ (−1) = ∞ + 0i`.
-/

namespace Azurite.AzComplexFloat

/-- `z ^ w` for Gaussian rationals, each part rounded once (`NaN` for a zero precision). -/
def gaussianRatPowGaussianRatPrecRound (z w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if z = 0 then gaussianIntPowGaussianIntPrecRound 0 (AzComplexBigExpFloat.signParts w) pRe pIm mRe mIm
  else fitC (AzComplexBigExpFloat.gaussianRatPowGaussianRatPrecRound z w pRe pIm mRe mIm) pRe pIm mRe mIm true true

end Azurite.AzComplexFloat
