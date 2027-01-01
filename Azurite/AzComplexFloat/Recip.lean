/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Root
public import Azurite.AzComplexBigExpFloat.Recip

@[expose] public section

/-!
# The reciprocal and the reciprocal square root on `AzComplexFloat`

* `recipPrecRound z` is `1/z`.
* `rsqrtPrecRound z` is the principal value of `z^(−1/2) = 1/√z`: `rootPrecRound` for `n = −2`.  The sign of a zero imaginary part chooses the side of the cut, the
  negative axis: `1/√(−1 ± 0i) = 0 ∓ i`.  `rsqrtGaussianRatPrecRound` is the same for a Gaussian rational.

Each part is rounded once and fitted into the exponent range.

**Signs of zeros and special values** of `1/z` for `z = a + bi`: the numerator `1` is exact and has no imaginary part, so the real part `a/|z|²` has the sign of `a`, and
the imaginary part `−b/|z|²` the opposite sign of `b`, also for zeros; hence `1/conj z = conj (1/z)`.  (The quotient `divPrecRound` of `1 + 0i` and `z` can have
other signs of zeros.)  If a part of `z` is infinite the parts are zeros with these signs, even if the other part is `NaN`.  As for `divPrecRound`,
`1/(±0 + 0i) = ±∞ + NaN i`.

Those of `1/√z` are the special values of the power `z ^ (−1/2)` (`PowFloatGaussianRat.lean`): `+∞ ∓ 0i` for `z = +0 ± 0i`, `0 ∓ ∞i` for `z = −0 ± 0i`, `0 ∓ 0i`
for an infinite `z` whose imaginary part has the sign `±`, `0 + 0i` if a part is infinite and the other one `NaN`, and `NaN + NaN i` for any other `z` with a `NaN` part.
Here too `1/√(conj z) = conj (1/√z)`.
-/

namespace Azurite.AzComplexFloat

/-- **`1/z`**, each part rounded once. -/
def recipPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if z.isZero then pair (.infinity z.re.signBit, .eq) (.nan, .eq)
  else fitC (z.toBig.recipPrecRound pRe pIm mRe mIm) pRe pIm mRe mIm z.re.signBit (!z.im.signBit)

/-- `1/z` at the larger precision of the parts, to nearest. -/
def recip (z : AzComplexFloat) : AzComplexFloat := (recipPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- **`1/√z`**, each part rounded once (`NaN` for a zero precision). -/
def rsqrtPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := rootPrecRound z (AzInt.ofInt (-2)) pRe pIm mRe mIm

/-- `1/√z` at the larger precision of the parts, to nearest. -/
def rsqrt (z : AzComplexFloat) : AzComplexFloat := (rsqrtPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- **`1/√w`** for a Gaussian rational `w`, each part rounded once. -/
def rsqrtGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  rootGaussianRatPrecRound w (AzInt.ofInt (-2)) pRe pIm mRe mIm

end Azurite.AzComplexFloat
