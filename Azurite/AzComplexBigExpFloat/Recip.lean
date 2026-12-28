/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Root

@[expose] public section

/-!
# The reciprocal and the reciprocal square root

* `recipPrecRound z` is `1/z`: the quotient `divPrecRound` with the numerator `1`.
* `rsqrtPrecRound z` is the principal value of `z^(−1/2) = 1/√z`, whose real part is not negative: `rootPrecRound` for `n = −2`.
  `rsqrtGaussianRatPrecRound` is the same for a Gaussian rational.

The parts are rounded independently, each once.

**Special values**: `1/z` and `1/√z` are `0` for a `z` with an infinite part and no `NaN` part, and `NaN + NaN i` for `z = 0`, since the zero has no sign here.
-/

namespace Azurite.AzComplexBigExpFloat

/-- **`1/z`**, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)`. -/
def recipPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded := divPrecRound one z pRe pIm mRe mIm

/-- **`1/√z`**, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def rsqrtPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  rootPrecRound z (AzInt.ofInt (-2)) pRe pIm mRe mIm

/-- **`1/√w`** for a Gaussian rational `w`. -/
def rsqrtGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  rootGaussianRatPrecRound w (AzInt.ofInt (-2)) pRe pIm mRe mIm

end Azurite.AzComplexBigExpFloat
