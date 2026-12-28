/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.LambertW

@[expose] public section

/-!
# The complex tree function

`treeTPrecRound z k` is `T_k(z) = −W_k(−z)`, a solution `t` of `t e^(−t) = z`, for any integer `k`: the function of DLMF §4.13 on the branches of the Lambert
function (`LambertW.lean`).  `treeTGaussianRatPrecRound` is the same for a Gaussian rational.  Each part is rounded once.

**Branch cuts.**  They are the negatives of those of `W_k`: on the positive axis, from `1/e` for `T₀`, and from `0` for the others.  Zeros have no signs here, and
`−x` for `x > 0` belongs to the upper side of the cut of `W_k`, so `x` belongs to the **lower** side of that of `T_k`: the imaginary part of `T₀(x)` is negative for
`x > 1/e`.  `T₀(x)` is real for `x ≤ 1/e`, and `T₋₁(x)` for `0 < x < 1/e`: these are the real functions `treeT0` and `treeTm1`.

**Special values** for `k ≠ 0`: `T_k(0) = +∞ − (2k − sgn k)π i`.  If a part of `z` is infinite and none is `NaN`, `T_k(z) = −∞ − (arg (−z) + 2πk) i`;
`−∞ + NaN i` if the other part is `NaN`; and `NaN + NaN i` for any other `z` with a `NaN` part.  `T₀(0) = 0`.
-/

namespace Azurite.AzComplexBigExpFloat

/-- The negative of a result, with the comparisons reversed. -/
def negRoundedC (r : Rounded) : Rounded := (-r.1, r.2.1.swap, r.2.2.swap)

/-- **`T_k(z) = −W_k(−z)`**, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def treeTPrecRound (z : AzComplexBigExpFloat) (k : AzInt) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  negRoundedC (lambertWPrecRound (-z) k pRe pIm (-mRe) (-mIm))

/-- **`T_k(w)`** for a Gaussian rational `w`. -/
def treeTGaussianRatPrecRound (w : AzGaussianRat) (k : AzInt) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  negRoundedC (lambertWGaussianRatPrecRound (-w) k pRe pIm (-mRe) (-mIm))

end Azurite.AzComplexBigExpFloat
