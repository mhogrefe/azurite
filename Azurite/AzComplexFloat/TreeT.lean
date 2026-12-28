/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.LambertW
public import Azurite.AzComplexBigExpFloat.TreeT

@[expose] public section

/-!
# The complex tree function on `AzComplexFloat`

`treeTPrecRound z k` is `T_k(z) = −W_k(−z)` for the branch `W_k` of `LambertW.lean`, each part rounded once and fitted into the exponent range.

**Branch cuts.**  The cuts are on the positive axis: that of `T₀` begins at `1/e`, those of the other branches at `0`.  The sign of a zero imaginary part chooses the
side, so that `T_k(conj z) = conj T_{−k}(z)` for all `z`.  `T₀(x ± 0i)` for `x ≤ 1/e` is the real value `± 0i`.

**Special values** for `z = a + bi`, with `θ = arg (−z)`, the value of `atan2 (−b) (−a)`:

| `z` | `T_k(z)` |
|---|---|
| `±0 ± 0i`, `k = 0` | `z` |
| `±0 ± 0i`, `k ≠ 0` | `+∞ − (θ + (2k − sgn k)π) i` |
| infinite, no part is `NaN` | `−∞ − (θ + 2πk) i` |
| infinite, the other part is `NaN` | `−∞ + NaN i` |
| any other `z` with a `NaN` part | `NaN + NaN i` |

The version for a Gaussian rational `w` is that of `AzComplexBigExpFloat/TreeT.lean`, for which a positive `w` is on the lower side of the cut; exact zeros in the
results are `+0`.
-/

namespace Azurite.AzComplexFloat

/-- The negative of a result, with the comparisons reversed. -/
def negRoundedC (r : Rounded) : Rounded := (-r.1, r.2.1.swap, r.2.2.swap)

/-- **`T_k(z) = −W_k(−z)`**, each part rounded once (`NaN` for a zero precision). -/
def treeTPrecRound (z : AzComplexFloat) (k : AzInt) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  negRoundedC (lambertWPrecRound (-z) k pRe pIm (-mRe) (-mIm))

/-- `T_k(z)` at the larger precision of the parts, to nearest. -/
def treeT (z : AzComplexFloat) (k : AzInt) : AzComplexFloat := (treeTPrecRound z k z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- **`T_k(w)`** for a Gaussian rational `w`, each part rounded once. -/
def treeTGaussianRatPrecRound (w : AzGaussianRat) (k : AzInt) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.treeTGaussianRatPrecRound w k pRe pIm mRe mIm) pRe pIm mRe mIm true true

end Azurite.AzComplexFloat
