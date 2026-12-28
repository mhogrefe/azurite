/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.InvTrig
public import Azurite.AzComplexBigExpFloat.LambertW

@[expose] public section

/-!
# The complex Lambert `W` function on `AzComplexFloat`

`lambertWPrecRound z k` is the branch `W_k(z)` of DLMF §4.13, for any integer `k`.  The parts are those of
`AzComplexBigExpFloat/LambertW.lean`, each rounded once and fitted into the exponent range.

**Branch cuts.**  The cuts are on the negative axis: that of `W₀` ends at `−1/e`, those of the other branches at `0`, and `W₁` and `W₋₁` have
the branch point `−1/e` on one side of their cuts.  The sign of a zero imaginary part chooses the side, so that
`W_k(conj z) = conj W_{−k}(z)` for all `z`.  For `x < −1/e` this gives `W_k(x − 0i) = W_{k−1}(x + 0i)`.

**Real values.**  `W₀(x ± 0i)` for `x ≥ −1/e` is the real value `± 0i`.  `W₋₁(x + 0i)` for `−1/e < x < 0` is the real value of the branch
`W₋₁` with the imaginary part `−0`, and `W₁(x − 0i)` is the same value with the imaginary part `+0`: these are the limits from the two sides.

**Special values** for `z = a + bi`, where `s` and `t` are the signs of `a` and `b`, also for zeros, and `θ = arg z` is the value of
`atan2 b a`, so that `θ = 0` or `t π` for `z = ±0 ± 0i`:

| `z` | `W_k(z)` |
|---|---|
| `±0 ± 0i`, `k = 0` | `z` |
| `±0 ± 0i`, `k ≠ 0` | `−∞ + (θ + (2k − sgn k)π) i`; an imaginary part `0` has the sign of `k` |
| infinite, no part is `NaN` | `+∞ + (θ + 2πk) i`; an imaginary part `0`, for `a = +∞` and `k = 0`, has the sign `t` |
| infinite, the other part is `NaN` | `+∞ + NaN i` |
| any other `z` with a `NaN` part | `NaN + NaN i` |

These are the limits.  The version for a Gaussian rational is the same; the zero parts of a rational count as `+0`, and exact zeros in the
results are `+0`.
-/

namespace Azurite.AzComplexFloat

open AzComplexBigExpFloat (lambertWPart lamSgn quarterPiRound signedBy)

/-- `W_k(−0 ± 0i)`, for `k ≠ 0`: the argument `θ` is `π` for `up`, and otherwise `−π`. -/
def lambertWNegZeroIm (up : Bool) (k : AzInt) (p : ℕ) [NeZero p] (mode : RoundingMode) : AzFloat × Ordering :=
  AzFloat.fitRange (quarterPiRound (AzInt.ofInt (if up then 4 else -4) + AzInt.ofInt 8 * k - AzInt.ofInt 4 * lamSgn k) p mode) p mode
    (decide (0 < k))

/-- The branch for the upper side of the cut: `−k` if `z` is on the lower side. -/
def lamSideBranch (z : AzComplexFloat) (k : AzInt) : AzInt := if z.im.isNegZero then -k else k

/-- **`W_k(z)`**, each part rounded once (`NaN` for a zero precision). -/
def lambertWPrecRound (z : AzComplexFloat) (k : AzInt) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h : pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else
    haveI : NeZero pRe := ⟨fun h' => h (Or.inl h')⟩
    haveI : NeZero pIm := ⟨fun h' => h (Or.inr h')⟩
    if z.re.isNegZero && z.im.isZero && decide (k ≠ 0) then
      pair (.infinity false, .eq) (lambertWNegZeroIm z.im.signBit k pIm mIm)
    else
      pair (AzFloat.fitRange (lambertWPart false z.re.big z.im.big (lamSideBranch z k) pRe mRe) pRe mRe z.re.signBit)
        (AzFloat.fitRange (signedBy z.im.isNegZero (lambertWPart true z.re.big z.im.big (lamSideBranch z k) pIm) mIm) pIm mIm
          (if k = 0 then z.im.signBit else decide (0 < k)))

/-- `W_k(z)` at the larger precision of the parts, to nearest. -/
def lambertW (z : AzComplexFloat) (k : AzInt) : AzComplexFloat :=
  (lambertWPrecRound z k z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- **`W_k(w)`** for a Gaussian rational `w`, each part rounded once. -/
def lambertWGaussianRatPrecRound (w : AzGaussianRat) (k : AzInt) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.lambertWGaussianRatPrecRound w k pRe pIm mRe mIm) pRe pIm mRe mIm true true

end Azurite.AzComplexFloat
