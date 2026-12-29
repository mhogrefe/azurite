/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.LnGammaGaussianRat
public import Azurite.AzComplexFloat.Gamma

@[expose] public section

/-!
# The logarithm of the complex gamma function on `AzComplexFloat`

`lnGammaPrecRound z` is the principal branch of `ln Γ(z)` as in `AzComplexBigExpFloat/LnGamma.lean`, each part rounded once and
fitted into the exponent range; `lnAbsGammaPrecRound z` is its real part `ln |Γ(z)|`.  As there, the loops have fuel, and a part is
correctly rounded, or `NaN` if its fuel runs out; `lnGammaPrecRoundFuel` and `lnAbsGammaPrecRoundFuel` take the fuel.

**The real axis**, `Im z = ±0`.  The real part is the real function `ln |Γ(x)|`, `+∞` at the poles and at `±∞`.  The sign of the zero
imaginary part of `z` is the side of the axis, and the imaginary part of the result is the limit from that side (`lnGammaAxisImF`):

* `x > 0`: a zero with the direction of `ln Γ` across the axis, `ln Γ(x + iε) = ln Γ(x) + iε ψ(x) + …`: the sign of `Im z` where
  `ψ(x) > 0`, the opposite one where `ψ(x) < 0` (`gammaDecreasing`).  For example `ln Γ(2 + 0i) = 0 + 0i` and
  `ln Γ(1 + 0i) = 0 − 0i`.
* `x < 0` between two poles: `π ⌊x⌋` above the axis and `−π ⌊x⌋` below it, correctly rounded.
* `x = ±0`: as `−ln z`, with the argument of Annex G of the C99 standard: `ln Γ(+0 ± 0i) = +∞ ∓ 0i` and `ln Γ(−0 ± 0i) = +∞ ∓ πi`.
* the poles `−1, −2, …` and `−∞`: `NaN`.

**Gaussian rationals.**  `lnGammaGaussianRatPrecRound w` and `lnAbsGammaGaussianRatPrecRound w` are `ln Γ(w)` and `ln |Γ(w)|` at a
Gaussian rational `w`, which is not rounded first (`AzComplexBigExpFloat/LnGammaGaussianRat.lean`).  A Gaussian rational has no signed
zeros: at a real `w` the imaginary part is `+0` for `w > 0` and the limit from above, `π ⌊w⌋`, between two poles.

**Special values.**  `a` and `b` are finite, `b ≠ 0`; `t` is a sign.

| `z` | `ln Γ(z)` |
|---|---|
| a part is `NaN` | `NaN + NaN i` |
| `−n ± 0i`, `n = 1, 2, …`, and `−∞ ± 0i` | `+∞ + NaN i` |
| `+∞ ± 0i` | `+∞ ± 0i` |
| `+∞ + tbi` | `+∞ + t∞ i` |
| `a + t∞ i`, `±0 + t∞ i` | `−∞ + t∞ i` |
| `−∞ + tbi` | `−∞ − t∞ i` |
| `±∞ + t∞ i` | `NaN + NaN i` |

Off the real axis no part of `ln Γ(z)` at a finite `z` is known to be `0`, and none is returned.
-/

namespace Azurite.AzComplexFloat

open AzComplexBigExpFloat (lnGammaPart)

/-- **The imaginary part of `ln Γ` on the real axis**, on the side `pos` of it (`true`: `Im z = +0`). -/
def lnGammaAxisImF (a : AzFloat) (pos : Bool) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  if a.isZero then
    if a.signBit then (AzFloat.zero (!pos), .eq)
    else AzFloat.fitRange (AzBigExpFloat.piIntPrecRound (if pos then -1 else 1) p mode) p mode true
  else if AzBigExpFloat.lt .zero a.big then (AzFloat.zero (pos != gammaDecreasing a), .eq)
  else if a.big.isFinite && !AzBigExpFloat.isInteger a.big then
    AzFloat.fitRange (AzBigExpFloat.piIntPrecRound
      (if pos then AzBigExpFloat.truncToAzInt a.big - 1 else -(AzBigExpFloat.truncToAzInt a.big - 1)) p mode) p mode true
  else (.nan, .eq)

/-- `ln Γ(z)` with the fuel of the loops explicit. -/
def lnGammaPrecRoundFuel (fuel : ℕ × ℕ) (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else pair (AzFloat.fitRange (lnGammaPart false fuel.1 z.toBig pRe mRe) pRe mRe true)
    (if z.im.isZero && !z.re.big.isNaN then lnGammaAxisImF z.re z.im.signBit pIm mIm
      else AzFloat.fitRange (lnGammaPart true fuel.2 z.toBig pIm mIm) pIm mIm z.im.signBit)

/-- **`ln Γ(z)`**, the principal branch, each part rounded once (`NaN` for a zero precision, or in a part whose fuel runs out). -/
def lnGammaPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  lnGammaPrecRoundFuel (AzBigExpFloat.zivDefaultFuel pRe, AzBigExpFloat.zivDefaultFuel pIm) z pRe pIm mRe mIm

/-- `ln Γ(z)` at the larger precision of the parts, to nearest. -/
def lnGamma (z : AzComplexFloat) : AzComplexFloat :=
  (lnGammaPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- `ln |Γ(z)|` with the fuel of its loop explicit. -/
def lnAbsGammaPrecRoundFuel (fuel : ℕ) (z : AzComplexFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  AzFloat.fitRange (AzComplexBigExpFloat.lnAbsGammaPrecRoundFuel fuel z.toBig p mode) p mode true

/-- **`ln |Γ(z)|`**, the real part of `ln Γ(z)`, rounded to precision `p` with `mode` (`NaN` for a zero precision, or if the fuel runs
out). -/
def lnAbsGammaPrecRound (z : AzComplexFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  lnAbsGammaPrecRoundFuel (AzBigExpFloat.zivDefaultFuel p) z p mode

/-- `ln |Γ(z)|` at the larger precision of the parts, to nearest. -/
def lnAbsGamma (z : AzComplexFloat) : AzFloat := (lnAbsGammaPrecRound z z.maxPrecision .Nearest).1

/-- `ln Γ(w)` for a Gaussian rational `w`, with the fuel of the loops explicit. -/
def lnGammaGaussianRatPrecRoundFuel (fuel : ℕ × ℕ) (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.lnGammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- **`ln Γ(w)`** for a Gaussian rational `w`, each part rounded once (`NaN` for a zero precision, or in a part whose fuel runs
out). -/
def lnGammaGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.lnGammaGaussianRatPrecRound w pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- `ln |Γ(w)|` for a Gaussian rational `w`, with the fuel of its loop explicit. -/
def lnAbsGammaGaussianRatPrecRoundFuel (fuel : ℕ) (w : AzGaussianRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  AzFloat.fitRange (AzComplexBigExpFloat.lnAbsGammaGaussianRatPrecRoundFuel fuel w p mode) p mode true

/-- **`ln |Γ(w)|`** for a Gaussian rational `w`, rounded to precision `p` with `mode` (`NaN` for a zero precision, or if the fuel runs
out). -/
def lnAbsGammaGaussianRatPrecRound (w : AzGaussianRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  AzFloat.fitRange (AzComplexBigExpFloat.lnAbsGammaGaussianRatPrecRound w p mode) p mode true

end Azurite.AzComplexFloat
