/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.ReciprocalGammaGaussianRat
public import Azurite.AzComplexFloat.Gamma

@[expose] public section

/-!
# The reciprocal of the complex gamma function on `AzComplexFloat`

`reciprocalGammaPrecRound z` is `1/Γ(z)` as in `AzComplexBigExpFloat/ReciprocalGamma.lean`, each part rounded once and fitted into the
exponent range.  As there, the loops have fuel, and a part is correctly rounded, or `NaN` if its fuel runs out;
`reciprocalGammaPrecRoundFuel` takes the fuel of the two parts.

**The real axis**, `Im z = ±0`.  The real part is the real function `AzFloat.reciprocalGammaPrecRound`: `1/Γ(±0 ± 0i)` has the real part
`±0`, and at the other zeros `−1, −2, …` the real part is `+0`.  The imaginary part is a zero with the direction of `1/Γ` across the
axis: `1/Γ(a + iε) = 1/Γ(a) + iε (1/Γ)'(a) + …`, so its sign is that of `Im z` where `(1/Γ)' > 0`, and the opposite one where
`(1/Γ)' < 0` (`reciprocalGammaIncreasing`).  `(1/Γ)' = −Γ'/Γ²` has the sign opposite to that of `Γ'`, and `(1/Γ)'(−n) = (−1)^n n!`.  For
example `1/Γ(1 + 0i) = 1 + 0i`, `1/Γ(2 + 0i) = 1 − 0i`, `1/Γ(+0 + 0i) = +0 + 0i` and `1/Γ(−1 + 0i) = +0 − 0i`.

**Gaussian rationals.**  `reciprocalGammaGaussianRatPrecRound w` is `1/Γ(w)` at a Gaussian rational `w`, which is not rounded first
(`AzComplexBigExpFloat/ReciprocalGammaGaussianRat.lean`).  A Gaussian rational has no signed zeros: the zero imaginary part of `1/Γ` at
a real `w` is `+0`, as is the real part at the zeros `0, −1, −2, …`.

**Special values.**  `a` and `b` are finite, `b ≠ 0`; `t` is a sign.

| `z` | `1/Γ(z)` |
|---|---|
| a part is `NaN` | `NaN + NaN i` |
| `−∞ ± 0i` | `NaN + NaN i`, as the real function |
| `+∞ ± 0i` | `+0 ∓ 0i` |
| `+∞ + tbi` | `+0 + t0 i` |
| `−∞ + tbi`, `a + t∞ i`, `±0 + t∞ i`, `±∞ + t∞ i` | `NaN + NaN i` |

In the row of `+∞ + tbi` the modulus tends to `0` and the direction has no limit; the sign of the imaginary zero keeps
`1/Γ(conj z) = conj (1/Γ(z))`.  Off the real axis no part of `1/Γ(z)` at a finite `z` is known to be `0`, and none is returned.
-/

namespace Azurite.AzComplexFloat

open AzComplexBigExpFloat (reciprocalGammaPart reciprocalGammaAxisIm)

/-- Is `(1/Γ)'(a) > 0` at a real `a` where `1/Γ` is defined?  At `±0`, where the derivative is `1`; at `−n`, where it is `(−1)^n n!`;
and elsewhere where `Γ' < 0` (`gammaDecreasing`). -/
def reciprocalGammaIncreasing (a : AzFloat) : Bool :=
  if a.isZero then true
  else if a.big.isFinite && AzBigExpFloat.isInteger a.big && a.big.isNegative then !(AzBigExpFloat.truncToAzInt a.big).isOdd
  else gammaDecreasing a

/-- The real part on the real axis: the real function. -/
def reciprocalGammaAxisRe (fuel : ℕ) (a : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  AzFloat.fitRange (AzBigExpFloat.reciprocalGammaPrecRoundFuel fuel a.big p mode) p mode (if a.isZero then a.signBit else true)

/-- The imaginary part on the real axis: `NaN` where the real function is not defined, else a zero with the direction of `1/Γ` across
the axis; `pos` is the sign of `Im z`. -/
def reciprocalGammaAxisImF (a : AzFloat) (pos : Bool) : AzFloat × Ordering :=
  if (reciprocalGammaAxisIm a.big).1.isNaN then (.nan, .eq)
  else (AzFloat.zero (pos == reciprocalGammaIncreasing a), .eq)

/-- `1/Γ(z)` with the fuel of the loops explicit. -/
def reciprocalGammaPrecRoundFuel (fuel : ℕ × ℕ) (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else if z.im.isZero && !z.re.big.isNaN then
    pair (reciprocalGammaAxisRe fuel.1 z.re pRe mRe) (reciprocalGammaAxisImF z.re z.im.signBit)
  else pair (AzFloat.fitRange (reciprocalGammaPart false fuel.1 z.toBig pRe mRe) pRe mRe true)
    (AzFloat.fitRange (reciprocalGammaPart true fuel.2 z.toBig pIm mIm) pIm mIm z.im.signBit)

/-- **`1/Γ(z)`**, each part rounded once (`NaN` for a zero precision, or in a part whose fuel runs out). -/
def reciprocalGammaPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  reciprocalGammaPrecRoundFuel (AzBigExpFloat.zivDefaultFuel pRe, AzBigExpFloat.zivDefaultFuel pIm) z pRe pIm mRe mIm

/-- `1/Γ(z)` at the larger precision of the parts, to nearest. -/
def reciprocalGamma (z : AzComplexFloat) : AzComplexFloat :=
  (reciprocalGammaPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- `1/Γ(w)` for a Gaussian rational `w`, with the fuel of the loops explicit. -/
def reciprocalGammaGaussianRatPrecRoundFuel (fuel : ℕ × ℕ) (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.reciprocalGammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- **`1/Γ(w)`** for a Gaussian rational `w`, each part rounded once (`NaN` for a zero precision, or in a part whose fuel runs out). -/
def reciprocalGammaGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.reciprocalGammaGaussianRatPrecRound w pRe pIm mRe mIm) pRe pIm mRe mIm true true

end Azurite.AzComplexFloat
