/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.GammaGaussianRat
public import Azurite.AzComplexFloat.InvHyp
public import Azurite.AzBigExpFloat.Digamma
public import Azurite.AzBigExpFloat.LnGamma

@[expose] public section

/-!
# The complex gamma function on `AzComplexFloat`

`gammaPrecRound z` is `Γ(z)` as in `AzComplexBigExpFloat/Gamma.lean`, each part rounded once and fitted into the exponent range.  As
there, the loops have fuel, and a part is correctly rounded, or `NaN` if its fuel runs out; `gammaPrecRoundFuel` takes the fuel of the
two parts.

**The real axis**, `Im z = ±0`.  The real part is the real function `AzFloat.gammaPrecRound`, so `Γ(±0 ± 0i)` has the real part `±∞`.
The imaginary part is a zero with the direction of `Γ` across the axis: `Γ(a + iε) = Γ(a) + iε Γ'(a) + …`, so its sign is that of
`Im z` where `Γ' > 0`, and the opposite one where `Γ' < 0` (`gammaDecreasing`: the signs of `Γ(a)` and of `ψ(a)` differ).  For example
`Γ(1 + 0i) = 1 − 0i`, `Γ(2 + 0i) = 1 + 0i` and `Γ(+0 + 0i) = ∞ − 0i`, like `1/z`.

**Gaussian rationals.**  `gammaGaussianRatPrecRound w` is `Γ(w)` at a Gaussian rational `w`, which is not rounded first
(`AzComplexBigExpFloat/GammaGaussianRat.lean`).  A Gaussian rational has no signed zeros: the zero imaginary part of `Γ` at a real `w` is
`+0`, and `Γ(w)` is `NaN + NaN i` at the poles `0, −1, −2, …`.

**Special values.**  `a` and `b` are finite, `b ≠ 0`; `t` is a sign.

| `z` | `Γ(z)` |
|---|---|
| a part is `NaN` | `NaN + NaN i` |
| `−n ± 0i`, `n = 1, 2, …`, and `−∞ ± 0i` | `NaN + NaN i`, as the real function |
| `+∞ ± 0i` | `∞ ± 0i` |
| `+∞ + tbi`, `+∞ + t∞ i` | `NaN + NaN i` |
| `−∞ + tbi`, `a + t∞ i`, `±0 + t∞ i`, `−∞ + t∞ i` | `+0 + t0 i` |

The modulus tends to `0` in the last row, and the direction has no limit; the sign of the imaginary zero keeps
`Γ(conj z) = conj Γ(z)`.  Off the real axis no part of `Γ(z)` at a finite `z` is known to be `0`, and none is returned.
-/

namespace Azurite.AzComplexFloat

open AzComplexBigExpFloat (gammaPart gammaAxisIm)

/-- Is `Γ'(a) < 0` at a real `a` where `Γ` is defined?  At `±0`, where `Γ'` is `−∞`; and where `Γ(a)` and `ψ(a)` have opposite
signs (`ψ` rounded to one bit; a `NaN` there counts as positive). -/
def gammaDecreasing (a : AzFloat) : Bool :=
  if a.isZero then true
  else if a.big.isFinite then
    AzBigExpFloat.gammaSign a.big == (AzBigExpFloat.digammaPrecRound a.big 1 .Nearest).1.isNegative
  else false

/-- The real part on the real axis: the real function, `±∞` at `±0`. -/
def gammaAxisRe (fuel : ℕ) (a : AzFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  if a.isZero then (AzFloat.infinity a.signBit, .eq)
  else AzFloat.fitRange (AzBigExpFloat.gammaPrecRoundFuel fuel a.big p mode) p mode true

/-- The imaginary part on the real axis: `NaN` where the real function is not defined, else a zero with the direction of `Γ` across
the axis; `pos` is the sign of `Im z`. -/
def gammaAxisImF (a : AzFloat) (pos : Bool) : AzFloat × Ordering :=
  if !a.isZero && (gammaAxisIm a.big).1.isNaN then (.nan, .eq)
  else (AzFloat.zero (pos != gammaDecreasing a), .eq)

/-- `Γ(z)` with the fuel of the loops explicit. -/
def gammaPrecRoundFuel (fuel : ℕ × ℕ) (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else if z.im.isZero && !z.re.big.isNaN then pair (gammaAxisRe fuel.1 z.re pRe mRe) (gammaAxisImF z.re z.im.signBit)
  else pair (AzFloat.fitRange (gammaPart false fuel.1 z.toBig pRe mRe) pRe mRe true)
    (AzFloat.fitRange (gammaPart true fuel.2 z.toBig pIm mIm) pIm mIm z.im.signBit)

/-- **`Γ(z)`**, each part rounded once (`NaN` for a zero precision, or in a part whose fuel runs out). -/
def gammaPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  gammaPrecRoundFuel (AzBigExpFloat.zivDefaultFuel pRe, AzBigExpFloat.zivDefaultFuel pIm) z pRe pIm mRe mIm

/-- `Γ(z)` at the larger precision of the parts, to nearest. -/
def gamma (z : AzComplexFloat) : AzComplexFloat :=
  (gammaPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- `Γ(w)` for a Gaussian rational `w`, with the fuel of the loops explicit. -/
def gammaGaussianRatPrecRoundFuel (fuel : ℕ × ℕ) (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.gammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- **`Γ(w)`** for a Gaussian rational `w`, each part rounded once (`NaN` for a zero precision, or in a part whose fuel runs out). -/
def gammaGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.gammaGaussianRatPrecRound w pRe pIm mRe mIm) pRe pIm mRe mIm true true

end Azurite.AzComplexFloat
