/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Basic
public import Azurite.AzComplexBigExpFloat.LnBetaGaussianRat

@[expose] public section

/-!
# The logarithm of the complex Beta function on `AzComplexFloat`

`lnBetaPrecRound a b pRe pIm mRe mIm` is `ln B(a, b) = ln Γ(a) + ln Γ(b) − ln Γ(a + b)` with the principal branch of `ln Γ`, and
`lnAbsBetaPrecRound a b p mode` its real part `ln |B(a, b)|`: the functions of `AzComplexBigExpFloat`
(`AzComplexBigExpFloat/LnBeta.lean`) on the arguments, each part fitted into the exponent range.  The loops have fuel, and a part
whose fuel runs out is `NaN`.

**Gaussian rationals.**  `lnBetaGaussianRatPrecRound`, `lnAbsBetaGaussianRatPrecRound` for two Gaussian rationals and
`lnBetaFloatGaussianRatPrecRound`, `lnAbsBetaFloatGaussianRatPrecRound` for a float and a Gaussian rational
(`AzComplexBigExpFloat/LnBetaGaussianRat.lean`).

**Special values.**

| arguments | `ln B(a, b)` |
|---|---|
| a part is `NaN` or infinite | `NaN + NaN i` |
| `a` or `b` is `±0 ± 0i` or `−n ± 0i`, `n = 1, 2, …` | `NaN + NaN i` |
| `a + b` is `0, −1, −2, …`, neither `a` nor `b` is a pole | `−∞ + NaN i` |
| `a` and `b` real | the real `ln \|B\|`, and a multiple of `π` (the limits from above of the three `ln Γ`) |

**Zeros.**  A real part that is an exact zero is `+0`.  An imaginary part that is an exact zero is `−0` if the imaginary parts of both
arguments are negative or `−0`, else `+0`; for Gaussian rationals it is `+0`.  The imaginary part on the real axis does not depend on
the signs of the imaginary zeros of the arguments.
-/

namespace Azurite.AzComplexFloat

open AzComplexBigExpFloat (lnBetaPart)

/-- `ln B(a, b)` with the fuel of the loops explicit. -/
def lnBetaPrecRoundFuel (fuel : ℕ × ℕ) (a b : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else pair (AzFloat.fitRange (lnBetaPart false fuel.1 a.toBig b.toBig pRe mRe) pRe mRe true)
    (AzFloat.fitRange (lnBetaPart true fuel.2 a.toBig b.toBig pIm mIm) pIm mIm (a.im.signBit || b.im.signBit))

/-- **`ln B(a, b)`**, each part rounded once (`NaN` for a zero precision, or in a part whose fuel runs out). -/
def lnBetaPrecRound (a b : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  lnBetaPrecRoundFuel (AzBigExpFloat.zivDefaultFuel pRe, AzBigExpFloat.zivDefaultFuel pIm) a b pRe pIm mRe mIm

/-- `ln B(a, b)` at the largest precision of the parts, to nearest. -/
def lnBeta (a b : AzComplexFloat) : AzComplexFloat :=
  (lnBetaPrecRound a b (max a.maxPrecision b.maxPrecision) (max a.maxPrecision b.maxPrecision) .Nearest .Nearest).1

/-- `ln B(a, b)` for Gaussian rationals, with the fuel of the loops explicit. -/
def lnBetaGaussianRatPrecRoundFuel (fuel : ℕ × ℕ) (a b : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.lnBetaGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- **`ln B(a, b)`** for Gaussian rationals, each part rounded once (`NaN` for a zero precision, or in a part whose fuel runs out). -/
def lnBetaGaussianRatPrecRound (a b : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.lnBetaGaussianRatPrecRound a b pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- `ln B(a, b)` for a float and a Gaussian rational, with the fuel of the loops explicit. -/
def lnBetaFloatGaussianRatPrecRoundFuel (fuel : ℕ × ℕ) (a : AzComplexFloat) (b : AzGaussianRat) (pRe pIm : Nat)
    (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.lnBetaFloatGaussianRatPrecRoundFuel fuel a.toBig b pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- **`ln B(a, b)`** for a float and a Gaussian rational, each part rounded once (`NaN` for a zero precision, or in a part whose fuel runs
out). -/
def lnBetaFloatGaussianRatPrecRound (a : AzComplexFloat) (b : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.lnBetaFloatGaussianRatPrecRound a.toBig b pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- `ln |B(a, b)|` with the fuel of its loop explicit. -/
def lnAbsBetaPrecRoundFuel (fuel : ℕ) (a b : AzComplexFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  AzFloat.fitRange (AzComplexBigExpFloat.lnAbsBetaPrecRoundFuel fuel a.toBig b.toBig p mode) p mode true

/-- **`ln |B(a, b)|`**, the real part of `ln B(a, b)`, rounded to precision `p` with `mode` (`NaN` for a zero precision, or if the fuel
runs out). -/
def lnAbsBetaPrecRound (a b : AzComplexFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  lnAbsBetaPrecRoundFuel (AzBigExpFloat.zivDefaultFuel p) a b p mode

/-- `ln |B(a, b)|` at the largest precision of the parts, to nearest. -/
def lnAbsBeta (a b : AzComplexFloat) : AzFloat := (lnAbsBetaPrecRound a b (max a.maxPrecision b.maxPrecision) .Nearest).1

/-- `ln |B(a, b)|` for Gaussian rationals, with the fuel of its loop explicit. -/
def lnAbsBetaGaussianRatPrecRoundFuel (fuel : ℕ) (a b : AzGaussianRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  AzFloat.fitRange (AzComplexBigExpFloat.lnAbsBetaGaussianRatPrecRoundFuel fuel a b p mode) p mode true

/-- **`ln |B(a, b)|`** for Gaussian rationals (`NaN` for a zero precision, or if the fuel runs out). -/
def lnAbsBetaGaussianRatPrecRound (a b : AzGaussianRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  AzFloat.fitRange (AzComplexBigExpFloat.lnAbsBetaGaussianRatPrecRound a b p mode) p mode true

/-- `ln |B(a, b)|` for a float and a Gaussian rational, with the fuel of its loop explicit. -/
def lnAbsBetaFloatGaussianRatPrecRoundFuel (fuel : ℕ) (a : AzComplexFloat) (b : AzGaussianRat) (p : Nat) (mode : RoundingMode) :
    AzFloat × Ordering :=
  AzFloat.fitRange (AzComplexBigExpFloat.lnAbsBetaFloatGaussianRatPrecRoundFuel fuel a.toBig b p mode) p mode true

/-- **`ln |B(a, b)|`** for a float and a Gaussian rational (`NaN` for a zero precision, or if the fuel runs out). -/
def lnAbsBetaFloatGaussianRatPrecRound (a : AzComplexFloat) (b : AzGaussianRat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  AzFloat.fitRange (AzComplexBigExpFloat.lnAbsBetaFloatGaussianRatPrecRound a.toBig b p mode) p mode true

end Azurite.AzComplexFloat
