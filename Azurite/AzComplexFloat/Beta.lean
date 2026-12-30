/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Basic
public import Azurite.AzComplexBigExpFloat.BetaGaussianRat

@[expose] public section

/-!
# The complex Beta function on `AzComplexFloat`

`betaPrecRound a b pRe pIm mRe mIm` is `B(a, b) = Γ(a) Γ(b) / Γ(a + b)`, each part rounded once: the function of
`AzComplexBigExpFloat` (`AzComplexBigExpFloat/Beta.lean`) on the arguments, each part fitted into the exponent range.  The loops have
fuel (`betaPrecRoundFuel`), and a part whose fuel runs out is `NaN`.

**Gaussian rationals.**  `betaGaussianRatPrecRound a b` for two Gaussian rationals and `betaFloatGaussianRatPrecRound a b` for a float
and a Gaussian rational, which are not rounded first (`AzComplexBigExpFloat/BetaGaussianRat.lean`).

**Special values.**

| arguments | `B(a, b)` |
|---|---|
| a part is `NaN` or infinite | `NaN + NaN i` |
| `a` or `b` is `±0 ± 0i` or `−n ± 0i`, `n = 1, 2, …` | `NaN + NaN i` |
| `a` and `b` real | the real function, with an imaginary zero |
| `a + b` is `0, −1, −2, …`, neither `a` nor `b` is real | `0 + 0i` |

**Zeros.**  A real part that is an exact zero is `+0`.  An imaginary part that is an exact zero (two real arguments, `b = conj a`, or
`a + b` at a pole of `Γ`) is `−0` if the imaginary parts of both arguments are negative or `−0`, else `+0`; for Gaussian rationals it
is `+0`.
-/

namespace Azurite.AzComplexFloat

open AzComplexBigExpFloat (betaPart)

/-- `B(a, b)` with the fuel of the loops explicit. -/
def betaPrecRoundFuel (fuel : ℕ × ℕ) (a b : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else pair (AzFloat.fitRange (betaPart false fuel.1 a.toBig b.toBig pRe mRe) pRe mRe true)
    (AzFloat.fitRange (betaPart true fuel.2 a.toBig b.toBig pIm mIm) pIm mIm (a.im.signBit || b.im.signBit))

/-- **`B(a, b)`**, each part rounded once (`NaN` for a zero precision, or in a part whose fuel runs out). -/
def betaPrecRound (a b : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  betaPrecRoundFuel (AzBigExpFloat.zivDefaultFuel pRe, AzBigExpFloat.zivDefaultFuel pIm) a b pRe pIm mRe mIm

/-- `B(a, b)` at the largest precision of the parts, to nearest. -/
def beta (a b : AzComplexFloat) : AzComplexFloat :=
  (betaPrecRound a b (max a.maxPrecision b.maxPrecision) (max a.maxPrecision b.maxPrecision) .Nearest .Nearest).1

/-- `B(a, b)` for Gaussian rationals, with the fuel of the loops explicit. -/
def betaGaussianRatPrecRoundFuel (fuel : ℕ × ℕ) (a b : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.betaGaussianRatPrecRoundFuel fuel a b pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- **`B(a, b)`** for Gaussian rationals, each part rounded once (`NaN` for a zero precision, or in a part whose fuel runs out). -/
def betaGaussianRatPrecRound (a b : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.betaGaussianRatPrecRound a b pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- `B(a, b)` for a float and a Gaussian rational, with the fuel of the loops explicit. -/
def betaFloatGaussianRatPrecRoundFuel (fuel : ℕ × ℕ) (a : AzComplexFloat) (b : AzGaussianRat) (pRe pIm : Nat)
    (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.betaFloatGaussianRatPrecRoundFuel fuel a.toBig b pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- **`B(a, b)`** for a float and a Gaussian rational, each part rounded once (`NaN` for a zero precision, or in a part whose fuel runs
out). -/
def betaFloatGaussianRatPrecRound (a : AzComplexFloat) (b : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.betaFloatGaussianRatPrecRound a.toBig b pRe pIm mRe mIm) pRe pIm mRe mIm true true

end Azurite.AzComplexFloat
