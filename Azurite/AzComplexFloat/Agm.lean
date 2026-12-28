/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Agm
public import Azurite.AzComplexFloat.InvHyp

@[expose] public section

/-!
# The complex arithmetic–geometric mean on `AzComplexFloat`

`agmPrecRound z w` is `AGM(z, w)` with the right choice of the square roots, as in `AzComplexBigExpFloat/Agm.lean`, each part rounded once and
fitted into the exponent range.  `agmGaussianRatPrecRound` is the same for two Gaussian rationals.  As there, the loops have fuel, and a part is
correctly rounded, or `NaN` if the fuel runs out.

**Branch cut.**  If `w/z` is a negative real number, both square roots of `zw` are equally close to the arithmetic mean.  The one with
`Im (b₁/a₁) > 0` is used, so that `AGM(1, −2) = AGM(−2, 1) = −0.423 − 0.661i`; the only exception is that the value is the conjugate of that if
the imaginary parts of `z` and `w` are both `−0`.  Hence `AGM(conj z, conj w) = conj AGM(z, w)` for all real `z` and `w` with imaginary parts of
the same sign.

**Zeros.**  A part that is exactly `0` is `−0` if that part of `z` and that part of `w` are both negative or `−0`, and `+0` otherwise; for
Gaussian rationals it is `+0`.

**Special values.**  `x` and `y` are positive, finite or `∞`, and at least one of them is `∞`; `s` and `t` are signs.

| `z` | `w` | `AGM(z, w)` |
|---|---|---|
| `±0 ± 0i` | finite | `±0 ± 0i` |
| `sx ± 0i` | `sy ± 0i` | `s∞ ± 0i` |
| `±0 + txi` | `±0 + tyi` | `±0 + t∞ i` |
| a part is infinite, and none of the above | any | `NaN + NaN i` |
| a part is `NaN` | any | `NaN + NaN i` |

and the same with `z` and `w` exchanged.  So `AGM(∞, 0) = AGM(∞, −1) = NaN + NaN i`: the real function is `NaN` there, too.
-/

namespace Azurite.AzComplexFloat

open AzComplexBigExpFloat (agmPart agmRatPart signedBy)

/-- Are the imaginary parts both `−0`? -/
def agmConj (z w : AzComplexFloat) : Bool := z.im.isNegZero && w.im.isNegZero

/-- `AGM(z, w)` with the fuel of the loops explicit. -/
def agmPrecRoundFuel (fuel : ℕ × ℕ) (z w : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else pair (AzFloat.fitRange (agmPart false fuel.1 z.toBig w.toBig pRe mRe) pRe mRe (z.re.signBit || w.re.signBit))
    (AzFloat.fitRange (signedBy (agmConj z w) (fun m => agmPart true fuel.2 z.toBig w.toBig pIm m) mIm) pIm mIm (z.im.signBit || w.im.signBit))

/-- **`AGM(z, w)`**, each part rounded once (`NaN` for a zero precision, or if the fuel runs out). -/
def agmPrecRound (z w : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  agmPrecRoundFuel (AzBigExpFloat.zivDefaultFuel pRe, AzBigExpFloat.zivDefaultFuel pIm) z w pRe pIm mRe mIm

/-- `AGM(z, w)` at the largest precision of the parts, to nearest. -/
def agm (z w : AzComplexFloat) : AzComplexFloat :=
  let p := max z.maxPrecision w.maxPrecision
  (agmPrecRound z w p p .Nearest .Nearest).1

/-- `AGM(u, v)` for Gaussian rationals with the fuel of the loops explicit. -/
def agmGaussianRatPrecRoundFuel (fuel : ℕ × ℕ) (u v : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else pair (AzFloat.fitRange (agmRatPart false fuel.1 u v pRe mRe) pRe mRe true) (AzFloat.fitRange (agmRatPart true fuel.2 u v pIm mIm) pIm mIm true)

/-- **`AGM(u, v)`** for Gaussian rationals, each part rounded once (`NaN` for a zero precision, or if the fuel runs out). -/
def agmGaussianRatPrecRound (u v : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  agmGaussianRatPrecRoundFuel (AzBigExpFloat.zivDefaultFuel pRe, AzBigExpFloat.zivDefaultFuel pIm) u v pRe pIm mRe mIm

end Azurite.AzComplexFloat
