/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.DigammaGaussianRat
public import Azurite.AzComplexFloat.LnGamma

@[expose] public section

/-!
# The complex digamma function on `AzComplexFloat`

`digammaPrecRound z` is `ψ(z)` as in `AzComplexBigExpFloat/Digamma.lean`, each part rounded once and fitted into the exponent range.
As there, the loops have fuel, and a part is correctly rounded, or `NaN` if its fuel runs out; `digammaPrecRoundFuel` takes the fuel.

**The real axis**, `Im z = ±0`.  The real part is the real function `ψ(x)`.  The imaginary part is a zero with the sign of `Im z`:
`ψ(x + iε) = ψ(x) + iε ψ′(x) + …` and `ψ′(x) > 0` between the poles.  At `x = ±0` the result is that of `−1/z`:
`ψ(+0 ± 0i) = −∞ ± 0i` and `ψ(−0 ± 0i) = +∞ ± 0i`.  At the poles `−1, −2, …`, which have no sign to tell the side, and at `−∞` it is
`NaN + NaN i`.

**Gaussian rationals.**  `digammaGaussianRatPrecRound w` is `ψ(w)` at a Gaussian rational `w`, which is not rounded first
(`AzComplexBigExpFloat/DigammaGaussianRat.lean`).  A Gaussian rational has no signed zeros: at a real `w` the imaginary part is `+0`,
and the result is `NaN + NaN i` at the poles `0, −1, −2, …`.

**Special values.**  `a` and `b` are finite, `b ≠ 0`; `t` is a sign.

| `z` | `ψ(z)` |
|---|---|
| a part is `NaN` | `NaN + NaN i` |
| `−n ± 0i`, `n = 1, 2, …`, and `−∞ ± 0i` | `NaN + NaN i` |
| `+0 + t0i`, `−0 + t0i` | `−∞ + t0i`, `+∞ + t0i` |
| `+∞ + t0i`, `+∞ + tbi` | `+∞ + t0i` |
| `a + t∞ i`, `±0 + t∞ i` | `+∞ + t(π/2) i` |
| `−∞ + tbi`, `±∞ + t∞ i` | `NaN + NaN i` |

Off the real axis no part of `ψ(z)` at a finite `z` is known to be `0`, and none is returned.
-/

namespace Azurite.AzComplexFloat

open AzComplexBigExpFloat (digammaPart)

/-- `ψ(z)` with the fuel of the loops explicit. -/
def digammaPrecRoundFuel (fuel : ℕ × ℕ) (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else if z.im.isZero && z.re.isZero then pair (AzFloat.infinity (!z.re.signBit), .eq) (AzFloat.zero z.im.signBit, .eq)
  else pair (AzFloat.fitRange (digammaPart false fuel.1 z.toBig pRe mRe) pRe mRe true)
    (AzFloat.fitRange (digammaPart true fuel.2 z.toBig pIm mIm) pIm mIm z.im.signBit)

/-- **`ψ(z)`**, each part rounded once (`NaN` for a zero precision, or in a part whose fuel runs out). -/
def digammaPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  digammaPrecRoundFuel (AzBigExpFloat.zivDefaultFuel pRe, AzBigExpFloat.zivDefaultFuel pIm) z pRe pIm mRe mIm

/-- `ψ(z)` at the larger precision of the parts, to nearest. -/
def digamma (z : AzComplexFloat) : AzComplexFloat :=
  (digammaPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- `ψ(w)` for a Gaussian rational `w`, with the fuel of the loops explicit. -/
def digammaGaussianRatPrecRoundFuel (fuel : ℕ × ℕ) (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.digammaGaussianRatPrecRoundFuel fuel w pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- **`ψ(w)`** for a Gaussian rational `w`, each part rounded once (`NaN` for a zero precision, or in a part whose fuel runs out). -/
def digammaGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.digammaGaussianRatPrecRound w pRe pIm mRe mIm) pRe pIm mRe mIm true true

end Azurite.AzComplexFloat
