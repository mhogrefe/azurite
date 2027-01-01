/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.ReciprocalGammaNear
public import Azurite.AzComplexBigExpFloat.Gamma

@[expose] public section

/-!
# The reciprocal of the complex gamma function

`reciprocalGammaPrecRound z pRe pIm mRe mIm` is `1/Γ(z)` (DLMF §5.2), an entire function, with the real part rounded to `(pRe, mRe)` and
the imaginary part to `(pIm, mIm)`, each once.

**Method.**  On the real axis it is the real function.  `1/Γ(conj z) = conj (1/Γ(z))`, so the imaginary part of `z` is taken positive.
Then each part is rounded by Ziv's loop on the brackets of `ReciprocalGammaNear.lean`: the enclosure of `ReciprocalGammaBracket.lean`,
which is that of `Γ` with the quotient turned over (`P/E` for `E/P`, no reciprocal of an enclosure is formed); and special brackets
where a part is next to a short number: next to the zero at `0`, the real part at `1`, `2` and `3`, and the imaginary part at the zeros
`−1, −2, …`.

**Fuel.**  As for `Γ`, it is not known whether a part of `1/Γ(a + ib)`, `b ≠ 0`, can be a rounding boundary, so the loops have fuel:
`reciprocalGammaPrecRoundFuel` takes the numbers of doublings of the working precision for the two parts, and `reciprocalGammaPrecRound`
uses `zivDefaultFuel`.  A part is the correctly rounded value, or `NaN` if the fuel runs out (`Equiv/ReciprocalGamma.lean`).  Enough fuel
gives the correctly rounded value unless a part of the exact value is a rounding boundary (`reciprocalGammaPrecRoundFuel_complete`).

**Special values.**

* `NaN + NaN i` if a part of `z` is `NaN`.
* **The real axis**, `Im z = 0`: the real `1/Γ(Re z)` and the imaginary part `0`, also at the zeros `0, −1, −2, …`; `0 + 0i` at `+∞`;
  `NaN + NaN i` at `−∞`, where the real function is `NaN`.
* `Re z = +∞` with a finite `Im z ≠ 0`: `0 + 0i`.  There `|Γ(z)|` grows without bound.
* Otherwise, if a part is infinite: `NaN + NaN i`.  For `Re z = −∞` or `Im z = ±∞` with a finite real part the modulus of `1/Γ(z)` grows
  without bound and its direction has no limit; at `+∞ ± ∞ i` the modulus has no limit.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-- **A part of `1/Γ(a + ib)` for finite `a` and `b > 0`**: Ziv's loop on `crgamApprox`. -/
def reciprocalGammaUpperLoop (im : Bool) (fuel : ℕ) (a b : AzBigExpFloat) (p : ℕ) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  zivLoop (crgamApprox im a b p mode) p mode fuel (p + zivGuardBits)

/-- **A part of `1/Γ(a + ib)`**, `b > 0`: by Taylor polynomials next to an integer (`GammaTaylor.lean`), else `reciprocalGammaUpperLoop`. -/
def reciprocalGammaUpper (im : Bool) (fuel : ℕ) (a b : AzBigExpFloat) (p : ℕ) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  match gamTay? true im a b p mode with
  | some r => r
  | none => reciprocalGammaUpperLoop im fuel a b p mode

/-- The imaginary part of `1/Γ` on the real axis: `0` where the real function is defined. -/
def reciprocalGammaAxisIm (a : AzBigExpFloat) : AzBigExpFloat × Ordering :=
  match a with
  | .nan => (.nan, .eq)
  | .infinity s => if s then (.zero, .eq) else (.nan, .eq)
  | _ => (.zero, .eq)

/-- **A part of `1/Γ(z)`** with the fuel of its loop. -/
def reciprocalGammaPart (im : Bool) (fuel : ℕ) (z : AzComplexBigExpFloat) (p : ℕ) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if z.isNaN then (.nan, .eq)
  else if z.im.isZero then
    if im then reciprocalGammaAxisIm z.re else AzBigExpFloat.reciprocalGammaPrecRoundFuel fuel z.re p mode
  else if isPosInf z.re && z.im.isFinite then (.zero, .eq)
  else if !z.isFinite then (.nan, .eq)
  else if z.im.isNegative then
    if im then negRounded (reciprocalGammaUpper true fuel z.re (-z.im) p (-mode))
    else reciprocalGammaUpper false fuel z.re (-z.im) p mode
  else reciprocalGammaUpper im fuel z.re z.im p mode

/-- `1/Γ(z)` with the fuel of the loops of the two parts explicit. -/
def reciprocalGammaPrecRoundFuel (fuel : ℕ × ℕ) (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else pair (reciprocalGammaPart false fuel.1 z pRe mRe) (reciprocalGammaPart true fuel.2 z pIm mIm)

/-- **`1/Γ(z)`**, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision, or in a part
whose fuel runs out). -/
def reciprocalGammaPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  reciprocalGammaPrecRoundFuel (zivDefaultFuel pRe, zivDefaultFuel pIm) z pRe pIm mRe mIm

end Azurite.AzComplexBigExpFloat
