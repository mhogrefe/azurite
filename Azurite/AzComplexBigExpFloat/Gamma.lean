/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.GammaTaylor
public import Azurite.AzComplexBigExpFloat.SinCos
public import Azurite.AzBigExpFloat.Gamma

@[expose] public section

/-!
# The complex gamma function

`gammaPrecRound z pRe pIm mRe mIm` is `Γ(z)` (DLMF §5.2) with the real part rounded to `(pRe, mRe)` and the imaginary part to
`(pIm, mIm)`, each once.

**Method.**  On the real axis it is the real function.  `Γ(conj z) = conj Γ(z)`, so the imaginary part of `z` is taken positive.  Then
each part is rounded by Ziv's loop on the brackets of `GammaNear.lean`: the enclosure of `GammaBracket.lean` (Stirling's series after a
shift, the reflection formula for `Re z < 1/2`), whose errors are small relative to each part, also for an imaginary part of `z` as
small as `2^(−10^22)`; and special brackets where a part is next to a short number (`Γ(n + ib)` for a tiny `b`, the poles at `0`, `−1`
and `−2`).

**Fuel.**  It is not known whether a part of `Γ(a + ib)`, `b ≠ 0`, can be a rounding boundary, so the loops have fuel, as for the real
function: `gammaPrecRoundFuel` takes the numbers of doublings of the working precision for the two parts, and `gammaPrecRound` uses
`zivDefaultFuel`.  A part is the correctly rounded value, or `NaN` if the fuel runs out (`Equiv/Gamma.lean`).  No fuel is involved in
the imaginary part on the real axis, which is `0`.  Enough fuel gives the correctly rounded value unless a part of the exact value is
a rounding boundary (`gammaPrecRoundFuel_complete`): the widths of the enclosure tend to `0` (`GammaConv.lean`).

**Special values.**

* `NaN + NaN i` if a part of `z` is `NaN`.
* **The real axis**, `Im z = 0`: the real `Γ(Re z)` and the imaginary part `0`; `NaN + NaN i` at the poles `0, −1, −2, …` and at `−∞`,
  where the real function is `NaN`; `∞ + 0i` at `+∞`.
* `Re z = +∞` off the real axis: `NaN + NaN i`.  The modulus grows without bound, and the direction `Im z · ln (Re z)` has no limit.
* `Re z = −∞` or `Im z = ±∞` otherwise: `0 + 0i`.  There `|Γ(z)|` tends to `0`: as `e^{−π|Im z|/2}` up to a power for a bounded real
  part, and faster than any exponential to the left.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-- **A part of `Γ(a + ib)` for finite `a` and `b > 0`**: the real part next to a positive integer by one test (`cgamIntRe?`), else
Ziv's loop on `cgamApprox`. -/
def gammaUpperLoop (im : Bool) (fuel : ℕ) (a b : AzBigExpFloat) (p : ℕ) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  match (if im then none else cgamIntRe? a b p mode) with
  | some r => r
  | none => zivLoop (cgamApprox im a b p mode) p mode fuel (p + zivGuardBits)

/-- **A part of `Γ(a + ib)`**, `b > 0`: by Taylor polynomials next to an integer (`GammaTaylor.lean`), else `gammaUpperLoop`. -/
def gammaUpper (im : Bool) (fuel : ℕ) (a b : AzBigExpFloat) (p : ℕ) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  match gamTay? false im a b p mode with
  | some r => r
  | none => gammaUpperLoop im fuel a b p mode

/-- The imaginary part of `Γ` on the real axis: `0` where the real function is defined. -/
def gammaAxisIm (a : AzBigExpFloat) : AzBigExpFloat × Ordering :=
  match a with
  | .nan => (.nan, .eq)
  | .infinity s => if s then (.zero, .eq) else (.nan, .eq)
  | .zero => (.nan, .eq)
  | .finite s e q m hv => if isInteger (.finite s e q m hv) && !s then (.nan, .eq) else (.zero, .eq)

/-- Is the number `+∞`? -/
def isPosInf (x : AzBigExpFloat) : Bool :=
  match x with
  | .infinity true => true
  | _ => false

/-- **A part of `Γ(z)`** with the fuel of its loop. -/
def gammaPart (im : Bool) (fuel : ℕ) (z : AzComplexBigExpFloat) (p : ℕ) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if z.isNaN then (.nan, .eq)
  else if z.im.isZero then
    if im then gammaAxisIm z.re else AzBigExpFloat.gammaPrecRoundFuel fuel z.re p mode
  else if isPosInf z.re then (.nan, .eq)
  else if !z.isFinite then (.zero, .eq)
  else if z.im.isNegative then
    if im then negRounded (gammaUpper true fuel z.re (-z.im) p (-mode)) else gammaUpper false fuel z.re (-z.im) p mode
  else gammaUpper im fuel z.re z.im p mode

/-- `Γ(z)` with the fuel of the loops of the two parts explicit. -/
def gammaPrecRoundFuel (fuel : ℕ × ℕ) (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else pair (gammaPart false fuel.1 z pRe mRe) (gammaPart true fuel.2 z pIm mIm)

/-- **`Γ(z)`**, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision, or in a part
whose fuel runs out). -/
def gammaPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  gammaPrecRoundFuel (zivDefaultFuel pRe, zivDefaultFuel pIm) z pRe pIm mRe mIm

end Azurite.AzComplexBigExpFloat
