/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.LnGammaAxis
public import Azurite.AzComplexBigExpFloat.Gamma
public import Azurite.AzBigExpFloat.LnGamma

@[expose] public section

/-!
# The logarithm of the complex gamma function

`lnGammaPrecRound z pRe pIm mRe mIm` is the principal branch of `ln Γ(z)` (DLMF §5.9(ii), §5.11; `CGamma.logGamma`) with the real
part rounded to `(pRe, mRe)` and the imaginary part to `(pIm, mIm)`, each once.  It is the branch that is analytic off the negative
real axis and real on the positive real axis; it is not `ln (Γ(z))`, whose imaginary part is confined to `(−π, π]`.
`lnAbsGammaPrecRound z p mode` is its real part alone, `ln |Γ(z)|`, a real number.

**Method.**  On the real axis the real part is the real function `ln |Γ(x)|`.  `ln Γ(conj z) = conj (ln Γ(z))` off the real axis, so
the imaginary part of `z` is taken positive.  Then each part is rounded by Ziv's loop on the brackets of `LnGammaNear.lean`: the
enclosure of `LnGammaBracket.lean` (Stirling's series after a shift, with the branch of the rising product followed by a count of
quarter turns; the reflection formula for `Re z < 1/2`), and a special bracket for the real part at `1 + ib` and `2 + ib` with a tiny
`b`, where it is about `b²`.  The imaginary part keeps its relative accuracy for a tiny `Im z` to the right of `0`.

**Fuel.**  It is not known whether a part of `ln Γ(a + ib)`, `b ≠ 0`, can be a rounding boundary, so the loops have fuel, as for the
real function: `lnGammaPrecRoundFuel` takes the numbers of doublings of the working precision for the two parts, and
`lnGammaPrecRound` uses `zivDefaultFuel`.  A part is the correctly rounded value, or `NaN` if the fuel runs out
(`Equiv/LnGamma.lean`).  Enough fuel gives the correctly rounded value unless a part of the exact value is a rounding boundary
(`lnGammaPrecRoundFuel_complete`).

**Special values.**

* `NaN + NaN i` if a part of `z` is `NaN`.
* **The real axis**, `Im z = 0`.  The real part is the real function `ln |Γ(x)|` (`AzBigExpFloat.lnAbsGammaPrecRound`): `+∞` at the
  poles `0, −1, −2, …` and at `±∞`.  The imaginary part is `0` for `x > 0` (also at `+∞`); for `x < 0` between two poles it is
  `π ⌊x⌋`, the limit from above, correctly rounded with no fuel; it is `NaN` at the poles and at `−∞`.
* `Re z = +∞` with a finite `Im z ≠ 0`: `+∞ ± ∞ i`, the sign that of `Im z` (`Im ln Γ ≈ Im z · ln Re z`).
* `Im z = ±∞` with a finite `Re z`: `−∞ ± ∞ i`, the sign that of `Im z` (`|Γ(z)| ≈ e^{−π |Im z| / 2}` up to a power).
* `Re z = −∞` with a finite `Im z ≠ 0`: `−∞ ∓ ∞ i`, the sign opposite to that of `Im z` (the imaginary part is about `π Re z` in the
  upper half plane).
* Two infinite parts: `NaN + NaN i`.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-- **A part of `ln Γ(a + ib)` for finite `a` and `b > 0`**: Ziv's loop on `clgamApprox`. -/
def lnGammaUpper (im : Bool) (fuel : ℕ) (a b : AzBigExpFloat) (p : ℕ) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  zivLoop (clgamApprox im a b p mode) p mode fuel (p + zivGuardBits)

/-- The imaginary part of `ln Γ` on the real axis: `0` to the right of `0`, `π ⌊a⌋` between two poles. -/
def lnGammaAxisIm (a : AzBigExpFloat) (p : ℕ) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  match a with
  | .nan => (.nan, .eq)
  | .infinity s => if s then (.zero, .eq) else (.nan, .eq)
  | .zero => (.nan, .eq)
  | .finite s e q m hv =>
    if s then (.zero, .eq)
    else if isInteger (.finite s e q m hv) then (.nan, .eq)
    else piIntPrecRound (truncToAzInt (.finite s e q m hv) - 1) p mode

/-- A part of `ln Γ(z)` for `z` off the real axis with an infinite part. -/
def lnGammaInf (im : Bool) (z : AzComplexBigExpFloat) : AzBigExpFloat × Ordering :=
  if z.re.isFinite then
    if im then (.infinity (!z.im.isNegative), .eq) else (.infinity false, .eq)
  else if z.im.isFinite then
    if isPosInf z.re then (if im then (.infinity (!z.im.isNegative), .eq) else (.infinity true, .eq))
    else if im then (.infinity z.im.isNegative, .eq) else (.infinity false, .eq)
  else (.nan, .eq)

/-- **A part of `ln Γ(z)`** with the fuel of its loop. -/
def lnGammaPart (im : Bool) (fuel : ℕ) (z : AzComplexBigExpFloat) (p : ℕ) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if z.isNaN then (.nan, .eq)
  else if z.im.isZero then
    if im then lnGammaAxisIm z.re p mode else (AzBigExpFloat.lnAbsGammaPrecRoundFuel fuel z.re p mode).1
  else if !z.isFinite then lnGammaInf im z
  else if z.im.isNegative then
    if im then negRounded (lnGammaUpper true fuel z.re (-z.im) p (-mode)) else lnGammaUpper false fuel z.re (-z.im) p mode
  else lnGammaUpper im fuel z.re z.im p mode

/-- `ln Γ(z)` with the fuel of the loops of the two parts explicit. -/
def lnGammaPrecRoundFuel (fuel : ℕ × ℕ) (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else pair (lnGammaPart false fuel.1 z pRe mRe) (lnGammaPart true fuel.2 z pIm mIm)

/-- **`ln Γ(z)`**, the principal branch, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero
precision, or in a part whose fuel runs out). -/
def lnGammaPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  lnGammaPrecRoundFuel (zivDefaultFuel pRe, zivDefaultFuel pIm) z pRe pIm mRe mIm

/-- `ln |Γ(z)|` with the fuel of its loop explicit. -/
def lnAbsGammaPrecRoundFuel (fuel : ℕ) (z : AzComplexBigExpFloat) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if p = 0 then (.nan, .eq) else lnGammaPart false fuel z p mode

/-- **`ln |Γ(z)|`**, the real part of `ln Γ(z)`, rounded to precision `p` with `mode` (`NaN` for a zero precision, or if the fuel
runs out). -/
def lnAbsGammaPrecRound (z : AzComplexBigExpFloat) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  lnAbsGammaPrecRoundFuel (zivDefaultFuel p) z p mode

end Azurite.AzComplexBigExpFloat
