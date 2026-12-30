/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.LnBeta
public import Azurite.AzComplexBigExpFloat.BetaGaussianRat
public import Azurite.AzComplexBigExpFloat.LnGammaGaussianRat
public import Azurite.AzBigExpFloat.LnBetaRat

@[expose] public section

/-!
# The logarithm of the complex Beta function at Gaussian rationals

`lnBetaGaussianRatPrecRound a b` and `lnAbsBetaGaussianRatPrecRound a b` are `ln B(a, b)` and `ln |B(a, b)|` for two Gaussian
rationals; `lnBetaFloatGaussianRatPrecRound a b` and `lnAbsBetaFloatGaussianRatPrecRound a b` for a complex float `a` and a Gaussian
rational `b`.  The arguments are not rounded first.

**Method.**  As for floats (`LnBeta.lean`): Ziv's loop on the sum of the enclosures of `ln Γ(a)`, `ln Γ(b)`, `−ln Γ(a + b)`
(`clgamRatAny`), with the exact sum `a + b`, and the same exact parts.  A float is the Gaussian rational that it is.

**Special values.**  `NaN + NaN i` where `a` or `b` is a pole of `Γ`, or a part of the float is `NaN` or infinite; `−∞ + NaN i` where
only `a + b` is a pole.

**Fuel.**  As for floats the loops have fuel, and a part whose fuel runs out is `NaN`.
-/

namespace Azurite.AzBigExpFloat

/-- The multiple of `π` that is the imaginary part of `ln Γ` at a real Gaussian rational that is no pole: `0` to the right of `0`,
else the floor. -/
def axisKQ (z : AzGaussianRat) : AzInt := if 0 < z.re then 0 else z.num.re.ediv z.den.toAzInt

/-- **The enclosure of `ln Γ(z)`** for a Gaussian rational `z`: the complex enclosure off the real axis, the real one on it. -/
def clgamRatAny (z : AzGaussianRat) (w : ℕ) : Option CEncl :=
  if 0 < z.im then clgamBoxRat z.num.re z.den z.im w
  else if z.im < 0 then (clgamBoxRat z.num.re z.den (-z.im) w).map conjC
  else realLn (gammaRatCore false z.re (gammaRatExp z.re) (decide (0 < z.re)) w)
    (if 0 < z.re then ptEncl zero else piInt w (z.num.re.ediv z.den.toAzInt)) w

/-- **The enclosure of `ln B(a, b)`** for Gaussian rationals at the working precision `w`; `none` if a term is missing. -/
def clbetaBoxRat (a b : AzGaussianRat) (w : ℕ) : Option CEncl :=
  clbetaSub (w + 64) (clgamRatAny a w) (clgamRatAny b w) (clgamRatAny (a + b) w)

end Azurite.AzBigExpFloat

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-- **A part of `ln B(a, b)`** for Gaussian rationals, with the fuel of its loop. -/
def lnBetaGaussianRatPart (im : Bool) (fuel : ℕ) (a b : AzGaussianRat) (p : ℕ) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if (decide (a.im.num = 0) && isPoleQ a.re) || (decide (b.im.num = 0) && isPoleQ b.re) then (.nan, .eq)
  else if decide ((a + b).im.num = 0) && isPoleQ (a + b).re then (if im then (.nan, .eq) else (.infinity false, .eq))
  else if decide (a.im.num = 0) && decide (b.im.num = 0) then
    if im then piIntPrecRound (axisKQ a + axisKQ b - axisKQ (a + b)) p mode
    else (AzBigExpFloat.lnAbsBetaRatPrecRoundFuel fuel a.re b.re p mode).1
  else if im && decide ((a + b).im.num = 0) && decide (a.re = b.re) then piIntPrecRound (-axisKQ (a + b)) p mode
  else if !im && lnBetaUnitQ a.re a.im b.re b.im then (.zero, .eq)
  else boxLoop im (clbetaBoxRat a b) fuel p mode

/-- `ln B(a, b)` for Gaussian rationals, with the fuel of the loops of the two parts explicit. -/
def lnBetaGaussianRatPrecRoundFuel (fuel : ℕ × ℕ) (a b : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else pair (lnBetaGaussianRatPart false fuel.1 a b pRe mRe) (lnBetaGaussianRatPart true fuel.2 a b pIm mIm)

/-- **`ln B(a, b)`** for Gaussian rationals (`NaN` for a zero precision, or in a part whose fuel runs out). -/
def lnBetaGaussianRatPrecRound (a b : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  lnBetaGaussianRatPrecRoundFuel (zivDefaultFuel pRe, zivDefaultFuel pIm) a b pRe pIm mRe mIm

/-- `ln |B(a, b)|` for Gaussian rationals, with the fuel of its loop explicit. -/
def lnAbsBetaGaussianRatPrecRoundFuel (fuel : ℕ) (a b : AzGaussianRat) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if p = 0 then (.nan, .eq) else lnBetaGaussianRatPart false fuel a b p mode

/-- **`ln |B(a, b)|`** for Gaussian rationals (`NaN` for a zero precision, or if the fuel runs out). -/
def lnAbsBetaGaussianRatPrecRound (a b : AzGaussianRat) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  lnAbsBetaGaussianRatPrecRoundFuel (zivDefaultFuel p) a b p mode

/-- **A part of `ln B(a, b)`** for a complex float `a` and a Gaussian rational `b`. -/
def lnBetaFloatGaussianRatPart (im : Bool) (fuel : ℕ) (a : AzComplexBigExpFloat) (b : AzGaussianRat) (p : ℕ) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  match a.re.toAzRat?, a.im.toAzRat? with
  | some x, some y => lnBetaGaussianRatPart im fuel (.ofParts x y) b p mode
  | _, _ => (.nan, .eq)

/-- `ln B(a, b)` for a complex float `a` and a Gaussian rational `b`, with the fuel of the loops of the two parts explicit. -/
def lnBetaFloatGaussianRatPrecRoundFuel (fuel : ℕ × ℕ) (a : AzComplexBigExpFloat) (b : AzGaussianRat) (pRe pIm : Nat)
    (mRe mIm : RoundingMode) : Rounded :=
  if pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else pair (lnBetaFloatGaussianRatPart false fuel.1 a b pRe mRe) (lnBetaFloatGaussianRatPart true fuel.2 a b pIm mIm)

/-- **`ln B(a, b)`** for a complex float `a` and a Gaussian rational `b` (`NaN` for a zero precision, or in a part whose fuel runs
out). -/
def lnBetaFloatGaussianRatPrecRound (a : AzComplexBigExpFloat) (b : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  lnBetaFloatGaussianRatPrecRoundFuel (zivDefaultFuel pRe, zivDefaultFuel pIm) a b pRe pIm mRe mIm

/-- `ln |B(a, b)|` for a complex float `a` and a Gaussian rational `b`, with the fuel of its loop explicit. -/
def lnAbsBetaFloatGaussianRatPrecRoundFuel (fuel : ℕ) (a : AzComplexBigExpFloat) (b : AzGaussianRat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  if p = 0 then (.nan, .eq) else lnBetaFloatGaussianRatPart false fuel a b p mode

/-- **`ln |B(a, b)|`** for a complex float `a` and a Gaussian rational `b` (`NaN` for a zero precision, or if the fuel runs out). -/
def lnAbsBetaFloatGaussianRatPrecRound (a : AzComplexBigExpFloat) (b : AzGaussianRat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  lnAbsBetaFloatGaussianRatPrecRoundFuel (zivDefaultFuel p) a b p mode

end Azurite.AzComplexBigExpFloat
