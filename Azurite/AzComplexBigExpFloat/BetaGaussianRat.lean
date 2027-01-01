/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Beta
public import Azurite.AzComplexBigExpFloat.GammaGaussianRat
public import Azurite.AzComplexBigExpFloat.ReciprocalGammaGaussianRat
public import Azurite.AzComplexBigExpFloat.DigammaGaussianRat
public import Azurite.AzBigExpFloat.BetaRat

@[expose] public section

/-!
# The complex Beta function at Gaussian rationals

`betaGaussianRatPrecRound a b pRe pIm mRe mIm` is `B(a, b)` for two Gaussian rationals, and
`betaFloatGaussianRatPrecRound a b pRe pIm mRe mIm` for a complex float `a` and a Gaussian rational `b`; each part is rounded once, and
the arguments are not rounded first.

**Method.**  As for floats (`Beta.lean`): Ziv's loop on the product of the enclosures of `Γ(a)`, `Γ(b)` and `1/Γ(a + b)`
(`cgamRatAny`: the complex enclosures `cgamBoxRat`, `crgamBoxRat` off the real axis, the real one `gammaRatCore` on it), with the
exact sum `a + b`; a part that is `0` (`betaZeroPartQ`) and the exact parts of `betaExactQ?` are not left to it.  A float is the Gaussian rational that it is
(`toAzRat?`), which is as long as its exponents are large.

**Special values.**  `NaN + NaN i` where `a` or `b` is a pole `0, −1, −2, …` of `Γ`, or a part of the float is `NaN` or infinite; two
real arguments give the real function `AzBigExpFloat.betaRatPrecRound` with the imaginary part `0`; `B(a, b) = 0` where `a + b` is a
pole of `Γ`.

**Fuel.**  As for floats: none where an argument is a positive integer or both are real (`betaGaussianRatPrecRoundFuel_eq_of_int`,
`betaFloatGaussianRatPrecRoundFuel_eq_of_int`); elsewhere the loops have fuel, and a part whose fuel runs out is `NaN`.
-/

namespace Azurite.AzBigExpFloat

/-- Is the rational `q` a pole of `Γ`: `0` or a negative integer? -/
def isPoleQ (q : AzRat) : Bool := decide (q.num = 0) || (decide (q.den = 1) && !q.sign)

/-- **The enclosure of `Γ(z)` or of `1/Γ(z)`** for a Gaussian rational `z`: the complex enclosures off the real axis, the real one on
it. -/
def cgamRatAny (recip : Bool) (z : AzGaussianRat) (w : ℕ) : Option CEncl :=
  if 0 < z.im then (if recip then crgamBoxRat z.num.re z.den z.im w else cgamBoxRat z.num.re z.den z.im w)
  else if z.im < 0 then (if recip then crgamBoxRat z.num.re z.den (-z.im) w else cgamBoxRat z.num.re z.den (-z.im) w).map conjC
  else realC (gammaRatCore recip z.re (gammaRatExp z.re) (decide (0 < z.re)) w)

/-- **The enclosure of `B(a, b)`** for Gaussian rationals at the working precision `w`; `none` if a factor is missing. -/
def cbetaBoxRat (a b : AzGaussianRat) (w : ℕ) : Option CEncl :=
  cbetaMul (w + 64) (cgamRatAny false a w) (cgamRatAny false b w) (cgamRatAny true (a + b) w)

/-- `betaIntFuel` for Gaussian rationals. -/
def betaIntLevelsQ (a b : AzGaussianRat) (p : ℕ) : ℕ :=
  if a.im.num = 0 then betaIntFuel a.re.num.size (b.re.num.size + b.im.num.size + b.den.size) p
  else betaIntFuel b.re.num.size (a.re.num.size + a.im.num.size + a.den.size) p

/-! ### An argument next to an integer -/

/-- `q = k + x` for the integer `k` next to a rational `q`; `none` for a large `q`. -/
def splitQ (q : AzRat) : Option (AzInt × AzRat) :=
  if q.num.size ≤ q.den.size + 13 then some ((q.round .Nearest).1, q - (q.round .Nearest).1.toAzRat) else none

/-- The data of `a = k + x + iy`, from `splitQ` of its real part. -/
def nearArgQ (s : AzInt × AzRat) (y : AzRat) : NearArg := ⟨s.1.toInt, fun V => (ratEncl s.2 V, ratEncl y V)⟩

/-- `ψ(c)` for a Gaussian rational `c`, and `ψ′(c)` for a real one. -/
def psiQ (c : AzGaussianRat) (W : ℕ) : Option (CEncl × Option Encl) :=
  if c.im.num = 0 then
    match digammaRatEncl c.re (gammaRatExp c.re) (decide (0 < c.re)) W, polygammaRatEncl 1 c.re (decide (0 < c.re)) W with
    | some G, some G₁ => some ((G, ptEncl zero), some G₁)
    | _, _ => none
  else if 0 < c.im then (cpsiBoxRat c.num.re c.den c.im W).map fun q => (q, none)
  else (cpsiBoxRat c.num.re c.den (-c.im) W).map fun q => (conjC q, none)

/-- `oneTry` for Gaussian rationals `a = k + x + iy` (`s = (k, x)`) and `b`. -/
def oneTryQ (im : Bool) (s : AzInt × AzRat) (y : AzRat) (b : AzGaussianRat) (p : ℕ) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  oneTry im (nearArgQ s y) (fun V => (ratEncl b.re V, ratEncl b.im V)) (fun V => (ratEncl (b.re + s.1.toAzRat) V, ratEncl b.im V))
    ((splitQ b.re).map fun t => ratEncl t.2 64) (psiQ (.ofParts (b.re + s.1.toAzRat) b.im)) p mode

/-- **`betaTay?` for Gaussian rationals.** -/
def betaTayQ? (im : Bool) (a b : AzGaussianRat) (p : ℕ) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  orTry (match splitQ a.re, splitQ b.re with
    | some s, some t => bothTry im (nearArgQ s a.im) (nearArgQ t b.im) (fun V => (ratEncl (s.2 + t.2) V, ratEncl (a.im + b.im) V)) p mode
    | _, _ => none)
  fun _ => orTry ((splitQ a.re).bind fun s => oneTryQ im s a.im b p mode) fun _ => (splitQ b.re).bind fun t => oneTryQ im t b.im a p mode

end Azurite.AzBigExpFloat

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-- **A part of `B(a, b)`** for Gaussian rationals, with the fuel of its loop. -/
def betaGaussianRatPart (im : Bool) (fuel : ℕ) (a b : AzGaussianRat) (p : ℕ) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if (decide (a.im.num = 0) && isPoleQ a.re) || (decide (b.im.num = 0) && isPoleQ b.re) then (.nan, .eq)
  else if decide (a.im.num = 0) && decide (b.im.num = 0) then
    if im then (.zero, .eq) else AzBigExpFloat.betaRatPrecRoundFuel fuel a.re b.re p mode
  else if decide ((a + b).im.num = 0) && isPoleQ (a + b).re then (.zero, .eq)
  else if betaZeroPartQ im a.re a.im b.re b.im then (.zero, .eq)
  else
    match betaExactQ? im a.re a.im b.re b.im with
    | some r => ofAzRatRound r p mode
    | none =>
      match betaTayQ? im a b p mode with
      | some r => r
      | none =>
        if betaIntArgQ a.re a.im b.re b.im then
          nanOrElse (boxLoop im (cbetaBoxRat a b) (min fuel (betaIntLevelsQ a b p)) p mode)
            fun _ => betaIntRoundQ im a.re a.im b.re b.im p mode
        else boxLoop im (cbetaBoxRat a b) fuel p mode

/-- `B(a, b)` for Gaussian rationals, with the fuel of the loops of the two parts explicit. -/
def betaGaussianRatPrecRoundFuel (fuel : ℕ × ℕ) (a b : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else pair (betaGaussianRatPart false fuel.1 a b pRe mRe) (betaGaussianRatPart true fuel.2 a b pIm mIm)

/-- **`B(a, b)`** for Gaussian rationals, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero
precision, or in a part whose fuel runs out). -/
def betaGaussianRatPrecRound (a b : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  betaGaussianRatPrecRoundFuel (zivDefaultFuel pRe, zivDefaultFuel pIm) a b pRe pIm mRe mIm

/-- **A part of `B(a, b)`** for a complex float `a` and a Gaussian rational `b`. -/
def betaFloatGaussianRatPart (im : Bool) (fuel : ℕ) (a : AzComplexBigExpFloat) (b : AzGaussianRat) (p : ℕ) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  match a.re.toAzRat?, a.im.toAzRat? with
  | some x, some y => betaGaussianRatPart im fuel (.ofParts x y) b p mode
  | _, _ => (.nan, .eq)

/-- `B(a, b)` for a complex float `a` and a Gaussian rational `b`, with the fuel of the loops of the two parts explicit. -/
def betaFloatGaussianRatPrecRoundFuel (fuel : ℕ × ℕ) (a : AzComplexBigExpFloat) (b : AzGaussianRat) (pRe pIm : Nat)
    (mRe mIm : RoundingMode) : Rounded :=
  if pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else pair (betaFloatGaussianRatPart false fuel.1 a b pRe mRe) (betaFloatGaussianRatPart true fuel.2 a b pIm mIm)

/-- **`B(a, b)`** for a complex float `a` and a Gaussian rational `b` (`NaN` for a zero precision, or in a part whose fuel runs out). -/
def betaFloatGaussianRatPrecRound (a : AzComplexBigExpFloat) (b : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  betaFloatGaussianRatPrecRoundFuel (zivDefaultFuel pRe, zivDefaultFuel pIm) a b pRe pIm mRe mIm

end Azurite.AzComplexBigExpFloat
