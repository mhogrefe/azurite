/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.ReciprocalGamma
public import Azurite.AzComplexBigExpFloat.GammaGaussianRat

@[expose] public section

/-!
# The reciprocal of the complex gamma function of a Gaussian rational

`reciprocalGammaGaussianRatPrecRound w pRe pIm mRe mIm` is `1/Γ(w)` for a Gaussian rational `w`, with the real part rounded to
`(pRe, mRe)` and the imaginary part to `(pIm, mIm)`, each once.  The argument is not rounded first.

**Method.**  On the real axis it is the real function of a rational number (`AzBigExpFloat.reciprocalGammaRatPrecRound`), and the
imaginary part is `0`, also at the zeros `0, −1, −2, …`.  Off it the imaginary part is taken positive by
`1/Γ(conj w) = conj (1/Γ(w))`, and each part is rounded by Ziv's loop on the enclosure `crgamBoxE` of `ReciprocalGammaBracket.lean` at
the roundings of the rational parts (`ratEncl`), with the exact reduction of the real part of `GammaGaussianRat.lean` for the
reflection.

**Fuel.**  As for floats, the loops have fuel: `reciprocalGammaGaussianRatPrecRoundFuel`.  A part whose fuel runs out is `NaN`.  There
are no special brackets as for floats next to the zeros and to `1`, `2`, `3`: an imaginary part of `w` below `2^(−p 2^fuel)` or so can
run out of fuel.
-/

namespace Azurite.AzBigExpFloat

/-- **The enclosure of `1/Γ(n/d + ib)`** for an integer `n`, a natural number `d ≠ 0` and a rational `b > 0`, at the working precision
`w`; `none` if a test fails. -/
def crgamBoxRat (n : AzInt) (d : AzNat) (b : AzRat) (w : ℕ) : Option CEncl :=
  let a := AzRat.ofAzInts n d.toAzInt
  let V := cgamRatPrec a b w
  if halfQ ≤ a then crgamBoxE V w false (ratEncl a V) (ratEncl b V) false false (ptEncl zero) (ptEncl zero)
  else
    let t := n.ediv d.toAzInt
    let f := a - t.toAzRat
    let up := decide (halfQ < f)
    let D := if up then 1 - f else f
    crgamBoxE V w true (ratEncl (1 - a) V) (ratEncl b V) up (if up then (t + 1).isOdd else t.isOdd) (ratEncl D V) (ratEncl (halfQ - D) V)

/-- The bracket of a part of `1/Γ(n/d + ib)`, `b > 0`. -/
def crgamRatApprox (im : Bool) (n : AzInt) (d : AzNat) (b : AzRat) (p : ℕ) (mode : RoundingMode) (w : ℕ) : Roundable × Roundable :=
  firstBracket p mode [fun _ => (crgamBoxRat n d b w).map fun q => listApprox [] (fun _ => CEncl.part im q) w]

end Azurite.AzBigExpFloat

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-- **A part of `1/Γ(n/d + ib)` for a rational `b > 0`**: Ziv's loop on `crgamRatApprox`. -/
def reciprocalGammaRatUpperLoop (im : Bool) (fuel : ℕ) (n : AzInt) (d : AzNat) (b : AzRat) (p : ℕ) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  zivLoop (crgamRatApprox im n d b p mode) p mode fuel (p + zivGuardBits)

/-- **A part of `1/Γ(n/d + ib)`**, `b > 0`: by Taylor polynomials next to an integer (`GammaTaylor.lean`), else `reciprocalGammaRatUpperLoop`. -/
def reciprocalGammaRatUpper (im : Bool) (fuel : ℕ) (n : AzInt) (d : AzNat) (b : AzRat) (p : ℕ) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  match gamTayRat? true im n d b p mode with
  | some r => r
  | none => reciprocalGammaRatUpperLoop im fuel n d b p mode

/-- **A part of `1/Γ(w)`** for a Gaussian rational `w`, with the fuel of its loop. -/
def reciprocalGammaGaussianRatPart (im : Bool) (fuel : ℕ) (w : AzGaussianRat) (p : ℕ) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if w.im.num = 0 then
    if im then (.zero, .eq) else AzBigExpFloat.reciprocalGammaRatPrecRoundFuel fuel w.re p mode
  else if w.im.sign then reciprocalGammaRatUpper im fuel w.num.re w.den w.im p mode
  else if im then negRounded (reciprocalGammaRatUpper true fuel w.num.re w.den (-w.im) p (-mode))
  else reciprocalGammaRatUpper false fuel w.num.re w.den (-w.im) p mode

/-- `1/Γ(w)` for a Gaussian rational `w`, with the fuel of the loops of the two parts explicit. -/
def reciprocalGammaGaussianRatPrecRoundFuel (fuel : ℕ × ℕ) (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else pair (reciprocalGammaGaussianRatPart false fuel.1 w pRe mRe) (reciprocalGammaGaussianRatPart true fuel.2 w pIm mIm)

/-- **`1/Γ(w)`** for a Gaussian rational `w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a
zero precision, or in a part whose fuel runs out). -/
def reciprocalGammaGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  reciprocalGammaGaussianRatPrecRoundFuel (zivDefaultFuel pRe, zivDefaultFuel pIm) w pRe pIm mRe mIm

end Azurite.AzComplexBigExpFloat
