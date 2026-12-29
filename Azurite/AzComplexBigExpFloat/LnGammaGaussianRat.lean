/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.LnGamma
public import Azurite.AzComplexBigExpFloat.GammaGaussianRat
public import Azurite.AzBigExpFloat.LnGammaRat

@[expose] public section

/-!
# The logarithm of the complex gamma function of a Gaussian rational

`lnGammaGaussianRatPrecRound w pRe pIm mRe mIm` is the principal branch of `ln Γ(w)` (`CGamma.logGamma`) for a Gaussian rational `w`,
with the real part rounded to `(pRe, mRe)` and the imaginary part to `(pIm, mIm)`, each once; `lnAbsGammaGaussianRatPrecRound w p mode`
is its real part `ln |Γ(w)|`.  The argument is not rounded first.

**Method.**  As for `Γ` (`GammaGaussianRat.lean`): off the real axis the imaginary part is taken positive by conjugation, and each part
is rounded by Ziv's loop on the enclosure `clgamBoxE` of `LnGammaBracket.lean` at the roundings of the rational parts; for
`Re w < 1/2` the integer `k` and the distance `d` of the reflection formula are exact, from the floor of the real part.

**The real axis.**  The real part is the real function `ln |Γ|` of a rational number (`AzBigExpFloat.lnAbsGammaRatPrecRound`), `+∞` at
the poles.  The imaginary part is `0` for `w > 0`, the correctly rounded `π ⌊w⌋` between two poles (the limit from above), and `NaN`
at the poles.

**Fuel.**  As for floats the loops have fuel, and a part whose fuel runs out is `NaN`.  There is no special bracket for the real part
at `1 + ib` and `2 + ib`: there an imaginary part of `w` below `2^(−p 2^fuel / 2)` or so can run out of fuel.
-/

namespace Azurite.AzBigExpFloat

/-- **The enclosure of `logGamma (n/d + ib)`** for an integer `n`, a natural number `d ≠ 0` and a rational `b > 0`, at the working
precision `w`; `none` if a test fails. -/
def clgamBoxRat (n : AzInt) (d : AzNat) (b : AzRat) (w : ℕ) : Option CEncl :=
  let a := AzRat.ofAzInts n d.toAzInt
  let V := cgamRatPrec a b w
  if halfQ ≤ a then clgamBoxE V w false (ratEncl a V) (ratEncl b V) false 0 (ptEncl zero) (ptEncl zero)
  else
    let t := n.ediv d.toAzInt
    let f := a - t.toAzRat
    let up := decide (halfQ < f)
    let D := if up then 1 - f else f
    clgamBoxE V w true (ratEncl (1 - a) V) (ratEncl b V) up (if up then t + 1 else t) (ratEncl D V) (ratEncl (halfQ - D) V)

/-- The bracket of a part of `logGamma (n/d + ib)`, `b > 0`. -/
def clgamRatApprox (im : Bool) (n : AzInt) (d : AzNat) (b : AzRat) (p : ℕ) (mode : RoundingMode) (w : ℕ) : Roundable × Roundable :=
  firstBracket p mode [fun _ => (clgamBoxRat n d b w).map fun q => listApprox [] (fun _ => CEncl.part im q) w]

end Azurite.AzBigExpFloat

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-- **A part of `ln Γ(n/d + ib)` for a rational `b > 0`**: Ziv's loop on `clgamRatApprox`. -/
def lnGammaRatUpper (im : Bool) (fuel : ℕ) (n : AzInt) (d : AzNat) (b : AzRat) (p : ℕ) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  zivLoop (clgamRatApprox im n d b p mode) p mode fuel (p + zivGuardBits)

/-- The imaginary part of `ln Γ(w)` at a real `w`: `0` for `w > 0`, `π ⌊w⌋` between two poles, `NaN` at the poles. -/
def lnGammaRatAxisIm (w : AzGaussianRat) (p : ℕ) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if w.re.num = 0 then (.nan, .eq)
  else if w.re.sign then (.zero, .eq)
  else if w.re.den = 1 then (.nan, .eq)
  else piIntPrecRound (w.num.re.ediv w.den.toAzInt) p mode

/-- **A part of `ln Γ(w)`** for a Gaussian rational `w`, with the fuel of its loop. -/
def lnGammaGaussianRatPart (im : Bool) (fuel : ℕ) (w : AzGaussianRat) (p : ℕ) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if w.im.num = 0 then
    if im then lnGammaRatAxisIm w p mode else (AzBigExpFloat.lnAbsGammaRatPrecRoundFuel fuel w.re p mode).1
  else if w.im.sign then lnGammaRatUpper im fuel w.num.re w.den w.im p mode
  else if im then negRounded (lnGammaRatUpper true fuel w.num.re w.den (-w.im) p (-mode))
  else lnGammaRatUpper false fuel w.num.re w.den (-w.im) p mode

/-- `ln Γ(w)` for a Gaussian rational `w`, with the fuel of the loops of the two parts explicit. -/
def lnGammaGaussianRatPrecRoundFuel (fuel : ℕ × ℕ) (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else pair (lnGammaGaussianRatPart false fuel.1 w pRe mRe) (lnGammaGaussianRatPart true fuel.2 w pIm mIm)

/-- **`ln Γ(w)`** for a Gaussian rational `w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a
zero precision, or in a part whose fuel runs out). -/
def lnGammaGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  lnGammaGaussianRatPrecRoundFuel (zivDefaultFuel pRe, zivDefaultFuel pIm) w pRe pIm mRe mIm

/-- `ln |Γ(w)|` for a Gaussian rational `w`, with the fuel of its loop explicit. -/
def lnAbsGammaGaussianRatPrecRoundFuel (fuel : ℕ) (w : AzGaussianRat) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if p = 0 then (.nan, .eq) else lnGammaGaussianRatPart false fuel w p mode

/-- **`ln |Γ(w)|`** for a Gaussian rational `w`, rounded to precision `p` with `mode` (`NaN` for a zero precision, or if the fuel runs
out). -/
def lnAbsGammaGaussianRatPrecRound (w : AzGaussianRat) (p : Nat) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  lnAbsGammaGaussianRatPrecRoundFuel (zivDefaultFuel p) w p mode

end Azurite.AzComplexBigExpFloat
