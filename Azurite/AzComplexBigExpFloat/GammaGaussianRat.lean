/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Gamma
public import Azurite.AzBigExpFloat.GammaRat
public import Azurite.AzGaussianRat.Parts

@[expose] public section

/-!
# The complex gamma function of a Gaussian rational

`gammaGaussianRatPrecRound w pRe pIm mRe mIm` is `Γ(w)` for a Gaussian rational `w`, with the real part rounded to `(pRe, mRe)` and the
imaginary part to `(pIm, mIm)`, each once.  The argument is not rounded first: `Γ(1/3 + i/7)` is the value at that point.

**Method.**  On the real axis it is the real function of a rational number (`AzBigExpFloat.gammaRatPrecRound`), and the imaginary part is
`0`.  Off it the imaginary part is taken positive by `Γ(conj w) = conj Γ(w)`, and each part is rounded by Ziv's loop on the enclosure
`cgamBoxE` of `GammaBracket.lean`, which takes enclosures of the parts: here the roundings of the rational numbers at the working
precision (`ratEncl`).  For `Re w < 1/2` the reflection formula needs `Re w = k + d` with an integer `k` and `|d| ≤ 1/2`; `k` and `d` are
exact, from the floor `⌊n/d⌋` of the real part by a division of integers.

**Fuel.**  As for floats, it is not known whether a part of `Γ(w)` can be a rounding boundary, so the loops have fuel:
`gammaGaussianRatPrecRoundFuel`.  A part whose fuel runs out is `NaN`.  There are no special brackets as for floats next to the poles and
to the positive integers: an imaginary part of `w` below `2^(−p 2^fuel)` or so can run out of fuel.

**Special values.**  `Γ(w)` is `NaN + NaN i` at the poles `0, −1, −2, …`; at the other real `w` the imaginary part is `0`.
-/

namespace Azurite.AzBigExpFloat

/-- The enclosure of a rational number by its roundings to `V` bits. -/
def ratEncl (q : AzRat) (V : ℕ) : Encl := ((ofAzRatRound q V .Floor).1, (ofAzRatRound q V .Ceiling).1)

/-- `1/2`. -/
def halfQ : AzRat := AzRat.ofAzInts (AzInt.ofInt 1) (AzInt.ofInt 2)

/-- The precision of the computation for the rational parts `a` and `b`. -/
def cgamRatPrec (a b : AzRat) (w : ℕ) : ℕ :=
  cgamPrecOf (posExpNat (max (expOf (ofAzRatRound a 2 .Nearest).1) (expOf (ofAzRatRound b 2 .Nearest).1))) w

/-- **The enclosure of `Γ(n/d + ib)`** for an integer `n`, a natural number `d ≠ 0` and a rational `b > 0`, at the working precision
`w`; `none` if a test fails. -/
def cgamBoxRat (n : AzInt) (d : AzNat) (b : AzRat) (w : ℕ) : Option CEncl :=
  let a := AzRat.ofAzInts n d.toAzInt
  let V := cgamRatPrec a b w
  if halfQ ≤ a then cgamBoxE V w false (ratEncl a V) (ratEncl b V) false false (ptEncl zero) (ptEncl zero)
  else
    let t := n.ediv d.toAzInt
    let f := a - t.toAzRat
    let up := decide (halfQ < f)
    let D := if up then 1 - f else f
    cgamBoxE V w true (ratEncl (1 - a) V) (ratEncl b V) up (if up then (t + 1).isOdd else t.isOdd) (ratEncl D V) (ratEncl (halfQ - D) V)

/-- The bracket of a part of `Γ(n/d + ib)`, `b > 0`. -/
def cgamRatApprox (im : Bool) (n : AzInt) (d : AzNat) (b : AzRat) (p : ℕ) (mode : RoundingMode) (w : ℕ) : Roundable × Roundable :=
  firstBracket p mode [fun _ => (cgamBoxRat n d b w).map fun q => listApprox [] (fun _ => CEncl.part im q) w]

/-- **`gamTayOf` for `n/d + ib`** with a rational `b`: next to an integer `k` with `|k| ≤ 4096`. -/
def gamTayRat? (recip im : Bool) (n : AzInt) (d : AzNat) (b : AzRat) (p : ℕ) (mode : RoundingMode) : Option (AzBigExpFloat × Ordering) :=
  let a := AzRat.ofAzInts n d.toAzInt
  if a.num.size ≤ a.den.size + 13 then
    let k := (a.round .Nearest).1
    let x := a - k.toAzRat
    gamTayOf recip im k.toInt (fun V => (ratEncl x V, ratEncl b V)) p mode
  else none

end Azurite.AzBigExpFloat

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-- **A part of `Γ(n/d + ib)` for a rational `b > 0`**: Ziv's loop on `cgamRatApprox`. -/
def gammaRatUpperLoop (im : Bool) (fuel : ℕ) (n : AzInt) (d : AzNat) (b : AzRat) (p : ℕ) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  zivLoop (cgamRatApprox im n d b p mode) p mode fuel (p + zivGuardBits)

/-- **A part of `Γ(n/d + ib)`**, `b > 0`: by Taylor polynomials next to an integer (`GammaTaylor.lean`), else `gammaRatUpperLoop`. -/
def gammaRatUpper (im : Bool) (fuel : ℕ) (n : AzInt) (d : AzNat) (b : AzRat) (p : ℕ) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  match gamTayRat? false im n d b p mode with
  | some r => r
  | none => gammaRatUpperLoop im fuel n d b p mode

/-- **A part of `Γ(w)`** for a Gaussian rational `w`, with the fuel of its loop. -/
def gammaGaussianRatPart (im : Bool) (fuel : ℕ) (w : AzGaussianRat) (p : ℕ) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if w.im.num = 0 then
    if im then (if w.re.num = 0 ∨ (w.re.den = 1 ∧ w.re.sign = false) then (.nan, .eq) else (.zero, .eq))
    else AzBigExpFloat.gammaRatPrecRoundFuel fuel w.re p mode
  else if w.im.sign then gammaRatUpper im fuel w.num.re w.den w.im p mode
  else if im then negRounded (gammaRatUpper true fuel w.num.re w.den (-w.im) p (-mode))
  else gammaRatUpper false fuel w.num.re w.den (-w.im) p mode

/-- `Γ(w)` for a Gaussian rational `w`, with the fuel of the loops of the two parts explicit. -/
def gammaGaussianRatPrecRoundFuel (fuel : ℕ × ℕ) (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else pair (gammaGaussianRatPart false fuel.1 w pRe mRe) (gammaGaussianRatPart true fuel.2 w pIm mIm)

/-- **`Γ(w)`** for a Gaussian rational `w`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero
precision, or in a part whose fuel runs out). -/
def gammaGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  gammaGaussianRatPrecRoundFuel (zivDefaultFuel pRe, zivDefaultFuel pIm) w pRe pIm mRe mIm

end Azurite.AzComplexBigExpFloat
