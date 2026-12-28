/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.AgmLoop
public import Azurite.AzComplexBigExpFloat.InvTrig
public import Azurite.AzBigExpFloat.Agm

@[expose] public section

/-!
# The complex arithmetic–geometric mean

`agmPrecRound z w` is the complex `AGM(z, w)` with the **right choice** of the square roots: at every step the square root of `ab` that is
closer to `(a + b)/2`.  If both are equally close, which happens only if `b/a` is a negative real number, and so only in the first step, it is
the one for which `b₁/a₁` has a positive imaginary part.  So `AGM` is symmetric and homogeneous, `AGM(kz, kw) = k AGM(z, w)`, and
`AGM(conj z, conj w) = conj AGM(z, w)` unless `w/z` is a negative real number (`Theory/ComplexAGM.lean`).
`agmGaussianRatPrecRound` is the same for two Gaussian rationals.  The parts are rounded independently, each once.

**Fuel.**  It is not known whether a part of `AGM(z, w)` can be a rounding boundary (`docs/open_problems.md`, 1.19).  So the loop has fuel, as for
other functions with that problem: `…Fuel` takes the number of doublings of the working precision, and the functions without it use
`zivDefaultFuel`.  The result is the correctly rounded part, or `NaN` if the fuel runs out; for a value that is no rounding boundary every
large enough fuel suffices.  No fuel is involved if

* a number is `0`, or `w = −z`: the value is `0`;
* `w/z > 0`: the parts are those of `z` times the real `AGM(1, w/z)`, which is irrational for `w ≠ z` by Schneider's theorem;
* `w = conj z` for the imaginary part, and `w = −conj z` for the real part: these parts are `0`.

**Special values.**  `NaN + NaN i` if a part is `NaN`.  If a part is infinite, the value is `NaN + NaN i` too, since the direction of the result
depends on more than the limits of the parts, unless both numbers are on the same half of the real or of the imaginary axis, where the value is
that of the real function: `AGM(∞, x) = ∞` for `x > 0`, and `NaN + NaN i` for `x = 0`.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-! ### Exact tests -/

/-- `Re (w conj z)`, as an exact sum. -/
def agmDot (z w : AzComplexBigExpFloat) : List AzBigExpFloat := [exactMul z.re w.re, exactMul z.im w.im]

/-- `Im (w conj z)`, as an exact sum. -/
def agmCross (z w : AzComplexBigExpFloat) : List AzBigExpFloat := [exactMul z.re w.im, -exactMul z.im w.re]

/-- `|z|² − |w|²`, as an exact sum. -/
def agmNorms (z w : AzComplexBigExpFloat) : List AzBigExpFloat :=
  [exactMul z.re z.re, exactMul z.im z.im, -exactMul w.re w.re, -exactMul w.im w.im]

/-- Is the exact sum positive? -/
def sumIsPos (l : List AzBigExpFloat) : Bool := sumIsNeg (negL l)

/-- The side of `z` on which the right square root of `zw` is, if it may be on the line orthogonal to `z`. -/
def agmSide? (z w : AzComplexBigExpFloat) : Option Bool :=
  if sumIsPos (agmCross z w) then some true
  else if sumIsNeg (agmCross z w) then some false
  else if sumIsNeg (agmDot z w) then
    if sumIsPos (agmNorms z w) then some true else if sumIsNeg (agmNorms z w) then some false else none
  else none

/-- Is `z = 0`, `w = 0` or `z + w = 0`? -/
def agmIsZero (z w : AzComplexBigExpFloat) : Bool :=
  (z.re.isZero && z.im.isZero) || (w.re.isZero && w.im.isZero) || (eqIEEE z.re (-w.re) && eqIEEE z.im (-w.im))

/-- Is `w/z > 0`, for `z, w ≠ 0`? -/
def agmSameRay (z w : AzComplexBigExpFloat) : Bool :=
  !sumIsPos (agmCross z w) && !sumIsNeg (agmCross z w) && sumIsPos (agmDot z w)

/-- Is the part `0` because of `w = ±conj z`? -/
def agmConjZero (im : Bool) (z w : AzComplexBigExpFloat) : Bool :=
  if im then eqIEEE z.re w.re && eqIEEE z.im (-w.im) else eqIEEE z.re (-w.re) && eqIEEE z.im w.im

/-! ### The enclosure -/

/-- Additional bits for the loss in the iteration. -/
def agmExtra (z w : AzComplexBigExpFloat) : ℕ :=
  40 + 2 * ((expOf z.re).abs.size + (expOf z.im).abs.size + (expOf w.re).abs.size + (expOf w.im).abs.size)

/-- The state for `a₁` and `b₁`; the flag tells whether it is valid. -/
def agmStart (W : ℕ) (z w : AzComplexBigExpFloat) : AgmState × Bool :=
  let a := halfC (sumEncl [z.re, w.re] W, sumEncl [z.im, w.im] W)
  let p : CEncl := (sumEncl [exactMul z.re w.re, -exactMul z.im w.im] W, sumEncl [exactMul z.re w.im, exactMul z.im w.re] W)
  let r := agmRootEncl W (ptEncl z.re, ptEncl z.im) p (agmSide? z w)
  -- `(z − w)²/4` from exact terms
  let q : CEncl := (Encl.half (Encl.half (sumEncl [exactMul z.re z.re, -exactMul (dbl z.re) w.re, exactMul w.re w.re,
      -exactMul z.im z.im, exactMul (dbl z.im) w.im, -exactMul w.im w.im] W)),
    Encl.half (sumEncl [exactMul z.re z.im, -exactMul z.re w.im, -exactMul w.re z.im, exactMul w.re w.im] W))
  let m := addC W a r.1
  (⟨a, r.1, divC W q m, (ptEncl .zero, ptEncl .zero)⟩, r.2 && lt .zero (normE W m).1)

/-- The enclosure of a part of `AGM(z, w) − (z + w)/2`. -/
def agmEncl (im : Bool) (z w : AzComplexBigExpFloat) (W : ℕ) : Option Encl :=
  let t := agmStart W z w
  if t.2 then some (agmLoop im W W t.1 (agmCand im W t.1)) else none

/-- The bracket of `(l + E)/d`, for an exact sum `l`. -/
def sumDivBracket (l : List AzBigExpFloat) (d : AzBigExpFloat) (E : Encl) (W : ℕ) : Roundable × Roundable :=
  (fun p mode => sumDivPrecRound (l ++ [strictLow E W]) d p mode, fun p mode => sumDivPrecRound (l ++ [E.2]) d p mode)

/-- The real or the imaginary part. -/
def partF (im : Bool) (z : AzComplexBigExpFloat) : AzBigExpFloat := if im then z.im else z.re

/-- The bracket of a part of `AGM(z, w)/d` at the working precision `w₀`. -/
def agmApprox (im : Bool) (z w : AzComplexBigExpFloat) (d : AzBigExpFloat) (w₀ : ℕ) : Roundable × Roundable :=
  let W := w₀ + agmExtra z w
  match agmEncl im z w W with
  | some E => sumDivBracket [partF im z <<< AzInt.ofInt (-1), partF im w <<< AzInt.ofInt (-1)] d E W
  | none => noBracket

/-! ### The functions -/

/-- A part of `AGM(z, w)/d` for finite `z` and `w`; `real` is the value if `w/z > 0`. -/
def agmFinite (im : Bool) (fuel : ℕ) (z w : AzComplexBigExpFloat) (d : AzBigExpFloat) (real : Unit → AzBigExpFloat × Ordering) (p : ℕ)
    (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if agmIsZero z w then (.zero, .eq)
  else if agmSameRay z w then real ()
  else if agmConjZero im z w then (.zero, .eq)
  else zivLoop (agmApprox im z w d) p mode fuel (p + zivGuardBits)

/-- The value of the real function for numbers of the same sign. -/
def agmSigned (x y : AzBigExpFloat) (p : ℕ) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if x.isZero && y.isZero then (.zero, .eq)
  else signedBy (x.isNegative || y.isNegative) (fun m => AzBigExpFloat.agmPrecRound x.abs y.abs p m) mode

/-- Do `x` and `y` not have opposite signs? -/
def agmSameSign (x y : AzBigExpFloat) : Bool := !(x.isNegative && y.isPositive) && !(x.isPositive && y.isNegative)

/-- Are `u` and `v` zero, and `x` and `y` both positive or both negative? -/
def agmOnRay (x y u v : AzBigExpFloat) : Bool := u.isZero && v.isZero && agmSameSign x y && !x.isZero && !y.isZero

/-- A part of `AGM(z, w)` if a part of `z` or `w` is infinite and none is `NaN`. -/
def agmInfinite (im : Bool) (z w : AzComplexBigExpFloat) : AzBigExpFloat × Ordering :=
  if agmOnRay z.re w.re z.im w.im then if im then (.zero, .eq) else (.infinity (!z.re.isNegative), .eq)
  else if agmOnRay z.im w.im z.re w.re then if im then (.infinity (!z.im.isNegative), .eq) else (.zero, .eq)
  else (.nan, .eq)

/-- A part of `AGM(z, w)`. -/
def agmPart (im : Bool) (fuel : ℕ) (z w : AzComplexBigExpFloat) (p : ℕ) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if z.isNaN || w.isNaN then (.nan, .eq)
  else if z.isFinite && w.isFinite then
    agmFinite im fuel z w AzBigExpFloat.one (fun _ => agmSigned (partF im z) (partF im w) p mode) p mode
  else agmInfinite im z w

/-- `AGM(z, w)` with the fuel of the loops explicit. -/
def agmPrecRoundFuel (fuel : ℕ × ℕ) (z w : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else pair (agmPart false fuel.1 z w pRe mRe) (agmPart true fuel.2 z w pIm mIm)

/-- **`AGM(z, w)`**, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision, or if the fuel runs
out). -/
def agmPrecRound (z w : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  agmPrecRoundFuel (zivDefaultFuel pRe, zivDefaultFuel pIm) z w pRe pIm mRe mIm

/-! ### Gaussian rationals -/

/-- `u` times the product of the denominators of `u` and `v`. -/
def agmRatArg (u v : AzGaussianRat) : AzComplexBigExpFloat :=
  ⟨exactMul (.ofAzInt u.num.re) (.ofAzNat v.den), exactMul (.ofAzInt u.num.im) (.ofAzNat v.den)⟩

/-- The value of the real function for rationals of the same sign. -/
def agmRatSigned (x y : AzRat) (p : ℕ) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  if x.num = 0 then (.zero, .eq) else signedBy (!x.sign) (fun m => AzBigExpFloat.agmRatPrecRound x.abs y.abs p m) mode

/-- A part of `AGM(u, v)`. -/
def agmRatPart (im : Bool) (fuel : ℕ) (u v : AzGaussianRat) (p : ℕ) (mode : RoundingMode) : AzBigExpFloat × Ordering :=
  agmFinite im fuel (agmRatArg u v) (agmRatArg v u) (exactMul (.ofAzNat u.den) (.ofAzNat v.den))
    (fun _ => if im then agmRatSigned u.im v.im p mode else agmRatSigned u.re v.re p mode) p mode

/-- `AGM(u, v)` for Gaussian rationals with the fuel of the loops explicit. -/
def agmGaussianRatPrecRoundFuel (fuel : ℕ × ℕ) (u v : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else pair (agmRatPart false fuel.1 u v pRe mRe) (agmRatPart true fuel.2 u v pIm mIm)

/-- **`AGM(u, v)`** for Gaussian rationals, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero
precision, or if the fuel runs out). -/
def agmGaussianRatPrecRound (u v : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  agmGaussianRatPrecRoundFuel (zivDefaultFuel pRe, zivDefaultFuel pIm) u v pRe pIm mRe mIm

end Azurite.AzComplexBigExpFloat
