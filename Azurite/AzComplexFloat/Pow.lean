/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Exp
public import Azurite.AzComplexFloat.GaussianRat
public import Azurite.AzComplexBigExpFloat.Pow

@[expose] public section

/-!
# `z ^ w` on `AzComplexFloat`

`e^(w ln z)`, each part rounded once and fitted into the exponent range, where `ln z = L + θi` with the argument `θ` of `atan2` with signed zeros:
the sign of a zero imaginary part of `z` chooses the side of the branch cut, so `(−2 ± 0i)^(1/2)` is `±√2 i` with a zero
real part.  The special values follow the rule of `AzComplexBigExpFloat/Pow.lean`, here also for `z = 0`, whose argument
is `±0` or `±π`: for example `(+0 + 0i)^(−1) = ∞ − 0i`.

**Signs of zeros.**  The parts have the directions `cos φ` and `sin φ` for `φ = uθ + vL`.  A part that is zero although its
direction is not (for a zero modulus) has the sign of the direction.  If the direction is exactly `0`, the sign is that of
the limit when each zero among the parts of `z` and `w` is replaced by a tiny number with its sign, to first order: the
sign of `−sin φ dφ` or `cos φ dφ` with

  `dφ = u dθ + θ du + L dv`, `dθ = (a db − b da) / |z|²`.

It is `+0` if two of these terms have different signs or if there is none, and also if `φ` is not finite.  For `z = 0`,
`dθ` has the sign of `b` if `a` is `+0`, and the opposite one if `a` is `−0`.  If one part of `z` is infinite
and the other finite, the finite one counts as a tiny number with its sign, like a zero: `(∞ − 5i)^1 = ∞ − 0i`.  The zero parts of an exact operand, such as a
Gaussian integer, are not replaced.
-/

namespace Azurite.AzComplexFloat

/-- An operand of a power: its value, and the signs of its zero parts, `1` or `−1`, or `0` for parts that are exact.
The signs are only used for parts that are zeros. -/
structure PowOperand where
  /-- The value. -/
  val : AzComplexBigExpFloat
  /-- The sign of a zero real part. -/
  re : Int
  /-- The sign of a zero imaginary part. -/
  im : Int

/-- A complex float as an operand. -/
def PowOperand.ofFloat (z : AzComplexFloat) : PowOperand :=
  ⟨z.toBig, if z.re.negZero then -1 else 1, if z.im.negZero then -1 else 1⟩

/-- An operand with exact parts. -/
def PowOperand.ofExact (z : AzComplexBigExpFloat) : PowOperand := ⟨z, 0, 0⟩

/-- The sign of a float, `0` for `0` and `NaN`. -/
def signOf (x : AzBigExpFloat) : Int := if x.isPositive then 1 else if x.isNegative then -1 else 0

/-- The common sign of the nonzero numbers in a list, `0` if they have different signs or if there are none. -/
def commonSign (l : List Int) : Int :=
  if l.any (0 < ·) then (if l.any (· < 0) then 0 else 1) else if l.any (· < 0) then -1 else 0

/-- Does the argument `π` of a negative number belong to this operand, if it is zero? -/
def PowOperand.negRe (z : PowOperand) : Bool := z.val.isZero && decide (z.re < 0)

/-- Is the imaginary part `−0`? -/
def PowOperand.negIm (z : PowOperand) : Bool := z.val.im.isZero && decide (z.im < 0)

/-- The sign of `dθ`. -/
def PowOperand.argChange (z : PowOperand) : Int :=
  if z.val.isZero then (if z.re < 0 then -z.im else z.im)
  else if z.val.im.isZero then signOf z.val.re * z.im
  else if z.val.re.isZero then -(signOf z.val.im * z.re)
  else if z.val.re.isInfinite && z.val.im.isFinite then signOf z.val.re * signOf z.val.im
  else if z.val.im.isInfinite && z.val.re.isFinite then -(signOf z.val.im * signOf z.val.re)
  else 0

/-- The sign of the argument `θ`, `0` if it is `0` or undefined. -/
def PowOperand.argSign (z : PowOperand) : Int :=
  if z.val.isNaN then 0
  else if z.val.im.isZero then
    (if z.val.re.isNegative || z.negRe then (if z.im < 0 then -1 else 1) else 0)
  else if z.val.re.isInfinite && z.val.re.isPositive && z.val.im.isFinite then 0
  else signOf z.val.im

/-- The sign of `dφ = u dθ + θ du + L dv`. -/
def angleChange (z w : PowOperand) : Int :=
  commonSign [signOf w.val.re * z.argChange,
    if w.val.re.isZero then z.argSign * w.re else 0,
    if w.val.im.isZero then
      signOf (AzComplexBigExpFloat.lnAbsPrecRound false z.val 2 .Nearest).1 * w.im
    else 0]

/-- The signs (`true` for `+0`) of zero parts with the direction `d = (cos φ, sin φ)`, given the sign `s` of `dφ`. -/
def directionSigns (d : AzComplexBigExpFloat) (s : Int) : Bool × Bool :=
  (if d.re.isZero then decide (0 ≤ -(signOf d.im * s)) else !d.re.isNegative,
    if d.im.isZero then decide (0 ≤ signOf d.re * s) else !d.im.isNegative)

/-- The conjugate of a rounded result. -/
def conjRounded (r : AzComplexBigExpFloat.Rounded) : AzComplexBigExpFloat.Rounded :=
  (r.1.conj, r.2.1, r.2.2.swap)

/-- `z ^ w` with unbounded exponents.  For an imaginary part `−0` of `z` this is the conjugate of the power of the
conjugates. -/
def powBig (z w : PowOperand) (pRe pIm : Nat) (mRe mIm : RoundingMode) : AzComplexBigExpFloat.Rounded :=
  if z.negIm then
    conjRounded (AzComplexBigExpFloat.powRulePrecRound z.negRe z.val w.val.conj pRe pIm mRe (-mIm))
  else AzComplexBigExpFloat.powRulePrecRound z.negRe z.val w.val pRe pIm mRe mIm

/-- The signs of the cosine and sine of `φ`, given the parts `r` of the power; `NaN` if `φ` is not finite. -/
def powDirection (z w : PowOperand) (r : AzComplexBigExpFloat) : AzComplexBigExpFloat :=
  if z.val.isFinite && !z.val.isZero && w.val.isFinite then r
  else
    let v := if z.negIm then w.val.conj else w.val
    if (AzComplexBigExpFloat.powKinds z.negRe z.val v).2 = .fin then
      let d : AzComplexBigExpFloat := ⟨AzComplexBigExpFloat.powDirPart z.negRe false z.val v,
        AzComplexBigExpFloat.powDirPart z.negRe true z.val v⟩
      if z.negIm then d.conj else d
    else AzComplexBigExpFloat.nan

/-- The signs of the zero parts of the power whose parts are `r`. -/
def powZeroSigns (z w : PowOperand) (r : AzComplexBigExpFloat) : Bool × Bool :=
  if r.re.isZero || r.im.isZero then directionSigns (powDirection z w r) (angleChange z w) else (true, true)

/-- `z ^ w`, each part rounded once (`NaN` for a zero precision). -/
def powOperandPrecRound (z w : PowOperand) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  let r := powBig z w pRe pIm mRe mIm
  let s := powZeroSigns z w r.1
  fitC r pRe pIm mRe mIm s.1 s.2

/-- `z ^ w`, each part rounded once (`NaN` for a zero precision). -/
def powPrecRound (z w : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  powOperandPrecRound (.ofFloat z) (.ofFloat w) pRe pIm mRe mIm

/-- `z ^ w` at the largest precision of the four parts, to nearest. -/
def pow (z w : AzComplexFloat) : AzComplexFloat :=
  let p := max z.maxPrecision w.maxPrecision
  (powPrecRound z w p p .Nearest .Nearest).1

/-- `z ^ n` for a Gaussian integer `n`, whose zero parts are exact. -/
def powGaussianIntPrecRound (z : AzComplexFloat) (n : AzGaussianInt) (pRe pIm : Nat) (mRe mIm : RoundingMode) :
    Rounded :=
  powOperandPrecRound (.ofFloat z) (.ofExact (AzComplexBigExpFloat.ofAzGaussianInt n)) pRe pIm mRe mIm

/-- `n ^ w` for a Gaussian integer `n`, whose zero parts are exact; `0` counts as `+0 + 0i`. -/
def gaussianIntPowPrecRound (n : AzGaussianInt) (w : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) :
    Rounded :=
  powOperandPrecRound (.ofExact (AzComplexBigExpFloat.ofAzGaussianInt n)) (.ofFloat w) pRe pIm mRe mIm

/-- `m ^ n` for Gaussian integers `m` and `n`; every zero part is `+0`. -/
def gaussianIntPowGaussianIntPrecRound (m n : AzGaussianInt) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  powOperandPrecRound (.ofExact (AzComplexBigExpFloat.ofAzGaussianInt m))
    (.ofExact (AzComplexBigExpFloat.ofAzGaussianInt n)) pRe pIm mRe mIm

end Azurite.AzComplexFloat
