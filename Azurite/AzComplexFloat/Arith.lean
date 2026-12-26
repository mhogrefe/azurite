/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Basic
public import Azurite.AzFloat.Misc

@[expose] public section

/-!
# Rounded arithmetic on `AzComplexFloat`

Each operation is that of `AzComplexBigExpFloat` followed by `fitC`.  `Equiv/Arith.lean` proves each
one to be the fitted correct rounding of its specification, for all operands.

**Signs of zeros.**  A part of a result is a sum of terms (`ac − bd` has the terms `ac` and `−bd`).
When it is an exact zero, its sign is that of a sum in IEEE arithmetic (`termsZeroSign`): zeros all of
one sign keep it, and any other exact zero is `+0`, except `−0` in `Floor` mode.  A quotient has the
signs of its numerators.

**Infinities** follow Annex G of the C99 standard.  A finite number divided by an infinity is zero, with
the sign of the product with the conjugate of the divisor in which infinite parts are replaced by `±1`
and the others by `±0`.

**Division by zero** multiplies the parts of the dividend by an infinity with the sign of the real part
of the divisor: `(a + bi)/(±0 + di) = (±∞)·a + (±∞)·b i`, where `∞·0 = NaN`.
-/

namespace Azurite.AzComplexFloat

/-- The sign of an exact zero that is a sum of terms, each given by whether it is a zero and by its
sign: zeros all of one sign keep it, otherwise `+0`, except `−0` in `Floor` mode. -/
def termsZeroSign (l : List (Bool × Bool)) (mode : RoundingMode) : Bool :=
  if l.all fun t => t.1 && t.2 then true
  else if l.all fun t => t.1 && !t.2 then false
  else mode != .Floor

/-- The term `x·y`: whether it is a zero, and its sign. -/
def term (x y : AzFloat) : Bool × Bool := (x.isZero || y.isZero, x.signBit == y.signBit)

/-- The term `−x·y`. -/
def negTerm (x y : AzFloat) : Bool × Bool := (x.isZero || y.isZero, x.signBit != y.signBit)

/-- `z + w`, the parts rounded independently. -/
def addPrecRound (z w : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (z.toBig.addPrecRound w.toBig pRe pIm mRe mIm) pRe pIm mRe mIm
    (AzFloat.addZeroSign z.re w.re mRe) (AzFloat.addZeroSign z.im w.im mIm)

/-- `z − w`, the parts rounded independently. -/
def subPrecRound (z w : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (z.toBig.subPrecRound w.toBig pRe pIm mRe mIm) pRe pIm mRe mIm
    (AzFloat.addZeroSign z.re (-w.re) mRe) (AzFloat.addZeroSign z.im (-w.im) mIm)

/-- `z · w`, each part rounded once. -/
def mulPrecRound (z w : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (z.toBig.mulPrecRound w.toBig pRe pIm mRe mIm) pRe pIm mRe mIm
    (termsZeroSign [term z.re w.re, negTerm z.im w.im] mRe)
    (termsZeroSign [term z.re w.im, term z.im w.re] mIm)

/-- `z²`, each part rounded once. -/
def sqrPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (z.toBig.sqrPrecRound pRe pIm mRe mIm) pRe pIm mRe mIm
    (termsZeroSign [term z.re z.re, negTerm z.im z.im] mRe) (z.re.signBit == z.im.signBit)

/-- `z · x` for a real float `x`, the parts rounded independently. -/
def mulFloatPrecRound (z : AzComplexFloat) (x : AzFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) :
    Rounded :=
  pair (z.re.mulPrecRound x pRe mRe) (z.im.mulPrecRound x pIm mIm)

/-- `z / x` for a real float `x`, the parts rounded independently. -/
def divFloatPrecRound (z : AzComplexFloat) (x : AzFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) :
    Rounded :=
  pair (z.re.divPrecRound x pRe mRe) (z.im.divPrecRound x pIm mIm)

/-- `|z|²`, rounded once; a zero is positive, and an infinity gives `+∞`. -/
def absSquaredPrecRound (z : AzComplexFloat) (p : Nat) (mode : RoundingMode) : AzFloat × Ordering :=
  AzFloat.fitRange (z.toBig.absSquaredPrecRound p mode) p mode true

/-- `±1` for `±∞`, and a zero with the sign of `x` otherwise. -/
def boxInf (x : AzFloat) : AzFloat :=
  if x.isInfinite then (if x.signBit then .ofBig .one else -.ofBig .one) else .zero x.signBit

/-- The signs of the zeros of `z / w` for a finite `z` and an infinite `w`. -/
def divInfSigns (z w : AzComplexFloat) (mRe mIm : RoundingMode) : Bool × Bool :=
  let c := boxInf w.re
  let d := boxInf w.im
  ((AzFloat.mulAddMulPrecRound z.re c z.im d 1 mRe).1.signBit,
    (AzFloat.mulSubMulPrecRound z.im c z.re d 1 mIm).1.signBit)

/-- The signs of the exact zeros of `z / w` for `w ≠ 0`. -/
def divSigns (z w : AzComplexFloat) (mRe mIm : RoundingMode) : Bool × Bool :=
  if w.isInfinite then divInfSigns z w mRe mIm
  else (termsZeroSign [term z.re w.re, term z.im w.im] mRe,
    termsZeroSign [term z.im w.re, negTerm z.re w.im] mIm)

/-- `z / w`, each part rounded once. -/
def divPrecRound (z w : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if w.isZero then pair (AzFloat.divByZero z.re w.re) (AzFloat.divByZero z.im w.re)
  else
    let s := divSigns z w mRe mIm
    fitC (z.toBig.divPrecRound w.toBig pRe pIm mRe mIm) pRe pIm mRe mIm s.1 s.2

/-- `e^(ix) = cos x + i sin x` for a real float `x`; `e^(±0 i) = 1 ± 0i`. -/
def cisPrecRound (x : AzFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.cisPrecRound x.big pRe pIm mRe mIm) pRe pIm mRe mIm true x.signBit

/-! ### Operators

Sums and differences round each part to the larger precision of the same parts of the operands,
products and quotients round both parts to the largest precision of all the parts; to nearest. -/

/-- The precision of an operation that mixes the parts of `z` and `w`. -/
def combinedPrecision (z w : AzComplexFloat) : Nat := max z.maxPrecision w.maxPrecision

instance : Add AzComplexFloat := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Sub AzComplexFloat := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩
instance : Mul AzComplexFloat := ⟨fun z w =>
  let p := combinedPrecision z w
  (mulPrecRound z w p p .Nearest .Nearest).1⟩
instance : Div AzComplexFloat := ⟨fun z w =>
  let p := combinedPrecision z w
  (divPrecRound z w p p .Nearest .Nearest).1⟩

/-- `z²` at the larger precision of the parts, to nearest. -/
def sqr (z : AzComplexFloat) : AzComplexFloat :=
  (sqrPrecRound z z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- `|z|²` at the larger precision of the parts, to nearest. -/
def absSquared (z : AzComplexFloat) : AzFloat := (absSquaredPrecRound z z.maxPrecision .Nearest).1

end Azurite.AzComplexFloat
