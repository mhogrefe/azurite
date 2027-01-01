/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Arith
public import Azurite.AzComplexBigExpFloat.GaussianRat

@[expose] public section

/-!
# Operations of `AzComplexFloat` with Gaussian rationals

The operations of `AzComplexBigExpFloat/GaussianRat.lean` followed by `fitC`.  A part of the Gaussian
rational that is zero counts as `+0`; the signs of exact zeros and division by zero are otherwise as
for two floats (`Arith.lean`).
-/

namespace Azurite.AzComplexFloat

/-- A Gaussian integer, exactly, each part at the least precision that holds it (`±∞` beyond the
exponent range). -/
def ofAzGaussianInt (n : AzGaussianInt) : AzComplexFloat := ⟨.ofAzInt n.re, .ofAzInt n.im⟩

/-- A Gaussian integer, its two parts rounded independently. -/
def ofAzGaussianIntRound (n : AzGaussianInt) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.ofAzGaussianIntRound n pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- A Gaussian rational, its two parts rounded independently. -/
def ofAzGaussianRatRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.ofAzGaussianRatRound w pRe pIm mRe mIm) pRe pIm mRe mIm true true

/-- A Gaussian rational as a complex float, exactly, each part at the least precision that holds it;
`none` when the denominator is not a power of two or a part is out of range. -/
def ofAzGaussianRat? (w : AzGaussianRat) : Option AzComplexFloat :=
  (AzComplexBigExpFloat.ofAzGaussianRat? w).bind fun z =>
    if z.re.inRange && z.im.inRange then some (ofBig z) else none

/-- The exact value as a Gaussian rational; `none` when a part is not finite. -/
def toAzGaussianRat? (z : AzComplexFloat) : Option AzGaussianRat := z.toBig.toAzGaussianRat?

/-- The parts of a Gaussian rational that is not rounded, as terms: `(is it zero, its sign)`. -/
def ratTerm (x : AzFloat) (n : AzInt) : Bool × Bool :=
  (x.isZero || n.abs == 0, x.signBit == (n.sign || n.abs == 0))

/-- The term `−x·n`. -/
def negRatTerm (x : AzFloat) (n : AzInt) : Bool × Bool :=
  (x.isZero || n.abs == 0, x.signBit != (n.sign || n.abs == 0))

/-- The sign of an exact zero `x ± n/d`: a zero `x` keeps its sign when `n = 0`, as for real floats
(`AzFloat.addRatPrecRound`); otherwise `+0`, except `−0` in `Floor` mode. -/
def addRatZeroSign (x : AzFloat) (n : AzInt) (mode : RoundingMode) : Bool :=
  if x.isZero && n.abs == 0 then x.signBit else mode != .Floor

/-- `z + w`, the parts rounded independently. -/
def addGaussianRatPrecRound (z : AzComplexFloat) (w : AzGaussianRat) (pRe pIm : Nat)
    (mRe mIm : RoundingMode) : Rounded :=
  fitC (z.toBig.addGaussianRatPrecRound w pRe pIm mRe mIm) pRe pIm mRe mIm
    (addRatZeroSign z.re w.num.re mRe)
    (addRatZeroSign z.im w.num.im mIm)

/-- `z − w`, the parts rounded independently. -/
def subGaussianRatPrecRound (z : AzComplexFloat) (w : AzGaussianRat) (pRe pIm : Nat)
    (mRe mIm : RoundingMode) : Rounded :=
  fitC (z.toBig.subGaussianRatPrecRound w pRe pIm mRe mIm) pRe pIm mRe mIm
    (addRatZeroSign z.re w.num.re mRe)
    (addRatZeroSign z.im w.num.im mIm)

/-- `z · w`, each part rounded once. -/
def mulGaussianRatPrecRound (z : AzComplexFloat) (w : AzGaussianRat) (pRe pIm : Nat)
    (mRe mIm : RoundingMode) : Rounded :=
  fitC (z.toBig.mulGaussianRatPrecRound w pRe pIm mRe mIm) pRe pIm mRe mIm
    (termsZeroSign [ratTerm z.re w.num.re, negRatTerm z.im w.num.im] mRe)
    (termsZeroSign [ratTerm z.re w.num.im, ratTerm z.im w.num.re] mIm)

/-- `z / w`, each part rounded once; division by zero multiplies the parts of `z` by `+∞`. -/
def divGaussianRatPrecRound (z : AzComplexFloat) (w : AzGaussianRat) (pRe pIm : Nat)
    (mRe mIm : RoundingMode) : Rounded :=
  if w = 0 then pair (AzFloat.divByZero z.re .posZero) (AzFloat.divByZero z.im .posZero)
  else fitC (z.toBig.divGaussianRatPrecRound w pRe pIm mRe mIm) pRe pIm mRe mIm
    (termsZeroSign [ratTerm z.re w.num.re, ratTerm z.im w.num.im] mRe)
    (termsZeroSign [ratTerm z.im w.num.re, negRatTerm z.re w.num.im] mIm)

/-- A float with the sign and the zeroness of an integer. -/
def signFloat (n : AzInt) : AzFloat :=
  if n.abs == 0 then .posZero else if n.sign then .ofBig .one else -.ofBig .one

/-- `w / z`, each part rounded once. -/
def gaussianRatDivPrecRound (w : AzGaussianRat) (z : AzComplexFloat) (pRe pIm : Nat)
    (mRe mIm : RoundingMode) : Rounded :=
  if z.isZero then pair (AzFloat.divByZero (signFloat w.num.re) z.re)
    (AzFloat.divByZero (signFloat w.num.im) z.re)
  else
    let s : Bool × Bool :=
      if z.isInfinite then
        let c := boxInf z.re
        let d := boxInf z.im
        let r := addMulSign c d w.num.re w.num.im mRe
        let i := addMulSign c (-d) w.num.im w.num.re mIm
        (r, i)
      else (termsZeroSign [ratTerm z.re w.num.re, ratTerm z.im w.num.im] mRe,
        termsZeroSign [ratTerm z.re w.num.im, negRatTerm z.im w.num.re] mIm)
    fitC (AzComplexBigExpFloat.gaussianRatDivPrecRound w z.toBig pRe pIm mRe mIm) pRe pIm mRe mIm
      s.1 s.2
where
  /-- The sign of `c·n + d·m`. -/
  addMulSign (c d : AzFloat) (n m : AzInt) (mode : RoundingMode) : Bool :=
    match AzBigExpFloat.partialCompare (AzBigExpFloat.mulAddMulPrecRound c.big
        (AzBigExpFloat.ofAzInt n) d.big (AzBigExpFloat.ofAzInt m) 2 .Floor).1 .zero with
    | some .gt => true
    | some .lt => false
    | _ => termsZeroSign [ratTerm c n, ratTerm d m] mode

/-- `x + z · w`, each part rounded once. -/
def addMulGaussianRatPrecRound (x z : AzComplexFloat) (w : AzGaussianRat) (pRe pIm : Nat)
    (mRe mIm : RoundingMode) : Rounded :=
  fitC (x.toBig.addMulGaussianRatPrecRound z.toBig w pRe pIm mRe mIm) pRe pIm mRe mIm
    (termsZeroSign [(x.re.isZero, x.re.signBit), ratTerm z.re w.num.re, negRatTerm z.im w.num.im] mRe)
    (termsZeroSign [(x.im.isZero, x.im.signBit), ratTerm z.re w.num.im, ratTerm z.im w.num.re] mIm)

/-- `x − z · w`, each part rounded once. -/
def subMulGaussianRatPrecRound (x z : AzComplexFloat) (w : AzGaussianRat) (pRe pIm : Nat)
    (mRe mIm : RoundingMode) : Rounded :=
  fitC (x.toBig.subMulGaussianRatPrecRound z.toBig w pRe pIm mRe mIm) pRe pIm mRe mIm
    (termsZeroSign [(x.re.isZero, x.re.signBit), negRatTerm z.re w.num.re, ratTerm z.im w.num.im] mRe)
    (termsZeroSign [(x.im.isZero, x.im.signBit), negRatTerm z.re w.num.im, negRatTerm z.im w.num.re]
      mIm)

/-! ### Comparisons and real functions -/

/-- Is `z = w`? -/
def eqGaussianRat (z : AzComplexFloat) (w : AzGaussianRat) : Bool := z.toBig.eqGaussianRat w

/-- Compare `|z|` with `|w|`; `none` for a `NaN` part, unless `z` is an infinity. -/
def partialCompareAbsGaussianRat (z : AzComplexFloat) (w : AzGaussianRat) : Option Ordering :=
  z.toBig.partialCompareAbsGaussianRat w

/-- Is `|z| = |w|`? -/
def eqAbsGaussianRat (z : AzComplexFloat) (w : AzGaussianRat) : Bool := z.toBig.eqAbsGaussianRat w

/-- `|w|`, rounded once. -/
def absGaussianRatPrecRound (w : AzGaussianRat) (p : Nat) (mode : RoundingMode) :
    AzFloat × Ordering :=
  AzFloat.fitRange (AzComplexBigExpFloat.absGaussianRatPrecRound w p mode) p mode true

/-- The argument of `w` in `(−π, π]`, rounded once. -/
def argGaussianRatPrecRound (w : AzGaussianRat) (p : Nat) (mode : RoundingMode) :
    AzFloat × Ordering :=
  AzFloat.fitRange (AzComplexBigExpFloat.argGaussianRatPrecRound w p mode) p mode true

/-- `|w|` and the argument of `w`, rounded independently, with the two comparisons. -/
def polarFormGaussianRatPrecRound (w : AzGaussianRat) (pAbs pArg : Nat) (mAbs mArg : RoundingMode) :
    AzFloat × AzFloat × Ordering × Ordering :=
  let r := absGaussianRatPrecRound w pAbs mAbs
  let t := argGaussianRatPrecRound w pArg mArg
  (r.1, t.1, r.2, t.2)

/-! ### Operators

Each part of a sum or difference has the precision of the same part of the float, a part without a
precision using that of the other; products and quotients use the larger precision of the parts. -/

instance : HAdd AzComplexFloat AzGaussianRat AzComplexFloat := ⟨fun z w =>
  (addGaussianRatPrecRound z w z.partPrecisions.1 z.partPrecisions.2 .Nearest .Nearest).1⟩
instance : HSub AzComplexFloat AzGaussianRat AzComplexFloat := ⟨fun z w =>
  (subGaussianRatPrecRound z w z.partPrecisions.1 z.partPrecisions.2 .Nearest .Nearest).1⟩
instance : HMul AzComplexFloat AzGaussianRat AzComplexFloat := ⟨fun z w =>
  (mulGaussianRatPrecRound z w z.maxPrecision z.maxPrecision .Nearest .Nearest).1⟩
instance : HDiv AzComplexFloat AzGaussianRat AzComplexFloat := ⟨fun z w =>
  (divGaussianRatPrecRound z w z.maxPrecision z.maxPrecision .Nearest .Nearest).1⟩
instance : HDiv AzGaussianRat AzComplexFloat AzComplexFloat := ⟨fun w z =>
  (gaussianRatDivPrecRound w z z.maxPrecision z.maxPrecision .Nearest .Nearest).1⟩

end Azurite.AzComplexFloat
