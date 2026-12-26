/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzFloat.Conversion
public import Azurite.AzFloat.Arith
public import Azurite.AzComplexBigExpFloat.Arith
public import Azurite.Algorithm.Named

@[expose] public section

/-!
# `AzComplexFloat`: complex floats with bounded exponents and signed zeros

Malachite's `ComplexFloat`: a pair of `AzFloat`s.  (`AzComplexBigExpFloat`, Malachite's
`ComplexBigExponentFloat`, is a pair of `AzBigExpFloat`s.)  The parts are independent: each has its
own precision and may be `±0`, `±∞` or `NaN`.  A number with an infinite part is an infinity, even
if the other part is `NaN` (Annex G of the C99 standard).

Every rounded operation is the one of `AzComplexBigExpFloat` on the underlying pair (`toBig`), followed
by `fitC`: each part is fitted into the exponent range with Malachite's overflow and underflow rules
(`AzFloat.fitRange`), and a part that is an exact zero gets a sign computed separately.

This file has the type, the constants and the exact operations.
-/

namespace Azurite

/-- A complex floating-point number `re + im·i` with bounded exponents and signed zeros. -/
structure AzComplexFloat where
  /-- The real part. -/
  re : AzFloat
  /-- The imaginary part. -/
  im : AzFloat
  deriving DecidableEq

/-- Malachite's `Named`. -/
instance : Named AzComplexFloat := ⟨"AzComplexFloat"⟩

namespace AzComplexFloat

/-- A real float as a complex one, with the imaginary part `+0`. -/
def ofFloat (x : AzFloat) : AzComplexFloat := ⟨x, .posZero⟩

/-- `0`, with positive zeros. -/
def zero : AzComplexFloat := ⟨.posZero, .posZero⟩

/-- `1`. -/
def one : AzComplexFloat := ⟨.ofBig .one, .posZero⟩

/-- The imaginary unit `i`. -/
def i : AzComplexFloat := ⟨.posZero, .ofBig .one⟩

/-- `NaN` in both parts. -/
def nan : AzComplexFloat := ⟨.nan, .nan⟩

instance : Inhabited AzComplexFloat := ⟨zero⟩

/-- The underlying pair of floats with unbounded exponents (forgetting the signs of zeros). -/
def toBig (z : AzComplexFloat) : AzComplexBigExpFloat := ⟨z.re.big, z.im.big⟩

/-- Clamp the parts of an `AzComplexBigExpFloat` into range (to nearest). -/
def ofBig (z : AzComplexBigExpFloat) : AzComplexFloat := ⟨.ofBig z.re, .ofBig z.im⟩

/-- Are both parts finite? -/
def isFinite (z : AzComplexFloat) : Bool := z.toBig.isFinite

/-- Is a part infinite? -/
def isInfinite (z : AzComplexFloat) : Bool := z.toBig.isInfinite

/-- Is a part `NaN`? -/
def isNaN (z : AzComplexFloat) : Bool := z.re.isNaN || z.im.isNaN

/-- Are both parts zeros, of any sign? -/
def isZero (z : AzComplexFloat) : Bool := z.toBig.isZero

/-- `−z`, exactly. -/
def neg (z : AzComplexFloat) : AzComplexFloat := ⟨-z.re, -z.im⟩

instance : Neg AzComplexFloat := ⟨neg⟩

/-- The complex conjugate, exactly. -/
def conj (z : AzComplexFloat) : AzComplexFloat := ⟨z.re, -z.im⟩

/-- `i·z`, exactly: `−b + ai`. -/
def mulI (z : AzComplexFloat) : AzComplexFloat := ⟨-z.im, z.re⟩

/-- `z/i`, exactly: `b − ai`. -/
def divI (z : AzComplexFloat) : AzComplexFloat := ⟨z.im, -z.re⟩

/-- Equality by value of both parts: `NaN ≠ NaN`, `+0 = −0`. -/
def eqIEEE (z w : AzComplexFloat) : Bool := z.re.eqIEEE w.re && z.im.eqIEEE w.im

/-- The result of a rounded operation: the value and the comparisons of its real and imaginary
parts with the exact ones. -/
abbrev Rounded : Type := AzComplexFloat × Ordering × Ordering

/-- Pair two rounded real results into a rounded complex one. -/
def pair (r i : AzFloat × Ordering) : Rounded := (⟨r.1, i.1⟩, r.2, i.2)

/-- Fit the two parts of a rounded result with unbounded exponents into the exponent range,
independently; `sRe` and `sIm` are the signs of parts that are exact zeros (`true` for `+0`). -/
def fitC (r : AzComplexBigExpFloat.Rounded) (pRe pIm : Nat) (mRe mIm : RoundingMode)
    (sRe sIm : Bool) : Rounded :=
  pair (AzFloat.fitRange (r.1.re, r.2.1) pRe mRe sRe) (AzFloat.fitRange (r.1.im, r.2.2) pIm mIm sIm)

/-- Change the precisions of the parts; zeros keep their signs (Malachite's `set_prec_round`). -/
def setPrecRound (z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  pair (AzFloat.fitRange (AzBigExpFloat.setPrecRound z.re.big pRe mRe) pRe mRe z.re.signBit)
    (AzFloat.fitRange (AzBigExpFloat.setPrecRound z.im.big pIm mIm) pIm mIm z.im.signBit)

/-- The larger precision of the parts, `1` if neither has one. -/
def maxPrecision (z : AzComplexFloat) : Nat := AzFloat.combinedPrecision z.re z.im

/-- The precisions of the parts, a part without one using that of the other. -/
def partPrecisions (z : AzComplexFloat) : Nat × Nat :=
  (z.re.precision?.getD z.maxPrecision, z.im.precision?.getD z.maxPrecision)

end AzComplexFloat

end Azurite
