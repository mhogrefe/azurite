/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Arith
public import Azurite.AzBigExpFloat.SumDiv
public import Azurite.AzBigExpFloat.AddSubRat
public import Azurite.AzBigExpFloat.SqrtRat
public import Azurite.AzBigExpFloat.Atan2Rat
public import Azurite.AzGaussianRat.Arith
public import Azurite.AzGaussianRat.Parts
public import Azurite.AzGaussianRat.Unary

@[expose] public section

/-!
# Operations of complex floats with Gaussian rationals

A Gaussian rational `w = (n₁ + n₂i)/d` is never rounded first: each part of each result is rounded
once, to `(pRe, mRe)` and `(pIm, mIm)`.

* **Conversions**: `ofAzGaussianInt` (exact, at the least precisions), `ofAzGaussianIntRound`,
  `ofAzGaussianRatRound`, `ofAzGaussianRat?` (exact, for a power of two as denominator) and
  `toAzGaussianRat?` (exact, for finite parts).
* **Sum and difference**, part by part: `addGaussianRatPrecRound`, `subGaussianRatPrecRound`.
* **Product, quotient, fused operations**: `mulGaussianRatPrecRound` (`z·w`),
  `divGaussianRatPrecRound` (`z/w`), `addMulGaussianRatPrecRound` (`x + z·w`),
  `subMulGaussianRatPrecRound` (`x − z·w`).  Each part is a sum of two or three products of floats
  and integers, divided by a positive integer: `sumDivPrecRound`, whose cost does not depend on the
  gaps between the exponents.  The quotient is the product with the exact `w⁻¹`, or with the
  conjugate of `w` when `z` is an infinity.
* **Quotient of a Gaussian rational**: `gaussianRatDivPrecRound w z` is `w/z`, the quotient of the
  floats `n₁ + n₂i` and `d·z`.
* **Comparisons**: `eqGaussianRat`; `partialCompareAbsGaussianRat` and `eqAbsGaussianRat` compare
  absolute values, by the sign of `|z|²d² − (n₁² + n₂²)`, a sum rounded to two bits.
* **Real functions of a Gaussian rational**: `absGaussianRatPrecRound`, `argGaussianRatPrecRound`
  (in `(−π, π]`, the negative axis on the upper side) and `polarFormGaussianRatPrecRound`.

Infinities follow Annex G of the C99 standard in products and quotients, as for two floats, and are
not recovered in the fused operations.  Division by zero gives `NaN` in both parts.
`Equiv/GaussianRat.lean` proves every operation correct for all operands.
-/

namespace Azurite.AzComplexBigExpFloat

/-! ### Conversions -/

/-- A Gaussian integer as a complex float, exactly, each part at the least precision that holds it. -/
def ofAzGaussianInt (n : AzGaussianInt) : AzComplexBigExpFloat :=
  ⟨AzBigExpFloat.ofAzInt n.re, AzBigExpFloat.ofAzInt n.im⟩

/-- A Gaussian integer, its two parts rounded independently. -/
def ofAzGaussianIntRound (n : AzGaussianInt) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  pair (AzBigExpFloat.setPrecRound (AzBigExpFloat.ofAzInt n.re) pRe mRe)
    (AzBigExpFloat.setPrecRound (AzBigExpFloat.ofAzInt n.im) pIm mIm)

/-- A Gaussian rational, its two parts rounded independently. -/
def ofAzGaussianRatRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  pair (AzBigExpFloat.ofAzRatRound w.re pRe mRe) (AzBigExpFloat.ofAzRatRound w.im pIm mIm)

/-- A Gaussian rational as a complex float, exactly, each part at the least precision that holds it;
`none` when the denominator is not a power of two. -/
def ofAzGaussianRat? (w : AzGaussianRat) : Option AzComplexBigExpFloat :=
  if w.den.isPowerOfTwo then
    let k := (AzNat.ofNat (w.den.size - 1)).toAzInt
    some ⟨AzBigExpFloat.ofAzInt w.num.re >>> k, AzBigExpFloat.ofAzInt w.num.im >>> k⟩
  else none

/-- The exact value of a complex float as a Gaussian rational; `none` when a part is not finite.  Only
usable when the exponents are small enough for the result to be written out. -/
def toAzGaussianRat? (z : AzComplexBigExpFloat) : Option AzGaussianRat :=
  z.re.toAzRat?.bind fun x => z.im.toAzRat?.map fun y => AzGaussianRat.ofParts x y

/-! ### Arithmetic -/

/-- `z + w`, the parts rounded independently. -/
def addGaussianRatPrecRound (z : AzComplexBigExpFloat) (w : AzGaussianRat) (pRe pIm : Nat)
    (mRe mIm : RoundingMode) : Rounded :=
  pair (AzBigExpFloat.addRatPrecRound z.re w.re pRe mRe)
    (AzBigExpFloat.addRatPrecRound z.im w.im pIm mIm)

/-- `z − w`, the parts rounded independently. -/
def subGaussianRatPrecRound (z : AzComplexBigExpFloat) (w : AzGaussianRat) (pRe pIm : Nat)
    (mRe mIm : RoundingMode) : Rounded :=
  pair (AzBigExpFloat.subRatPrecRound z.re w.re pRe mRe)
    (AzBigExpFloat.subRatPrecRound z.im w.im pIm mIm)

/-- `z · w`, each part rounded once; infinities follow Annex G. -/
def mulGaussianRatPrecRound (z : AzComplexBigExpFloat) (w : AzGaussianRat) (pRe pIm : Nat)
    (mRe mIm : RoundingMode) : Rounded :=
  let n := ofAzGaussianInt w.num
  let d := AzBigExpFloat.ofAzNat w.den
  let r := pair
    (AzBigExpFloat.sumDivPrecRound
      [AzBigExpFloat.exactMul z.re n.re, -AzBigExpFloat.exactMul z.im n.im] d pRe mRe)
    (AzBigExpFloat.sumDivPrecRound
      [AzBigExpFloat.exactMul z.re n.im, AzBigExpFloat.exactMul z.im n.re] d pIm mIm)
  if z.isInfinite && r.1.re.isNaN && r.1.im.isNaN then infMul z.annexG n else r

/-- `z / w`, each part rounded once; infinities follow Annex G, and division by zero gives `NaN` in
both parts. -/
def divGaussianRatPrecRound (z : AzComplexBigExpFloat) (w : AzGaussianRat) (pRe pIm : Nat)
    (mRe mIm : RoundingMode) : Rounded :=
  if w = 0 then (nan, .eq, .eq)
  else if z.isFinite then mulGaussianRatPrecRound z w⁻¹ pRe pIm mRe mIm
  else if z.isInfinite then mulGaussianRatPrecRound z w.conj pRe pIm mRe mIm
  else (nan, .eq, .eq)

/-- `w / z`, each part rounded once; infinities follow Annex G, and division by zero gives `NaN` in
both parts. -/
def gaussianRatDivPrecRound (w : AzGaussianRat) (z : AzComplexBigExpFloat) (pRe pIm : Nat)
    (mRe mIm : RoundingMode) : Rounded :=
  let d := AzBigExpFloat.ofAzNat w.den
  divPrecRound (ofAzGaussianInt w.num)
    (if z.isFinite then ⟨AzBigExpFloat.exactMul z.re d, AzBigExpFloat.exactMul z.im d⟩ else z)
    pRe pIm mRe mIm

/-- `x + z · w`, each part rounded once. -/
def addMulGaussianRatPrecRound (x z : AzComplexBigExpFloat) (w : AzGaussianRat) (pRe pIm : Nat)
    (mRe mIm : RoundingMode) : Rounded :=
  let n := ofAzGaussianInt w.num
  let d := AzBigExpFloat.ofAzNat w.den
  pair
    (AzBigExpFloat.sumDivPrecRound [AzBigExpFloat.exactMul x.re d,
      AzBigExpFloat.exactMul z.re n.re, -AzBigExpFloat.exactMul z.im n.im] d pRe mRe)
    (AzBigExpFloat.sumDivPrecRound [AzBigExpFloat.exactMul x.im d,
      AzBigExpFloat.exactMul z.re n.im, AzBigExpFloat.exactMul z.im n.re] d pIm mIm)

/-- `x − z · w`, each part rounded once. -/
def subMulGaussianRatPrecRound (x z : AzComplexBigExpFloat) (w : AzGaussianRat) (pRe pIm : Nat)
    (mRe mIm : RoundingMode) : Rounded :=
  let n := ofAzGaussianInt w.num
  let d := AzBigExpFloat.ofAzNat w.den
  pair
    (AzBigExpFloat.sumDivPrecRound [AzBigExpFloat.exactMul x.re d,
      -AzBigExpFloat.exactMul z.re n.re, AzBigExpFloat.exactMul z.im n.im] d pRe mRe)
    (AzBigExpFloat.sumDivPrecRound [AzBigExpFloat.exactMul x.im d,
      -AzBigExpFloat.exactMul z.re n.im, -AzBigExpFloat.exactMul z.im n.re] d pIm mIm)

/-! ### Comparisons -/

/-- Is `z = w`?  `false` when a part of `z` is not finite. -/
def eqGaussianRat (z : AzComplexBigExpFloat) (w : AzGaussianRat) : Bool :=
  let n := ofAzGaussianInt w.num
  let d := AzBigExpFloat.ofAzNat w.den
  AzBigExpFloat.eqIEEE (AzBigExpFloat.exactMul z.re d) n.re
    && AzBigExpFloat.eqIEEE (AzBigExpFloat.exactMul z.im d) n.im

/-- Compare `|z|` with `|w|`: an infinity is larger, even if its other part is `NaN`; `none` for any
other `z` with a `NaN` part. -/
def partialCompareAbsGaussianRat (z : AzComplexBigExpFloat) (w : AzGaussianRat) : Option Ordering :=
  if z.isInfinite then some .gt
  else
    let n := ofAzGaussianInt w.num
    let d := AzBigExpFloat.ofAzNat w.den
    let a := AzBigExpFloat.exactMul z.re d
    let b := AzBigExpFloat.exactMul z.im d
    AzBigExpFloat.partialCompare
      (AzBigExpFloat.sumPrecRound [AzBigExpFloat.exactMul a a, AzBigExpFloat.exactMul b b,
        -AzBigExpFloat.exactMul n.re n.re, -AzBigExpFloat.exactMul n.im n.im] 2 .Floor).1 .zero

/-- Is `|z| = |w|`? -/
def eqAbsGaussianRat (z : AzComplexBigExpFloat) (w : AzGaussianRat) : Bool :=
  partialCompareAbsGaussianRat z w == some .eq

/-! ### Real functions of a Gaussian rational -/

/-- `|w|`, rounded once to precision `p` with `mode`. -/
def absGaussianRatPrecRound (w : AzGaussianRat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  AzBigExpFloat.sqrtRatPrecRound w.absSquared p mode

/-- The argument of `w` in `(−π, π]`, rounded once to precision `p` with `mode`; `0` for `w = 0`. -/
def argGaussianRatPrecRound (w : AzGaussianRat) (p : Nat) (mode : RoundingMode) :
    AzBigExpFloat × Ordering :=
  AzBigExpFloat.atan2RatPrecRound w.im w.re p mode

/-- `|w|` and the argument of `w`, rounded independently, with the two comparisons. -/
def polarFormGaussianRatPrecRound (w : AzGaussianRat) (pAbs pArg : Nat) (mAbs mArg : RoundingMode) :
    AzBigExpFloat × AzBigExpFloat × Ordering × Ordering :=
  let r := absGaussianRatPrecRound w pAbs mAbs
  let t := argGaussianRatPrecRound w pArg mArg
  (r.1, t.1, r.2, t.2)

end Azurite.AzComplexBigExpFloat
