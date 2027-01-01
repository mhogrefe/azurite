/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.GaussianRat
public import Azurite.AzComplexBigExpFloat.Fused

@[expose] public section

/-!
# Fused operations and sums on `AzComplexFloat`

The operations of `AzComplexBigExpFloat/Fused.lean`, each part rounded once and fitted into the exponent range: `addMulPrecRound` (`x + y·z`), `subMulPrecRound`
(`x − y·z`), `mulAddMulPrecRound` (`x·y + z·w`), `mulSubMulPrecRound` (`x·y − z·w`), the last two also for a Gaussian rational `w`, `sumPrecRound` for lists, and
`dotPrecRound` for the dot product of two lists, without conjugation.

**Special values.**  A part is `NaN` if one of its terms is, or if its terms have infinities of both signs; infinite products are not recovered as in Annex G of the C99
standard, so both parts can be `NaN` although an operand is infinite.

**Signs of zeros.**  An exact zero has the sign of a sum of its terms in IEEE arithmetic (`termsZeroSign`): zeros all of one sign keep it, and any other exact zero is `+0`,
except `−0` in `Floor` mode.  A zero part of a Gaussian rational counts as `+0`.  The empty sum and the empty dot product are `+0 + 0i`.
-/

namespace Azurite.AzComplexFloat

/-- Whether the terms of a part of `z · w` are zeros, and their signs; of the imaginary part for `sn`. -/
def mulSignTerms (sn : Bool) (z w : AzComplexFloat) : List (Bool × Bool) :=
  if sn then [term z.re w.im, term z.im w.re] else [term z.re w.re, negTerm z.im w.im]

/-- The same for `−z · w`. -/
def negMulSignTerms (sn : Bool) (z w : AzComplexFloat) : List (Bool × Bool) :=
  if sn then [negTerm z.re w.im, negTerm z.im w.re] else [negTerm z.re w.re, term z.im w.im]

/-- The same for `z · w` with a Gaussian rational `w`. -/
def mulRatSignTerms (sn : Bool) (z : AzComplexFloat) (w : AzGaussianRat) : List (Bool × Bool) :=
  if sn then [ratTerm z.re w.num.im, ratTerm z.im w.num.re] else [ratTerm z.re w.num.re, negRatTerm z.im w.num.im]

/-- The same for `−z · w` with a Gaussian rational `w`. -/
def negMulRatSignTerms (sn : Bool) (z : AzComplexFloat) (w : AzGaussianRat) : List (Bool × Bool) :=
  if sn then [negRatTerm z.re w.num.im, negRatTerm z.im w.num.re] else [negRatTerm z.re w.num.re, ratTerm z.im w.num.im]

/-- **`x + y·z`**, each part rounded once. -/
def addMulPrecRound (x y z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (x.toBig.addMulPrecRound y.toBig z.toBig pRe pIm mRe mIm) pRe pIm mRe mIm
    (termsZeroSign ((x.re.isZero, x.re.signBit) :: mulSignTerms false y z) mRe) (termsZeroSign ((x.im.isZero, x.im.signBit) :: mulSignTerms true y z) mIm)

/-- **`x − y·z`**, each part rounded once. -/
def subMulPrecRound (x y z : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (x.toBig.subMulPrecRound y.toBig z.toBig pRe pIm mRe mIm) pRe pIm mRe mIm
    (termsZeroSign ((x.re.isZero, x.re.signBit) :: negMulSignTerms false y z) mRe) (termsZeroSign ((x.im.isZero, x.im.signBit) :: negMulSignTerms true y z) mIm)

/-- **`x·y + z·w`**, each part rounded once. -/
def mulAddMulPrecRound (x y z w : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (x.toBig.mulAddMulPrecRound y.toBig z.toBig w.toBig pRe pIm mRe mIm) pRe pIm mRe mIm
    (termsZeroSign (mulSignTerms false x y ++ mulSignTerms false z w) mRe) (termsZeroSign (mulSignTerms true x y ++ mulSignTerms true z w) mIm)

/-- **`x·y − z·w`**, each part rounded once. -/
def mulSubMulPrecRound (x y z w : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (x.toBig.mulSubMulPrecRound y.toBig z.toBig w.toBig pRe pIm mRe mIm) pRe pIm mRe mIm
    (termsZeroSign (mulSignTerms false x y ++ negMulSignTerms false z w) mRe) (termsZeroSign (mulSignTerms true x y ++ negMulSignTerms true z w) mIm)

/-- **`x·y + z·w`** for a Gaussian rational `w`, each part rounded once. -/
def mulAddMulGaussianRatPrecRound (x y z : AzComplexFloat) (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (x.toBig.mulAddMulGaussianRatPrecRound y.toBig z.toBig w pRe pIm mRe mIm) pRe pIm mRe mIm
    (termsZeroSign (mulSignTerms false x y ++ mulRatSignTerms false z w) mRe) (termsZeroSign (mulSignTerms true x y ++ mulRatSignTerms true z w) mIm)

/-- **`x·y − z·w`** for a Gaussian rational `w`, each part rounded once. -/
def mulSubMulGaussianRatPrecRound (x y z : AzComplexFloat) (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (x.toBig.mulSubMulGaussianRatPrecRound y.toBig z.toBig w pRe pIm mRe mIm) pRe pIm mRe mIm
    (termsZeroSign (mulSignTerms false x y ++ negMulRatSignTerms false z w) mRe) (termsZeroSign (mulSignTerms true x y ++ negMulRatSignTerms true z w) mIm)

/-- **The sum** of a list, each part rounded once. -/
def sumPrecRound (xs : List AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.sumPrecRound (xs.map toBig) pRe pIm mRe mIm) pRe pIm mRe mIm
    (termsZeroSign (xs.map fun x => (x.re.isZero, x.re.signBit)) mRe) (termsZeroSign (xs.map fun x => (x.im.isZero, x.im.signBit)) mIm)

/-- **The dot product** `∑ zₖ wₖ`, without conjugation, each part rounded once; additional elements of the longer list are ignored. -/
def dotPrecRound (zs ws : List AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  fitC (AzComplexBigExpFloat.dotPrecRound (zs.map toBig) (ws.map toBig) pRe pIm mRe mIm) pRe pIm mRe mIm
    (termsZeroSign (List.zipWith (mulSignTerms false) zs ws).flatten mRe) (termsZeroSign (List.zipWith (mulSignTerms true) zs ws).flatten mIm)

end Azurite.AzComplexFloat
