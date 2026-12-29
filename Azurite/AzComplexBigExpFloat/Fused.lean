/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.GaussianRat

@[expose] public section

/-!
# Fused operations and sums of complex floats

Each part of each result is one correctly rounded sum of exact products (`sumPrecRound`, whose cost does not depend on the gaps between the exponents), to
`(pRe, mRe)` and `(pIm, mIm)`:

* `addMulPrecRound x y z` is `x + y·z`, `subMulPrecRound x y z` is `x − y·z`;
* `mulAddMulPrecRound x y z w` is `x·y + z·w`, `mulSubMulPrecRound x y z w` is `x·y − z·w`; with `GaussianRat` the last factor `w` is a Gaussian rational, which
  is not rounded (`addMulGaussianRatPrecRound` and `subMulGaussianRatPrecRound` are in `GaussianRat.lean`);
* `sumPrecRound` is the sum of a list, part by part; the empty sum is `0`;
* `dotPrecRound` is the dot product `∑ zₖ wₖ` of two lists, without conjugation; additional elements of the longer list are ignored.

A part is `NaN` if one of its terms is, or if its terms have infinities of both signs.  Unlike in `mulPrecRound`, infinite products are not recovered as in Annex G of
the C99 standard, so both parts can be `NaN` although an operand is infinite.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat (exactMul ofAzNat)

/-- The terms of a part of `z · w`: of the imaginary part for `sn`. -/
def mulTerms (sn : Bool) (z w : AzComplexBigExpFloat) : List AzBigExpFloat :=
  if sn then [exactMul z.re w.im, exactMul z.im w.re] else [exactMul z.re w.re, -exactMul z.im w.im]

/-- The terms of a part of `−z · w`. -/
def negMulTerms (sn : Bool) (z w : AzComplexBigExpFloat) : List AzBigExpFloat :=
  if sn then [-exactMul z.re w.im, -exactMul z.im w.re] else [-exactMul z.re w.re, exactMul z.im w.im]

/-- **`x + y·z`**, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)`. -/
def addMulPrecRound (x y z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  pair (AzBigExpFloat.sumPrecRound (x.re :: mulTerms false y z) pRe mRe) (AzBigExpFloat.sumPrecRound (x.im :: mulTerms true y z) pIm mIm)

/-- **`x − y·z`**, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)`. -/
def subMulPrecRound (x y z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  pair (AzBigExpFloat.sumPrecRound (x.re :: negMulTerms false y z) pRe mRe) (AzBigExpFloat.sumPrecRound (x.im :: negMulTerms true y z) pIm mIm)

/-- **`x·y + z·w`**, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)`. -/
def mulAddMulPrecRound (x y z w : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  pair (AzBigExpFloat.sumPrecRound (mulTerms false x y ++ mulTerms false z w) pRe mRe)
    (AzBigExpFloat.sumPrecRound (mulTerms true x y ++ mulTerms true z w) pIm mIm)

/-- **`x·y − z·w`**, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)`. -/
def mulSubMulPrecRound (x y z w : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  pair (AzBigExpFloat.sumPrecRound (mulTerms false x y ++ negMulTerms false z w) pRe mRe)
    (AzBigExpFloat.sumPrecRound (mulTerms true x y ++ negMulTerms true z w) pIm mIm)

/-- **`x·y + z·w`** for a Gaussian rational `w`: each part is a sum of four terms divided by the denominator of `w`. -/
def mulAddMulGaussianRatPrecRound (x y z : AzComplexBigExpFloat) (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  let d := ofAzNat w.den
  let t := fun sn => (mulTerms sn x y).map (exactMul · d) ++ mulTerms sn z (ofAzGaussianInt w.num)
  pair (AzBigExpFloat.sumDivPrecRound (t false) d pRe mRe) (AzBigExpFloat.sumDivPrecRound (t true) d pIm mIm)

/-- **`x·y − z·w`** for a Gaussian rational `w`. -/
def mulSubMulGaussianRatPrecRound (x y z : AzComplexBigExpFloat) (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  let d := ofAzNat w.den
  let t := fun sn => (mulTerms sn x y).map (exactMul · d) ++ negMulTerms sn z (ofAzGaussianInt w.num)
  pair (AzBigExpFloat.sumDivPrecRound (t false) d pRe mRe) (AzBigExpFloat.sumDivPrecRound (t true) d pIm mIm)

/-- **The sum** of a list, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)`. -/
def sumPrecRound (xs : List AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  pair (AzBigExpFloat.sumPrecRound (xs.map re) pRe mRe) (AzBigExpFloat.sumPrecRound (xs.map im) pIm mIm)

/-- **The dot product** `∑ zₖ wₖ`, without conjugation, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)`. -/
def dotPrecRound (zs ws : List AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  pair (AzBigExpFloat.sumPrecRound (List.zipWith (mulTerms false) zs ws).flatten pRe mRe)
    (AzBigExpFloat.sumPrecRound (List.zipWith (mulTerms true) zs ws).flatten pIm mIm)

end Azurite.AzComplexBigExpFloat
