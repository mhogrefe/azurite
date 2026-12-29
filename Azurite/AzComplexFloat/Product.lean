/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Arith
public import Azurite.AzComplexBigExpFloat.Product

@[expose] public section

/-!
# The product of a list of complex floats on `AzComplexFloat`

`productPrecRound xs` is the exact product of `AzComplexBigExpFloat/Product.lean`, each part rounded once and fitted into the exponent range: only the result can overflow or
underflow.  The empty product is `1 + 0i`.

**Special values and signs of zeros** are those of multiplying the factors from left to right by `mulPrecRound` with exact intermediate products, where only the last
multiplication uses the rounding modes of the caller and the earlier ones round to nearest: the result is the exact product, rounded once.  For an exact zero part of the
result this needs the signs of the zero parts of all the intermediate products (`productZeroSigns`).
-/

namespace Azurite.AzComplexFloat

/-- A float with the sign and the zeroness of `x`, and the sign `s` for a zero. -/
def signOnly (x : AzBigExpFloat) (s : Bool) : AzFloat :=
  if x.isZero then .zero s else if x.isNegative then -.ofBig .one else .ofBig .one

/-- The signs of the zero parts of the product of the finite factors `done ++ l`, where the parts of `z` have the signs and the zeroness of those of the product of
`done`. -/
def productSignsFrom (mRe mIm : RoundingMode) (z : AzComplexFloat) (done : List AzComplexBigExpFloat) : List AzComplexFloat → Bool × Bool
  | [] => (z.re.signBit, z.im.signBit)
  | w :: l =>
    let done := done ++ [w.toBig]
    let v := (AzComplexBigExpFloat.productPrecRound done 2 2 .Nearest .Nearest).1
    productSignsFrom mRe mIm ⟨signOnly v.re (termsZeroSign [term z.re w.re, negTerm z.im w.im] (if l.isEmpty then mRe else .Nearest)),
      signOnly v.im (termsZeroSign [term z.re w.im, term z.im w.re] (if l.isEmpty then mIm else .Nearest))⟩ done l

/-- The signs of the exact zeros of a product. -/
def productZeroSigns (mRe mIm : RoundingMode) : List AzComplexFloat → Bool × Bool
  | [] => (true, true)
  | x :: l => productSignsFrom mRe mIm x [x.toBig] l

/-- **The product** of a list, each part rounded once (`NaN` for a zero precision). -/
def productPrecRound (xs : List AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  let r := AzComplexBigExpFloat.productPrecRound (xs.map toBig) pRe pIm mRe mIm
  let s := if r.1.re.isZero || r.1.im.isZero then productZeroSigns mRe mIm xs else (true, true)
  fitC r pRe pIm mRe mIm s.1 s.2

end Azurite.AzComplexFloat
