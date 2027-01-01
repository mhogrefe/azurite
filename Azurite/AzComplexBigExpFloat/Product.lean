/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.ProductParts

@[expose] public section

/-!
# The product of a list of complex floats

`productPrecRound xs` is the exact product, each part rounded once: the intermediate products are not rounded.  For finite factors the parts are computed by
`ProductParts.lean`: the cost is that of a product tree of the significands, unless the exponents of the parts of many factors are extremely different.  The empty
product is `1`.

**Infinities and `NaN`s.**  If a factor has a part that is not finite, the result is that of multiplying the factors from left to right with `mulPrecRound`, with exact
intermediate products.  The product `a + bi` of the finite factors before the first other factor only matters through the signs of `a`, `b`, `a − b` and `a + b`, and is
replaced by a small number with the same signs (`signModel`).  All later intermediate products have only infinite and `NaN` parts.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat (Sparse sparseProd finProductPart)

/-- `0`, `±1` or `±2`: the sign of `x`, and `2` if `larger`. -/
def signModelPart (x : AzBigExpFloat) (larger : Bool) : AzBigExpFloat :=
  if x.isZero then .zero else
    let y := if larger then AzBigExpFloat.two else .one
    if x.isNegative then -y else y

/-- A small number `a' + b' i` for which `a'`, `b'`, `a' − b'` and `a' + b'` have the same signs as for the product `a + bi` of a list of finite floats. -/
def signModel (l : List AzComplexBigExpFloat) : AzComplexBigExpFloat :=
  let z := sparseProd (some 8) l
  let l' := ⟨.one, .one⟩ :: l
  let z' := sparseProd (some 8) l'
  let part := fun sn l z => (finProductPart sn l z 2 .Nearest).1
  let a := part false l z
  let b := part true l z
  let d := part false l' z'  -- `a − b`
  let s := part true l' z'  -- `a + b`
  ⟨signModelPart a (!d.isZero && !s.isZero && d.isNegative == s.isNegative), signModelPart b (!d.isZero && !s.isZero && d.isNegative != s.isNegative)⟩

/-- Multiply from left to right. -/
def mulLeft (z : AzComplexBigExpFloat) (l : List AzComplexBigExpFloat) : AzComplexBigExpFloat :=
  l.foldl (fun z w => (mulPrecRound z w 2 2 .Nearest .Nearest).1) z

/-- **The product** of a list, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)` (`NaN` for a zero precision). -/
def productPrecRound (xs : List AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else if xs.all (·.isFinite) then
    let z := sparseProd (some 8) xs
    pair (finProductPart false xs z pRe mRe) (finProductPart true xs z pIm mIm)
  else match xs.takeWhile (·.isFinite) with
    | z :: m => (mulLeft (signModel (z :: m)) (xs.dropWhile (·.isFinite)), .eq, .eq)
    | [] => match xs with
      | [] => (one, .eq, .eq)  -- not reached: all factors are finite
      | [x] => pair (AzBigExpFloat.setPrecRound x.re pRe mRe) (AzBigExpFloat.setPrecRound x.im pIm mIm)
      | x :: l => (mulLeft x l, .eq, .eq)

end Azurite.AzComplexBigExpFloat
