/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Arith
public import Azurite.AzBigExpFloat.SqrtParts
public import Azurite.AzBigExpFloat.SqrtRat
public import Azurite.AzBigExpFloat.Atan2
public import Azurite.AzGaussianRat.Parts
public import Azurite.AzGaussianRat.Unary

@[expose] public section

/-!
# The square root

`sqrtPrecRound z` is the principal square root, with a nonnegative real part, each part rounded once.  For
`z = a + ib` with `b ≠ 0` let `u = √((|z| + |a|)/2)` and `v = √((|z| − |a|)/2)`; the root is `u ± iv` for
`a ≥ 0` and `v ± iu` for `a < 0`, with the sign of `b` (`sqrtPartPrecRound`, which has no Ziv loop: a part
can be equal to a number with few bits, as in `√(−3 + 4i) = 1 + 2i`, or extremely close to one).  The branch
cut, the negative axis, goes with the upper side.

`sqrtGaussianRatPrecRound w` is the same for a Gaussian rational `(n₁ + n₂i)/d`, as
`√(d n₁ + d n₂ i) / d`.

Special values (Malachite's, those of `csqrt` in Annex G of the C99 standard without the signs of zeros):
`√(a ± ∞i) = ∞ ± ∞i` even if `a` is `NaN`; `√(∞ + bi) = ∞` and `√(−∞ + bi) = ±∞i` for a finite `b`;
`√(∞ + NaN i) = ∞ + NaN i` and `√(−∞ + NaN i) = NaN + ∞i`; `NaN` in both parts for any other `z` with a `NaN`
part.
-/

namespace Azurite.AzComplexBigExpFloat

/-- `√(a + ib) / d` for finite `a` and `b ≠ 0`, and a positive `d`. -/
def sqrtDivPrecRound (a b d : AzBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  pair (AzBigExpFloat.sqrtPartPrecRound (!a.isNegative) a b d pRe mRe)
    (AzBigExpFloat.signedRound (!b.isNegative)
      (AzBigExpFloat.sqrtPartPrecRound a.isNegative a b d) pIm mIm)

/-- `√z`, the real part rounded to `(pRe, mRe)`, the imaginary part to `(pIm, mIm)`
(`NaN` for a zero precision). -/
def sqrtPrecRound (z : AzComplexBigExpFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else if z.im.isInfinite then (⟨.infinity true, z.im⟩, .eq, .eq)
  else if z.re = .infinity true then
    (⟨.infinity true, if z.im.isNaN then .nan else .zero⟩, .eq, .eq)
  else if z.re = .infinity false then
    (if z.im.isNaN then ⟨.nan, .infinity true⟩ else ⟨.zero, .infinity (!z.im.isNegative)⟩, .eq, .eq)
  else if !z.isFinite then (nan, .eq, .eq)
  else if z.im = .zero then
    if z.re.isNegative then pair (.zero, .eq) (AzBigExpFloat.sqrtPrecRound (-z.re) pIm mIm)
    else pair (AzBigExpFloat.sqrtPrecRound z.re pRe mRe) (.zero, .eq)
  else sqrtDivPrecRound z.re z.im .one pRe pIm mRe mIm

/-- `√w` for a Gaussian rational `w`, the parts rounded independently (`NaN` for a zero precision). -/
def sqrtGaussianRatPrecRound (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if pRe = 0 ∨ pIm = 0 then (nan, .eq, .eq)
  else if w.num.im.abs = 0 then
    if w.re.sign then pair (AzBigExpFloat.sqrtRatPrecRound w.re pRe mRe) (.zero, .eq)
    else pair (.zero, .eq) (AzBigExpFloat.sqrtRatPrecRound (-w.re) pIm mIm)
  else
    let d := w.den.toAzInt
    sqrtDivPrecRound (AzBigExpFloat.ofAzInt (w.num.re * d)) (AzBigExpFloat.ofAzInt (w.num.im * d))
      (AzBigExpFloat.ofAzNat w.den) pRe pIm mRe mIm

end Azurite.AzComplexBigExpFloat
