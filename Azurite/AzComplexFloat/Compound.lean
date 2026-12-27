/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Pow
public import Azurite.AzComplexFloat.PowGaussianRat
public import Azurite.AzComplexBigExpFloat.Compound

@[expose] public section

/-!
# The compound function `(1 + z)^n` on `AzComplexFloat`

`(1 + z)^n` for an integer `n`: the parts of `AzComplexBigExpFloat/Compound.lean`, each rounded once and fitted into the exponent range.
The special values and the signs of zeros are those of `z ^ w` (`Pow.lean`) at the base `1 + z`, whose imaginary part is that of `z`
with its sign, and whose real part is `+0` for `z = −1`.  So `(1 + z)^0 = 1` for every `z`, also for `NaN`, and
`(1 + (−1 ± 0i))^(−1) = ∞ ∓ 0i`.

`compoundGaussianRatPrecRound` is the same for a Gaussian rational; every zero part of its result is `+0`.
-/

namespace Azurite.AzComplexFloat

/-- An operand with the kinds and the signs of the parts of `1 + z`.  It is only used where the values do not matter. -/
def onePlusOperand (z : AzComplexFloat) : PowOperand :=
  ⟨⟨if z.re.big.isFinite then AzComplexBigExpFloat.signOnePlus z.re.big else z.re.big, z.im.big⟩, 1, if z.im.negZero then -1 else 1⟩

/-- `(1 + z)^n` with unbounded exponents.  For an imaginary part `−0` this is the conjugate of the power of the conjugate. -/
def compoundBig (z : AzComplexFloat) (n : AzInt) (pRe pIm : Nat) (mRe mIm : RoundingMode) : AzComplexBigExpFloat.Rounded :=
  if z.im.negZero then conjRounded (AzComplexBigExpFloat.compoundRulePrecRound z.toBig n pRe pIm mRe (-mIm))
  else AzComplexBigExpFloat.compoundRulePrecRound z.toBig n pRe pIm mRe mIm

/-- `(1 + z)^n`, each part rounded once (`NaN` for a zero precision). -/
def compoundPrecRound (z : AzComplexFloat) (n : AzInt) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  let r := compoundBig z n pRe pIm mRe mIm
  let s := powZeroSigns (onePlusOperand z) (.ofExact ⟨.ofAzInt n, .zero⟩) r.1
  fitC r pRe pIm mRe mIm s.1 s.2

/-- `(1 + z)^n` at the larger precision of the parts of `z`, to nearest. -/
def compound (z : AzComplexFloat) (n : AzInt) : AzComplexFloat :=
  (compoundPrecRound z n z.maxPrecision z.maxPrecision .Nearest .Nearest).1

/-- `(1 + w)^n` for a Gaussian rational `w`, each part rounded once. -/
def compoundGaussianRatPrecRound (w : AzGaussianRat) (n : AzInt) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  gaussianRatPowGaussianRatPrecRound (1 + w) (.ofParts n.toAzRat 0) pRe pIm mRe mIm

end Azurite.AzComplexFloat
