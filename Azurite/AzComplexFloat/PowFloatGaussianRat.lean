/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/
module

public import Azurite.AzComplexFloat.Pow
public import Azurite.AzComplexBigExpFloat.PowFloatGaussianRat

@[expose] public section

/-!
# `z ^ w` for a Gaussian rational `w`, on `AzComplexFloat`

The parts are those of `AzComplexBigExpFloat/PowFloatGaussianRat.lean`, fitted into the exponent range.  As in `Pow.lean`, the
argument of `z` is that of `atan2` with signed zeros, the rule also holds for `z = 0` (`(+0 + 0i)^(−1/3) = ∞`), and for an
imaginary part `−0` of `z` the power is the conjugate of the power of the conjugates.

**Signs of zeros**, as in `Pow.lean`: the parts of `w` are exact and contribute nothing, so the change of the angle
`φ = uθ + vL` is `dφ = u dθ`.
-/

namespace Azurite.AzComplexFloat

open AzComplexBigExpFloat (numFloat floatRatDirPart)

/-- The sign of a rational number. -/
def ratSign (q : AzRat) : Int := signOf (AzBigExpFloat.ofAzInt q.numInt)

/-- The sign of `dφ = u dθ`. -/
def ratExpAngleChange (z : PowOperand) (w : AzGaussianRat) : Int := commonSign [ratSign w.re * z.argChange]

/-- `z ^ w` with unbounded exponents.  For an imaginary part `−0` of `z` this is the conjugate of the power of the
conjugates. -/
def powGaussianRatBig (z : PowOperand) (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) :
    AzComplexBigExpFloat.Rounded :=
  if z.negIm then
    conjRounded (AzComplexBigExpFloat.powGaussianRatRulePrecRound z.negRe z.val w.conj pRe pIm mRe (-mIm))
  else AzComplexBigExpFloat.powGaussianRatRulePrecRound z.negRe z.val w pRe pIm mRe mIm

/-- The signs of the cosine and sine of `φ`, given the parts `r` of the power; `NaN` if `φ` is not finite. -/
def powGaussianRatDirection (z : PowOperand) (w : AzGaussianRat) (r : AzComplexBigExpFloat) : AzComplexBigExpFloat :=
  if z.val.isFinite && !z.val.isZero then r
  else
    let v := if z.negIm then w.conj else w
    if (AzComplexBigExpFloat.powKinds z.negRe z.val (numFloat v)).2 = .fin then
      let d : AzComplexBigExpFloat := ⟨floatRatDirPart z.negRe false z.val v, floatRatDirPart z.negRe true z.val v⟩
      if z.negIm then d.conj else d
    else AzComplexBigExpFloat.nan

/-- The signs of the zero parts of the power whose parts are `r`. -/
def powGaussianRatZeroSigns (z : PowOperand) (w : AzGaussianRat) (r : AzComplexBigExpFloat) : Bool × Bool :=
  if r.re.isZero || r.im.isZero then directionSigns (powGaussianRatDirection z w r) (ratExpAngleChange z w)
  else (true, true)

/-- `z ^ w` for a Gaussian rational `w`, each part rounded once (`NaN` for a zero precision). -/
def powGaussianRatPrecRound (z : AzComplexFloat) (w : AzGaussianRat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  let r := powGaussianRatBig (.ofFloat z) w pRe pIm mRe mIm
  let s := powGaussianRatZeroSigns (.ofFloat z) w r.1
  fitC r pRe pIm mRe mIm s.1 s.2

end Azurite.AzComplexFloat
