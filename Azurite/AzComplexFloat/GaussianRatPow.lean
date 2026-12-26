/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Pow
public import Azurite.AzComplexBigExpFloat.GaussianRatPow

@[expose] public section

/-!
# `z ^ w` for a Gaussian rational `z`, on `AzComplexFloat`

The parts are those of `AzComplexBigExpFloat/GaussianRatPow.lean`, fitted into the exponent range.  The argument of a negative
rational is `π`.

**Signs of zeros**, as in `Pow.lean`: a zero part of `z` is exactly `0` and contributes nothing, so the change of the angle
`φ = uθ + vL` is `dφ = θ du + L dv`, with a term for each zero among `u` and `v`.  For example `(−2)^(2 + 0i) = 4 + 0i` and
`(−2)^(2 − 0i) = 4 − 0i`.  The base `0` counts as the Gaussian integer `0`.
-/

namespace Azurite.AzComplexFloat

open AzComplexBigExpFloat (Cls SumCls ratLnCls ratArgCls ratPowKinds finiteOrZero finiteOrZero_isFinite)

/-- The sign of a kind. -/
def clsSign : Cls → Int
  | .fin s => if s then 1 else -1
  | .inf s => if s then 1 else -1
  | _ => 0

/-- The sign of `dφ = θ du + L dv`. -/
def ratAngleChange (z : AzGaussianRat) (w : PowOperand) : Int :=
  commonSign [if w.val.re.isZero then clsSign (ratArgCls z) * w.re else 0,
    if w.val.im.isZero then clsSign (ratLnCls z) * w.im else 0]

/-- The signs of the cosine and sine of `φ`, given the parts `r` of the power; `NaN` if `φ` is not finite. -/
def ratPowDirection (z : AzGaussianRat) (h0 : z.toComplex ≠ 0) (w r : AzComplexBigExpFloat) : AzComplexBigExpFloat :=
  if w.isFinite then r
  else if (ratPowKinds z w).2 = .fin then
    ⟨(ratPowFloatPart false z h0 (finiteOrZero w.re) (finiteOrZero w.im) (finiteOrZero_isFinite _)
        (finiteOrZero_isFinite _) 2 .Nearest).1,
      (ratPowFloatPart true z h0 (finiteOrZero w.re) (finiteOrZero w.im) (finiteOrZero_isFinite _)
        (finiteOrZero_isFinite _) 2 .Nearest).1⟩
  else AzComplexBigExpFloat.nan

/-- The signs of the zero parts of the power whose parts are `r`. -/
def ratPowZeroSigns (z : AzGaussianRat) (h0 : z.toComplex ≠ 0) (w : AzComplexFloat) (r : AzComplexBigExpFloat) :
    Bool × Bool :=
  if r.re.isZero || r.im.isZero then
    directionSigns (ratPowDirection z h0 w.toBig r) (ratAngleChange z (.ofFloat w))
  else (true, true)

/-- `z ^ w` for a Gaussian rational `z`, each part rounded once (`NaN` for a zero precision). -/
def gaussianRatPowPrecRound (z : AzGaussianRat) (w : AzComplexFloat) (pRe pIm : Nat) (mRe mIm : RoundingMode) : Rounded :=
  if h0 : z = 0 then gaussianIntPowPrecRound 0 w pRe pIm mRe mIm
  else
    have h0' : z.toComplex ≠ 0 := (AzComplexBigExpFloat.toComplex_eq_zero_iff z).not.mpr h0
    let r := AzComplexBigExpFloat.gaussianRatPowPrecRound z w.toBig pRe pIm mRe mIm
    let s := ratPowZeroSigns z h0' w r.1
    fitC r pRe pIm mRe mIm s.1 s.2

end Azurite.AzComplexFloat
