/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Ln
public import Azurite.AzComplexFloat.Equiv.Arith
public import Azurite.AzFloat.Equiv.FitFar
public import Azurite.AzFloat.Equiv.Trig
public import Azurite.AzComplexBigExpFloat.Equiv.Ln

@[expose] public section

/-!
# Correctness of `ln z` and `ln(1 + z)` on `AzComplexFloat`

The real parts are the fitted correct roundings of the specification, for **all** `z`
(`lnPrecRound_eq`, `lnP1PrecRound_eq`).  The imaginary part of `ln z` is the real function `atan2` with its
signed zeros, whose correctness is in `AzFloat/Equiv/Trig.lean`; that of `ln(1 + z)` is the fitted correct
rounding of the argument of `1 + z`, `atan2` at the sign of `1 + a` for a zero imaginary part, and that of
`ln z` for a real part that is not finite.
-/

namespace Azurite.AzComplexFloat

open AzBigExpFloat

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode) (z : AzComplexFloat)

/-- **`ln z`.** -/
theorem lnPrecRound_eq : lnPrecRound z pRe pIm mRe mIm
    = pair (AzFloat.fitRange (roundVal pRe mRe (AzComplexBigExpFloat.CSpec.lnAbs false z.toCVal))
        pRe mRe true)
      (AzFloat.atan2PrecRound z.im z.re pIm mIm) := by
  unfold lnPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), AzComplexBigExpFloat.lnAbsPrecRound_eq]
  rfl

/-- **`ln(1 + z)`** for a finite real part and an imaginary part that is not a zero. -/
theorem lnP1PrecRound_eq (h1 : z.re.isFinite = true) (h2 : z.im.isZero = false) :
    lnP1PrecRound z pRe pIm mRe mIm
      = fitC (AzComplexBigExpFloat.liftC AzComplexBigExpFloat.CSpec.lnP1 z.toBig pRe pIm mRe mIm)
        pRe pIm mRe mIm (!z.isZero || z.re.signBit) z.im.signBit := by
  unfold lnP1PrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), h1, h2, Bool.not_true,
    ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true,
    AzComplexBigExpFloat.lnAbsPrecRound_eq, AzComplexBigExpFloat.argOnePlusPrecRound_eq]
  rfl

/-- **`ln(1 + z)`** for a finite real part and a zero imaginary part: `ln |1 + a|`, and `±0` or `±π`. -/
theorem lnP1PrecRound_of_isZero (h1 : z.re.isFinite = true) (h2 : z.im.isZero = true) :
    lnP1PrecRound z pRe pIm mRe mIm
      = pair (AzFloat.fitRange (roundVal pRe mRe (AzComplexBigExpFloat.CSpec.lnAbs true z.toCVal))
        pRe mRe (!z.isZero || z.re.signBit))
        (AzFloat.atan2PrecRound z.im (signOnePlus z.re) pIm mIm) := by
  unfold lnP1PrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), h1, h2, Bool.not_true,
    ite_eq_right Bool.false_ne_true, ite_eq_left rfl, AzComplexBigExpFloat.lnAbsPrecRound_eq]
  rfl

/-- **`ln(1 + z)`** for an infinite or `NaN` real part: the imaginary part is that of `ln z`. -/
theorem lnP1PrecRound_of_not_isFinite (h1 : z.re.isFinite = false) :
    lnP1PrecRound z pRe pIm mRe mIm
      = pair (AzFloat.fitRange (roundVal pRe mRe (AzComplexBigExpFloat.CSpec.lnAbs true z.toCVal))
        pRe mRe (!z.isZero || z.re.signBit)) (AzFloat.atan2PrecRound z.im z.re pIm mIm) := by
  unfold lnP1PrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), h1, Bool.not_false, ite_eq_left rfl,
    AzComplexBigExpFloat.lnAbsPrecRound_eq]
  rfl

variable (w : AzGaussianRat)

/-- **`ln w`** for a Gaussian rational `w ≠ 0`. -/
theorem lnGaussianRatPrecRound_eq (hw : w ≠ 0) : lnGaussianRatPrecRound w pRe pIm mRe mIm
    = fitC (AzComplexBigExpFloat.roundC pRe pIm mRe mIm (Complex.log w.toComplex)) pRe pIm mRe mIm
      true true := by
  rw [lnGaussianRatPrecRound, AzComplexBigExpFloat.lnGaussianRatPrecRound_eq_roundC _ _ _ _ _ hw]

/-- **`ln(1 + w)`** for a Gaussian rational `w ≠ −1`. -/
theorem lnP1GaussianRatPrecRound_eq (hw : 1 + w ≠ 0) : lnP1GaussianRatPrecRound w pRe pIm mRe mIm
    = fitC (AzComplexBigExpFloat.roundC pRe pIm mRe mIm (Complex.log (1 + w.toComplex))) pRe pIm mRe mIm
      true true := by
  rw [lnP1GaussianRatPrecRound, AzComplexBigExpFloat.lnP1GaussianRatPrecRound_eq_roundC _ _ _ _ _ hw]

end Azurite.AzComplexFloat
