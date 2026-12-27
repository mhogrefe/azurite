/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.InvHyp
public import Azurite.AzComplexFloat.Equiv.InvTrig
public import Azurite.AzComplexBigExpFloat.Equiv.InvHyp

@[expose] public section

/-!
# Correctness of `asinh z`, `acosh z` and `atanh z` on `AzComplexFloat`

`asinhPrecRound_eq`, `acoshPrecRound_eq`, `atanhPrecRound_eq`: for all `z` the results are the fitted correct roundings of the
specifications `CSpec.asinh`, `CSpec.acosh` and `CSpec.atanh` of `AzComplexBigExpFloat/Equiv/InvHyp.lean`, where a zero with a minus sign
negates one part, the real one for `a = −0` in `asinh` and the imaginary one for `b = −0` in the others: the values on the other side of
the branch cuts, since `asinh (−conj z) = −conj (asinh z)`, `acosh (conj z) = conj (acosh z)` and `atanh (conj z) = conj (atanh z)`.

`…_eq_roundC`: for a finite `z` these are `carcsinh z`, `carccosh z` and `carctanh z`, with these signs.
`…GaussianRatPrecRound_eq`: the same for a Gaussian rational.  The signs of exact zeros are definitions.
-/

namespace Azurite.AzComplexFloat

open AzBigExpFloat AzComplexBigExpFloat

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode) (z : AzComplexFloat)

/-- **`asinh z`** is the fitted correct rounding of `CSpec.asinh`, for all `z`, on the side of a cut that the sign of a zero gives. -/
theorem asinhPrecRound_eq : asinhPrecRound z pRe pIm mRe mIm
    = fitC (roundCVal pRe pIm mRe mIm (negIf z.re.isNegZero (CSpec.asinh z.toCVal).1, (CSpec.asinh z.toCVal).2)) pRe pIm mRe mIm
      z.re.signBit z.im.signBit := by
  unfold asinhPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), asinReRound_eq, asinImFit_eq, Bool.false_bne, Bool.false_bne]
  rfl

/-- **`acosh z`** is the fitted correct rounding of `CSpec.acosh`, for all `z`, on the side of a cut that the sign of a zero gives. -/
theorem acoshPrecRound_eq : acoshPrecRound z pRe pIm mRe mIm
    = fitC (roundCVal pRe pIm mRe mIm ((CSpec.acosh z.toCVal).1, negIf z.im.isNegZero (CSpec.acosh z.toCVal).2)) pRe pIm mRe mIm
      true z.im.signBit := by
  unfold acoshPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), asinImRound_eq, toVal_abs,
    signedBy_eq_negIf pIm mIm (fun m => acoshImRound_eq z.re.big z.im.big pIm m)]
  rfl

/-- **`atanh z`** is the fitted correct rounding of `CSpec.atanh`, for all `z`, on the side of a cut that the sign of a zero gives. -/
theorem atanhPrecRound_eq : atanhPrecRound z pRe pIm mRe mIm
    = fitC (roundCVal pRe pIm mRe mIm ((CSpec.atanh z.toCVal).1, negIf z.im.isNegZero (CSpec.atanh z.toCVal).2)) pRe pIm mRe mIm
      z.re.signBit z.im.signBit := by
  unfold atanhPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), atanReFit_eq, atanImRound_eq]
  rfl

variable {z}

/-- **`asinh z` is correctly rounded** for a finite `z`; `a = −0` belongs to the left side of the cuts. -/
theorem asinhPrecRound_eq_roundC (hz : z.toBig.isFinite = true) : asinhPrecRound z pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm (if z.re.isNegZero then -(starRingEnd ℂ) (carcsinh (toComplex z.toBig)) else carcsinh (toComplex z.toBig))) pRe pIm mRe mIm
      z.re.signBit z.im.signBit := by
  rw [asinhPrecRound_eq, show z.toCVal = CVal.ofComplex (toComplex z.toBig) from toCVal_of_isFinite hz, asinh_ofComplex]
  unfold CVal.ofComplex
  rw [negIf_coe]
  cases z.re.isNegZero
  · rfl
  · simp only [↓reduceIte]
    rw [roundC_eq, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, neg_neg]
    rfl

/-- **`acosh z` is correctly rounded** for a finite `z`; `b = −0` belongs to the lower side of the cuts. -/
theorem acoshPrecRound_eq_roundC (hz : z.toBig.isFinite = true) : acoshPrecRound z pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm (if z.im.isNegZero then (starRingEnd ℂ) (carccosh (toComplex z.toBig)) else carccosh (toComplex z.toBig))) pRe pIm mRe mIm
      true z.im.signBit := by
  rw [acoshPrecRound_eq, show z.toCVal = CVal.ofComplex (toComplex z.toBig) from toCVal_of_isFinite hz, acosh_ofComplex]
  unfold CVal.ofComplex
  rw [negIf_coe]
  cases z.im.isNegZero <;> rfl

/-- **`atanh z` is correctly rounded** for a finite `z` `≠ ±1`; `b = −0` belongs to the lower side of the cuts. -/
theorem atanhPrecRound_eq_roundC (hz : z.toBig.isFinite = true) (h1 : toComplex z.toBig ≠ 1)
    (h2 : toComplex z.toBig ≠ -1) : atanhPrecRound z pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm (if z.im.isNegZero then (starRingEnd ℂ) (carctanh (toComplex z.toBig)) else carctanh (toComplex z.toBig))) pRe pIm mRe mIm
      z.re.signBit z.im.signBit := by
  rw [atanhPrecRound_eq, show z.toCVal = CVal.ofComplex (toComplex z.toBig) from toCVal_of_isFinite hz, atanh_ofComplex h1 h2]
  unfold CVal.ofComplex
  rw [negIf_coe]
  cases z.im.isNegZero <;> rfl

variable (w : AzGaussianRat)

/-- **`asinh w`** is the fitted correct rounding, for a Gaussian rational `w`. -/
theorem asinhGaussianRatPrecRound_eq : asinhGaussianRatPrecRound w pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm (carcsinh w.toComplex)) pRe pIm mRe mIm true true := by
  rw [asinhGaussianRatPrecRound, AzComplexBigExpFloat.asinhGaussianRatPrecRound_eq_roundC]

/-- **`acosh w`** is the fitted correct rounding, for a Gaussian rational `w`. -/
theorem acoshGaussianRatPrecRound_eq : acoshGaussianRatPrecRound w pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm (carccosh w.toComplex)) pRe pIm mRe mIm true true := by
  rw [acoshGaussianRatPrecRound, AzComplexBigExpFloat.acoshGaussianRatPrecRound_eq_roundC]

/-- **`atanh w`** is the fitted correct rounding, for a Gaussian rational `w ≠ ±1`. -/
theorem atanhGaussianRatPrecRound_eq (h1 : w.toComplex ≠ 1) (h2 : w.toComplex ≠ -1) :
    atanhGaussianRatPrecRound w pRe pIm mRe mIm
      = fitC (roundC pRe pIm mRe mIm (carctanh w.toComplex)) pRe pIm mRe mIm true true := by
  rw [atanhGaussianRatPrecRound, AzComplexBigExpFloat.atanhGaussianRatPrecRound_eq_roundC _ _ _ _ w h1 h2]

end Azurite.AzComplexFloat
