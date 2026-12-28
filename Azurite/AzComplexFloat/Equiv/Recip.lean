/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Recip
public import Azurite.AzComplexFloat.Equiv.Root
public import Azurite.AzComplexBigExpFloat.Equiv.Recip

@[expose] public section

/-!
# Correctness of the reciprocal and the reciprocal square root on `AzComplexFloat`

`recipPrecRound_eq`: for all `z` except zeros the parts are the fitted correct roundings of `1/z`, and exact zeros have the signs of `a` and `−b` for `z = a + bi`.
`rsqrtPrecRound_eq` and `rsqrtPrecRound_eq_of_negZero`: for a finite `z ≠ 0` those of `1/√z`, on the side of the cut that the sign of a zero imaginary part gives.
-/

namespace Azurite.AzComplexFloat

open AzComplexBigExpFloat

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

/-- **`1/z`** for all `z` that are not zeros. -/
theorem recipPrecRound_eq {z : AzComplexFloat} (h : z.isZero = false) : recipPrecRound z pRe pIm mRe mIm
    = fitC (liftC (fun v => CSpec.div (CVal.ofComplex 1) v) z.toBig pRe pIm mRe mIm) pRe pIm mRe mIm z.re.signBit (!z.im.signBit) := by
  rw [recipPrecRound, h, ← recipPrecRound_eq_liftC]
  rfl

/-- **`1/z` is correctly rounded** for a finite `z ≠ 0`. -/
theorem recipPrecRound_eq_roundC {z : AzComplexFloat} (h : z.isZero = false) (hz : z.toBig.isFinite = true) (h0 : toComplex z.toBig ≠ 0) :
    recipPrecRound z pRe pIm mRe mIm
      = fitC (roundC pRe pIm mRe mIm (toComplex z.toBig)⁻¹) pRe pIm mRe mIm z.re.signBit (!z.im.signBit) := by
  rw [recipPrecRound, h, AzComplexBigExpFloat.recipPrecRound_eq_roundC _ _ _ _ hz h0]
  rfl

/-- **`1/√z` is correctly rounded** for a finite `z ≠ 0`. -/
theorem rsqrtPrecRound_eq {z : AzComplexFloat} (hz : z.isFinite = true) (h0 : toComplex z.toBig ≠ 0) (hs : z.im.negZero = false) :
    ∃ s t : Bool, rsqrtPrecRound z pRe pIm mRe mIm
      = fitC (roundC pRe pIm mRe mIm (toComplex z.toBig ^ ((2 : ℕ) : ℂ)⁻¹)⁻¹) pRe pIm mRe mIm s t := by
  have h := rootPrecRound_eq pRe pIm mRe mIm hz h0 ofInt_neg_two_ne_zero hs
  rwa [AzInt.toInt_ofInt, cpow_neg_half] at h

/-- **`1/√z` is correctly rounded** for a finite `z ≠ 0`, on the lower side of the branch cut. -/
theorem rsqrtPrecRound_eq_of_negZero {z : AzComplexFloat} (hz : z.isFinite = true) (h0 : toComplex z.toBig ≠ 0) (hs : z.im.negZero = true) :
    ∃ s t : Bool, rsqrtPrecRound z pRe pIm mRe mIm
      = fitC (roundC pRe pIm mRe mIm ((starRingEnd ℂ) (toComplex z.toBig ^ ((2 : ℕ) : ℂ)⁻¹)⁻¹)) pRe pIm mRe mIm s t := by
  have h := rootPrecRound_eq_of_negZero pRe pIm mRe mIm hz h0 ofInt_neg_two_ne_zero hs
  rwa [AzInt.toInt_ofInt, cpow_neg_half] at h

/-- **`1/√w` is correctly rounded** for a Gaussian rational `w ≠ 0`. -/
theorem rsqrtGaussianRatPrecRound_eq {w : AzGaussianRat} (h0 : w ≠ 0) : rsqrtGaussianRatPrecRound w pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm (w.toComplex ^ ((2 : ℕ) : ℂ)⁻¹)⁻¹) pRe pIm mRe mIm true true := by
  rw [rsqrtGaussianRatPrecRound, rootGaussianRatPrecRound_eq pRe pIm mRe mIm h0 ofInt_neg_two_ne_zero, AzInt.toInt_ofInt, cpow_neg_half]

end Azurite.AzComplexFloat
