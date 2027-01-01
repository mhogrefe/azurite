/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Sqrt
public import Azurite.AzComplexFloat.Equiv.Arith
public import Azurite.AzComplexBigExpFloat.Equiv.Sqrt

@[expose] public section

/-!
# Correctness of the square root on `AzComplexFloat`

`sqrtPrecRound_eq`: for **every** `z` whose imaginary part is not `−0`, the result is the fitted correct
rounding of `CSpec.sqrt`.  `sqrtPrecRound_of_negZero`: for the imaginary part `−0` it is the conjugate of the
root of the conjugate, with the rounding mode of the imaginary part reflected.
-/

namespace Azurite.AzComplexFloat

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode) (z : AzComplexFloat)

theorem sqrtCore_eq : sqrtCore z pRe pIm mRe mIm
    = fitC (AzComplexBigExpFloat.liftC AzComplexBigExpFloat.CSpec.sqrt z.toBig pRe pIm mRe mIm)
      pRe pIm mRe mIm true z.im.signBit := by
  rw [sqrtCore, AzComplexBigExpFloat.sqrtPrecRound_eq_liftC]

/-- **`√z`** for an imaginary part that is not `−0`. -/
theorem sqrtPrecRound_eq (hz : z.im.negZero = false) : sqrtPrecRound z pRe pIm mRe mIm
    = fitC (AzComplexBigExpFloat.liftC AzComplexBigExpFloat.CSpec.sqrt z.toBig pRe pIm mRe mIm)
      pRe pIm mRe mIm true z.im.signBit := by
  rw [sqrtPrecRound, hz, ite_eq_right Bool.false_ne_true, sqrtCore_eq]

omit [NeZero pRe] [NeZero pIm] in
/-- **`√z`** for the imaginary part `−0`: `conj (√(conj z))`. -/
theorem sqrtPrecRound_of_negZero (hz : z.im.negZero = true) : sqrtPrecRound z pRe pIm mRe mIm
    = ((sqrtPrecRound z.conj pRe pIm mRe (-mIm)).1.conj, (sqrtPrecRound z.conj pRe pIm mRe (-mIm)).2.1,
      (sqrtPrecRound z.conj pRe pIm mRe (-mIm)).2.2.swap) := by
  have h0 : z.im.big = .zero := z.im.negZero_zero hz
  have hc : z.conj.im.negZero = false := by
    show (AzFloat.neg z.im).negZero = false
    unfold AzFloat.neg
    rw [ite_eq_left (show z.im.big.isZero = true by rw [h0]; rfl), hz]
    rfl
  rw [sqrtPrecRound, hz, ite_eq_left rfl, sqrtPrecRound, hc, ite_eq_right Bool.false_ne_true]

/-- **`√w`** for a Gaussian rational `w`. -/
theorem sqrtGaussianRatPrecRound_eq (w : AzGaussianRat) : sqrtGaussianRatPrecRound w pRe pIm mRe mIm
    = fitC (AzComplexBigExpFloat.roundC pRe pIm mRe mIm (w.toComplex ^ ((2 : ℕ) : ℂ)⁻¹)) pRe pIm mRe mIm
      true true := by
  rw [sqrtGaussianRatPrecRound, AzComplexBigExpFloat.sqrtGaussianRatPrecRound_eq_roundC]

end Azurite.AzComplexFloat
