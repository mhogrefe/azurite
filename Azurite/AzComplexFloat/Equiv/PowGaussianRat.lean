/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.PowGaussianRat
public import Azurite.AzComplexFloat.Equiv.Pow
public import Azurite.AzComplexBigExpFloat.Equiv.PowGaussianRat

@[expose] public section

/-!
# Correctness of `z ^ w` for Gaussian rationals, on `AzComplexFloat`

`gaussianRatPowGaussianRatPrecRound_eq`: for Gaussian rationals `z ≠ 0` and `w` the result is the fitted correct rounding of
`z ^ w`, and its zero parts are `+0`.  A power of `0` is that of the Gaussian integers `0` and `±1`, `0` with the same signs,
which follows the rule of `powOperandPrecRound_eq`.
-/

namespace Azurite.AzComplexFloat

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

/-- **`z ^ w`** for Gaussian rationals `z ≠ 0` and `w` is the fitted correct rounding of the power. -/
theorem gaussianRatPowGaussianRatPrecRound_eq {z : AzGaussianRat} (h0 : z ≠ 0) (w : AzGaussianRat) :
    gaussianRatPowGaussianRatPrecRound z w pRe pIm mRe mIm
      = fitC (AzComplexBigExpFloat.roundC pRe pIm mRe mIm (z.toComplex ^ w.toComplex)) pRe pIm mRe mIm true true := by
  unfold gaussianRatPowGaussianRatPrecRound
  rw [ite_eq_right h0, AzComplexBigExpFloat.gaussianRatPowGaussianRatPrecRound_eq_roundC pRe pIm mRe mIm h0]

omit [NeZero pRe] [NeZero pIm] in
/-- A power of `0` is that of Gaussian integers. -/
theorem gaussianRatPowGaussianRatPrecRound_zero (w : AzGaussianRat) :
    gaussianRatPowGaussianRatPrecRound 0 w pRe pIm mRe mIm
      = gaussianIntPowGaussianIntPrecRound 0 (AzComplexBigExpFloat.signParts w) pRe pIm mRe mIm := by
  unfold gaussianRatPowGaussianRatPrecRound
  rw [ite_eq_left rfl]

end Azurite.AzComplexFloat
