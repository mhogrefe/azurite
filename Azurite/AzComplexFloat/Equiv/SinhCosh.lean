/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.SinhCosh
public import Azurite.AzComplexFloat.Equiv.SinCos
public import Azurite.AzComplexBigExpFloat.Equiv.SinhCosh

@[expose] public section

/-!
# Correctness of `sinh z` and `cosh z` on `AzComplexFloat`

`sinhPrecRound_eq`, `coshPrecRound_eq`: for **all** `z` the results are the fitted correct roundings of the specifications
`CSpec.sinh` and `CSpec.cosh` of `AzComplexBigExpFloat/Equiv/SinhCosh.lean`; for a finite `z` these are `Complex.sinh z` and
`Complex.cosh z` (`sinhPrecRound_eq_roundC`, `coshPrecRound_eq_roundC`).  The signs of exact zeros are `partZeroSign`, which
is a definition.
-/

namespace Azurite.AzComplexFloat

open AzBigExpFloat AzComplexBigExpFloat

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode) (z : AzComplexFloat)

/-- **`sinh z`** is the fitted correct rounding of `CSpec.sinh`, for all `z`. -/
theorem sinhPrecRound_eq : sinhPrecRound z pRe pIm mRe mIm
    = fitC (liftC CSpec.sinh z.toBig pRe pIm mRe mIm) pRe pIm mRe mIm (partZeroSign false true false z.im z.re)
      (partZeroSign true false false z.im z.re) := by
  unfold sinhPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), sinCosPartFit_eq, sinCosPartFit_eq]
  rfl

/-- **`sinh z` is correctly rounded** for a finite `z`. -/
theorem sinhPrecRound_eq_roundC (hz : z.toBig.isFinite = true) : sinhPrecRound z pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm (Complex.sinh (toComplex z.toBig))) pRe pIm mRe mIm
      (partZeroSign false true false z.im z.re) (partZeroSign true false false z.im z.re) := by
  rw [sinhPrecRound_eq, ← AzComplexBigExpFloat.sinhPrecRound_eq_liftC,
    AzComplexBigExpFloat.sinhPrecRound_eq_roundC pRe pIm mRe mIm hz]

/-- **`cosh z`** is the fitted correct rounding of `CSpec.cosh`, for all `z`. -/
theorem coshPrecRound_eq : coshPrecRound z pRe pIm mRe mIm
    = fitC (liftC CSpec.cosh z.toBig pRe pIm mRe mIm) pRe pIm mRe mIm (partZeroSign false false false z.im z.re)
      (partZeroSign true true false z.im z.re) := by
  unfold coshPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), sinCosPartFit_eq, sinCosPartFit_eq]
  rfl

/-- **`cosh z` is correctly rounded** for a finite `z`. -/
theorem coshPrecRound_eq_roundC (hz : z.toBig.isFinite = true) : coshPrecRound z pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm (Complex.cosh (toComplex z.toBig))) pRe pIm mRe mIm
      (partZeroSign false false false z.im z.re) (partZeroSign true true false z.im z.re) := by
  rw [coshPrecRound_eq, ← AzComplexBigExpFloat.coshPrecRound_eq_liftC,
    AzComplexBigExpFloat.coshPrecRound_eq_roundC pRe pIm mRe mIm hz]

omit [NeZero pRe] [NeZero pIm] in
/-- **`sinhCoshPrecRound`** gives the values of the two functions. -/
theorem sinhCoshPrecRound_eq : sinhCoshPrecRound z pRe pIm mRe mIm
    = (sinhPrecRound z pRe pIm mRe mIm, coshPrecRound z pRe pIm mRe mIm) := rfl

end

end Azurite.AzComplexFloat
