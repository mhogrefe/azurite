/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.GaussianRatPow
public import Azurite.AzComplexFloat.Equiv.Pow
public import Azurite.AzComplexBigExpFloat.Equiv.GaussianRatPow

@[expose] public section

/-!
# Correctness of `z ^ w` for a Gaussian rational `z`, on `AzComplexFloat`

`gaussianRatPowPrecRound_eq`: for a Gaussian rational `z ≠ 0` and **all** `w` the parts are the fitted correct roundings of the
rule `CSpec.pow` at the exact value of `z`; for a finite `w` this is the power of `ℂ` (`gaussianRatPowPrecRound_eq_roundC`).
The signs of zero parts are `ratPowZeroSigns`, which is a definition.  A power of `0` is that of the Gaussian integer `0`.
-/

namespace Azurite.AzComplexFloat


variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

/-- **`z ^ w`** for a Gaussian rational `z ≠ 0` and all `w`: the rule, rounded and fitted. -/
theorem gaussianRatPowPrecRound_eq {z : AzGaussianRat} (h0 : z ≠ 0) (w : AzComplexFloat) :
    ∃ s t : Bool, gaussianRatPowPrecRound z w pRe pIm mRe mIm
      = fitC (AzComplexBigExpFloat.roundCVal pRe pIm mRe mIm (AzComplexBigExpFloat.CSpec.pow
        (AzComplexBigExpFloat.CVal.ofComplex z.toComplex) (AzComplexBigExpFloat.toCVal w.toBig))) pRe pIm mRe mIm s t := by
  have h0' : z.toComplex ≠ 0 := (AzComplexBigExpFloat.toComplex_eq_zero_iff z).not.mpr h0
  refine ⟨(ratPowZeroSigns z h0' w (AzComplexBigExpFloat.gaussianRatPowPrecRound z w.toBig pRe pIm mRe mIm).1).1,
    (ratPowZeroSigns z h0' w (AzComplexBigExpFloat.gaussianRatPowPrecRound z w.toBig pRe pIm mRe mIm).1).2, ?_⟩
  unfold gaussianRatPowPrecRound
  rw [dite_eq_right h0, ← AzComplexBigExpFloat.gaussianRatPowPrecRound_eq]

/-- **`z ^ w` is correctly rounded** for a Gaussian rational `z ≠ 0` and a finite `w`. -/
theorem gaussianRatPowPrecRound_eq_roundC {z : AzGaussianRat} (h0 : z ≠ 0) {w : AzComplexFloat}
    (hw : w.toBig.isFinite = true) : ∃ s t : Bool, gaussianRatPowPrecRound z w pRe pIm mRe mIm
      = fitC (AzComplexBigExpFloat.roundC pRe pIm mRe mIm (z.toComplex ^ AzComplexBigExpFloat.toComplex w.toBig))
        pRe pIm mRe mIm s t := by
  obtain ⟨s, t, h⟩ := gaussianRatPowPrecRound_eq pRe pIm mRe mIm h0 w
  refine ⟨s, t, ?_⟩
  rw [h, ← AzComplexBigExpFloat.gaussianRatPowPrecRound_eq,
    AzComplexBigExpFloat.gaussianRatPowPrecRound_eq_roundC pRe pIm mRe mIm h0 hw]

omit [NeZero pRe] [NeZero pIm] in
/-- A power of `0` is that of the Gaussian integer `0`. -/
theorem gaussianRatPowPrecRound_zero (w : AzComplexFloat) :
    gaussianRatPowPrecRound 0 w pRe pIm mRe mIm = gaussianIntPowPrecRound 0 w pRe pIm mRe mIm := by
  unfold gaussianRatPowPrecRound
  rw [dite_eq_left rfl]

end Azurite.AzComplexFloat
