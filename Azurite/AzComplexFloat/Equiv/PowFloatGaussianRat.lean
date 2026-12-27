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

public import Azurite.AzComplexFloat.PowFloatGaussianRat
public import Azurite.AzComplexFloat.Equiv.Pow
public import Azurite.AzComplexBigExpFloat.Equiv.PowFloatGaussianRat

@[expose] public section

/-!
# Correctness of `z ^ w` for a Gaussian rational `w`, on `AzComplexFloat`

* `powGaussianRatPrecRound_eq_rule`: if the imaginary part of `z` is not `−0`, then for **all** such `z` the parts are the fitted
  correct roundings of the rule at the exact `w`, with the argument `π` for `z = −0 + 0i`.
* `powGaussianRatPrecRound_eq`: for a finite `z ≠ 0` this is the power of `ℂ`; `powGaussianRatPrecRound_eq_of_negZero` is
  the same on the lower side of the branch cut, the conjugate of the power of the conjugates.

The signs of zero parts are `powGaussianRatZeroSigns`, which is a definition.
-/

namespace Azurite.AzComplexFloat

open AzBigExpFloat AzComplexBigExpFloat

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

theorem powGaussianRatBig_of_not_negIm {z : PowOperand} (w : AzGaussianRat) (hn : z.negIm = false) :
    powGaussianRatBig z w pRe pIm mRe mIm = roundCVal pRe pIm mRe mIm
      (CSpec.powRuleAt z.negRe (AzComplexBigExpFloat.toCVal z.val) (CVal.ofComplex w.toComplex)) := by
  unfold powGaussianRatBig
  rw [hn, ite_eq_right Bool.false_ne_true, powGaussianRatRulePrecRound_eq]

theorem powGaussianRatBig_finite {z : PowOperand} (hz : z.val.isFinite = true) (h0 : toComplex z.val ≠ 0)
    (w : AzGaussianRat) (hn : z.negIm = false) :
    powGaussianRatBig z w pRe pIm mRe mIm = roundC pRe pIm mRe mIm (toComplex z.val ^ w.toComplex) := by
  rw [powGaussianRatBig_of_not_negIm pRe pIm mRe mIm w hn, toCVal_of_isFinite hz, powRuleAt_ofComplex _ h0]
  rfl

theorem powGaussianRatBig_finite_of_negIm {z : PowOperand} (hz : z.val.isFinite = true) (h0 : toComplex z.val ≠ 0)
    (w : AzGaussianRat) (hn : z.negIm = true) : powGaussianRatBig z w pRe pIm mRe mIm
      = roundC pRe pIm mRe mIm ((starRingEnd ℂ) (toComplex z.val ^ (starRingEnd ℂ) w.toComplex)) := by
  unfold powGaussianRatBig
  rw [hn, ite_eq_left rfl, powGaussianRatRulePrecRound_eq, toCVal_of_isFinite hz, toComplex_conj,
    powRuleAt_ofComplex _ h0, conjRounded_roundCVal]
  unfold roundC conjC CVal.ofComplex
  simp

/-- **`z ^ w`** for all `z` whose imaginary part is not `−0`: the rule, rounded and fitted. -/
theorem powGaussianRatPrecRound_eq_rule (z : AzComplexFloat) (w : AzGaussianRat)
    (hn : (PowOperand.ofFloat z).negIm = false) : ∃ s t : Bool, powGaussianRatPrecRound z w pRe pIm mRe mIm
      = fitC (roundCVal pRe pIm mRe mIm (CSpec.powRuleAt (PowOperand.ofFloat z).negRe
        (AzComplexBigExpFloat.toCVal z.toBig) (CVal.ofComplex w.toComplex))) pRe pIm mRe mIm s t := by
  refine ⟨(powGaussianRatZeroSigns (.ofFloat z) w (powGaussianRatBig (.ofFloat z) w pRe pIm mRe mIm).1).1,
    (powGaussianRatZeroSigns (.ofFloat z) w (powGaussianRatBig (.ofFloat z) w pRe pIm mRe mIm).1).2, ?_⟩
  unfold powGaussianRatPrecRound
  dsimp only
  rw [powGaussianRatBig_of_not_negIm pRe pIm mRe mIm (z := .ofFloat z) w hn]
  rfl

/-- **`z ^ w` is correctly rounded** for a finite `z ≠ 0`, if the imaginary part of `z` is not `−0`. -/
theorem powGaussianRatPrecRound_eq {z : AzComplexFloat} (hz : z.isFinite = true) (h0 : toComplex z.toBig ≠ 0)
    (w : AzGaussianRat) (hn : z.im.negZero = false) : ∃ s t : Bool, powGaussianRatPrecRound z w pRe pIm mRe mIm
      = fitC (roundC pRe pIm mRe mIm (toComplex z.toBig ^ w.toComplex)) pRe pIm mRe mIm s t := by
  refine ⟨(powGaussianRatZeroSigns (.ofFloat z) w (powGaussianRatBig (.ofFloat z) w pRe pIm mRe mIm).1).1,
    (powGaussianRatZeroSigns (.ofFloat z) w (powGaussianRatBig (.ofFloat z) w pRe pIm mRe mIm).1).2, ?_⟩
  unfold powGaussianRatPrecRound
  dsimp only
  rw [powGaussianRatBig_finite pRe pIm mRe mIm (z := .ofFloat z) hz h0 w
    (by simp [PowOperand.negIm, PowOperand.ofFloat, hn])]
  rfl

/-- **`z ^ w` is correctly rounded** for a finite `z ≠ 0`, on the lower side of the branch cut. -/
theorem powGaussianRatPrecRound_eq_of_negZero {z : AzComplexFloat} (hz : z.isFinite = true) (h0 : toComplex z.toBig ≠ 0)
    (w : AzGaussianRat) (hn : z.im.negZero = true) : ∃ s t : Bool, powGaussianRatPrecRound z w pRe pIm mRe mIm
      = fitC (roundC pRe pIm mRe mIm ((starRingEnd ℂ) (toComplex z.toBig ^ (starRingEnd ℂ) w.toComplex)))
        pRe pIm mRe mIm s t := by
  have hi : z.toBig.im.isZero = true := by
    show z.im.big.isZero = true
    rw [z.im.negZero_zero hn]; rfl
  refine ⟨(powGaussianRatZeroSigns (.ofFloat z) w (powGaussianRatBig (.ofFloat z) w pRe pIm mRe mIm).1).1,
    (powGaussianRatZeroSigns (.ofFloat z) w (powGaussianRatBig (.ofFloat z) w pRe pIm mRe mIm).1).2, ?_⟩
  unfold powGaussianRatPrecRound
  dsimp only
  rw [powGaussianRatBig_finite_of_negIm pRe pIm mRe mIm (z := .ofFloat z) hz h0 w
    (by unfold PowOperand.negIm PowOperand.ofFloat; dsimp only; rw [hi, hn]; rfl)]
  rfl

end Azurite.AzComplexFloat
