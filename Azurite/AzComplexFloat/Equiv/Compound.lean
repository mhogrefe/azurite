/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Compound
public import Azurite.AzComplexFloat.Equiv.Pow
public import Azurite.AzComplexFloat.Equiv.PowGaussianRat
public import Azurite.AzComplexBigExpFloat.Equiv.Compound

@[expose] public section

/-!
# Correctness of `(1 + z)^n` on `AzComplexFloat`

For a finite `z ≠ −1` the parts of `compoundPrecRound z n` are the fitted correct roundings of those of `(1 + z)^n`
(`compoundPrecRound_eq`).  `compoundPrecRound_eq_rule`: for all `z` whose imaginary part is not `−0` they are those of the rule for
`z ^ w` at the base `1 + z`.  `compoundGaussianRatPrecRound_eq` is for Gaussian rationals.  The signs of exact zeros are definitions.
-/

namespace Azurite.AzComplexFloat

open AzComplexBigExpFloat

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode) (z : AzComplexFloat) (n : AzInt)

/-- **`(1 + z)^n`** for all `z` whose imaginary part is not `−0`: the rule, rounded and fitted. -/
theorem compoundPrecRound_eq_rule (hs : z.im.negZero = false) : ∃ s t : Bool, compoundPrecRound z n pRe pIm mRe mIm
    = fitC (roundCVal pRe pIm mRe mIm (CSpec.powRuleAt false (CSpec.onePlus (AzComplexBigExpFloat.toCVal z.toBig))
        (CVal.ofComplex (n.toInt : ℂ)))) pRe pIm mRe mIm s t := by
  have h : compoundBig z n pRe pIm mRe mIm = roundCVal pRe pIm mRe mIm (CSpec.powRuleAt false
      (CSpec.onePlus (AzComplexBigExpFloat.toCVal z.toBig)) (CVal.ofComplex (n.toInt : ℂ))) := by
    unfold compoundBig
    rw [hs, ite_eq_right Bool.false_ne_true]
    exact compoundRulePrecRound_eq pRe pIm mRe mIm z.toBig n
  unfold compoundPrecRound
  dsimp only
  rw [h]
  exact ⟨_, _, rfl⟩

variable {z}

/-- **`(1 + z)^n` is correctly rounded** for a finite `z ≠ −1`. -/
theorem compoundPrecRound_eq (hz : z.isFinite = true) (h0 : 1 + toComplex z.toBig ≠ 0) :
    ∃ s t : Bool, compoundPrecRound z n pRe pIm mRe mIm
      = fitC (roundC pRe pIm mRe mIm ((1 + toComplex z.toBig) ^ n.toInt)) pRe pIm mRe mIm s t := by
  have hv : CSpec.powRuleAt false (CSpec.onePlus (AzComplexBigExpFloat.toCVal z.toBig)) (CVal.ofComplex (n.toInt : ℂ))
      = CVal.ofComplex ((1 + toComplex z.toBig) ^ n.toInt) := by
    rw [toCVal_of_isFinite hz, CSpec.onePlus_ofComplex, powRuleAt_ofComplex false h0, Complex.cpow_intCast]
  cases hs : z.im.negZero
  · obtain ⟨s, t, h⟩ := compoundPrecRound_eq_rule pRe pIm mRe mIm z n hs
    rw [hv] at h
    exact ⟨s, t, h⟩
  · -- the power is real
    have hi : (toComplex z.toBig).im = 0 := by
      show AzBigExpFloat.fval z.im.big = 0
      rw [z.im.negZero_zero hs]; rfl
    have hc : (starRingEnd ℂ) ((1 + toComplex z.toBig) ^ n.toInt) = (1 + toComplex z.toBig) ^ n.toInt := by
      rw [map_zpow₀]
      congr 1
      rw [map_add, map_one, Complex.conj_eq_iff_im.mpr hi]
    have h : compoundBig z n pRe pIm mRe mIm = roundC pRe pIm mRe mIm ((1 + toComplex z.toBig) ^ n.toInt) := by
      unfold compoundBig
      rw [hs, ite_eq_left rfl, compoundRulePrecRound_eq, hv, conjRounded_roundCVal]
      have : conjC (CVal.ofComplex ((1 + toComplex z.toBig) ^ n.toInt))
          = CVal.ofComplex ((starRingEnd ℂ) ((1 + toComplex z.toBig) ^ n.toInt)) := by
        generalize (1 + toComplex z.toBig) ^ n.toInt = y
        unfold conjC CVal.ofComplex
        simp
      rw [this, hc]
      rfl
    unfold compoundPrecRound
    dsimp only
    rw [h]
    exact ⟨_, _, rfl⟩

/-- **`(1 + w)^n` is correctly rounded** for a Gaussian rational `w ≠ −1`. -/
theorem compoundGaussianRatPrecRound_eq {w : AzGaussianRat} (h0 : 1 + w ≠ 0) :
    compoundGaussianRatPrecRound w n pRe pIm mRe mIm
      = fitC (roundC pRe pIm mRe mIm ((1 + w.toComplex) ^ n.toInt)) pRe pIm mRe mIm true true := by
  rw [compoundGaussianRatPrecRound, gaussianRatPowGaussianRatPrecRound_eq pRe pIm mRe mIm h0, toComplex_one_add,
    toComplex_intExponent, Complex.cpow_intCast]

end Azurite.AzComplexFloat
