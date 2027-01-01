/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.ExpGaussianRat
public import Azurite.AzComplexBigExpFloat.Equiv.GaussianRat
public import Azurite.AzBigExpFloat.Equiv.ExpRat
public import Azurite.AzBigExpFloat.Equiv.ExpM1Rat
public import Azurite.AzRat.Equiv.Order

@[expose] public section

/-!
# Correct rounding of `e^w` and `e^w − 1` for a Gaussian rational `w`

`expGaussianRatPrecRound_eq_roundC` and `expM1GaussianRatPrecRound_eq_roundC`: the results are the
exact values `Complex.exp w` and `Complex.exp w − 1` with the two parts correctly rounded,
independently, in every pair of precisions and modes.
-/

namespace Azurite.AzBigExpFloat

/-- **`e^a cos b` is correctly rounded** at rationals. -/
theorem expReRatPrecRound_eq (a : AzRat) {b : AzRat} (hb : b.num ≠ 0) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : expReRatPrecRound a b hb p mode = roundVal p mode
      (some ((Real.exp (AzRat.toRat a : ℝ) * Real.cos (AzRat.toRat b : ℝ) : ℝ) : EReal)) := by
  rw [expReRatPrecRound, shiftApprox_loop_eq toVal_zero_coe
    ((expRatEncl_eCv a).prod (Real.exp_pos _).le (cosRatEncl_eCv b))
    (irrational_exp_mul_cos_toRat a hb) p mode (by unfold zivGuardBits; omega), zero_add]

/-- **`e^a sin b` is correctly rounded** at rationals. -/
theorem expImRatPrecRound_eq (a : AzRat) {b : AzRat} (hb : b.num ≠ 0) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : expImRatPrecRound a b hb p mode = roundVal p mode
      (some ((Real.exp (AzRat.toRat a : ℝ) * Real.sin (AzRat.toRat b : ℝ) : ℝ) : EReal)) := by
  rw [expImRatPrecRound, shiftApprox_loop_eq toVal_zero_coe
    ((expRatEncl_eCv a).prod (Real.exp_pos _).le (sinRatEncl_eCv hb))
    (irrational_exp_mul_sin_toRat a hb) p mode (by unfold zivGuardBits; omega), zero_add]

/-- **`e^a cos b − 1` is correctly rounded** at rationals. -/
theorem expM1ReRatPrecRound_eq (a : AzRat) {b : AzRat} (hb : b.num ≠ 0) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : expM1ReRatPrecRound a b hb p mode = roundVal p mode
      (some ((Real.exp (AzRat.toRat a : ℝ) * Real.cos (AzRat.toRat b : ℝ) - 1 : ℝ) : EReal)) := by
  rw [expM1ReRatPrecRound, shiftApprox_loop_eq (toVal_neg_of_coe toVal_one')
    ((expRatEncl_eCv _).prod (Real.exp_pos _).le (cosRatEncl_eCv b))
    (irrational_exp_mul_cos_sub_one_toRat _ hb) p mode (by unfold zivGuardBits; omega),
    neg_add_eq_sub]
  unfold expM1ReRatClamp
  dsimp only
  split_ifs with h
  · have hc : AzRat.toRat (AzInt.ofInt (-((p : ℤ) + 70))).toAzRat = -((p : ℚ) + 70) := by
      rw [AzRat.toRat_toAzRat_int, AzInt.toInt_ofInt]; push_cast; rfl
    have h1 := (AzRat.lt_iff_toRat_lt _ _).mp h
    rw [hc] at h1
    have h2 : (AzRat.toRat a : ℝ) ≤ -((p : ℝ) + 70) := by exact_mod_cast h1.le
    have hcos : Real.cos (AzRat.toRat b : ℝ) ≠ 0 := (irrational_cos_rat (toRat_ne_zero hb)).ne_zero
    rw [hc]
    push_cast
    exact roundVal_exp_mul_cos_sub_one_clamp p mode hcos h2
  · rfl

end Azurite.AzBigExpFloat

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

variable (w : AzGaussianRat) (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

theorem toComplex_im_of_num_eq_zero (hb : w.im.num = 0) : w.toComplex.im = 0 :=
  (AzRat.toRat_eq_zero_iff _).mpr hb

/-- **`e^w` is correctly rounded** for a Gaussian rational `w`. -/
theorem expGaussianRatPrecRound_eq_roundC : expGaussianRatPrecRound w pRe pIm mRe mIm
    = roundC pRe pIm mRe mIm (Complex.exp w.toComplex) := by
  unfold expGaussianRatPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), roundC_eq, Complex.exp_re,
    Complex.exp_im]
  by_cases hb : w.im.num = 0
  · rw [dite_eq_left hb, expRatPrecRound_eq, Spec.exp_coe, toComplex_im_of_num_eq_zero w hb,
      Real.cos_zero, Real.sin_zero, mul_one, mul_zero, EReal.coe_zero, roundVal_zero]
    rfl
  · rw [dite_eq_right hb, expReRatPrecRound_eq, expImRatPrecRound_eq]
    rfl

/-- **`e^w − 1` is correctly rounded** for a Gaussian rational `w`. -/
theorem expM1GaussianRatPrecRound_eq_roundC : expM1GaussianRatPrecRound w pRe pIm mRe mIm
    = roundC pRe pIm mRe mIm (Complex.exp w.toComplex - 1) := by
  unfold expM1GaussianRatPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), roundC_eq, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero, Complex.exp_re, Complex.exp_im]
  by_cases hb : w.im.num = 0
  · rw [dite_eq_left hb, expM1RatPrecRound_eq, Spec.expM1_coe, toComplex_im_of_num_eq_zero w hb,
      Real.cos_zero, Real.sin_zero, mul_one, mul_zero, EReal.coe_zero, roundVal_zero]
    rfl
  · rw [dite_eq_right hb, expM1ReRatPrecRound_eq, expImRatPrecRound_eq]
    rfl

end Azurite.AzComplexBigExpFloat
