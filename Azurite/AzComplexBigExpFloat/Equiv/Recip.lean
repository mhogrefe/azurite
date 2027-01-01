/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Recip
public import Azurite.AzComplexBigExpFloat.Equiv.Arith
public import Azurite.AzComplexBigExpFloat.Equiv.Root

@[expose] public section

/-!
# Correct rounding of the reciprocal and the reciprocal square root

`recipPrecRound_eq_liftC` and `rsqrtPrecRound_eq` are for all `z`; for a finite `z ≠ 0` the results are the correct roundings of `z⁻¹` and `z^(−1/2)`, which is the
inverse of the principal square root (`cpow_neg_half`).
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

theorem cpow_neg_half (c : ℂ) : c ^ ((-2 : ℤ) : ℂ)⁻¹ = (c ^ ((2 : ℕ) : ℂ)⁻¹)⁻¹ := by
  rw [← Complex.cpow_neg]
  congr 1
  push_cast
  rw [inv_neg]

theorem ofInt_neg_two_ne_zero : AzInt.ofInt (-2) ≠ 0 := fun h => by
  have := congrArg AzInt.toInt h
  rw [AzInt.toInt_ofInt, AzInt.toInt_zero] at this
  omega

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

theorem isFinite_one' : (one : AzComplexBigExpFloat).isFinite = true := rfl

theorem toComplex_one' : toComplex one = 1 := Complex.ext (fval_of_toVal_coe toVal_one') rfl

/-- **`1/z`**, for all `z`. -/
theorem recipPrecRound_eq_liftC (z : AzComplexBigExpFloat) : recipPrecRound z pRe pIm mRe mIm
    = liftC (fun v => CSpec.div (CVal.ofComplex 1) v) z pRe pIm mRe mIm := by
  unfold recipPrecRound
  rw [divPrecRound_eq_liftC₂]
  unfold liftC₂ liftC
  rw [toCVal_of_isFinite isFinite_one', toComplex_one']

/-- **`1/z` is correctly rounded** for a finite `z ≠ 0`. -/
theorem recipPrecRound_eq_roundC {z : AzComplexBigExpFloat} (hz : z.isFinite = true) (h0 : toComplex z ≠ 0) :
    recipPrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (toComplex z)⁻¹ := by
  unfold recipPrecRound
  rw [divPrecRound_eq_roundC _ _ _ _ isFinite_one' hz h0, toComplex_one', one_div]

/-- **`1/√z`**, for all `z`: the rule for the power with the exponent `−1/2`. -/
theorem rsqrtPrecRound_eq (z : AzComplexBigExpFloat) : rsqrtPrecRound z pRe pIm mRe mIm
    = roundCVal pRe pIm mRe mIm (CSpec.pow (toCVal z) (CVal.ofComplex ((-2 : ℤ) : ℂ)⁻¹)) := by
  unfold rsqrtPrecRound
  rw [rootPrecRound_eq _ _ _ _ _ ofInt_neg_two_ne_zero, AzInt.toInt_ofInt]

/-- **`1/√z` is correctly rounded** for a finite `z ≠ 0`. -/
theorem rsqrtPrecRound_eq_roundC {z : AzComplexBigExpFloat} (hz : z.isFinite = true) (h0 : toComplex z ≠ 0) :
    rsqrtPrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (toComplex z ^ ((2 : ℕ) : ℂ)⁻¹)⁻¹ := by
  unfold rsqrtPrecRound
  rw [rootPrecRound_eq_roundC _ _ _ _ hz h0 ofInt_neg_two_ne_zero, AzInt.toInt_ofInt, cpow_neg_half]

/-- **`1/√w` is correctly rounded** for a Gaussian rational `w ≠ 0`. -/
theorem rsqrtGaussianRatPrecRound_eq_roundC {w : AzGaussianRat} (h0 : w ≠ 0) :
    rsqrtGaussianRatPrecRound w pRe pIm mRe mIm = roundC pRe pIm mRe mIm (w.toComplex ^ ((2 : ℕ) : ℂ)⁻¹)⁻¹ := by
  unfold rsqrtGaussianRatPrecRound
  rw [rootGaussianRatPrecRound_eq_roundC _ _ _ _ h0 ofInt_neg_two_ne_zero, AzInt.toInt_ofInt, cpow_neg_half]

end

end Azurite.AzComplexBigExpFloat
