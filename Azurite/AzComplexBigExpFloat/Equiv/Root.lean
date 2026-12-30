/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Root
public import Azurite.AzComplexBigExpFloat.Equiv.PowFloatGaussianRat
public import Azurite.AzComplexBigExpFloat.Equiv.PowGaussianRat

@[expose] public section

/-!
# Correct rounding of the principal roots

* `rootPrecRound_eq`: for **all** `z` and `n ≠ 0` the result is the rounded value of the specification `CSpec.pow` at `z` and the exact
  exponent `1/n`; `rootPrecRound_eq_roundC`: for a finite `z ≠ 0` it is `z ^ (1/n)` in `ℂ` with the two parts correctly rounded,
  independently.
* `rootGaussianRatPrecRound_eq`, `rootGaussianRatPrecRound_eq_roundC`: the same for a Gaussian rational.
* `cpow_inv_int_zpow`: `z ^ (1/n)` is a root, its `n`-th power is `z`.
-/

namespace Azurite.AzComplexBigExpFloat

theorem toComplex_rootExponent (n : AzInt) : (rootExponent n).toComplex = (n.toInt : ℂ)⁻¹ := by
  unfold rootExponent
  rw [AzGaussianRat.toComplex_ofParts, AzRat.toRat_ofAzInts, AzRat.toRat_zero, AzInt.toInt_one]
  have : (⟨(((1 : ℤ) : ℚ) / (n.toInt : ℚ) : ℚ), ((0 : ℚ) : ℝ)⟩ : ℂ) = (((n.toInt : ℝ)⁻¹ : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [this]; push_cast; rfl

/-- The `n`-th power of `z ^ (1/n)` is `z`. -/
theorem cpow_inv_int_zpow (z : ℂ) {n : ℤ} (hn : n ≠ 0) (hz : z ≠ 0) : (z ^ (n : ℂ)⁻¹) ^ n = z := by
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [Complex.cpow_def_of_ne_zero hz, ← Complex.exp_intCast_mul, mul_left_comm, mul_inv_cancel₀ hnc, mul_one,
    Complex.exp_log hz]

theorem toInt_three : (3 : AzInt).toInt = 3 := by decide +kernel

theorem three_ne_zero' : (3 : AzInt) ≠ 0 := fun h => by
  have := congrArg AzInt.toInt h
  rw [toInt_three, AzInt.toInt_zero] at this
  exact absurd this (by norm_num)

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode) {n : AzInt}

/-- **`z ^ (1/n)`** for all `z`. -/
theorem rootPrecRound_eq (z : AzComplexBigExpFloat) (hn : n ≠ 0) : rootPrecRound z n pRe pIm mRe mIm
    = roundCVal pRe pIm mRe mIm (CSpec.pow (toCVal z) (CVal.ofComplex (n.toInt : ℂ)⁻¹)) := by
  rw [rootPrecRound, ite_eq_right hn, powGaussianRatPrecRound_eq, toComplex_rootExponent]

/-- **The principal root is correctly rounded** for a finite `z ≠ 0`. -/
theorem rootPrecRound_eq_roundC {z : AzComplexBigExpFloat} (hz : z.isFinite = true) (h0 : toComplex z ≠ 0) (hn : n ≠ 0) :
    rootPrecRound z n pRe pIm mRe mIm = roundC pRe pIm mRe mIm (toComplex z ^ (n.toInt : ℂ)⁻¹) := by
  rw [rootPrecRound, ite_eq_right hn, powGaussianRatPrecRound_eq_roundC pRe pIm mRe mIm hz h0, toComplex_rootExponent]

/-- **The principal cube root is correctly rounded** for a finite `z ≠ 0`. -/
theorem cbrtPrecRound_eq_roundC {z : AzComplexBigExpFloat} (hz : z.isFinite = true) (h0 : toComplex z ≠ 0) :
    cbrtPrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (toComplex z ^ (3 : ℂ)⁻¹) := by
  rw [cbrtPrecRound, rootPrecRound_eq_roundC pRe pIm mRe mIm hz h0 three_ne_zero', toInt_three]
  norm_num

/-- **`w ^ (1/n)`** for all Gaussian rationals `w`. -/
theorem rootGaussianRatPrecRound_eq (w : AzGaussianRat) (hn : n ≠ 0) : rootGaussianRatPrecRound w n pRe pIm mRe mIm
    = roundCVal pRe pIm mRe mIm (CSpec.pow (CVal.ofComplex w.toComplex) (CVal.ofComplex (n.toInt : ℂ)⁻¹)) := by
  rw [rootGaussianRatPrecRound, ite_eq_right hn, gaussianRatPowGaussianRatPrecRound_eq, toComplex_rootExponent]

/-- **The principal root is correctly rounded** for a Gaussian rational `w ≠ 0`. -/
theorem rootGaussianRatPrecRound_eq_roundC {w : AzGaussianRat} (h0 : w ≠ 0) (hn : n ≠ 0) :
    rootGaussianRatPrecRound w n pRe pIm mRe mIm = roundC pRe pIm mRe mIm (w.toComplex ^ (n.toInt : ℂ)⁻¹) := by
  rw [rootGaussianRatPrecRound, ite_eq_right hn, gaussianRatPowGaussianRatPrecRound_eq_roundC pRe pIm mRe mIm h0,
    toComplex_rootExponent]

/-- **The principal cube root is correctly rounded** for a Gaussian rational `w ≠ 0`. -/
theorem cbrtGaussianRatPrecRound_eq_roundC {w : AzGaussianRat} (h0 : w ≠ 0) :
    cbrtGaussianRatPrecRound w pRe pIm mRe mIm = roundC pRe pIm mRe mIm (w.toComplex ^ (3 : ℂ)⁻¹) := by
  rw [cbrtGaussianRatPrecRound, rootGaussianRatPrecRound_eq_roundC pRe pIm mRe mIm h0 three_ne_zero',
    toInt_three]
  norm_num

end

end Azurite.AzComplexBigExpFloat
