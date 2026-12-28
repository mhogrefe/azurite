/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.LambertW
public import Azurite.AzComplexFloat.Equiv.InvTrig
public import Azurite.AzComplexBigExpFloat.Equiv.LambertW

@[expose] public section

/-!
# The complex Lambert `W` function on `AzComplexFloat`: correctness

* `lambertWPrecRound_eq`: for all `z` except `−0 ± 0i` the result is the fitted correct rounding of `CSpec.lambertW` of
  `AzComplexBigExpFloat/Equiv/LambertW.lean`, where an imaginary part `−0` stands for the conjugate of the value of the branch `−k`;
  `lambertWPrecRound_eq_roundC` for a finite `z ≠ 0`.
* `lambertW_conj`: `W_{−k}(conj z) = conj W_k(z)` for a `z` that is not real, which is the reason for that.
* `lambertWPrecRound_negZero`: the values at `−0 ± 0i`.
* `lambertWGaussianRatPrecRound_eq`: the same for a Gaussian rational.

The signs of exact zeros are definitions.
-/

namespace Azurite

open Complex
open scoped Real ComplexConjugate

/-- **`W_{−k}(conj z) = conj W_k(z)`** if `z` is not real. -/
theorem lambertW_conj (k : ℤ) {z : ℂ} (hz : z.im ≠ 0) : DLMF.lambertW (-k) (conj z) = conj (DLMF.lambertW k z) := by
  -- the case `arg z + 2πk < 0`
  have key : ∀ (k : ℤ) {x y : ℝ}, y ≠ 0 → arg ⟨x, y⟩ + 2 * π * k < 0 → DLMF.lambertW (-k) ⟨x, -y⟩ = conj (DLMF.lambertW k ⟨x, y⟩) :=
    fun k x y hy hb => by
      have hp := Real.pi_pos
      have hz : (⟨x, y⟩ : ℂ) ≠ 0 := fun h => hy (congrArg Complex.im h)
      have hz' : (⟨x, -y⟩ : ℂ) ≠ 0 := fun h => hy (neg_eq_zero.mp (congrArg Complex.im h))
      have hne : arg ⟨x, y⟩ ≠ π := fun h => hy (arg_eq_pi_iff.mp h).2
      have ha : arg ⟨x, -y⟩ = -arg ⟨x, y⟩ := by
        rw [show (⟨x, -y⟩ : ℂ) = conj ⟨x, y⟩ from rfl, arg_conj, ite_eq_right hne]
      have hs : ∀ c : ℤ, arg ⟨x, y⟩ + 2 * π * k ≠ c * π := fun c h => by
        have h1 := (norm_mul_trig_arg ⟨x, y⟩ k).2
        rw [h, Real.sin_int_mul_pi, mul_zero] at h1
        exact hy h1
      have e : arg ⟨x, -y⟩ + 2 * π * ((-k : ℤ) : ℝ) = -(arg ⟨x, y⟩ + 2 * π * k) := by rw [ha]; push_cast; ring
      have p1 := lamPt_lambertW hz' (-k) (by rw [e]; linarith) (Or.inl (by
        rw [e]; intro h; exact hs (-1) (by push_cast; linarith)))
      rw [e] at p1
      exact p1.unique (lamPt_conj_lambertW hz k hb (Or.inl fun h => hs (-1) (by push_cast; linarith)))
  obtain ⟨x, y⟩ := z
  have hy : y ≠ 0 := hz
  have hs : arg ⟨x, y⟩ + 2 * π * k ≠ 0 := fun h => by
    have h1 := (norm_mul_trig_arg ⟨x, y⟩ k).2
    rw [h, Real.sin_zero, mul_zero] at h1
    exact hy h1
  rcases lt_or_gt_of_ne hs with h | h
  · exact key k hy h
  · have hne : arg ⟨x, y⟩ ≠ π := fun h => hy (arg_eq_pi_iff.mp h).2
    have := key (-k) (x := x) (y := -y) (neg_ne_zero.mpr hy) (by
      rw [show (⟨x, -y⟩ : ℂ) = conj ⟨x, y⟩ from rfl, arg_conj, ite_eq_right hne]; push_cast; linarith)
    rw [neg_neg, neg_neg] at this
    rw [this, conj_conj]
    rfl

namespace AzComplexFloat

open AzBigExpFloat AzComplexBigExpFloat

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

/-- **`W_k(z)`** is the fitted correct rounding of `CSpec.lambertW`, for all `z` except `−0 ± 0i`, on the side of the cut that the sign of
a zero imaginary part gives. -/
theorem lambertWPrecRound_eq (z : AzComplexFloat) (k : AzInt) (h : (z.re.isNegZero && z.im.isZero && decide (k ≠ 0)) = false) :
    lambertWPrecRound z k pRe pIm mRe mIm = fitC (roundCVal pRe pIm mRe mIm
        ((CSpec.lambertW (lamSideBranch z k).toInt z.toCVal).1, negIf z.im.isNegZero (CSpec.lambertW (lamSideBranch z k).toInt z.toCVal).2))
      pRe pIm mRe mIm z.re.signBit (if k = 0 then z.im.signBit else decide (0 < k)) := by
  unfold lambertWPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), h, ite_eq_right Bool.false_ne_true]
  have key := fun (im : Bool) (p : ℕ) [NeZero p] (m : RoundingMode) => lambertWPart_eq im z.toBig (lamSideBranch z k) p m
  have h1 := key false pRe mRe
  rw [ite_eq_right Bool.false_ne_true] at h1
  have h2 : ∀ m, lambertWPart true z.re.big z.im.big (lamSideBranch z k) pIm m
      = roundVal pIm m (CSpec.lambertW (lamSideBranch z k).toInt z.toCVal).2 := fun m => (key true pIm m).trans (by rw [ite_eq_left rfl]; rfl)
  rw [show lambertWPart false z.re.big z.im.big (lamSideBranch z k) pRe mRe = _ from h1, signedBy_eq_negIf pIm mIm h2]
  rfl

/-- **`W_k(z)` is correctly rounded** for a finite `z ≠ 0`; the imaginary part `−0` belongs to the lower side of the cuts. -/
theorem lambertWPrecRound_eq_roundC {z : AzComplexFloat} (hz : z.toBig.isFinite = true) (h0 : toComplex z.toBig ≠ 0) (k : AzInt) :
    lambertWPrecRound z k pRe pIm mRe mIm = fitC (roundC pRe pIm mRe mIm
        (if z.im.isNegZero then conj (DLMF.lambertW (-k.toInt) (toComplex z.toBig)) else DLMF.lambertW k.toInt (toComplex z.toBig)))
      pRe pIm mRe mIm z.re.signBit (if k = 0 then z.im.signBit else decide (0 < k)) := by
  have hne : (z.re.isNegZero && z.im.isZero && decide (k ≠ 0)) = false := by
    by_contra hc
    rw [Bool.not_eq_false, Bool.and_eq_true, Bool.and_eq_true] at hc
    refine h0 (Complex.ext ?_ ?_)
    · show fval z.re.big = 0
      rw [z.re.negZero_zero hc.1.1]; rfl
    · show fval z.im.big = 0
      rw [fval_isZero hc.1.2]; rfl
  rw [lambertWPrecRound_eq _ _ _ _ _ _ hne, show z.toCVal = CVal.ofComplex (toComplex z.toBig) from toCVal_of_isFinite hz,
    lambertW_ofComplex h0]
  unfold CVal.ofComplex lamSideBranch
  rw [negIf_coe]
  cases z.im.isNegZero
  · rfl
  · simp only [↓reduceIte]
    rw [AzInt.toInt_neg]
    rfl

/-- **`W_k(−0 ± 0i)`** for `k ≠ 0`: `−∞ + (θ + (2k − sgn k)π) i` with `θ = ±π`. -/
theorem lambertWPrecRound_negZero {z : AzComplexFloat} {k : AzInt} (h : (z.re.isNegZero && z.im.isZero && decide (k ≠ 0)) = true) :
    lambertWPrecRound z k pRe pIm mRe mIm = pair (.infinity false, .eq) (AzFloat.fitRange (roundVal pIm mIm
      (some (((if z.im.signBit then π else -π) + (2 * k.toInt - k.toInt.sign) * π : ℝ) : EReal))) pIm mIm (decide (0 < k))) := by
  unfold lambertWPrecRound lambertWNegZeroIm
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), h, ite_eq_left rfl, quarterPiRound_eq, AzInt.toInt_sub, AzInt.toInt_add,
    AzInt.toInt_mul, AzInt.toInt_mul, AzInt.toInt_ofInt, AzInt.toInt_ofInt, AzInt.toInt_ofInt, toInt_lamSgn]
  congr 5
  cases z.im.signBit
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]; push_cast; ring
  · rw [ite_eq_left rfl, ite_eq_left rfl]; push_cast; ring

/-- **`W_k(w)`** is the fitted correct rounding, for a Gaussian rational `w ≠ 0`. -/
theorem lambertWGaussianRatPrecRound_eq {w : AzGaussianRat} (h0 : w ≠ 0) (k : AzInt) : lambertWGaussianRatPrecRound w k pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm (DLMF.lambertW k.toInt w.toComplex)) pRe pIm mRe mIm true true := by
  rw [lambertWGaussianRatPrecRound, AzComplexBigExpFloat.lambertWGaussianRatPrecRound_eq_roundC _ _ _ _ h0]

end AzComplexFloat

end Azurite
