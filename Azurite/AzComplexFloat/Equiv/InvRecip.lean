/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.InvRecip
public import Azurite.AzComplexFloat.Equiv.InvHyp
public import Azurite.AzComplexBigExpFloat.Equiv.InvRecip

@[expose] public section

/-!
# Correctness of `acsc z`, `asec z`, `acot z`, `acsch z`, `asech z` and `acoth z` on `AzComplexFloat`

`…PrecRound_eq`: for all `z` (except `±0 ± 0i`, where `acsc`, `asec`, `acsch` and `asech` are singular: `recip_of_isZero`) the results are the fitted correct roundings of the specifications `CSpec.acsc`, …, `CSpec.acoth` of
`AzComplexBigExpFloat/Equiv/InvRecip.lean`, where a zero with a minus sign negates one part, the real one for `a = −0` in `acot` and `acsch`
and the imaginary one for `b = −0` in the others: the values on the other side of the branch cuts.

`…PrecRound_eq_roundC`: for a finite `z ≠ 0` these are `carccsc z`, …, `carccoth z`, with these signs.
`…GaussianRatPrecRound_eq`: the same for a Gaussian rational.  The signs of exact zeros are definitions.
-/

namespace Azurite.AzComplexFloat

open AzBigExpFloat AzComplexBigExpFloat

section

variable (p : ℕ) [NeZero p] (mode : RoundingMode)

theorem negRounded_roundVal (v : Option EReal) : negRounded (roundVal p (-mode) v) = roundVal p mode (v.map fun x => -x) := by
  rw [roundVal_map_neg]; rfl

theorem negIf_not (s : Bool) (v : Option EReal) : negIf (true != s) v = negIf s (v.map fun x => -x) := by
  unfold negIf
  cases s
  · rfl
  · cases v <;> simp

/-- **The imaginary part of `asec`** is the fitted correct rounding. -/
theorem recipAsinImFit_eq (a b : AzFloat) : recipAsinImFit false a b p mode
    = AzFloat.fitRange (roundVal p mode (negIf b.isNegZero (CSpec.rAsinIm (a.big.toVal, b.big.toVal)))) p mode b.signBit := by
  rw [recipAsinImFit, signedBy_eq_negIf p mode (fun m => recipAsinImRound_eq p m a.big b.big), Bool.false_bne, Bool.false_bne]

/-- **The imaginary part of `acsc`** is the fitted correct rounding. -/
theorem recipAsinImFit_neg_eq (a b : AzFloat) : recipAsinImFit true a b p mode
    = AzFloat.fitRange (roundVal p mode (negIf b.isNegZero ((CSpec.rAsinIm (a.big.toVal, b.big.toVal)).map fun x => -x))) p mode
      (!b.signBit) := by
  rw [recipAsinImFit, signedBy_eq_negIf p mode (fun m => recipAsinImRound_eq p m a.big b.big), negIf_not, Bool.true_bne]

/-- **The real part of `acot`** is the fitted correct rounding. -/
theorem recipAtanReFit_eq (a b : AzFloat) : recipAtanReFit false a b p mode
    = AzFloat.fitRange (roundVal p mode (negIf a.isNegZero (CSpec.rAtanRe (a.big.toVal, b.big.toVal)))) p mode a.signBit := by
  rw [recipAtanReFit, signedBy_eq_negIf p mode (fun m => recipAtanReRound_eq p m a.big b.big), Bool.false_bne, Bool.false_bne]

/-- The negative of the real part of `atan (z/|z|²)`, for the imaginary part of `acoth`. -/
theorem recipAtanReFit_neg_eq (a b : AzFloat) : recipAtanReFit true a b p mode
    = AzFloat.fitRange (roundVal p mode (negIf a.isNegZero ((CSpec.rAtanRe (a.big.toVal, b.big.toVal)).map fun x => -x))) p mode
      (!a.signBit) := by
  rw [recipAtanReFit, signedBy_eq_negIf p mode (fun m => recipAtanReRound_eq p m a.big b.big), negIf_not, Bool.true_bne]

end

theorem toCVal_ne_zero {z : AzComplexFloat} (h : (z.re.isZero && z.im.isZero) = false) : z.toCVal ≠ CVal.ofComplex 0 := fun hc => by
  have h1 := (AzComplexBigExpFloat.isZero_iff z.toBig).mpr hc
  obtain ⟨h2, h3⟩ := of_decide_eq_true h1
  have h4 : z.re.isZero = true := by show z.toBig.re.isZero = true; rw [h2]; rfl
  have h5 : z.im.isZero = true := by show z.toBig.im.isZero = true; rw [h3]; rfl
  rw [h4, h5] at h
  exact absurd h (by simp)

theorem isZero_false_of_ne {z : AzComplexFloat} (h0 : toComplex z.toBig ≠ 0) : (z.re.isZero && z.im.isZero) = false := by
  by_contra hc
  rw [Bool.not_eq_false, Bool.and_eq_true] at hc
  exact h0 (Complex.ext (by show fval z.re.big = 0; rw [fval_isZero hc.1]; rfl) (by show fval z.im.big = 0; rw [fval_isZero hc.2]; rfl))

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

/-- **The values at `±0 ± 0i`** of the functions with a singularity there, with the direction of the signed zero. -/
theorem recip_of_isZero {z : AzComplexFloat} (h : (z.re.isZero && z.im.isZero) = true) :
    acscPrecRound z pRe pIm mRe mIm = pair (AzFloat.fitRange (roundVal pRe mRe
        (some ((if z.re.signBit then Real.pi / 2 else -(Real.pi / 2) : ℝ) : EReal))) pRe mRe true) (.infinity (!z.im.signBit), .eq) ∧
    asecPrecRound z pRe pIm mRe mIm = pair (if z.re.signBit then (.posZero, .eq) else
        AzFloat.fitRange (roundVal pRe mRe (some ((Real.pi : ℝ) : EReal))) pRe mRe true) (.infinity z.im.signBit, .eq) ∧
    acschPrecRound z pRe pIm mRe mIm = pair (.infinity z.re.signBit, .eq) (.zero (!z.im.signBit), .eq) ∧
    asechPrecRound z pRe pIm mRe mIm = pair (.infinity true, .eq) (if z.re.signBit then (.zero (!z.im.signBit), .eq) else
        AzFloat.fitRange (roundVal pIm mIm (some ((if !z.im.signBit then Real.pi else -Real.pi : ℝ) : EReal))) pIm mIm true) := by
  have hn := not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩
  have hp : ∀ (p : ℕ) [NeZero p] (m : RoundingMode), piPrecRound p m = roundVal p m (some ((Real.pi : ℝ) : EReal)) :=
    fun p _ m => piPrecRound_eq_liftVal₀ p m
  unfold acscPrecRound asecPrecRound acschPrecRound asechPrecRound
  simp only [dite_eq_right hn, h, ↓reduceIte]
  refine ⟨?_, ?_, trivial, ?_⟩
  · rw [signedPi_eq]
  · rw [hp]
  · rw [signedRound_eq (fun p _ m => hp p m)]

/-- **`acsc z`** is the fitted correct rounding of `CSpec.acsc`, for all `z` except the zeros, on the side of a cut that the sign of a zero gives. -/
theorem acscPrecRound_eq (z : AzComplexFloat) (h0 : (z.re.isZero && z.im.isZero) = false) : acscPrecRound z pRe pIm mRe mIm
    = fitC (roundCVal pRe pIm mRe mIm ((CSpec.acsc z.toCVal).1, negIf z.im.isNegZero (CSpec.acsc z.toCVal).2)) pRe pIm mRe mIm
      z.re.signBit (!z.im.signBit) := by
  unfold acscPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), h0, ite_eq_right Bool.false_ne_true, recipAsinReRound_eq, recipAsinImFit_neg_eq]
  unfold CSpec.acsc
  rw [ite_eq_right (toCVal_ne_zero h0)]
  rfl

/-- **`acsc z` is correctly rounded** for a finite `z ≠ 0`; `b = −0` belongs to the lower side of the cuts. -/
theorem acscPrecRound_eq_roundC {z : AzComplexFloat} (hz : z.toBig.isFinite = true) (h0 : toComplex z.toBig ≠ 0) :
    acscPrecRound z pRe pIm mRe mIm = fitC (roundC pRe pIm mRe mIm
        (if z.im.isNegZero then (starRingEnd ℂ) (carccsc (toComplex z.toBig)) else carccsc (toComplex z.toBig))) pRe pIm mRe mIm
      z.re.signBit (!z.im.signBit) := by
  rw [acscPrecRound_eq _ _ _ _ _ (isZero_false_of_ne h0), show z.toCVal = CVal.ofComplex (toComplex z.toBig) from toCVal_of_isFinite hz, acsc_ofComplex h0]
  unfold CVal.ofComplex
  rw [negIf_coe]
  cases z.im.isNegZero <;> rfl

/-- **`acsc w`** is the fitted correct rounding, for a Gaussian rational `w ≠ 0`. -/
theorem acscGaussianRatPrecRound_eq {w : AzGaussianRat} (h0 : w ≠ 0) :
    acscGaussianRatPrecRound w pRe pIm mRe mIm = fitC (roundC pRe pIm mRe mIm (carccsc w.toComplex)) pRe pIm mRe mIm true true := by
  rw [acscGaussianRatPrecRound, AzComplexBigExpFloat.acscGaussianRatPrecRound_eq_roundC _ _ _ _ h0]

/-- **`asec z`** is the fitted correct rounding of `CSpec.asec`, for all `z` except the zeros, on the side of a cut that the sign of a zero gives. -/
theorem asecPrecRound_eq (z : AzComplexFloat) (h0 : (z.re.isZero && z.im.isZero) = false) : asecPrecRound z pRe pIm mRe mIm
    = fitC (roundCVal pRe pIm mRe mIm ((CSpec.asec z.toCVal).1, negIf z.im.isNegZero (CSpec.asec z.toCVal).2)) pRe pIm mRe mIm
      true z.im.signBit := by
  unfold asecPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), h0, ite_eq_right Bool.false_ne_true, recipAcosReRound_eq, recipAsinImFit_eq]
  unfold CSpec.asec
  rw [ite_eq_right (toCVal_ne_zero h0)]
  rfl

/-- **`asec z` is correctly rounded** for a finite `z ≠ 0`; `b = −0` belongs to the lower side of the cuts. -/
theorem asecPrecRound_eq_roundC {z : AzComplexFloat} (hz : z.toBig.isFinite = true) (h0 : toComplex z.toBig ≠ 0) :
    asecPrecRound z pRe pIm mRe mIm = fitC (roundC pRe pIm mRe mIm
        (if z.im.isNegZero then (starRingEnd ℂ) (carcsec (toComplex z.toBig)) else carcsec (toComplex z.toBig))) pRe pIm mRe mIm
      true z.im.signBit := by
  rw [asecPrecRound_eq _ _ _ _ _ (isZero_false_of_ne h0), show z.toCVal = CVal.ofComplex (toComplex z.toBig) from toCVal_of_isFinite hz, asec_ofComplex h0]
  unfold CVal.ofComplex
  rw [negIf_coe]
  cases z.im.isNegZero <;> rfl

/-- **`asec w`** is the fitted correct rounding, for a Gaussian rational `w ≠ 0`. -/
theorem asecGaussianRatPrecRound_eq {w : AzGaussianRat} (h0 : w ≠ 0) :
    asecGaussianRatPrecRound w pRe pIm mRe mIm = fitC (roundC pRe pIm mRe mIm (carcsec w.toComplex)) pRe pIm mRe mIm true true := by
  rw [asecGaussianRatPrecRound, AzComplexBigExpFloat.asecGaussianRatPrecRound_eq_roundC _ _ _ _ h0]

/-- **`acot z`** is the fitted correct rounding of `CSpec.acot`, for all `z`, on the side of a cut that the sign of a zero gives. -/
theorem acotPrecRound_eq (z : AzComplexFloat) : acotPrecRound z pRe pIm mRe mIm
    = fitC (roundCVal pRe pIm mRe mIm (negIf z.re.isNegZero (CSpec.acot z.toCVal).1, (CSpec.acot z.toCVal).2)) pRe pIm mRe mIm
      z.re.signBit (!z.im.signBit) := by
  unfold acotPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), recipAtanReFit_eq, recipAtanImRound_eq, negRounded_roundVal]
  rfl

/-- **`acot z` is correctly rounded** for a finite `z ≠ 0`, `z ≠ ±i`; `a = −0` belongs to the left side of the cuts. -/
theorem acotPrecRound_eq_roundC {z : AzComplexFloat} (hz : z.toBig.isFinite = true) (h0 : toComplex z.toBig ≠ 0) (h1 : toComplex z.toBig ≠ Complex.I) (h2 : toComplex z.toBig ≠ -Complex.I) :
    acotPrecRound z pRe pIm mRe mIm = fitC (roundC pRe pIm mRe mIm
        (if z.re.isNegZero then -(starRingEnd ℂ) (carccot (toComplex z.toBig)) else carccot (toComplex z.toBig))) pRe pIm mRe mIm
      z.re.signBit (!z.im.signBit) := by
  rw [acotPrecRound_eq, show z.toCVal = CVal.ofComplex (toComplex z.toBig) from toCVal_of_isFinite hz, acot_ofComplex h0 h1 h2]
  unfold CVal.ofComplex
  rw [negIf_coe]
  cases z.re.isNegZero
  · rfl
  · simp only [↓reduceIte]
    rw [roundC_eq, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, neg_neg]
    rfl

/-- **`acot w`** is the fitted correct rounding, for a Gaussian rational `w ≠ 0`, `w ≠ ±i`. -/
theorem acotGaussianRatPrecRound_eq {w : AzGaussianRat} (h0 : w ≠ 0) (h1 : w.toComplex ≠ Complex.I) (h2 : w.toComplex ≠ -Complex.I) :
    acotGaussianRatPrecRound w pRe pIm mRe mIm = fitC (roundC pRe pIm mRe mIm (carccot w.toComplex)) pRe pIm mRe mIm true true := by
  rw [acotGaussianRatPrecRound, AzComplexBigExpFloat.acotGaussianRatPrecRound_eq_roundC _ _ _ _ h0 h1 h2]

/-- **`acsch z`** is the fitted correct rounding of `CSpec.acsch`, for all `z` except the zeros, on the side of a cut that the sign of a zero gives. -/
theorem acschPrecRound_eq (z : AzComplexFloat) (h0 : (z.re.isZero && z.im.isZero) = false) : acschPrecRound z pRe pIm mRe mIm
    = fitC (roundCVal pRe pIm mRe mIm (negIf z.re.isNegZero (CSpec.acsch z.toCVal).1, (CSpec.acsch z.toCVal).2)) pRe pIm mRe mIm
      z.re.signBit (!z.im.signBit) := by
  unfold acschPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), h0, ite_eq_right Bool.false_ne_true, recipAsinImFit_eq, recipAsinReRound_eq, negRounded_roundVal]
  unfold CSpec.acsch
  rw [ite_eq_right (toCVal_ne_zero h0)]
  rfl

/-- **`acsch z` is correctly rounded** for a finite `z ≠ 0`; `a = −0` belongs to the left side of the cuts. -/
theorem acschPrecRound_eq_roundC {z : AzComplexFloat} (hz : z.toBig.isFinite = true) (h0 : toComplex z.toBig ≠ 0) :
    acschPrecRound z pRe pIm mRe mIm = fitC (roundC pRe pIm mRe mIm
        (if z.re.isNegZero then -(starRingEnd ℂ) (carccsch (toComplex z.toBig)) else carccsch (toComplex z.toBig))) pRe pIm mRe mIm
      z.re.signBit (!z.im.signBit) := by
  rw [acschPrecRound_eq _ _ _ _ _ (isZero_false_of_ne h0), show z.toCVal = CVal.ofComplex (toComplex z.toBig) from toCVal_of_isFinite hz, acsch_ofComplex h0]
  unfold CVal.ofComplex
  rw [negIf_coe]
  cases z.re.isNegZero
  · rfl
  · simp only [↓reduceIte]
    rw [roundC_eq, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, neg_neg]
    rfl

/-- **`acsch w`** is the fitted correct rounding, for a Gaussian rational `w ≠ 0`. -/
theorem acschGaussianRatPrecRound_eq {w : AzGaussianRat} (h0 : w ≠ 0) :
    acschGaussianRatPrecRound w pRe pIm mRe mIm = fitC (roundC pRe pIm mRe mIm (carccsch w.toComplex)) pRe pIm mRe mIm true true := by
  rw [acschGaussianRatPrecRound, ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), ite_eq_right h0, AzComplexBigExpFloat.acschGaussianRatPrecRound_eq_roundC _ _ _ _ h0]

/-- **`asech z`** is the fitted correct rounding of `CSpec.asech`, for all `z` except the zeros, on the side of a cut that the sign of a zero gives. -/
theorem asechPrecRound_eq (z : AzComplexFloat) (h0 : (z.re.isZero && z.im.isZero) = false) : asechPrecRound z pRe pIm mRe mIm
    = fitC (roundCVal pRe pIm mRe mIm ((CSpec.asech z.toCVal).1, negIf z.im.isNegZero (CSpec.asech z.toCVal).2)) pRe pIm mRe mIm
      true (!z.im.signBit) := by
  unfold asechPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), h0, ite_eq_right Bool.false_ne_true, recipAsinImRound_eq, toVal_abs,
    signedBy_eq_negIf pIm mIm (fun m => asechImRound_eq pIm m z.re.big z.im.big)]
  unfold CSpec.asech
  rw [ite_eq_right (toCVal_ne_zero h0)]
  rfl

/-- **`asech z` is correctly rounded** for a finite `z ≠ 0`; `b = −0` belongs to the lower side of the cuts. -/
theorem asechPrecRound_eq_roundC {z : AzComplexFloat} (hz : z.toBig.isFinite = true) (h0 : toComplex z.toBig ≠ 0) :
    asechPrecRound z pRe pIm mRe mIm = fitC (roundC pRe pIm mRe mIm
        (if z.im.isNegZero then (starRingEnd ℂ) (carcsech (toComplex z.toBig)) else carcsech (toComplex z.toBig))) pRe pIm mRe mIm
      true (!z.im.signBit) := by
  rw [asechPrecRound_eq _ _ _ _ _ (isZero_false_of_ne h0), show z.toCVal = CVal.ofComplex (toComplex z.toBig) from toCVal_of_isFinite hz, asech_ofComplex h0]
  unfold CVal.ofComplex
  rw [negIf_coe]
  cases z.im.isNegZero <;> rfl

/-- **`asech w`** is the fitted correct rounding, for a Gaussian rational `w ≠ 0`. -/
theorem asechGaussianRatPrecRound_eq {w : AzGaussianRat} (h0 : w ≠ 0) :
    asechGaussianRatPrecRound w pRe pIm mRe mIm = fitC (roundC pRe pIm mRe mIm (carcsech w.toComplex)) pRe pIm mRe mIm true true := by
  rw [asechGaussianRatPrecRound, AzComplexBigExpFloat.asechGaussianRatPrecRound_eq_roundC _ _ _ _ h0]

/-- **`acoth z`** is the fitted correct rounding of `CSpec.acoth`, for all `z`, on the side of a cut that the sign of a zero gives. -/
theorem acothPrecRound_eq (z : AzComplexFloat) : acothPrecRound z pRe pIm mRe mIm
    = fitC (roundCVal pRe pIm mRe mIm ((CSpec.acoth z.toCVal).1, negIf z.im.isNegZero (CSpec.acoth z.toCVal).2)) pRe pIm mRe mIm
      z.re.signBit (!z.im.signBit) := by
  unfold acothPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), recipAtanImRound_eq, recipAtanReFit_neg_eq]
  rfl

/-- **`acoth z` is correctly rounded** for a finite `z ≠ 0`, `z ≠ ±1`; `b = −0` belongs to the lower side of the cuts. -/
theorem acothPrecRound_eq_roundC {z : AzComplexFloat} (hz : z.toBig.isFinite = true) (h0 : toComplex z.toBig ≠ 0) (h1 : toComplex z.toBig ≠ 1) (h2 : toComplex z.toBig ≠ -1) :
    acothPrecRound z pRe pIm mRe mIm = fitC (roundC pRe pIm mRe mIm
        (if z.im.isNegZero then (starRingEnd ℂ) (carccoth (toComplex z.toBig)) else carccoth (toComplex z.toBig))) pRe pIm mRe mIm
      z.re.signBit (!z.im.signBit) := by
  rw [acothPrecRound_eq, show z.toCVal = CVal.ofComplex (toComplex z.toBig) from toCVal_of_isFinite hz, acoth_ofComplex h0 h1 h2]
  unfold CVal.ofComplex
  rw [negIf_coe]
  cases z.im.isNegZero <;> rfl

/-- **`acoth w`** is the fitted correct rounding, for a Gaussian rational `w ≠ 0`, `w ≠ ±1`. -/
theorem acothGaussianRatPrecRound_eq {w : AzGaussianRat} (h0 : w ≠ 0) (h1 : w.toComplex ≠ 1) (h2 : w.toComplex ≠ -1) :
    acothGaussianRatPrecRound w pRe pIm mRe mIm = fitC (roundC pRe pIm mRe mIm (carccoth w.toComplex)) pRe pIm mRe mIm true true := by
  rw [acothGaussianRatPrecRound, AzComplexBigExpFloat.acothGaussianRatPrecRound_eq_roundC _ _ _ _ h0 h1 h2]

end Azurite.AzComplexFloat
