/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.InvTrig
public import Azurite.AzComplexFloat.Equiv.RecipTrig
public import Azurite.AzComplexBigExpFloat.Equiv.InvTrig

@[expose] public section

/-!
# Correctness of `asin z`, `acos z` and `atan z` on `AzComplexFloat`

`asinPrecRound_eq`, `acosPrecRound_eq`, `atanPrecRound_eq`: for all `z` the results are the fitted correct roundings of the
specifications `CSpec.asin`, `CSpec.acos` and `CSpec.atan` of `AzComplexBigExpFloat/Equiv/InvTrig.lean`, where a zero with a minus sign
negates one part, the imaginary one for `b = −0` and the real one for `a = −0` in `atan`: the values on the other side of the branch
cuts, since `asin (conj z) = conj (asin z)` and `atan (−conj z) = −conj (atan z)`.

`…_eq_roundC`: for a finite `z` these are `carcsin z`, `carccos z` and `Complex.arctan z`, with these signs.
`…GaussianRatPrecRound_eq`: the same for a Gaussian rational.  The signs of exact zeros are definitions.
-/

namespace Azurite.AzComplexFloat

open AzBigExpFloat AzComplexBigExpFloat

/-- The negative for `s`. -/
noncomputable def negIf (s : Bool) (v : Option EReal) : Option EReal := if s then v.map (fun x => -x) else v

section

variable (p pRe pIm : ℕ) [NeZero p] [NeZero pRe] [NeZero pIm] (mRe mIm mode : RoundingMode)

theorem signedBy_eq_negIf {s : Bool} {f : RoundingMode → AzBigExpFloat × Ordering} {v : Option EReal}
    (hf : ∀ m, f m = roundVal p m v) : signedBy s f mode = roundVal p mode (negIf s v) := by
  unfold signedBy negRounded negIf
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hf mode
  · simp only [↓reduceIte]; rw [hf, roundVal_map_neg]

/-- **The imaginary part of `asin` and `acos`** is the fitted correct rounding. -/
theorem asinImFit_eq (neg : Bool) (a b : AzFloat) : asinImFit neg a b p mode
    = AzFloat.fitRange (roundVal p mode (negIf (neg != b.isNegZero) (CSpec.asinIm (a.big.toVal, b.big.toVal)))) p mode
      (neg != b.signBit) := by
  rw [asinImFit, signedBy_eq_negIf p mode (fun m => asinImRound_eq p m a.big b.big)]

/-- **The real part of `atan`** is the fitted correct rounding. -/
theorem atanReFit_eq (a b : AzFloat) : atanReFit a b p mode
    = AzFloat.fitRange (roundVal p mode (negIf a.isNegZero (CSpec.atanRe (a.big.toVal, b.big.toVal)))) p mode a.signBit := by
  rw [atanReFit, signedBy_eq_negIf p mode (fun m => atanReRound_eq p m a.big b.big)]

variable (z : AzComplexFloat)

/-- **`asin z`** is the fitted correct rounding of `CSpec.asin`, for all `z`, on the side of a cut that the sign of a zero gives. -/
theorem asinPrecRound_eq : asinPrecRound z pRe pIm mRe mIm
    = fitC (roundCVal pRe pIm mRe mIm ((CSpec.asin z.toCVal).1, negIf z.im.isNegZero (CSpec.asin z.toCVal).2)) pRe pIm mRe mIm
      z.re.signBit z.im.signBit := by
  unfold asinPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), asinReRound_eq, asinImFit_eq, Bool.false_bne, Bool.false_bne]
  rfl

/-- **`acos z`** is the fitted correct rounding of `CSpec.acos`, for all `z`, on the side of a cut that the sign of a zero gives. -/
theorem acosPrecRound_eq : acosPrecRound z pRe pIm mRe mIm
    = fitC (roundCVal pRe pIm mRe mIm ((CSpec.acos z.toCVal).1, negIf z.im.isNegZero (CSpec.acos z.toCVal).2)) pRe pIm mRe mIm
      true (!z.im.signBit) := by
  have h : negIf z.im.isNegZero (CSpec.acos z.toCVal).2
      = negIf (true != z.im.isNegZero) (CSpec.asinIm (z.re.big.toVal, z.im.big.toVal)) := by
    unfold negIf
    cases z.im.isNegZero
    · rfl
    · show ((CSpec.asinIm z.toCVal).map _).map _ = CSpec.asinIm z.toCVal
      cases CSpec.asinIm z.toCVal <;> simp
  unfold acosPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), acosReRound_eq, asinImFit_eq, h, Bool.true_bne z.im.signBit]
  rfl

/-- **`atan z`** is the fitted correct rounding of `CSpec.atan`, for all `z`, on the side of a cut that the sign of a zero gives. -/
theorem atanPrecRound_eq : atanPrecRound z pRe pIm mRe mIm
    = fitC (roundCVal pRe pIm mRe mIm (negIf z.re.isNegZero (CSpec.atan z.toCVal).1, (CSpec.atan z.toCVal).2)) pRe pIm mRe mIm
      z.re.signBit z.im.signBit := by
  unfold atanPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), atanReFit_eq, atanImRound_eq]
  rfl

variable {z}

theorem negIf_coe (s : Bool) (r : ℝ) : negIf s (some (r : EReal)) = some ((if s then -r else r : ℝ) : EReal) := by
  cases s
  · rfl
  · simp [negIf]

/-- **`asin z` is correctly rounded** for a finite `z`; `b = −0` belongs to the lower side of the cuts. -/
theorem asinPrecRound_eq_roundC (hz : z.toBig.isFinite = true) : asinPrecRound z pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm
        (if z.im.isNegZero then (starRingEnd ℂ) (carcsin (toComplex z.toBig)) else carcsin (toComplex z.toBig))) pRe pIm mRe mIm
      z.re.signBit z.im.signBit := by
  rw [asinPrecRound_eq, show z.toCVal = CVal.ofComplex (toComplex z.toBig) from toCVal_of_isFinite hz, asin_ofComplex]
  unfold CVal.ofComplex
  rw [negIf_coe]
  cases z.im.isNegZero <;> rfl

/-- **`acos z` is correctly rounded** for a finite `z`; `b = −0` belongs to the lower side of the cuts. -/
theorem acosPrecRound_eq_roundC (hz : z.toBig.isFinite = true) : acosPrecRound z pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm
        (if z.im.isNegZero then (starRingEnd ℂ) (carccos (toComplex z.toBig)) else carccos (toComplex z.toBig))) pRe pIm mRe mIm
      true (!z.im.signBit) := by
  rw [acosPrecRound_eq, show z.toCVal = CVal.ofComplex (toComplex z.toBig) from toCVal_of_isFinite hz, acos_ofComplex]
  unfold CVal.ofComplex
  rw [negIf_coe]
  cases z.im.isNegZero <;> rfl

/-- **`atan z` is correctly rounded** for a finite `z ≠ ±i`; `a = −0` belongs to the left side of the cuts. -/
theorem atanPrecRound_eq_roundC (hz : z.toBig.isFinite = true) (h1 : toComplex z.toBig ≠ Complex.I)
    (h2 : toComplex z.toBig ≠ -Complex.I) : atanPrecRound z pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm (if z.re.isNegZero then -(starRingEnd ℂ) (Complex.arctan (toComplex z.toBig))
        else Complex.arctan (toComplex z.toBig))) pRe pIm mRe mIm z.re.signBit z.im.signBit := by
  rw [atanPrecRound_eq, show z.toCVal = CVal.ofComplex (toComplex z.toBig) from toCVal_of_isFinite hz, atan_ofComplex h1 h2]
  unfold CVal.ofComplex
  rw [negIf_coe]
  cases z.re.isNegZero
  · rfl
  · simp only [↓reduceIte]
    rw [roundC_eq, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, neg_neg]
    rfl

variable (w : AzGaussianRat)

/-- **`asin w`** is the fitted correct rounding, for a Gaussian rational `w`. -/
theorem asinGaussianRatPrecRound_eq : asinGaussianRatPrecRound w pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm (carcsin w.toComplex)) pRe pIm mRe mIm true true := by
  rw [asinGaussianRatPrecRound, AzComplexBigExpFloat.asinGaussianRatPrecRound_eq_roundC]

/-- **`acos w`** is the fitted correct rounding, for a Gaussian rational `w`. -/
theorem acosGaussianRatPrecRound_eq : acosGaussianRatPrecRound w pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm (carccos w.toComplex)) pRe pIm mRe mIm true true := by
  rw [acosGaussianRatPrecRound, AzComplexBigExpFloat.acosGaussianRatPrecRound_eq_roundC]

/-- **`atan w`** is the fitted correct rounding, for a Gaussian rational `w ≠ ±i`. -/
theorem atanGaussianRatPrecRound_eq (h1 : w.toComplex ≠ Complex.I) (h2 : w.toComplex ≠ -Complex.I) :
    atanGaussianRatPrecRound w pRe pIm mRe mIm
      = fitC (roundC pRe pIm mRe mIm (Complex.arctan w.toComplex)) pRe pIm mRe mIm true true := by
  rw [atanGaussianRatPrecRound, AzComplexBigExpFloat.atanGaussianRatPrecRound_eq_roundC _ _ _ _ w h1 h2]

end

end Azurite.AzComplexFloat
