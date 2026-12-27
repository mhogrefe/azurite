/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.RecipHyp
public import Azurite.AzComplexFloat.Equiv.RecipTrig
public import Azurite.AzComplexBigExpFloat.Equiv.RecipHyp

@[expose] public section

/-!
# Correctness of `sech z`, `csch z` and `coth z` on `AzComplexFloat`

`sechPrecRound_eq`, `cschPrecRound_eq`, `cothPrecRound_eq`: the results are the fitted correct roundings of the specifications
`CSpec.sech`, `CSpec.csch` and `CSpec.coth` of `AzComplexBigExpFloat/Equiv/RecipHyp.lean`, for all `z` except the poles `±0 ± 0i` of the
last two (`…_of_isZero`).  For a finite `z` these are `1/cosh z`, `1/sinh z` and `cosh z/sinh z` (`…_eq_roundC`).
`sechGaussianRatPrecRound_eq`, …: the same for a Gaussian rational.  The signs of exact zeros are definitions.
-/

namespace Azurite.AzComplexFloat

open AzBigExpFloat AzComplexBigExpFloat

section

variable (p pRe pIm : ℕ) [NeZero p] [NeZero pRe] [NeZero pIm] (mRe mIm mode : RoundingMode)

/-- **The real part of `coth`** is the fitted correct rounding of the rule. -/
theorem cothReFit_eq (a b : AzFloat) : cothReFit a b p mode
    = AzFloat.fitRange (roundVal p mode (CSpec.cotPartOf true b.big.toVal a.big.toVal)) p mode a.signBit := by
  rw [cothReFit, cotRulePart_eq]

/-- The negative of `cotPart false` falls too. -/
theorem neg_cotPart_decays {b : ℝ} (hb : Real.sin b * Real.cos b ≠ 0) (x y : ℝ)
    (h : (1 ≤ x ∧ x ≤ y) ∨ (y ≤ x ∧ x ≤ -1)) :
    (0 < -cotPart false b y ∧ -cotPart false b y ≤ -cotPart false b x) ∨
      (-cotPart false b y < 0 ∧ -cotPart false b x ≤ -cotPart false b y) := by
  rcases cotPart_decays hb x y h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨by linarith, by linarith⟩
  · exact Or.inl ⟨by linarith, by linarith⟩

/-- **The imaginary part of `coth`** is the fitted correct rounding of the rule. -/
theorem cothImFit_eq (a b : AzFloat) : cothImFit a b p mode
    = AzFloat.fitRange (roundVal p mode ((CSpec.cotPartOf false b.big.toVal a.big.toVal).map fun x => -x)) p mode
      (!tanhImZeroSign b) := by
  have hf : ∀ x : AzBigExpFloat, negRounded (cotRulePart false b.big x p (-mode))
      = roundVal p mode ((CSpec.cotPartOf false b.big.toVal x.toVal).map fun x => -x) := fun x => by
    rw [cotRulePart_eq, roundVal_map_neg]; rfl
  unfold cothImFit
  dsimp only
  by_cases hc : (a.big.isNormal && b.big.isNormal) = true
  swap
  · rw [ite_eq_right hc, hf]
  rw [ite_eq_left hc]
  rw [Bool.and_eq_true] at hc
  obtain ⟨ha, hb⟩ := hc
  have hval : ∀ x : AzBigExpFloat, x.isNormal = true → (CSpec.cotPartOf false b.big.toVal x.toVal).map (fun x => -x)
      = some ((-cotPart false (fval b.big) (fval x) : ℝ) : EReal) := fun x hx => by
    rw [toVal_of_isFinite ((isNormal_iff_isFinite_ne_zero _).mp hb).1,
      toVal_of_isFinite ((isNormal_iff_isFinite_ne_zero x).mp hx).1, cotPartOf_coe _ (Or.inl (fval_normal_ne_zero hb)),
      Option.map_some, EReal.coe_neg]
  rw [fitDecay_eq p mode (g := fun x => -cotPart false (fval b.big) x) (fun x hx => by rw [hf, hval x hx])
    (neg_cotPart_decays (mul_ne_zero (sin_fval_ne_zero hb) (cos_fval_ne_zero hb))) ha, hval _ ha]
  exact (AzFloat.fitRange_roundVal_sign p mode
    (neg_ne_zero.mpr (irrational_recipPart_fval true false hb ha).2.ne_zero) _).symm

/-- **The imaginary part of `coth`** is the fitted correct rounding at rationals. -/
theorem cothRatImFit_eq (a b : AzRat) : cothRatImFit a b p mode = AzFloat.fitRange (roundVal p mode
    ((CSpec.cotPartOf false (some ((b.toRat : ℝ) : EReal)) (some ((a.toRat : ℝ) : EReal))).map fun x => -x)) p mode true := by
  have hf : ∀ x : AzRat, negRounded (cotRatPart false b x p (-mode))
      = roundVal p mode ((CSpec.cotPartOf false (some ((b.toRat : ℝ) : EReal)) (some ((x.toRat : ℝ) : EReal))).map
        fun x => -x) := fun x => by
    rw [cotRatPart_eq, roundVal_map_neg]; rfl
  unfold cothRatImFit
  dsimp only
  by_cases hc : b.num = 0 ∨ a.num = 0
  · rw [ite_eq_left hc, hf]
  rw [ite_eq_right hc]
  rw [not_or] at hc
  have hb : (b.toRat : ℝ) ≠ 0 := by exact_mod_cast toRat_ne_zero hc.1
  have hval : ∀ x : AzRat,
      (CSpec.cotPartOf false (some ((b.toRat : ℝ) : EReal)) (some ((x.toRat : ℝ) : EReal))).map (fun x => -x)
        = some ((-cotPart false (b.toRat : ℝ) (x.toRat : ℝ) : ℝ) : EReal) := fun x => by
    rw [cotPartOf_coe _ (Or.inl hb), Option.map_some, EReal.coe_neg]
  rw [fitDecayRat_eq p mode (g := fun x => -cotPart false (b.toRat : ℝ) x) (fun x => by rw [hf, hval])
    (neg_cotPart_decays (mul_ne_zero (irrational_sin_rat (toRat_ne_zero hc.1)).ne_zero
      (irrational_cos_rat (toRat_ne_zero hc.1)).ne_zero)) a, hval]

variable (z : AzComplexFloat)

/-- **`sech z`** is the fitted correct rounding of `CSpec.sech`, for all `z`. -/
theorem sechPrecRound_eq : sechPrecRound z pRe pIm mRe mIm
    = fitC (liftC CSpec.sech z.toBig pRe pIm mRe mIm) pRe pIm mRe mIm (recipZeroSign false false false z.im z.re)
      (recipZeroSign false true true z.im z.re) := by
  unfold sechPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), recipPartFit_eq, recipPartFit_eq]
  rfl

/-- **`sech z` is correctly rounded** for a finite `z`. -/
theorem sechPrecRound_eq_roundC (hz : z.toBig.isFinite = true) : sechPrecRound z pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm ((Complex.cosh (toComplex z.toBig))⁻¹)) pRe pIm mRe mIm
      (recipZeroSign false false false z.im z.re) (recipZeroSign false true true z.im z.re) := by
  rw [sechPrecRound_eq, ← AzComplexBigExpFloat.sechPrecRound_eq_liftC,
    AzComplexBigExpFloat.sechPrecRound_eq_roundC pRe pIm mRe mIm hz]

/-- **`csch z`** is the fitted correct rounding of `CSpec.csch`, for all `z` but the zeros. -/
theorem cschPrecRound_eq (h0 : (z.re.isZero && z.im.isZero) = false) : cschPrecRound z pRe pIm mRe mIm
    = fitC (liftC CSpec.csch z.toBig pRe pIm mRe mIm) pRe pIm mRe mIm (recipZeroSign true true false z.im z.re)
      (recipZeroSign true false true z.im z.re) := by
  unfold cschPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), h0, ite_eq_right Bool.false_ne_true, recipPartFit_eq, recipPartFit_eq]
  rfl

/-- **The pole**: `csch (±0 ± 0i) = ±∞ + NaN i`, with the sign of the real part. -/
theorem cschPrecRound_of_isZero (h0 : (z.re.isZero && z.im.isZero) = true) : cschPrecRound z pRe pIm mRe mIm
    = pair (.infinity z.re.signBit, .eq) (.nan, .eq) := by
  unfold cschPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), h0, ite_eq_left rfl]

/-- **`csch z` is correctly rounded** for a finite `z` that is not a zero. -/
theorem cschPrecRound_eq_roundC (hz : z.toBig.isFinite = true) (h0 : (z.re.isZero && z.im.isZero) = false) : cschPrecRound z pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm ((Complex.sinh (toComplex z.toBig))⁻¹)) pRe pIm mRe mIm
      (recipZeroSign true true false z.im z.re) (recipZeroSign true false true z.im z.re) := by
  rw [cschPrecRound_eq _ _ _ _ _ h0, ← AzComplexBigExpFloat.cschPrecRound_eq_liftC,
    AzComplexBigExpFloat.cschPrecRound_eq_roundC pRe pIm mRe mIm hz (toComplex_ne_zero hz h0)]

/-- **`coth z`** is the fitted correct rounding of `CSpec.coth`, for all `z` but the zeros. -/
theorem cothPrecRound_eq (h0 : (z.re.isZero && z.im.isZero) = false) : cothPrecRound z pRe pIm mRe mIm
    = fitC (liftC CSpec.coth z.toBig pRe pIm mRe mIm) pRe pIm mRe mIm z.re.signBit
      (!tanhImZeroSign z.im) := by
  unfold cothPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), h0, ite_eq_right Bool.false_ne_true, cothReFit_eq, cothImFit_eq]
  rfl

/-- **The pole**: `coth (±0 ± 0i) = ±∞ + NaN i`, with the sign of the real part. -/
theorem cothPrecRound_of_isZero (h0 : (z.re.isZero && z.im.isZero) = true) : cothPrecRound z pRe pIm mRe mIm
    = pair (.infinity z.re.signBit, .eq) (.nan, .eq) := by
  unfold cothPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), h0, ite_eq_left rfl]

/-- **`coth z` is correctly rounded** for a finite `z` that is not a zero. -/
theorem cothPrecRound_eq_roundC (hz : z.toBig.isFinite = true) (h0 : (z.re.isZero && z.im.isZero) = false) : cothPrecRound z pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm (Complex.cosh (toComplex z.toBig) / Complex.sinh (toComplex z.toBig))) pRe pIm mRe mIm
      z.re.signBit (!tanhImZeroSign z.im) := by
  rw [cothPrecRound_eq _ _ _ _ _ h0, ← AzComplexBigExpFloat.cothPrecRound_eq_liftC,
    AzComplexBigExpFloat.cothPrecRound_eq_roundC pRe pIm mRe mIm hz (toComplex_ne_zero hz h0)]

variable (w : AzGaussianRat)

/-- **`sech w`** is the fitted correct rounding, for a Gaussian rational `w`. -/
theorem sechGaussianRatPrecRound_eq : sechGaussianRatPrecRound w pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm ((Complex.cosh w.toComplex)⁻¹)) pRe pIm mRe mIm true true := by
  rw [← AzComplexBigExpFloat.sechGaussianRatPrecRound_eq_roundC pRe pIm mRe mIm w,
    AzComplexBigExpFloat.sechGaussianRatPrecRound_eq]
  unfold sechGaussianRatPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), recipRatPartFit_eq, recipRatPartFit_eq]
  rfl

/-- **`csch w`** is the fitted correct rounding, for a Gaussian rational `w` that is not `0`. -/
theorem cschGaussianRatPrecRound_eq (h0 : w.toComplex ≠ 0) : cschGaussianRatPrecRound w pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm ((Complex.sinh w.toComplex)⁻¹)) pRe pIm mRe mIm true true := by
  rw [← AzComplexBigExpFloat.cschGaussianRatPrecRound_eq_roundC pRe pIm mRe mIm w h0,
    AzComplexBigExpFloat.cschGaussianRatPrecRound_eq]
  unfold cschGaussianRatPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), ite_eq_right (fun h => num_of_ne_zero h0 ⟨h.2, h.1⟩), recipRatPartFit_eq, recipRatPartFit_eq]
  rfl

/-- **`coth w`** is the fitted correct rounding, for a Gaussian rational `w` that is not `0`. -/
theorem cothGaussianRatPrecRound_eq (h0 : w.toComplex ≠ 0) : cothGaussianRatPrecRound w pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm (Complex.cosh w.toComplex / Complex.sinh w.toComplex)) pRe pIm mRe mIm true true := by
  rw [← AzComplexBigExpFloat.cothGaussianRatPrecRound_eq_roundC pRe pIm mRe mIm w h0,
    AzComplexBigExpFloat.cothGaussianRatPrecRound_eq]
  unfold cothGaussianRatPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), ite_eq_right (fun h => num_of_ne_zero h0 ⟨h.2, h.1⟩), cotRatPart_eq, cothRatImFit_eq]
  rfl

end

end Azurite.AzComplexFloat
