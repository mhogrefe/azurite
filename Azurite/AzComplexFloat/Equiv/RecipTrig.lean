/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.RecipTrig
public import Azurite.AzComplexFloat.Equiv.TrigGaussianRat
public import Azurite.AzComplexBigExpFloat.Equiv.RecipTrigGaussianRat

@[expose] public section

/-!
# Correctness of `sec z`, `csc z` and `cot z` on `AzComplexFloat`

`secPrecRound_eq`, `cscPrecRound_eq`, `cotPrecRound_eq`: the results are the fitted correct roundings of the specifications
`CSpec.sec`, `CSpec.csc` and `CSpec.cot` of `AzComplexBigExpFloat/Equiv/RecipTrig.lean`, for all `z` except the poles `±0 ± 0i` of the
last two (`cscPrecRound_of_isZero`, `cotPrecRound_of_isZero`).  For a finite `z` these are `1/cos z`, `1/sin z` and `cos z/sin z`
(`…_eq_roundC`).  `secGaussianRatPrecRound_eq`, …: the same for a Gaussian rational.  The signs of exact zeros are definitions.
-/

namespace Azurite.AzComplexFloat

open AzBigExpFloat AzComplexBigExpFloat

section

variable (p pRe pIm : ℕ) [NeZero p] [NeZero pRe] [NeZero pIm] (mRe mIm mode : RoundingMode)

/-! ### The parts fall with `|y|` -/

/-- `h(y) / (t² + sinh² y)` is positive and falls for `y ≥ 1` if `t² ≤ 1`, where `h` is the hyperbolic sine or cosine. -/
theorem hyp_quot_decays (sh : Bool) {t x y : ℝ} (ht : t ^ 2 ≤ 1) (hx : 1 ≤ x) (hxy : x ≤ y) :
    0 < (if sh then Real.sinh y else Real.cosh y) / (t ^ 2 + Real.sinh y ^ 2) ∧
      (if sh then Real.sinh y else Real.cosh y) / (t ^ 2 + Real.sinh y ^ 2)
        ≤ (if sh then Real.sinh x else Real.cosh x) / (t ^ 2 + Real.sinh x ^ 2) := by
  have h1 : 1 ≤ Real.sinh x := hx.trans (Real.self_le_sinh_iff.mpr (by linarith))
  have h2 : Real.sinh x ≤ Real.sinh y := Real.sinh_le_sinh.mpr hxy
  have c1 := Real.cosh_sq x
  have c2 := Real.cosh_sq y
  have p1 := Real.cosh_pos x
  have p2 := Real.cosh_pos y
  have h3 : Real.cosh x ≤ Real.cosh y := by
    rw [Real.cosh_le_cosh, abs_of_pos (by linarith), abs_of_pos (by linarith)]; exact hxy
  have t0 := sq_nonneg t
  generalize Real.sinh x = S at *
  generalize Real.sinh y = T at *
  generalize Real.cosh x = C at *
  generalize Real.cosh y = D at *
  have hS : 0 < t ^ 2 + S ^ 2 := by positivity
  have hT : 0 < t ^ 2 + T ^ 2 := by have : 0 < T := by linarith
                                    positivity
  cases sh <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · refine ⟨div_pos p2 hT, ?_⟩
    rw [div_le_div_iff₀ hT hS]
    have e : C * (t ^ 2 + T ^ 2) - D * (t ^ 2 + S ^ 2) = (D - C) * (C * D + (1 - t ^ 2)) := by
      linear_combination -C * c2 + D * c1
    have : 0 ≤ (D - C) * (C * D + (1 - t ^ 2)) :=
      mul_nonneg (by linarith) (add_nonneg (mul_pos p1 p2).le (by linarith))
    linarith
  · refine ⟨div_pos (by linarith) hT, ?_⟩
    rw [div_le_div_iff₀ hT hS]
    have e : S * (t ^ 2 + T ^ 2) - T * (t ^ 2 + S ^ 2) = (T - S) * (S * T - t ^ 2) := by ring
    have : 0 ≤ (T - S) * (S * T - t ^ 2) := mul_nonneg (by linarith) (by nlinarith)
    linarith

/-- The magnitudes of the parts of `sec` and `csc` fall with `|y|`. -/
theorem recipPart_decays (cs im : Bool) {a c : ℝ} (hc : c ≠ 0) (x y : ℝ)
    (h : (1 ≤ x ∧ x ≤ y) ∨ (y ≤ x ∧ x ≤ -1)) :
    let g := fun y => c * ((if im then Real.sinh y else Real.cosh y)
      / ((if cs then Real.sin a else Real.cos a) ^ 2 + Real.sinh y ^ 2))
    (0 < g y ∧ g y ≤ g x) ∨ (g y < 0 ∧ g x ≤ g y) := by
  have ht : (if cs then Real.sin a else Real.cos a) ^ 2 ≤ 1 := by
    cases cs
    · exact Real.cos_sq_le_one a
    · exact Real.sin_sq_le_one a
  dsimp only
  -- the quotients at `x` and `y` have the same sign, and the one at `y` is smaller
  have key : (0 < (if im then Real.sinh y else Real.cosh y) / ((if cs then Real.sin a else Real.cos a) ^ 2 + Real.sinh y ^ 2)
        ∧ (if im then Real.sinh y else Real.cosh y) / ((if cs then Real.sin a else Real.cos a) ^ 2 + Real.sinh y ^ 2)
          ≤ (if im then Real.sinh x else Real.cosh x) / ((if cs then Real.sin a else Real.cos a) ^ 2 + Real.sinh x ^ 2)) ∨
      ((if im then Real.sinh y else Real.cosh y) / ((if cs then Real.sin a else Real.cos a) ^ 2 + Real.sinh y ^ 2) < 0
        ∧ (if im then Real.sinh x else Real.cosh x) / ((if cs then Real.sin a else Real.cos a) ^ 2 + Real.sinh x ^ 2)
          ≤ (if im then Real.sinh y else Real.cosh y) / ((if cs then Real.sin a else Real.cos a) ^ 2 + Real.sinh y ^ 2)) := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (hyp_quot_decays im ht h1 h2)
    · obtain ⟨k1, k2⟩ := hyp_quot_decays im ht (x := -x) (y := -y) (by linarith) (by linarith)
      rw [Real.sinh_neg, Real.sinh_neg, Real.cosh_neg, Real.cosh_neg, neg_sq, neg_sq] at k2
      rw [Real.sinh_neg, Real.cosh_neg, neg_sq] at k1
      cases im
      · exact Or.inl ⟨k1, k2⟩
      · simp only [↓reduceIte, neg_div] at k1 k2 ⊢
        exact Or.inr ⟨by linarith, by linarith⟩
  rcases lt_or_gt_of_ne hc with hc | hc
  · rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨mul_neg_of_neg_of_pos hc h1, mul_le_mul_of_nonpos_left h2 hc.le⟩
    · exact Or.inl ⟨mul_pos_of_neg_of_neg hc h1, mul_le_mul_of_nonpos_left h2 hc.le⟩
  · rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨mul_pos hc h1, mul_le_mul_of_nonneg_left h2 hc.le⟩
    · exact Or.inr ⟨mul_neg_of_pos_of_neg hc h1, mul_le_mul_of_nonneg_left h2 hc.le⟩

/-- The real part of `cot` falls with `|y|`. -/
theorem cotPart_decays {a : ℝ} (ha : Real.sin a * Real.cos a ≠ 0) (x y : ℝ)
    (h : (1 ≤ x ∧ x ≤ y) ∨ (y ≤ x ∧ x ≤ -1)) :
    (0 < cotPart false a y ∧ cotPart false a y ≤ cotPart false a x) ∨
      (cotPart false a y < 0 ∧ cotPart false a x ≤ cotPart false a y) := by
  have h1 : Real.sin (a + Real.pi / 2) * Real.cos (a + Real.pi / 2) ≠ 0 := by
    rw [Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, mul_neg, neg_ne_zero, mul_comm]; exact ha
  rw [(cotPart_eq_tanhPart a y).2, (cotPart_eq_tanhPart a x).2]
  rcases tanhPart_decays h1 x y (away_of_one h) with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact Or.inr ⟨by linarith, by linarith⟩
  · exact Or.inl ⟨by linarith, by linarith⟩

theorem recipPart_eq_mul (cs im ng : Bool) (a y : ℝ) :
    (if ng then -recipPart cs im a y else recipPart cs im a y)
      = ((if ng then -1 else 1) * if (cs != im) then Real.sin a else Real.cos a)
        * ((if im then Real.sinh y else Real.cosh y) / ((if cs then Real.sin a else Real.cos a) ^ 2 + Real.sinh y ^ 2)) := by
  unfold recipPart
  cases ng <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

/-! ### Floats -/

/-- **Every part of `sec` and `csc`** is the fitted correct rounding of the rule. -/
theorem recipPartFit_eq (cs im ng : Bool) (a b : AzFloat) : recipPartFit cs im ng a b p mode
    = AzFloat.fitRange (roundVal p mode (if ng then (CSpec.secCsc cs im a.big.toVal b.big.toVal).map fun x => -x
        else CSpec.secCsc cs im a.big.toVal b.big.toVal)) p mode (recipZeroSign cs im ng a b) := by
  have hfy : ∀ y : AzBigExpFloat,
      (if ng then negRounded (recipRulePart cs im a.big y p (-mode)) else recipRulePart cs im a.big y p mode)
        = roundVal p mode (if ng then (CSpec.secCsc cs im a.big.toVal y.toVal).map fun x => -x
          else CSpec.secCsc cs im a.big.toVal y.toVal) := fun y => by
    cases ng
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact recipRulePart_eq cs im a.big y p mode
    · simp only [↓reduceIte]
      rw [recipRulePart_eq, roundVal_map_neg]
      rfl
  unfold recipPartFit
  dsimp only
  by_cases hc : (a.big.isNormal && b.big.isNormal) = true
  swap
  · rw [ite_eq_right hc, hfy]
  rw [ite_eq_left hc]
  rw [Bool.and_eq_true] at hc
  obtain ⟨ha, hb⟩ := hc
  have hval : ∀ y : AzBigExpFloat, y.isNormal = true →
      (if ng then (CSpec.secCsc cs im a.big.toVal y.toVal).map fun x => -x else CSpec.secCsc cs im a.big.toVal y.toVal)
        = some (((if ng then -recipPart cs im (fval a.big) (fval y) else recipPart cs im (fval a.big) (fval y)) : ℝ) : EReal) :=
    fun y hy => by
      rw [toVal_of_isFinite ((isNormal_iff_isFinite_ne_zero _).mp ha).1,
        toVal_of_isFinite ((isNormal_iff_isFinite_ne_zero y).mp hy).1, secCsc_coe _ _ (fun _ => Or.inl (fval_normal_ne_zero ha))]
      cases ng <;> simp
  have hT : (if (cs != im) then Real.sin (fval a.big) else Real.cos (fval a.big)) ≠ 0 := by
    split_ifs
    · exact sin_fval_ne_zero ha
    · exact cos_fval_ne_zero ha
  have hσ : (if ng then -1 else 1 : ℝ) ≠ 0 := by split_ifs <;> norm_num
  rw [fitDecay_eq p mode (g := fun y => if ng then -recipPart cs im (fval a.big) y else recipPart cs im (fval a.big) y)
    (fun y hy => by rw [hfy, hval y hy]) (fun x y h => ?_) hb, hval _ hb]
  · refine (AzFloat.fitRange_roundVal_sign p mode ?_ _).symm
    have := (irrational_recipPart_fval cs im ha hb).1.ne_zero
    split_ifs
    · exact neg_ne_zero.mpr this
    · exact this
  · simp only [recipPart_eq_mul]
    exact recipPart_decays cs im (mul_ne_zero hσ hT) x y h

/-- **The real part of `cot`** is the fitted correct rounding of the rule. -/
theorem cotReFit_eq (a b : AzFloat) : cotReFit a b p mode
    = AzFloat.fitRange (roundVal p mode (CSpec.cotPartOf false a.big.toVal b.big.toVal)) p mode (tanhImZeroSign a) := by
  unfold cotReFit
  by_cases hc : (a.big.isNormal && b.big.isNormal) = true
  swap
  · rw [ite_eq_right hc, cotRulePart_eq]
  rw [ite_eq_left hc]
  rw [Bool.and_eq_true] at hc
  obtain ⟨ha, hb⟩ := hc
  have hval : ∀ y : AzBigExpFloat, y.isNormal = true → CSpec.cotPartOf false a.big.toVal y.toVal
      = some ((cotPart false (fval a.big) (fval y) : ℝ) : EReal) := fun y hy => by
    rw [toVal_of_isFinite ((isNormal_iff_isFinite_ne_zero _).mp ha).1,
      toVal_of_isFinite ((isNormal_iff_isFinite_ne_zero y).mp hy).1, cotPartOf_coe _ (Or.inl (fval_normal_ne_zero ha))]
  rw [fitDecay_eq p mode (g := fun y => cotPart false (fval a.big) y) (fun y hy => by rw [cotRulePart_eq, hval y hy])
    (cotPart_decays (mul_ne_zero (sin_fval_ne_zero ha) (cos_fval_ne_zero ha))) hb, hval _ hb]
  exact (AzFloat.fitRange_roundVal_sign p mode (irrational_recipPart_fval true false ha hb).2.ne_zero _).symm

/-- **The imaginary part of `cot`** is the fitted correct rounding of the rule. -/
theorem cotImFit_eq (a b : AzFloat) : cotImFit a b p mode
    = AzFloat.fitRange (roundVal p mode ((CSpec.cotPartOf true a.big.toVal b.big.toVal).map fun x => -x)) p mode
      (!b.signBit) := by
  unfold cotImFit
  rw [cotRulePart_eq, roundVal_map_neg]
  rfl

variable (z : AzComplexFloat)

theorem toComplex_ne_zero {z : AzComplexFloat} (hz : z.toBig.isFinite = true) (h0 : (z.re.isZero && z.im.isZero) = false) :
    toComplex z.toBig ≠ 0 := fun h => by
  obtain ⟨h1, h2⟩ := (AzComplexBigExpFloat.isFinite_iff _).mp hz
  have key : ∀ x : AzFloat, x.big.isFinite = true → fval x.big = 0 → x.isZero = true := fun x hx h' => by
    have : x.big = .zero := by
      by_contra hne
      exact fval_normal_ne_zero ((isNormal_iff_isFinite_ne_zero _).mpr ⟨hx, hne⟩) h'
    simp [AzFloat.isZero, this]
  rw [key _ h1 (congrArg Complex.re h), key _ h2 (congrArg Complex.im h)] at h0
  exact absurd h0 (by simp)

/-- **`sec z`** is the fitted correct rounding of `CSpec.sec`, for all `z`. -/
theorem secPrecRound_eq : secPrecRound z pRe pIm mRe mIm
    = fitC (liftC CSpec.sec z.toBig pRe pIm mRe mIm) pRe pIm mRe mIm (recipZeroSign false false false z.re z.im)
      (recipZeroSign false true false z.re z.im) := by
  unfold secPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), recipPartFit_eq, recipPartFit_eq]
  rfl

/-- **`sec z` is correctly rounded** for a finite `z`. -/
theorem secPrecRound_eq_roundC (hz : z.toBig.isFinite = true) : secPrecRound z pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm ((Complex.cos (toComplex z.toBig))⁻¹)) pRe pIm mRe mIm
      (recipZeroSign false false false z.re z.im) (recipZeroSign false true false z.re z.im) := by
  rw [secPrecRound_eq, ← AzComplexBigExpFloat.secPrecRound_eq_liftC,
    AzComplexBigExpFloat.secPrecRound_eq_roundC pRe pIm mRe mIm hz]

/-- **`csc z`** is the fitted correct rounding of `CSpec.csc`, for all `z` but the zeros. -/
theorem cscPrecRound_eq (h0 : (z.re.isZero && z.im.isZero) = false) : cscPrecRound z pRe pIm mRe mIm
    = fitC (liftC CSpec.csc z.toBig pRe pIm mRe mIm) pRe pIm mRe mIm (recipZeroSign true false false z.re z.im)
      (recipZeroSign true true true z.re z.im) := by
  unfold cscPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), h0, ite_eq_right Bool.false_ne_true, recipPartFit_eq, recipPartFit_eq]
  rfl

/-- **The pole**: `csc (±0 ± 0i) = ±∞ + NaN i`, with the sign of the real part. -/
theorem cscPrecRound_of_isZero (h0 : (z.re.isZero && z.im.isZero) = true) : cscPrecRound z pRe pIm mRe mIm
    = pair (.infinity z.re.signBit, .eq) (.nan, .eq) := by
  unfold cscPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), h0, ite_eq_left rfl]

/-- **`csc z` is correctly rounded** for a finite `z` that is not a zero. -/
theorem cscPrecRound_eq_roundC (hz : z.toBig.isFinite = true) (h0 : (z.re.isZero && z.im.isZero) = false) : cscPrecRound z pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm ((Complex.sin (toComplex z.toBig))⁻¹)) pRe pIm mRe mIm
      (recipZeroSign true false false z.re z.im) (recipZeroSign true true true z.re z.im) := by
  rw [cscPrecRound_eq _ _ _ _ _ h0, ← AzComplexBigExpFloat.cscPrecRound_eq_liftC,
    AzComplexBigExpFloat.cscPrecRound_eq_roundC pRe pIm mRe mIm hz (toComplex_ne_zero hz h0)]

/-- **`cot z`** is the fitted correct rounding of `CSpec.cot`, for all `z` but the zeros. -/
theorem cotPrecRound_eq (h0 : (z.re.isZero && z.im.isZero) = false) : cotPrecRound z pRe pIm mRe mIm
    = fitC (liftC CSpec.cot z.toBig pRe pIm mRe mIm) pRe pIm mRe mIm (tanhImZeroSign z.re)
      (!z.im.signBit) := by
  unfold cotPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), h0, ite_eq_right Bool.false_ne_true, cotReFit_eq, cotImFit_eq]
  rfl

/-- **The pole**: `cot (±0 ± 0i) = ±∞ + NaN i`, with the sign of the real part. -/
theorem cotPrecRound_of_isZero (h0 : (z.re.isZero && z.im.isZero) = true) : cotPrecRound z pRe pIm mRe mIm
    = pair (.infinity z.re.signBit, .eq) (.nan, .eq) := by
  unfold cotPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), h0, ite_eq_left rfl]

/-- **`cot z` is correctly rounded** for a finite `z` that is not a zero. -/
theorem cotPrecRound_eq_roundC (hz : z.toBig.isFinite = true) (h0 : (z.re.isZero && z.im.isZero) = false) : cotPrecRound z pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm (Complex.cos (toComplex z.toBig) / Complex.sin (toComplex z.toBig))) pRe pIm mRe mIm
      (tanhImZeroSign z.re) (!z.im.signBit) := by
  rw [cotPrecRound_eq _ _ _ _ _ h0, ← AzComplexBigExpFloat.cotPrecRound_eq_liftC,
    AzComplexBigExpFloat.cotPrecRound_eq_roundC pRe pIm mRe mIm hz (toComplex_ne_zero hz h0)]

/-! ### Gaussian rationals -/

/-- **Every part of `sec` and `csc`** is the fitted correct rounding at rationals. -/
theorem recipRatPartFit_eq (cs im ng : Bool) (a b : AzRat) : recipRatPartFit cs im ng a b p mode
    = AzFloat.fitRange (roundVal p mode (if ng then
        (CSpec.secCsc cs im (some ((a.toRat : ℝ) : EReal)) (some ((b.toRat : ℝ) : EReal))).map fun x => -x
        else CSpec.secCsc cs im (some ((a.toRat : ℝ) : EReal)) (some ((b.toRat : ℝ) : EReal)))) p mode true := by
  have hfy : ∀ y : AzRat,
      (if ng then negRounded (recipRatPart cs im a y p (-mode)) else recipRatPart cs im a y p mode)
        = roundVal p mode (if ng then
          (CSpec.secCsc cs im (some ((a.toRat : ℝ) : EReal)) (some ((y.toRat : ℝ) : EReal))).map fun x => -x
          else CSpec.secCsc cs im (some ((a.toRat : ℝ) : EReal)) (some ((y.toRat : ℝ) : EReal))) := fun y => by
    cases ng
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact recipRatPart_eq cs im a y p mode
    · simp only [↓reduceIte]
      rw [recipRatPart_eq, roundVal_map_neg]
      rfl
  unfold recipRatPartFit
  dsimp only
  by_cases hc : a.num = 0 ∨ b.num = 0
  · rw [ite_eq_left hc, hfy]
  rw [ite_eq_right hc]
  rw [not_or] at hc
  have ha : (a.toRat : ℝ) ≠ 0 := by exact_mod_cast toRat_ne_zero hc.1
  have hval : ∀ y : AzRat, (if ng then
      (CSpec.secCsc cs im (some ((a.toRat : ℝ) : EReal)) (some ((y.toRat : ℝ) : EReal))).map fun x => -x
      else CSpec.secCsc cs im (some ((a.toRat : ℝ) : EReal)) (some ((y.toRat : ℝ) : EReal)))
        = some (((if ng then -recipPart cs im (a.toRat : ℝ) (y.toRat : ℝ) else recipPart cs im (a.toRat : ℝ) (y.toRat : ℝ)) : ℝ)
          : EReal) := fun y => by
    rw [secCsc_coe _ _ (fun _ => Or.inl ha)]
    cases ng <;> simp
  have hT : (if (cs != im) then Real.sin (a.toRat : ℝ) else Real.cos (a.toRat : ℝ)) ≠ 0 := by
    split_ifs
    · exact (irrational_sin_rat (toRat_ne_zero hc.1)).ne_zero
    · exact (irrational_cos_rat (toRat_ne_zero hc.1)).ne_zero
  have hσ : (if ng then -1 else 1 : ℝ) ≠ 0 := by split_ifs <;> norm_num
  rw [fitDecayRat_eq p mode (g := fun y => if ng then -recipPart cs im (a.toRat : ℝ) y else recipPart cs im (a.toRat : ℝ) y)
    (fun y => by rw [hfy, hval y]) (fun x y h => ?_) b, hval]
  simp only [recipPart_eq_mul]
  exact recipPart_decays cs im (mul_ne_zero hσ hT) x y h

/-- **The real part of `cot`** is the fitted correct rounding at rationals. -/
theorem cotRatReFit_eq (a b : AzRat) : cotRatReFit a b p mode = AzFloat.fitRange (roundVal p mode
    (CSpec.cotPartOf false (some ((a.toRat : ℝ) : EReal)) (some ((b.toRat : ℝ) : EReal)))) p mode true := by
  unfold cotRatReFit
  by_cases hc : a.num = 0 ∨ b.num = 0
  · rw [ite_eq_left hc, cotRatPart_eq]
  rw [ite_eq_right hc]
  rw [not_or] at hc
  have ha : (a.toRat : ℝ) ≠ 0 := by exact_mod_cast toRat_ne_zero hc.1
  have hval : ∀ y : AzRat, CSpec.cotPartOf false (some ((a.toRat : ℝ) : EReal)) (some ((y.toRat : ℝ) : EReal))
      = some ((cotPart false (a.toRat : ℝ) (y.toRat : ℝ) : ℝ) : EReal) := fun y => cotPartOf_coe _ (Or.inl ha)
  rw [fitDecayRat_eq p mode (g := fun y => cotPart false (a.toRat : ℝ) y) (fun y => by rw [cotRatPart_eq, hval])
    (cotPart_decays (mul_ne_zero (irrational_sin_rat (toRat_ne_zero hc.1)).ne_zero
      (irrational_cos_rat (toRat_ne_zero hc.1)).ne_zero)) b, hval]

variable (w : AzGaussianRat)

theorem num_of_ne_zero {w : AzGaussianRat} (h0 : w.toComplex ≠ 0) : ¬ (w.re.num = 0 ∧ w.im.num = 0) := fun h =>
  h0 (Complex.ext (toRat_eq_zero' h.1) (toRat_eq_zero' h.2))

/-- **`sec w`** is the fitted correct rounding, for a Gaussian rational `w`. -/
theorem secGaussianRatPrecRound_eq : secGaussianRatPrecRound w pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm ((Complex.cos w.toComplex)⁻¹)) pRe pIm mRe mIm true true := by
  rw [← AzComplexBigExpFloat.secGaussianRatPrecRound_eq_roundC w pRe pIm mRe mIm,
    AzComplexBigExpFloat.secGaussianRatPrecRound_eq]
  unfold secGaussianRatPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), recipRatPartFit_eq, recipRatPartFit_eq]
  rfl

/-- **`csc w`** is the fitted correct rounding, for a Gaussian rational `w` that is not `0`. -/
theorem cscGaussianRatPrecRound_eq (h0 : w.toComplex ≠ 0) : cscGaussianRatPrecRound w pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm ((Complex.sin w.toComplex)⁻¹)) pRe pIm mRe mIm true true := by
  rw [← AzComplexBigExpFloat.cscGaussianRatPrecRound_eq_roundC w pRe pIm mRe mIm h0,
    AzComplexBigExpFloat.cscGaussianRatPrecRound_eq]
  unfold cscGaussianRatPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), ite_eq_right (num_of_ne_zero h0), recipRatPartFit_eq, recipRatPartFit_eq]
  rfl

/-- **`cot w`** is the fitted correct rounding, for a Gaussian rational `w` that is not `0`. -/
theorem cotGaussianRatPrecRound_eq (h0 : w.toComplex ≠ 0) : cotGaussianRatPrecRound w pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm (Complex.cos w.toComplex / Complex.sin w.toComplex)) pRe pIm mRe mIm true true := by
  rw [← AzComplexBigExpFloat.cotGaussianRatPrecRound_eq_roundC w pRe pIm mRe mIm h0,
    AzComplexBigExpFloat.cotGaussianRatPrecRound_eq]
  unfold cotGaussianRatPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), ite_eq_right (num_of_ne_zero h0), cotRatReFit_eq, cotRatPart_eq]
  unfold CSpec.cot roundCVal; rw [roundVal_map_neg]; rfl

end

end Azurite.AzComplexFloat
