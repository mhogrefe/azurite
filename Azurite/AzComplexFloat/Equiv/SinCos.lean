/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.SinCos
public import Azurite.AzComplexFloat.Equiv.Exp
public import Azurite.AzComplexBigExpFloat.Equiv.SinCos

@[expose] public section

/-!
# Correctness of `sin z` and `cos z` on `AzComplexFloat`

`sinPrecRound_eq`, `cosPrecRound_eq`: for **all** `z` the results are the fitted correct roundings of the specifications
`CSpec.sin` and `CSpec.cos` of `AzComplexBigExpFloat/Equiv/SinCos.lean`; for a finite `z` these are `Complex.sin z` and
`Complex.cos z` (`sinPrecRound_eq_roundC`, `cosPrecRound_eq_roundC`).  The signs of exact zeros are `partZeroSign`, which is a
definition.

`fitHyp_eq`: trying `±2^41` first gives the fitted value, because the magnitude of the part grows with `|b|`.
-/

namespace Azurite.AzComplexFloat

open AzBigExpFloat AzComplexBigExpFloat

section

variable (p pRe pIm : ℕ) [NeZero p] [NeZero pRe] [NeZero pIm] (mRe mIm mode : RoundingMode)

theorem isNormal_expClamp : expClamp.isNormal = true := by decide +kernel

theorem isNormal_neg_expClamp : (-expClamp).isNormal = true := by decide +kernel

theorem fval_expClamp_pos : 0 < fval expClamp := by
  have h : expClamp.toVal = some (((2 : ℝ) ^ (41 : ℤ) : ℝ) : EReal) := by
    unfold expClamp
    rw [toVal_powerOf2, AzInt.toInt_ofInt]
  rw [fval_of_toVal_coe h]
  positivity

/-- **`fitHyp` is the fitted `f b`**, if the magnitude of `g` grows away from `0` on both sides. -/
theorem fitHyp_eq {f : AzBigExpFloat → AzBigExpFloat × Ordering} {g : ℝ → ℝ}
    (hf : ∀ y, y.isNormal = true → f y = roundVal p mode (some ((g (fval y) : ℝ) : EReal)))
    (hg : ∀ x y, (0 < x ∧ x ≤ y) ∨ (y ≤ x ∧ x < 0) → (0 < g x ∧ g x ≤ g y) ∨ (g x < 0 ∧ g y ≤ g x))
    {b : AzBigExpFloat} (hb : b.isNormal = true) :
    fitHyp f b p mode = AzFloat.fitRange (roundVal p mode (some ((g (fval b) : ℝ) : EReal))) p mode true := by
  have hO := one_lt_overflowBound
  have hbf := ((isNormal_iff_isFinite_ne_zero b).mp hb).1
  have key : ∀ x y, (0 < x ∧ x ≤ y) ∨ (y ≤ x ∧ x < 0) →
      (AzFloat.overflowBound ≤ g x → g x ≤ g y) ∧ (g x ≤ -AzFloat.overflowBound → g y ≤ g x) := fun x y h => by
    rcases hg x y h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun _ => h2, fun h3 => by linarith⟩
    · exact ⟨fun h3 => by linarith, fun _ => h2⟩
  have hcp := fval_expClamp_pos
  have hneg : fval (-expClamp) = -fval expClamp := fval_neg isFinite_expClamp
  unfold fitHyp
  split_ifs with c1 c2
  · have hlt := (lt_eq_true_iff (toVal_of_isFinite isFinite_expClamp) (toVal_of_isFinite hbf)).mp c1
    exact AzFloat.fitFar_over p mode (key _ _ (Or.inl ⟨hcp, hlt.le⟩)) (hf _ isNormal_expClamp) (hf _ hb)
  · have hlt := (lt_eq_true_iff (toVal_of_isFinite hbf) (toVal_of_isFinite isFinite_neg_expClamp)).mp c2
    exact AzFloat.fitFar_over p mode (key _ _ (Or.inr ⟨hlt.le, by rw [hneg]; linarith⟩)) (hf _ isNormal_neg_expClamp)
      (hf _ hb)
  · rw [hf b hb]

/-- The magnitude of `c h(y)` grows away from `0`. -/
theorem hyp_grows (sh : Bool) {c : ℝ} (hc : c ≠ 0) (x y : ℝ) (h : (0 < x ∧ x ≤ y) ∨ (y ≤ x ∧ x < 0)) :
    (0 < c * (if sh then Real.sinh x else Real.cosh x)
        ∧ c * (if sh then Real.sinh x else Real.cosh x) ≤ c * (if sh then Real.sinh y else Real.cosh y)) ∨
      (c * (if sh then Real.sinh x else Real.cosh x) < 0
        ∧ c * (if sh then Real.sinh y else Real.cosh y) ≤ c * (if sh then Real.sinh x else Real.cosh x)) := by
  -- `H x` and `H y` have the same sign, and `|H x| ≤ |H y|`
  have hH : (0 < (if sh then Real.sinh x else Real.cosh x)
        ∧ (if sh then Real.sinh x else Real.cosh x) ≤ (if sh then Real.sinh y else Real.cosh y)) ∨
      ((if sh then Real.sinh x else Real.cosh x) < 0
        ∧ (if sh then Real.sinh y else Real.cosh y) ≤ (if sh then Real.sinh x else Real.cosh x)) := by
    cases sh
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine Or.inl ⟨Real.cosh_pos x, Real.cosh_le_cosh.mpr ?_⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_pos h1, abs_of_pos (by linarith)]; exact h2
      · rw [abs_of_neg h2, abs_of_neg (by linarith)]; linarith
    · simp only [↓reduceIte]
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Real.sinh_pos_iff.mpr h1, Real.sinh_le_sinh.mpr h2⟩
      · exact Or.inr ⟨Real.sinh_neg_iff.mpr h2, Real.sinh_le_sinh.mpr h1⟩
  rcases lt_or_gt_of_ne hc with hc | hc
  · rcases hH with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨mul_neg_of_neg_of_pos hc h1, mul_le_mul_of_nonpos_left h2 hc.le⟩
    · exact Or.inl ⟨mul_pos_of_neg_of_neg hc h1, mul_le_mul_of_nonpos_left h2 hc.le⟩
  · rcases hH with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨mul_pos hc h1, mul_le_mul_of_nonneg_left h2 hc.le⟩
    · exact Or.inr ⟨mul_neg_of_pos_of_neg hc h1, mul_le_mul_of_nonneg_left h2 hc.le⟩

/-- **Every part** is the fitted correct rounding of the rule. -/
theorem sinCosPartFit_eq (sn sh ng : Bool) (a b : AzFloat) : sinCosPartFit sn sh ng a b p mode
    = AzFloat.fitRange (roundVal p mode (if ng then (CSpec.trigHyp sn sh a.big.toVal b.big.toVal).map fun x => -x
        else CSpec.trigHyp sn sh a.big.toVal b.big.toVal)) p mode (partZeroSign sn sh ng a b) := by
  have hfy : ∀ y : AzBigExpFloat,
      (if ng then negRounded (sinCosPart sn sh a.big y p (-mode)) else sinCosPart sn sh a.big y p mode)
        = roundVal p mode (if ng then (CSpec.trigHyp sn sh a.big.toVal y.toVal).map fun x => -x
          else CSpec.trigHyp sn sh a.big.toVal y.toVal) := fun y => by
    cases ng
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact sinCosPart_eq sn sh a.big y p mode
    · simp only [↓reduceIte]
      rw [sinCosPart_eq, roundVal_map_neg]
      rfl
  unfold sinCosPartFit
  dsimp only
  by_cases hc : (a.big.isFinite && b.big.isNormal && !(sn && a.big.isZero)) = true
  · rw [ite_eq_left hc]
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at hc
    obtain ⟨⟨haf, hbn⟩, hsz⟩ := hc
    have hbf := ((isNormal_iff_isFinite_ne_zero b.big).mp hbn).1
    set t : ℝ := (if ng then -1 else 1) * (if sn then Real.sin (fval a.big) else Real.cos (fval a.big)) with ht
    have ht0 : t ≠ 0 := by
      have h1 : (if sn then Real.sin (fval a.big) else Real.cos (fval a.big)) ≠ 0 := by
        by_cases haz : a.big.isZero = true
        · have hsn : sn = false := by
            rcases hsz with h | h
            · exact h
            · rw [haz] at h; exact absurd h (by simp)
          have hfa : fval a.big = 0 := by cases hx : a.big <;> simp_all [AzBigExpFloat.isZero, fval]
          rw [hsn, hfa]
          simp
        · have han : a.big.isNormal = true := by
            cases hx : a.big <;> simp_all [AzBigExpFloat.isFinite, AzBigExpFloat.isNormal, AzBigExpFloat.isZero]
          cases sn
          · exact cos_fval_ne_zero han
          · exact sin_fval_ne_zero han
      rw [ht]
      refine mul_ne_zero ?_ h1
      split_ifs <;> norm_num
    have hval : ∀ y : AzBigExpFloat, y.isNormal = true →
        (if ng then (CSpec.trigHyp sn sh a.big.toVal y.toVal).map fun x => -x
          else CSpec.trigHyp sn sh a.big.toVal y.toVal)
          = some ((t * (if sh then Real.sinh (fval y) else Real.cosh (fval y)) : ℝ) : EReal) := fun y hy => by
      rw [toVal_of_isFinite haf, toVal_of_isFinite ((isNormal_iff_isFinite_ne_zero y).mp hy).1, trigHyp_coe, ht]
      unfold trigHypVal
      cases ng
      · simp
      · simp only [↓reduceIte, Option.map_some, ← EReal.coe_neg]
        congr 2
        ring
    rw [fitHyp_eq p mode (g := fun y => t * (if sh then Real.sinh y else Real.cosh y))
        (fun y hy => by rw [hfy, hval y hy]) (fun x y h => hyp_grows sh ht0 x y h) hbn, hval _ hbn]
    refine (AzFloat.fitRange_roundVal_sign p mode (mul_ne_zero ht0 ?_) _).symm
    cases sh
    · exact (Real.cosh_pos _).ne'
    · exact fun h => fval_normal_ne_zero hbn (Real.sinh_eq_zero.mp h)
  · rw [ite_eq_right hc, hfy]

variable (z : AzComplexFloat)

/-- **`sin z`** is the fitted correct rounding of `CSpec.sin`, for all `z`. -/
theorem sinPrecRound_eq : sinPrecRound z pRe pIm mRe mIm
    = fitC (liftC CSpec.sin z.toBig pRe pIm mRe mIm) pRe pIm mRe mIm (partZeroSign true false false z.re z.im)
      (partZeroSign false true false z.re z.im) := by
  unfold sinPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), sinCosPartFit_eq, sinCosPartFit_eq]
  rfl

/-- **`cos z`** is the fitted correct rounding of `CSpec.cos`, for all `z`. -/
theorem cosPrecRound_eq : cosPrecRound z pRe pIm mRe mIm
    = fitC (liftC CSpec.cos z.toBig pRe pIm mRe mIm) pRe pIm mRe mIm (partZeroSign false false false z.re z.im)
      (partZeroSign true true true z.re z.im) := by
  unfold cosPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), sinCosPartFit_eq, sinCosPartFit_eq]
  rfl

/-- **`sin z` is correctly rounded** for a finite `z`. -/
theorem sinPrecRound_eq_roundC (hz : z.toBig.isFinite = true) : sinPrecRound z pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm (Complex.sin (toComplex z.toBig))) pRe pIm mRe mIm
      (partZeroSign true false false z.re z.im) (partZeroSign false true false z.re z.im) := by
  rw [sinPrecRound_eq, ← AzComplexBigExpFloat.sinPrecRound_eq_liftC,
    AzComplexBigExpFloat.sinPrecRound_eq_roundC pRe pIm mRe mIm hz]

/-- **`cos z` is correctly rounded** for a finite `z`. -/
theorem cosPrecRound_eq_roundC (hz : z.toBig.isFinite = true) : cosPrecRound z pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm (Complex.cos (toComplex z.toBig))) pRe pIm mRe mIm
      (partZeroSign false false false z.re z.im) (partZeroSign true true true z.re z.im) := by
  rw [cosPrecRound_eq, ← AzComplexBigExpFloat.cosPrecRound_eq_liftC,
    AzComplexBigExpFloat.cosPrecRound_eq_roundC pRe pIm mRe mIm hz]

end

end Azurite.AzComplexFloat
