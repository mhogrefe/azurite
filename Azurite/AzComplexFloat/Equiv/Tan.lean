/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Tan
public import Azurite.AzComplexFloat.Equiv.SinCos
public import Azurite.AzComplexBigExpFloat.Equiv.Tan

@[expose] public section

/-!
# Correctness of `tan z` and `tanh z` on `AzComplexFloat`

`tanhPrecRound_eq`, `tanPrecRound_eq`: for **all** `z` the results are the fitted correct roundings of the specifications
`CSpec.tanh` and `CSpec.tan` of `AzComplexBigExpFloat/Equiv/Tan.lean`; for a finite `z` these are `Complex.tanh z` and
`Complex.tan z` (`tanhPrecRound_eq_roundC`, `tanPrecRound_eq_roundC`).  The signs of exact zeros are `a.signBit` and
`tanhImZeroSign`, which are definitions.

`fitDecay_eq`: trying `±2^41` first gives the fitted value, because the magnitude of the part falls with `|a|`.
-/

namespace Azurite.AzComplexFloat

open AzBigExpFloat AzComplexBigExpFloat

section

variable (p pRe pIm : ℕ) [NeZero p] [NeZero pRe] [NeZero pIm] (mRe mIm mode : RoundingMode)

theorem one_le_fval_expClamp : 1 ≤ fval expClamp := by
  have h : expClamp.toVal = some (((2 : ℝ) ^ (41 : ℤ) : ℝ) : EReal) := by
    unfold expClamp
    rw [toVal_powerOf2, AzInt.toInt_ofInt]
  rw [fval_of_toVal_coe h]
  norm_num

/-- **`fitDecay` is the fitted `f a`**, if `g ≠ 0` keeps its sign and its magnitude falls away from `±1` on both sides. -/
theorem fitDecay_eq {f : AzBigExpFloat → AzBigExpFloat × Ordering} {g : ℝ → ℝ}
    (hf : ∀ x, x.isNormal = true → f x = roundVal p mode (some ((g (fval x) : ℝ) : EReal)))
    (hg : ∀ x y, (1 ≤ x ∧ x ≤ y) ∨ (y ≤ x ∧ x ≤ -1) → (0 < g y ∧ g y ≤ g x) ∨ (g y < 0 ∧ g x ≤ g y))
    {a : AzBigExpFloat} (ha : a.isNormal = true) :
    fitDecay f a p mode = AzFloat.fitRange (roundVal p mode (some ((g (fval a) : ℝ) : EReal))) p mode true := by
  have haf := ((isNormal_iff_isFinite_ne_zero a).mp ha).1
  have hcp := one_le_fval_expClamp
  have hneg : fval (-expClamp) = -fval expClamp := fval_neg isFinite_expClamp
  unfold fitDecay
  split_ifs with c1 c2
  · have hlt := (lt_eq_true_iff (toVal_of_isFinite isFinite_expClamp) (toVal_of_isFinite haf)).mp c1
    exact AzFloat.fitFar_under p mode (hg _ _ (Or.inl ⟨hcp, hlt.le⟩)) (hf _ isNormal_expClamp) (hf _ ha)
  · have hlt := (lt_eq_true_iff (toVal_of_isFinite haf) (toVal_of_isFinite isFinite_neg_expClamp)).mp c2
    exact AzFloat.fitFar_under p mode (hg _ _ (Or.inr ⟨hlt.le, by rw [hneg]; linarith⟩)) (hf _ isNormal_neg_expClamp)
      (hf _ ha)
  · rw [hf a ha]

/-- The magnitude of the imaginary part of `tanh (x + iy)` falls with `|x|`. -/
theorem tanhPart_decays {y : ℝ} (hy : Real.sin y * Real.cos y ≠ 0) (x x' : ℝ)
    (h : (0 < x ∧ x ≤ x') ∨ (x' ≤ x ∧ x < 0)) :
    (0 < tanhPart true x' y ∧ tanhPart true x' y ≤ tanhPart true x y) ∨
      (tanhPart true x' y < 0 ∧ tanhPart true x y ≤ tanhPart true x' y) := by
  have hx : x ≠ 0 := by rcases h with h | h <;> [exact h.1.ne'; exact h.2.ne]
  have hx' : x' ≠ 0 := by rcases h with h | h <;> intro h0 <;> linarith [h.1, h.2]
  have habs : |x| ≤ |x'| := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_pos h1, abs_of_pos (by linarith)]; exact h2
    · rw [abs_of_neg h2, abs_of_neg (by linarith)]; linarith
  have hd := tanhPart_den_pos hx y
  have hd' := tanhPart_den_pos hx' y
  have hle : Real.sinh x ^ 2 + Real.cos y ^ 2 ≤ Real.sinh x' ^ 2 + Real.cos y ^ 2 := by
    have h1 : |Real.sinh x| ≤ |Real.sinh x'| := by
      rw [Real.abs_sinh, Real.abs_sinh]; exact Real.sinh_le_sinh.mpr habs
    have := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, sq_abs] at this
    linarith
  unfold tanhPart
  simp only [↓reduceIte]
  rcases lt_or_gt_of_ne hy with h1 | h1
  · refine Or.inr ⟨div_neg_of_neg_of_pos h1 hd', ?_⟩
    rw [div_le_div_iff₀ hd hd']
    exact mul_le_mul_of_nonpos_left hle h1.le
  · exact Or.inl ⟨div_pos h1 hd', div_le_div_of_nonneg_left h1.le hd hle⟩

theorem away_of_one {x y : ℝ} (h : (1 ≤ x ∧ x ≤ y) ∨ (y ≤ x ∧ x ≤ -1)) : (0 < x ∧ x ≤ y) ∨ (y ≤ x ∧ x < 0) :=
  h.imp (fun h => ⟨by linarith [h.1], h.2⟩) (fun h => ⟨h.1, by linarith [h.2]⟩)

/-- **The imaginary part of `tanh`** is the fitted correct rounding of the rule. -/
theorem tanhImFit_eq (a b : AzFloat) : tanhImFit a b p mode
    = AzFloat.fitRange (roundVal p mode (CSpec.tanhIm a.big.toVal b.big.toVal)) p mode (tanhImZeroSign b) := by
  unfold tanhImFit
  by_cases hc : (a.big.isNormal && b.big.isNormal) = true
  · rw [ite_eq_left hc]
    rw [Bool.and_eq_true] at hc
    obtain ⟨ha, hb⟩ := hc
    have hbf := ((isNormal_iff_isFinite_ne_zero _).mp hb).1
    have hval : ∀ x : AzBigExpFloat, x.isNormal = true →
        CSpec.tanhIm x.toVal b.big.toVal = some ((tanhPart true (fval x) (fval b.big) : ℝ) : EReal) := fun x hx => by
      rw [toVal_of_isFinite ((isNormal_iff_isFinite_ne_zero x).mp hx).1, toVal_of_isFinite hbf, tanhIm_coe]
    have hsc : Real.sin (fval b.big) * Real.cos (fval b.big) ≠ 0 :=
      mul_ne_zero (sin_fval_ne_zero hb) (cos_fval_ne_zero hb)
    rw [fitDecay_eq p mode (g := fun x => tanhPart true x (fval b.big))
        (fun x hx => by rw [tanhIm_eq, hval x hx]) (fun x y h => tanhPart_decays hsc x y (away_of_one h)) ha, hval _ ha]
    refine (AzFloat.fitRange_roundVal_sign p mode ?_ _).symm
    exact (irrational_tanhPart_fval true ha hb).ne_zero
  · rw [ite_eq_right hc, tanhIm_eq]

variable (z : AzComplexFloat)

/-- **`tanh z`** is the fitted correct rounding of `CSpec.tanh`, for all `z`. -/
theorem tanhPrecRound_eq : tanhPrecRound z pRe pIm mRe mIm
    = fitC (liftC CSpec.tanh z.toBig pRe pIm mRe mIm) pRe pIm mRe mIm z.re.signBit (tanhImZeroSign z.im) := by
  unfold tanhPrecRound tanhReFit
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), tanhRe_eq, tanhImFit_eq]
  rfl

/-- **`tan z`** is the fitted correct rounding of `CSpec.tan`, for all `z`. -/
theorem tanPrecRound_eq : tanPrecRound z pRe pIm mRe mIm
    = fitC (liftC CSpec.tan z.toBig pRe pIm mRe mIm) pRe pIm mRe mIm (tanhImZeroSign z.re) z.im.signBit := by
  unfold tanPrecRound tanhReFit
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), tanhRe_eq, tanhImFit_eq]
  rfl

/-- **`tanh z` is correctly rounded** for a finite `z`. -/
theorem tanhPrecRound_eq_roundC (hz : z.toBig.isFinite = true) : tanhPrecRound z pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm (Complex.tanh (toComplex z.toBig))) pRe pIm mRe mIm z.re.signBit
      (tanhImZeroSign z.im) := by
  rw [tanhPrecRound_eq, ← AzComplexBigExpFloat.tanhPrecRound_eq_liftC,
    AzComplexBigExpFloat.tanhPrecRound_eq_roundC pRe pIm mRe mIm hz]

/-- **`tan z` is correctly rounded** for a finite `z`. -/
theorem tanPrecRound_eq_roundC (hz : z.toBig.isFinite = true) : tanPrecRound z pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm (Complex.tan (toComplex z.toBig))) pRe pIm mRe mIm (tanhImZeroSign z.re)
      z.im.signBit := by
  rw [tanPrecRound_eq, ← AzComplexBigExpFloat.tanPrecRound_eq_liftC,
    AzComplexBigExpFloat.tanPrecRound_eq_roundC pRe pIm mRe mIm hz]

end

end Azurite.AzComplexFloat
