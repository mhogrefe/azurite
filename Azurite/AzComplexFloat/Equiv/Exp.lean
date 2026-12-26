/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.Exp
public import Azurite.AzComplexFloat.Equiv.Arith
public import Azurite.AzFloat.Equiv.FitFar
public import Azurite.AzComplexBigExpFloat.Equiv.Exp
public import Azurite.AzComplexBigExpFloat.Equiv.ExpGaussianRat

@[expose] public section

/-!
# Correctness of `e^z` and `e^z − 1` on `AzComplexFloat`

`expPrecRound_eq`, `expM1PrecRound_eq`: for **all** `z`, the results are the fitted correct roundings of
the specifications; in particular, trying the clamped real part first never changes the result.
`expGaussianRatPrecRound_eq`, `expM1GaussianRatPrecRound_eq`: the same for a Gaussian rational.
-/

namespace Azurite.AzComplexFloat

open AzBigExpFloat

theorem one_lt_overflowBound : (1 : ℝ) < AzFloat.overflowBound :=
  one_lt_zpow₀ (by norm_num) (by norm_num)

/-! ### Growth of the parts -/

/-- `g` grows in magnitude without changing its sign once it is beyond the exponent range. -/
def Grows (g : ℝ → ℝ) : Prop := ∀ x y, x ≤ y →
  (AzFloat.overflowBound ≤ g x → g x ≤ g y) ∧ (g x ≤ -AzFloat.overflowBound → g y ≤ g x)

/-- `g` has a constant sign, and its magnitude grows. -/
def Shrinks (g : ℝ → ℝ) : Prop := ∀ x y, x ≤ y → (0 < g x ∧ g x ≤ g y) ∨ (g x < 0 ∧ g y ≤ g x)

theorem shrinks_exp_mul {c : ℝ} (hc : c ≠ 0) : Shrinks fun x => Real.exp x * c := fun x y h => by
  have he := Real.exp_le_exp.mpr h
  have hx := Real.exp_pos x
  rcases lt_or_gt_of_ne hc with hc | hc
  · exact Or.inr ⟨mul_neg_of_pos_of_neg hx hc, mul_le_mul_of_nonpos_right he hc.le⟩
  · exact Or.inl ⟨mul_pos hx hc, mul_le_mul_of_nonneg_right he hc.le⟩

theorem Shrinks.grows {g : ℝ → ℝ} (h : Shrinks g) : Grows g := fun x y hxy => by
  have hO := one_lt_overflowBound
  rcases h x y hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ => h2, fun h3 => by linarith⟩
  · exact ⟨fun h3 => by linarith, fun _ => h2⟩

theorem grows_exp_mul_sub_one (c : ℝ) : Grows fun x => Real.exp x * c - 1 := fun x y h => by
  have hO := one_lt_overflowBound
  have he := Real.exp_le_exp.mpr h
  have hx := Real.exp_pos x
  constructor
  · intro h1
    have hc : 0 ≤ c := by
      by_contra hc
      have := mul_neg_of_pos_of_neg hx (not_le.mp hc)
      simp only at h1
      linarith
    have := mul_le_mul_of_nonneg_right he hc
    simp only
    linarith
  · intro h1
    have hc : c ≤ 0 := by
      by_contra hc
      have := mul_pos hx (not_le.mp hc)
      simp only at h1
      linarith
    have := mul_le_mul_of_nonpos_right he hc
    simp only
    linarith

section

variable (p pRe pIm : ℕ) [NeZero p] [NeZero pRe] [NeZero pIm] (mRe mIm mode : RoundingMode)

/-! ### Trying the clamped argument first -/

/-- **`fitExp` is the fitted `f a`.** -/
theorem fitExp_eq {under : Bool} {f : (a : AzBigExpFloat) → a.isFinite = true → AzBigExpFloat × Ordering}
    {g : ℝ → ℝ} (hf : ∀ a ha, f a ha = roundVal p mode (some ((g (fval a) : ℝ) : EReal)))
    (h1 : Grows g) (h2 : under = true → Shrinks g) (a : AzBigExpFloat) (ha : a.isFinite = true) :
    fitExp under f a ha p mode
      = AzFloat.fitRange (roundVal p mode (some ((g (fval a) : ℝ) : EReal))) p mode true := by
  unfold fitExp
  split_ifs with c1 c2
  · exact AzFloat.fitFar_over p mode (h1 _ _ ((lt_eq_true_iff (toVal_of_isFinite isFinite_expClamp)
      (toVal_of_isFinite ha)).mp c1).le) (hf _ _) (hf _ _)
  · rw [Bool.and_eq_true] at c2
    exact AzFloat.fitFar_under p mode (h2 c2.1 _ _ ((lt_eq_true_iff (toVal_of_isFinite ha)
      (toVal_of_isFinite isFinite_neg_expClamp)).mp c2.2).le) (hf _ _) (hf _ _)
  · rw [hf]

/-- **`fitExpRat` is the fitted `f a`.** -/
theorem fitExpRat_eq {under : Bool} {f : AzRat → AzBigExpFloat × Ordering} {g : ℝ → ℝ}
    (hf : ∀ a, f a = roundVal p mode (some ((g (AzRat.toRat a : ℝ) : ℝ) : EReal)))
    (h1 : Grows g) (h2 : under = true → Shrinks g) (a : AzRat) :
    fitExpRat under f a p mode
      = AzFloat.fitRange (roundVal p mode (some ((g (AzRat.toRat a : ℝ) : ℝ) : EReal))) p mode true := by
  unfold fitExpRat
  split_ifs with c1 c2
  · have h := (AzRat.lt_iff_toRat_lt _ _).mp c1
    exact AzFloat.fitFar_over p mode (h1 _ _ (by exact_mod_cast h.le)) (hf _) (hf _)
  · rw [Bool.and_eq_true, decide_eq_true_eq] at c2
    have h := (AzRat.lt_iff_toRat_lt _ _).mp c2.2
    exact AzFloat.fitFar_under p mode (h2 c2.1 _ _ (by exact_mod_cast h.le)) (hf _) (hf _)
  · rw [hf]

/-! ### Floats -/

variable {a b : AzBigExpFloat}

theorem cos_fval_ne_zero (hb : b.isNormal = true) : Real.cos (fval b) ≠ 0 := fun h => by
  have := irrational_exp_mul_cos_fval (a := AzBigExpFloat.zero) rfl hb
  rw [h, mul_zero] at this
  exact this.ne_zero rfl

theorem sin_fval_ne_zero (hb : b.isNormal = true) : Real.sin (fval b) ≠ 0 := fun h => by
  have := irrational_exp_mul_sin_fval (a := AzBigExpFloat.zero) rfl hb
  rw [h, mul_zero] at this
  exact this.ne_zero rfl

/-- For a finite `z` with a nonzero imaginary part, the unfitted result has the parts of the real
functions. -/
theorem liftC_exp_of_normal (ha : a.isFinite = true) (hb : b.isNormal = true) :
    AzComplexBigExpFloat.liftC AzComplexBigExpFloat.CSpec.exp ⟨a, b⟩ pRe pIm mRe mIm
      = AzComplexBigExpFloat.pair
        (roundVal pRe mRe (some ((Real.exp (fval a) * Real.cos (fval b) : ℝ) : EReal)))
        (roundVal pIm mIm (some ((Real.exp (fval a) * Real.sin (fval b) : ℝ) : EReal))) := by
  have hf : (⟨a, b⟩ : AzComplexBigExpFloat).isFinite = true :=
    (AzComplexBigExpFloat.isFinite_iff _).mpr ⟨ha, ((isNormal_iff_isFinite_ne_zero b).mp hb).1⟩
  rw [← AzComplexBigExpFloat.expPrecRound_eq_liftC,
    AzComplexBigExpFloat.expPrecRound_eq_roundC _ _ _ _ hf, AzComplexBigExpFloat.roundC_eq,
    Complex.exp_re, Complex.exp_im]
  rfl

theorem liftC_expM1_of_normal (ha : a.isFinite = true) (hb : b.isNormal = true) :
    AzComplexBigExpFloat.liftC AzComplexBigExpFloat.CSpec.expM1 ⟨a, b⟩ pRe pIm mRe mIm
      = AzComplexBigExpFloat.pair
        (roundVal pRe mRe (some ((Real.exp (fval a) * Real.cos (fval b) - 1 : ℝ) : EReal)))
        (roundVal pIm mIm (some ((Real.exp (fval a) * Real.sin (fval b) : ℝ) : EReal))) := by
  have hf : (⟨a, b⟩ : AzComplexBigExpFloat).isFinite = true :=
    (AzComplexBigExpFloat.isFinite_iff _).mpr ⟨ha, ((isNormal_iff_isFinite_ne_zero b).mp hb).1⟩
  rw [← AzComplexBigExpFloat.expM1PrecRound_eq_liftC,
    AzComplexBigExpFloat.expM1PrecRound_eq_roundC _ _ _ _ hf, AzComplexBigExpFloat.roundC_eq,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero, Complex.exp_re,
    Complex.exp_im]
  rfl

variable (z : AzComplexFloat)

/-- **`e^z`** is the fitted correct rounding of `CSpec.exp`, for all `z`. -/
theorem expPrecRound_eq : expPrecRound z pRe pIm mRe mIm
    = fitC (AzComplexBigExpFloat.liftC AzComplexBigExpFloat.CSpec.exp z.toBig pRe pIm mRe mIm)
      pRe pIm mRe mIm (expSigns z).1 (expSigns z).2 := by
  unfold expPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]
  split_ifs with hz
  · obtain ⟨ha, hb⟩ := hz
    have hc := cos_fval_ne_zero hb
    have hs := sin_fval_ne_zero hb
    rw [show z.toBig = ⟨z.re.big, z.im.big⟩ from rfl, liftC_exp_of_normal pRe pIm mRe mIm ha hb,
      fitExp_eq pRe mRe (g := fun x => Real.exp x * Real.cos (fval z.im.big))
        (fun a ha => expRePrecRound_eq ha hb pRe mRe) (shrinks_exp_mul hc).grows
        (fun _ => shrinks_exp_mul hc),
      fitExp_eq pIm mIm (g := fun x => Real.exp x * Real.sin (fval z.im.big))
        (fun a ha => expImPrecRound_eq ha hb pIm mIm) (shrinks_exp_mul hs).grows
        (fun _ => shrinks_exp_mul hs)]
    unfold fitC AzComplexBigExpFloat.pair
    dsimp only
    rw [AzFloat.fitRange_roundVal_sign pRe mRe (mul_ne_zero (Real.exp_pos _).ne' hc) (expSigns z).1,
      AzFloat.fitRange_roundVal_sign pIm mIm (mul_ne_zero (Real.exp_pos _).ne' hs) (expSigns z).2]
  · rw [AzComplexBigExpFloat.expPrecRound_eq_liftC]

/-- **`e^z − 1`** is the fitted correct rounding of `CSpec.expM1`, for all `z`. -/
theorem expM1PrecRound_eq : expM1PrecRound z pRe pIm mRe mIm
    = fitC (AzComplexBigExpFloat.liftC AzComplexBigExpFloat.CSpec.expM1 z.toBig pRe pIm mRe mIm)
      pRe pIm mRe mIm (!z.re.negZero) (expSigns z).2 := by
  unfold expM1PrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]
  split_ifs with hz
  · obtain ⟨ha, hb⟩ := hz
    have hs := sin_fval_ne_zero hb
    have h0 : Real.exp (fval z.re.big) * Real.cos (fval z.im.big) - 1 ≠ 0 :=
      (irrational_exp_mul_cos_sub_one_fval ha hb).ne_zero
    rw [show z.toBig = ⟨z.re.big, z.im.big⟩ from rfl, liftC_expM1_of_normal pRe pIm mRe mIm ha hb,
      fitExp_eq pRe mRe (g := fun x => Real.exp x * Real.cos (fval z.im.big) - 1)
        (fun a ha => expM1RePrecRound_eq ha hb pRe mRe) (grows_exp_mul_sub_one _)
        (fun h => absurd h (by simp)),
      fitExp_eq pIm mIm (g := fun x => Real.exp x * Real.sin (fval z.im.big))
        (fun a ha => expImPrecRound_eq ha hb pIm mIm) (shrinks_exp_mul hs).grows
        (fun _ => shrinks_exp_mul hs)]
    unfold fitC AzComplexBigExpFloat.pair
    dsimp only
    rw [AzFloat.fitRange_roundVal_sign pRe mRe h0 (!z.re.negZero),
      AzFloat.fitRange_roundVal_sign pIm mIm (mul_ne_zero (Real.exp_pos _).ne' hs) (expSigns z).2]
  · rw [AzComplexBigExpFloat.expM1PrecRound_eq_liftC]

/-! ### Gaussian rationals -/

variable (w : AzGaussianRat)

/-- **`e^w`** is the fitted correct rounding of `Complex.exp w`. -/
theorem expGaussianRatPrecRound_eq : expGaussianRatPrecRound w pRe pIm mRe mIm
    = fitC (AzComplexBigExpFloat.roundC pRe pIm mRe mIm (Complex.exp w.toComplex)) pRe pIm mRe mIm
      true true := by
  unfold expGaussianRatPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), AzComplexBigExpFloat.roundC_eq,
    Complex.exp_re, Complex.exp_im]
  by_cases hb : w.im.num = 0
  · rw [dite_eq_left hb, fitExpRat_eq pRe mRe (g := fun x => Real.exp x * 1)
      (fun a => by rw [expRatPrecRound_eq, Spec.exp_coe, mul_one]) (shrinks_exp_mul one_ne_zero).grows
      (fun _ => shrinks_exp_mul one_ne_zero), AzComplexBigExpFloat.toComplex_im_of_num_eq_zero w hb,
      Real.cos_zero, Real.sin_zero, mul_zero, EReal.coe_zero, roundVal_zero]
    rfl
  · have hc : Real.cos (AzRat.toRat w.im : ℝ) ≠ 0 := (irrational_cos_rat (toRat_ne_zero hb)).ne_zero
    have hs : Real.sin (AzRat.toRat w.im : ℝ) ≠ 0 := (irrational_sin_rat (toRat_ne_zero hb)).ne_zero
    rw [dite_eq_right hb, fitExpRat_eq pRe mRe (g := fun x => Real.exp x * Real.cos (AzRat.toRat w.im : ℝ))
      (fun a => expReRatPrecRound_eq a hb pRe mRe) (shrinks_exp_mul hc).grows
      (fun _ => shrinks_exp_mul hc),
      fitExpRat_eq pIm mIm (g := fun x => Real.exp x * Real.sin (AzRat.toRat w.im : ℝ))
      (fun a => expImRatPrecRound_eq a hb pIm mIm) (shrinks_exp_mul hs).grows
      (fun _ => shrinks_exp_mul hs)]
    rfl

/-- **`e^w − 1`** is the fitted correct rounding of `Complex.exp w − 1`. -/
theorem expM1GaussianRatPrecRound_eq : expM1GaussianRatPrecRound w pRe pIm mRe mIm
    = fitC (AzComplexBigExpFloat.roundC pRe pIm mRe mIm (Complex.exp w.toComplex - 1)) pRe pIm mRe mIm
      true true := by
  unfold expM1GaussianRatPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), AzComplexBigExpFloat.roundC_eq,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero, Complex.exp_re,
    Complex.exp_im]
  by_cases hb : w.im.num = 0
  · rw [dite_eq_left hb, fitExpRat_eq pRe mRe (g := fun x => Real.exp x * 1 - 1)
      (fun a => by rw [expM1RatPrecRound_eq, Spec.expM1_coe, mul_one]) (grows_exp_mul_sub_one 1)
      (fun h => absurd h (by simp)), AzComplexBigExpFloat.toComplex_im_of_num_eq_zero w hb,
      Real.cos_zero, Real.sin_zero, mul_zero, EReal.coe_zero, roundVal_zero]
    rfl
  · have hs : Real.sin (AzRat.toRat w.im : ℝ) ≠ 0 := (irrational_sin_rat (toRat_ne_zero hb)).ne_zero
    rw [dite_eq_right hb, fitExpRat_eq pRe mRe
      (g := fun x => Real.exp x * Real.cos (AzRat.toRat w.im : ℝ) - 1)
      (fun a => expM1ReRatPrecRound_eq a hb pRe mRe) (grows_exp_mul_sub_one _)
      (fun h => absurd h (by simp)),
      fitExpRat_eq pIm mIm (g := fun x => Real.exp x * Real.sin (AzRat.toRat w.im : ℝ))
      (fun a => expImRatPrecRound_eq a hb pIm mIm) (shrinks_exp_mul hs).grows
      (fun _ => shrinks_exp_mul hs)]
    rfl

end

end Azurite.AzComplexFloat
