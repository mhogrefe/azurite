/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.TrigGaussianRat
public import Azurite.AzComplexFloat.Equiv.Tan
public import Azurite.AzComplexFloat.Equiv.SinhCosh
public import Azurite.AzComplexBigExpFloat.Equiv.TrigGaussianRat

@[expose] public section

/-!
# Correctness of the trigonometric and hyperbolic functions of a Gaussian rational, as an `AzComplexFloat`

`sinGaussianRatPrecRound_eq` and the same for `cos`, `tan`, `sinh`, `cosh` and `tanh`: the results are the fitted correct
roundings of `Complex.sin w`, …; exact zeros are `+0`.
-/

namespace Azurite.AzComplexFloat

open AzBigExpFloat AzComplexBigExpFloat

section

variable (p pRe pIm : ℕ) [NeZero p] [NeZero pRe] [NeZero pIm] (mRe mIm mode : RoundingMode)

theorem toRat_expClampRat : ((expClampRat.toRat : ℚ) : ℝ) = 2 ^ 41 := by
  unfold expClampRat
  rw [AzRat.toRat_toAzRat_int, AzInt.toInt_ofInt]
  norm_num

theorem num_ne_zero_of_toRat {a : AzRat} (h : (a.toRat : ℝ) ≠ 0) : a.num ≠ 0 := fun h0 => h (toRat_eq_zero' h0)

theorem expClampRat_num : expClampRat.num ≠ 0 := num_ne_zero_of_toRat (by rw [toRat_expClampRat]; positivity)

theorem neg_expClampRat_num : (-expClampRat).num ≠ 0 :=
  num_ne_zero_of_toRat (by rw [AzRat.toRat_neg, Rat.cast_neg, toRat_expClampRat]; norm_num)

/-- Where `a` is, for the tests of `fitHypRat` and `fitDecayRat`. -/
theorem clamp_cases (a : AzRat) :
    (expClampRat < a → 0 < (expClampRat.toRat : ℝ) ∧ (expClampRat.toRat : ℝ) ≤ (a.toRat : ℝ)) ∧
      (a < -expClampRat → (a.toRat : ℝ) ≤ ((-expClampRat).toRat : ℝ) ∧ ((-expClampRat).toRat : ℝ) < 0) := by
  refine ⟨fun h => ⟨by rw [toRat_expClampRat]; positivity, ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · exact_mod_cast ((AzRat.lt_iff_toRat_lt _ _).mp h).le
  · exact_mod_cast ((AzRat.lt_iff_toRat_lt _ _).mp h).le
  · rw [AzRat.toRat_neg, Rat.cast_neg, toRat_expClampRat]; norm_num

/-- **`fitHypRat` is the fitted `f b`**, if the magnitude of `g` grows away from `0` on both sides. -/
theorem fitHypRat_eq {f : AzRat → AzBigExpFloat × Ordering} {g : ℝ → ℝ}
    (hf : ∀ y : AzRat, y.num ≠ 0 → f y = roundVal p mode (some ((g (y.toRat : ℝ) : ℝ) : EReal)))
    (hg : ∀ x y, (0 < x ∧ x ≤ y) ∨ (y ≤ x ∧ x < 0) → (0 < g x ∧ g x ≤ g y) ∨ (g x < 0 ∧ g y ≤ g x))
    {b : AzRat} (hb : b.num ≠ 0) :
    fitHypRat f b p mode = AzFloat.fitRange (roundVal p mode (some ((g (b.toRat : ℝ) : ℝ) : EReal))) p mode true := by
  have hO := one_lt_overflowBound
  have key : ∀ x y, (0 < x ∧ x ≤ y) ∨ (y ≤ x ∧ x < 0) →
      (AzFloat.overflowBound ≤ g x → g x ≤ g y) ∧ (g x ≤ -AzFloat.overflowBound → g y ≤ g x) := fun x y h => by
    rcases hg x y h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨fun _ => h2, fun h3 => by linarith⟩
    · exact ⟨fun h3 => by linarith, fun _ => h2⟩
  obtain ⟨c1, c2⟩ := clamp_cases b
  unfold fitHypRat
  split_ifs with h1 h2
  · exact AzFloat.fitFar_over p mode (key _ _ (Or.inl (c1 h1))) (hf _ expClampRat_num) (hf _ hb)
  · exact AzFloat.fitFar_over p mode (key _ _ (Or.inr (c2 h2))) (hf _ neg_expClampRat_num) (hf _ hb)
  · rw [hf b hb]

/-- **`fitDecayRat` is the fitted `f a`**, if `g ≠ 0` keeps its sign and its magnitude falls away from `±1`. -/
theorem fitDecayRat_eq {f : AzRat → AzBigExpFloat × Ordering} {g : ℝ → ℝ}
    (hf : ∀ x : AzRat, f x = roundVal p mode (some ((g (x.toRat : ℝ) : ℝ) : EReal)))
    (hg : ∀ x y, (1 ≤ x ∧ x ≤ y) ∨ (y ≤ x ∧ x ≤ -1) → (0 < g y ∧ g y ≤ g x) ∨ (g y < 0 ∧ g x ≤ g y)) (a : AzRat) :
    fitDecayRat f a p mode = AzFloat.fitRange (roundVal p mode (some ((g (a.toRat : ℝ) : ℝ) : EReal))) p mode true := by
  obtain ⟨c1, c2⟩ := clamp_cases a
  unfold fitDecayRat
  split_ifs with h1 h2
  · refine AzFloat.fitFar_under p mode (hg _ _ (Or.inl ⟨?_, (c1 h1).2⟩)) (hf _) (hf _)
    rw [toRat_expClampRat]; norm_num
  · refine AzFloat.fitFar_under p mode (hg _ _ (Or.inr ⟨(c2 h2).1, ?_⟩)) (hf _) (hf _)
    rw [AzRat.toRat_neg, Rat.cast_neg, toRat_expClampRat]; norm_num
  · rw [hf a]

/-- **Every product** is the fitted correct rounding. -/
theorem sinCosRatPartFit_eq (sn sh ng : Bool) (a b : AzRat) : sinCosRatPartFit sn sh ng a b p mode
    = AzFloat.fitRange (roundVal p mode (some ((if ng then -trigHypVal sn sh (a.toRat : ℝ) (b.toRat : ℝ)
        else trigHypVal sn sh (a.toRat : ℝ) (b.toRat : ℝ) : ℝ) : EReal))) p mode true := by
  have hf : ∀ y : AzRat,
      (if ng then negRounded (sinCosRatPart sn sh a y p (-mode)) else sinCosRatPart sn sh a y p mode)
        = roundVal p mode (some ((if ng then -trigHypVal sn sh (a.toRat : ℝ) (y.toRat : ℝ)
          else trigHypVal sn sh (a.toRat : ℝ) (y.toRat : ℝ) : ℝ) : EReal)) := fun y => by
    cases ng
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact sinCosRatPart_eq sn sh a y p mode
    · simp only [↓reduceIte]
      rw [sinCosRatPart_eq, roundVal_neg]
      rfl
  unfold sinCosRatPartFit
  dsimp only
  by_cases hc : b.num = 0 ∨ (sn = true ∧ a.num = 0)
  · rw [ite_eq_left hc, hf]
  · rw [ite_eq_right hc]
    rw [not_or] at hc
    set t : ℝ := (if ng then -1 else 1) * (if sn then Real.sin (a.toRat : ℝ) else Real.cos (a.toRat : ℝ)) with ht
    have ht0 : t ≠ 0 := by
      rw [ht]
      refine mul_ne_zero (by split_ifs <;> norm_num) ?_
      by_cases ha : a.num = 0
      · have hsn : sn = false := by
          by_contra h; exact hc.2 ⟨by simpa using h, ha⟩
        rw [hsn, toRat_eq_zero' ha]; simp
      · cases sn
        · exact (irrational_cos_rat (toRat_ne_zero ha)).ne_zero
        · exact (irrational_sin_rat (toRat_ne_zero ha)).ne_zero
    have hv : ∀ y : ℝ, (if ng then -trigHypVal sn sh (a.toRat : ℝ) y else trigHypVal sn sh (a.toRat : ℝ) y)
        = t * (if sh then Real.sinh y else Real.cosh y) := fun y => by
      rw [ht]; unfold trigHypVal
      cases ng <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
    rw [hv]
    exact fitHypRat_eq p mode (g := fun y => t * (if sh then Real.sinh y else Real.cosh y))
      (fun y _ => by rw [hf, hv]) (fun x y h => hyp_grows sh ht0 x y h) hc.1

/-- **The imaginary part of `tanh`** is the fitted correct rounding. -/
theorem tanhRatImFit_eq (a b : AzRat) : tanhRatImFit a b p mode
    = AzFloat.fitRange (roundVal p mode (some ((tanhPart true (a.toRat : ℝ) (b.toRat : ℝ) : ℝ) : EReal))) p mode true := by
  unfold tanhRatImFit
  by_cases hc : a.num = 0 ∨ b.num = 0
  · rw [ite_eq_left hc, tanhRatIm_eq]
  · rw [ite_eq_right hc]
    rw [not_or] at hc
    have hsc : Real.sin (b.toRat : ℝ) * Real.cos (b.toRat : ℝ) ≠ 0 :=
      mul_ne_zero (irrational_sin_rat (toRat_ne_zero hc.2)).ne_zero (irrational_cos_rat (toRat_ne_zero hc.2)).ne_zero
    exact fitDecayRat_eq p mode (g := fun x => tanhPart true x (b.toRat : ℝ))
      (fun x => tanhRatIm_eq x b p mode) (fun x y h => tanhPart_decays hsc x y (away_of_one h)) a

variable (w : AzGaussianRat)

/-- **`sin w`** is the fitted correct rounding of `Complex.sin w`. -/
theorem sinGaussianRatPrecRound_eq : sinGaussianRatPrecRound w pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm (Complex.sin w.toComplex)) pRe pIm mRe mIm true true := by
  unfold sinGaussianRatPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]
  rw [sinCosRatPartFit_eq, sinCosRatPartFit_eq, roundC_eq, (sin_parts _).1, (sin_parts _).2]
  rfl

/-- **`cos w`** is the fitted correct rounding of `Complex.cos w`. -/
theorem cosGaussianRatPrecRound_eq : cosGaussianRatPrecRound w pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm (Complex.cos w.toComplex)) pRe pIm mRe mIm true true := by
  unfold cosGaussianRatPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]
  rw [sinCosRatPartFit_eq, sinCosRatPartFit_eq, roundC_eq, (cos_parts _).1, (cos_parts _).2]
  rfl

/-- **`sinh w`** is the fitted correct rounding of `Complex.sinh w`. -/
theorem sinhGaussianRatPrecRound_eq : sinhGaussianRatPrecRound w pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm (Complex.sinh w.toComplex)) pRe pIm mRe mIm true true := by
  unfold sinhGaussianRatPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]
  rw [sinCosRatPartFit_eq, sinCosRatPartFit_eq, roundC_eq, (sinh_parts _).1, (sinh_parts _).2]
  rfl

/-- **`cosh w`** is the fitted correct rounding of `Complex.cosh w`. -/
theorem coshGaussianRatPrecRound_eq : coshGaussianRatPrecRound w pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm (Complex.cosh w.toComplex)) pRe pIm mRe mIm true true := by
  unfold coshGaussianRatPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]
  rw [sinCosRatPartFit_eq, sinCosRatPartFit_eq, roundC_eq, (cosh_parts _).1, (cosh_parts _).2]
  rfl

/-- **`tan w`** is the fitted correct rounding of `Complex.tan w`. -/
theorem tanGaussianRatPrecRound_eq : tanGaussianRatPrecRound w pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm (Complex.tan w.toComplex)) pRe pIm mRe mIm true true := by
  unfold tanGaussianRatPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]
  rw [tanhRatRe_eq, tanhRatImFit_eq, roundC_eq, (tan_parts _).1, (tan_parts _).2]
  rfl

/-- **`tanh w`** is the fitted correct rounding of `Complex.tanh w`. -/
theorem tanhGaussianRatPrecRound_eq : tanhGaussianRatPrecRound w pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm (Complex.tanh w.toComplex)) pRe pIm mRe mIm true true := by
  unfold tanhGaussianRatPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]
  rw [tanhRatRe_eq, tanhRatImFit_eq, roundC_eq, (tanh_parts _).1, (tanh_parts _).2]
  rfl

end

end Azurite.AzComplexFloat
