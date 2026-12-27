/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.TrigGaussianRat
public import Azurite.AzComplexBigExpFloat.Equiv.SinhCosh
public import Azurite.AzComplexBigExpFloat.Equiv.Tan
public import Azurite.AzComplexBigExpFloat.Equiv.GaussianRat
public import Azurite.AzBigExpFloat.Equiv.SinRat
public import Azurite.AzBigExpFloat.Equiv.CosRat
public import Azurite.AzBigExpFloat.Equiv.TanRat
public import Azurite.AzBigExpFloat.Equiv.SinhRat
public import Azurite.AzBigExpFloat.Equiv.Cosh

@[expose] public section

/-!
# Correct rounding of the trigonometric and hyperbolic functions of a Gaussian rational

`sinGaussianRatPrecRound_eq_roundC` and the same for `cos`, `tan`, `sinh`, `cosh` and `tanh`: the results are the exact values
`Complex.sin w`, … with the two parts correctly rounded, independently, in every pair of precisions and modes.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-! ### The parts of the functions -/

theorem coe_pair_eq {a b c d : ℝ} (h : ((some (a : EReal), some (b : EReal)) : CVal) = (some (c : EReal), some (d : EReal))) :
    c = a ∧ d = b := by
  simp only [Prod.mk.injEq, Option.some.injEq, EReal.coe_eq_coe_iff] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem sin_parts (z : ℂ) : (Complex.sin z).re = trigHypVal true false z.re z.im ∧ (Complex.sin z).im = trigHypVal false true z.re z.im := by
  have h := sin_ofComplex z
  unfold CSpec.sin CVal.ofComplex at h
  rw [trigHyp_coe, trigHyp_coe] at h
  exact coe_pair_eq h

theorem cos_parts (z : ℂ) : (Complex.cos z).re = trigHypVal false false z.re z.im ∧ (Complex.cos z).im = -trigHypVal true true z.re z.im := by
  have h := cos_ofComplex z
  unfold CSpec.cos CVal.ofComplex at h
  rw [trigHyp_coe, trigHyp_coe] at h
  exact coe_pair_eq h

theorem sinh_parts (z : ℂ) : (Complex.sinh z).re = trigHypVal false true z.im z.re ∧ (Complex.sinh z).im = trigHypVal true false z.im z.re := by
  have h := sinh_ofComplex z
  unfold CSpec.sinh CVal.ofComplex at h
  rw [trigHyp_coe, trigHyp_coe] at h
  exact coe_pair_eq h

theorem cosh_parts (z : ℂ) : (Complex.cosh z).re = trigHypVal false false z.im z.re ∧ (Complex.cosh z).im = trigHypVal true true z.im z.re := by
  have h := cosh_ofComplex z
  unfold CSpec.cosh CVal.ofComplex at h
  rw [trigHyp_coe, trigHyp_coe] at h
  exact coe_pair_eq h

theorem tan_parts (z : ℂ) : (Complex.tan z).re = tanhPart true z.im z.re ∧ (Complex.tan z).im = tanhPart false z.im z.re := by
  have h := tan_ofComplex z
  unfold CSpec.tan CVal.ofComplex at h
  rw [tanhRe_coe, tanhIm_coe] at h
  exact coe_pair_eq h

theorem tanh_parts (z : ℂ) : (Complex.tanh z).re = tanhPart false z.re z.im ∧ (Complex.tanh z).im = tanhPart true z.re z.im := by
  have h := tanh_ofComplex z
  unfold CSpec.tanh CVal.ofComplex at h
  rw [tanhRe_coe, tanhIm_coe] at h
  exact coe_pair_eq h

/-! ### The rounded parts -/

theorem toRat_eq_zero' {a : AzRat} (h : a.num = 0) : (a.toRat : ℝ) = 0 := by
  exact_mod_cast (AzRat.toRat_eq_zero_iff a).mpr h

/-- **Every product is correctly rounded** at rationals. -/
theorem sinCosRatPart_eq (sn sh : Bool) (a b : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    sinCosRatPart sn sh a b p mode
      = roundVal p mode (some ((trigHypVal sn sh (a.toRat : ℝ) (b.toRat : ℝ) : ℝ) : EReal)) := by
  unfold sinCosRatPart
  by_cases hz : (sn = true ∧ a.num = 0) ∨ (sh = true ∧ b.num = 0)
  · rw [ite_eq_left hz]
    have : trigHypVal sn sh (a.toRat : ℝ) (b.toRat : ℝ) = 0 := by
      unfold trigHypVal
      rcases hz with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [toRat_eq_zero' h] <;> simp
    rw [this, EReal.coe_zero, roundVal_zero]
  rw [ite_eq_right hz]
  by_cases hb : b.num = 0
  · have hsh : sh = false := by
      by_contra h; exact hz (Or.inr ⟨by simpa using h, hb⟩)
    rw [dite_eq_left hb, toRat_eq_zero' hb, hsh]
    unfold trigHypVal
    cases sn
    · simp only [Bool.false_eq_true, ↓reduceIte, Real.cosh_zero, mul_one]
      rw [cosRatPrecRound_eq, Spec.cos_coe]
    · simp only [Bool.false_eq_true, ↓reduceIte, Real.cosh_zero, mul_one]
      rw [sinRatPrecRound_eq, Spec.sin_coe]
  rw [dite_eq_right hb]
  by_cases ha : a.num = 0
  · have hsn : sn = false := by
      by_contra h; exact hz (Or.inl ⟨by simpa using h, ha⟩)
    rw [dite_eq_left ha, toRat_eq_zero' ha, hsn]
    unfold trigHypVal
    cases sh
    · simp only [Bool.false_eq_true, ↓reduceIte, Real.cos_zero, one_mul]
      rw [coshRatPrecRound_eq, Spec.cosh_coe]
    · simp only [Bool.false_eq_true, ↓reduceIte, Real.cos_zero, one_mul]
      rw [sinhRatPrecRound_eq, Spec.sinh_coe]
  · rw [dite_eq_right ha, trigHypRatPart_eq]

/-- **The real part of `tanh` is correctly rounded** at rationals. -/
theorem tanhRatRe_eq (a b : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) : tanhRatRe a b p mode
    = roundVal p mode (some ((tanhPart false (a.toRat : ℝ) (b.toRat : ℝ) : ℝ) : EReal)) := by
  unfold tanhRatRe
  by_cases h : a.num = 0 ∨ b.num = 0
  · have h1 := tanhRe_coe (a.toRat : ℝ) (b.toRat : ℝ)
    unfold CSpec.tanhRe at h1
    rw [ite_eq_left (by
      rcases h with h | h
      · exact Or.inl (by rw [toRat_eq_zero' h, EReal.coe_zero])
      · exact Or.inr (Or.inl (by rw [toRat_eq_zero' h, EReal.coe_zero]))), Option.bind_some] at h1
    rw [dite_eq_left h, tanhRatPrecRound_eq, h1]
  · rw [dite_eq_right h, tanhRatPartRound_eq]

/-- **The imaginary part of `tanh` is correctly rounded** at rationals. -/
theorem tanhRatIm_eq (a b : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) : tanhRatIm a b p mode
    = roundVal p mode (some ((tanhPart true (a.toRat : ℝ) (b.toRat : ℝ) : ℝ) : EReal)) := by
  unfold tanhRatIm
  have h1 := tanhIm_coe (a.toRat : ℝ) (b.toRat : ℝ)
  unfold CSpec.tanhIm at h1
  by_cases hb : b.num = 0
  · rw [ite_eq_left (Or.inl (by rw [toRat_eq_zero' hb, EReal.coe_zero]))] at h1
    rw [dite_eq_left hb, ← h1, roundVal_zero]
  have hb0 : (b.toRat : ℝ) ≠ 0 := by exact_mod_cast toRat_ne_zero hb
  rw [dite_eq_right hb]
  by_cases ha : a.num = 0
  · rw [ite_eq_right (by simpa using hb0), ite_eq_left (by rw [toRat_eq_zero' ha, EReal.coe_zero]),
      Option.bind_some] at h1
    rw [dite_eq_left ha, tanRatPrecRound_eq, h1]
  · rw [dite_eq_right ha, tanhRatPartRound_eq]

section

variable (w : AzGaussianRat) (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

/-- **`sin w` is correctly rounded** for a Gaussian rational `w`. -/
theorem sinGaussianRatPrecRound_eq_roundC : sinGaussianRatPrecRound w pRe pIm mRe mIm
    = roundC pRe pIm mRe mIm (Complex.sin w.toComplex) := by
  unfold sinGaussianRatPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]
  rw [sinCosRatPart_eq, sinCosRatPart_eq, roundC_eq, (sin_parts _).1, (sin_parts _).2]
  rfl

/-- **`cos w` is correctly rounded** for a Gaussian rational `w`. -/
theorem cosGaussianRatPrecRound_eq_roundC : cosGaussianRatPrecRound w pRe pIm mRe mIm
    = roundC pRe pIm mRe mIm (Complex.cos w.toComplex) := by
  unfold cosGaussianRatPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]
  rw [sinCosRatPart_eq, sinCosRatPart_eq, roundC_eq, (cos_parts _).1, (cos_parts _).2, roundVal_neg]
  rfl

/-- **`sinh w` is correctly rounded** for a Gaussian rational `w`. -/
theorem sinhGaussianRatPrecRound_eq_roundC : sinhGaussianRatPrecRound w pRe pIm mRe mIm
    = roundC pRe pIm mRe mIm (Complex.sinh w.toComplex) := by
  unfold sinhGaussianRatPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]
  rw [sinCosRatPart_eq, sinCosRatPart_eq, roundC_eq, (sinh_parts _).1, (sinh_parts _).2]
  rfl

/-- **`cosh w` is correctly rounded** for a Gaussian rational `w`. -/
theorem coshGaussianRatPrecRound_eq_roundC : coshGaussianRatPrecRound w pRe pIm mRe mIm
    = roundC pRe pIm mRe mIm (Complex.cosh w.toComplex) := by
  unfold coshGaussianRatPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]
  rw [sinCosRatPart_eq, sinCosRatPart_eq, roundC_eq, (cosh_parts _).1, (cosh_parts _).2]
  rfl

/-- **`tan w` is correctly rounded** for a Gaussian rational `w`. -/
theorem tanGaussianRatPrecRound_eq_roundC : tanGaussianRatPrecRound w pRe pIm mRe mIm
    = roundC pRe pIm mRe mIm (Complex.tan w.toComplex) := by
  unfold tanGaussianRatPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]
  rw [tanhRatRe_eq, tanhRatIm_eq, roundC_eq, (tan_parts _).1, (tan_parts _).2]
  rfl

/-- **`tanh w` is correctly rounded** for a Gaussian rational `w`. -/
theorem tanhGaussianRatPrecRound_eq_roundC : tanhGaussianRatPrecRound w pRe pIm mRe mIm
    = roundC pRe pIm mRe mIm (Complex.tanh w.toComplex) := by
  unfold tanhGaussianRatPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]
  rw [tanhRatRe_eq, tanhRatIm_eq, roundC_eq, (tanh_parts _).1, (tanh_parts _).2]
  rfl

end

end Azurite.AzComplexBigExpFloat
