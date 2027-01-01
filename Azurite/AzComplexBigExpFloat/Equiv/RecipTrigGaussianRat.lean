/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.RecipTrigGaussianRat
public import Azurite.AzComplexBigExpFloat.Equiv.RecipTrig
public import Azurite.AzComplexBigExpFloat.Equiv.TrigGaussianRat
public import Azurite.AzBigExpFloat.Equiv.SecWithPeriod
public import Azurite.AzBigExpFloat.Equiv.Csc
public import Azurite.AzBigExpFloat.Equiv.Cot
public import Azurite.AzBigExpFloat.Equiv.Sech
public import Azurite.AzBigExpFloat.Equiv.Csch
public import Azurite.AzBigExpFloat.Equiv.Coth

@[expose] public section

/-!
# Correct rounding of `sec w`, `csc w` and `cot w` for a Gaussian rational `w`

`secGaussianRatPrecRound_eq_roundC`, and for `w ≠ 0` `cscGaussianRatPrecRound_eq_roundC` and `cotGaussianRatPrecRound_eq_roundC`: the
results are `1/cos w`, `1/sin w` and `cos w/sin w` with the two parts correctly rounded, independently.  `…_eq`: for all `w` they
are the roundings of the specifications for floats.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-- **Every part of `sec` and `csc` follows the rules** at rationals. -/
theorem recipRatPart_eq (cs im : Bool) (a b : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    recipRatPart cs im a b p mode
      = roundVal p mode (CSpec.secCsc cs im (some ((a.toRat : ℝ) : EReal)) (some ((b.toRat : ℝ) : EReal))) := by
  have hz : ∀ {x : AzRat}, x.num = 0 → (x.toRat : ℝ) = 0 := toRat_eq_zero'
  have hn : ∀ {x : AzRat}, x.num ≠ 0 → (x.toRat : ℝ) ≠ 0 := fun h => by exact_mod_cast toRat_ne_zero h
  unfold recipRatPart
  by_cases h1 : cs = true ∧ a.num = 0 ∧ b.num = 0
  · rw [ite_eq_left h1, hz h1.2.1, hz h1.2.2, h1.1]
    unfold CSpec.secCsc
    rw [ite_eq_left ⟨rfl, by simp, by simp⟩]
    rfl
  have h1' : cs = true → (a.toRat : ℝ) ≠ 0 ∨ (b.toRat : ℝ) ≠ 0 := fun hc => by
    by_cases ha : a.num = 0
    · exact Or.inr (hn fun hb => h1 ⟨hc, ha, hb⟩)
    · exact Or.inl (hn ha)
  rw [ite_eq_right h1, secCsc_coe cs im h1']
  by_cases h2 : ((cs != im) = true ∧ a.num = 0) ∨ (im = true ∧ b.num = 0)
  · rw [ite_eq_left h2, recipPart_zero (h2.imp (fun h => ⟨h.1, hz h.2⟩) (fun h => ⟨h.1, hz h.2⟩)), EReal.coe_zero, roundVal_zero]
  rw [ite_eq_right h2]
  rw [not_or] at h2
  by_cases hb : b.num = 0
  · have him : im = false := by
      by_contra h; exact h2.2 ⟨by simpa using h, hb⟩
    subst him
    have ha : cs = true → a.num ≠ 0 := fun hc ha => h1 ⟨hc, ha, hb⟩
    have hs : cs = true → Real.sin (a.toRat : ℝ) ≠ 0 := fun hc => (irrational_sin_rat (toRat_ne_zero (ha hc))).ne_zero
    rw [dite_eq_left hb, hz hb, recipPart_axis cs hs]
    cases cs
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [secRatPrecRound_eq, Spec.sec_coe]
    · simp only [↓reduceIte]
      rw [cscRatPrecRound_eq, (csc_cot_coe (hs rfl)).1]
  rw [dite_eq_right hb]
  by_cases ha : a.num = 0
  · have hci : im = cs := by
      by_contra h
      exact h2.1 ⟨by cases cs <;> cases im <;> simp_all, ha⟩
    subst hci
    rw [dite_eq_left ha, hz ha, recipPart_im_axis im (hn hb)]
    cases im
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [sechRatPrecRound_eq, Spec.sech_coe]
    · simp only [↓reduceIte]
      rw [cschRatPrecRound_eq, Spec.csch_coe (hn hb), finiteOrNone_coe]
  · rw [dite_eq_right ha, recipRatPartRound_eq]

/-- **Every part of `cot` follows the rules** at rationals. -/
theorem cotRatPart_eq (im : Bool) (a b : AzRat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    cotRatPart im a b p mode
      = roundVal p mode (CSpec.cotPartOf im (some ((a.toRat : ℝ) : EReal)) (some ((b.toRat : ℝ) : EReal))) := by
  have hz : ∀ {x : AzRat}, x.num = 0 → (x.toRat : ℝ) = 0 := toRat_eq_zero'
  have hn : ∀ {x : AzRat}, x.num ≠ 0 → (x.toRat : ℝ) ≠ 0 := fun h => by exact_mod_cast toRat_ne_zero h
  unfold cotRatPart
  by_cases h1 : a.num = 0 ∧ b.num = 0
  · rw [ite_eq_left h1, hz h1.1, hz h1.2]
    unfold CSpec.cotPartOf
    rw [ite_eq_left ⟨by simp, by simp⟩]
    rfl
  have h1' : (a.toRat : ℝ) ≠ 0 ∨ (b.toRat : ℝ) ≠ 0 := by
    by_cases ha : a.num = 0
    · exact Or.inr (hn fun hb => h1 ⟨ha, hb⟩)
    · exact Or.inl (hn ha)
  rw [ite_eq_right h1, cotPartOf_coe im h1']
  by_cases hb : b.num = 0
  · have hs : Real.sin (a.toRat : ℝ) ≠ 0 := (irrational_sin_rat (toRat_ne_zero fun ha => h1 ⟨ha, hb⟩)).ne_zero
    rw [dite_eq_left hb, hz hb]
    cases im
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [cotPart_axis hs, cotRatPrecRound_eq, (csc_cot_coe hs).2]
    · simp only [↓reduceIte]
      rw [cotPart_zero (im := true) (by simp), EReal.coe_zero, roundVal_zero]
  rw [dite_eq_right hb]
  by_cases ha : a.num = 0
  · rw [dite_eq_left ha, hz ha]
    cases im
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [cotPart_zero (im := false) (by simp), EReal.coe_zero, roundVal_zero]
    · simp only [↓reduceIte]
      rw [cotPart_im_axis (hn hb), cothRatPrecRound_eq, Spec.coth_coe (hn hb), finiteOrNone_coe]
  · rw [dite_eq_right ha, cotRatPartRound_eq]

section

variable (w : AzGaussianRat) (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

/-- **`sec w`** is the rounding of `CSpec.sec`, for all `w`. -/
theorem secGaussianRatPrecRound_eq : secGaussianRatPrecRound w pRe pIm mRe mIm
    = roundCVal pRe pIm mRe mIm (CSpec.sec (CVal.ofComplex w.toComplex)) := by
  unfold secGaussianRatPrecRound CSpec.sec roundCVal CVal.ofComplex
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), recipRatPart_eq, recipRatPart_eq]
  rfl

/-- **`sec w` is correctly rounded** for a Gaussian rational `w`. -/
theorem secGaussianRatPrecRound_eq_roundC : secGaussianRatPrecRound w pRe pIm mRe mIm
    = roundC pRe pIm mRe mIm ((Complex.cos w.toComplex)⁻¹) := by
  rw [secGaussianRatPrecRound_eq, sec_ofComplex, roundC]

/-- **`csc w`** is the rounding of `CSpec.csc`, for all `w`. -/
theorem cscGaussianRatPrecRound_eq : cscGaussianRatPrecRound w pRe pIm mRe mIm
    = roundCVal pRe pIm mRe mIm (CSpec.csc (CVal.ofComplex w.toComplex)) := by
  unfold cscGaussianRatPrecRound CSpec.csc roundCVal CVal.ofComplex
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), recipRatPart_eq, recipRatPart_eq, roundVal_map_neg]
  rfl

/-- **`csc w` is correctly rounded** for a Gaussian rational `w` that is not `0`. -/
theorem cscGaussianRatPrecRound_eq_roundC (h0 : w.toComplex ≠ 0) : cscGaussianRatPrecRound w pRe pIm mRe mIm
    = roundC pRe pIm mRe mIm ((Complex.sin w.toComplex)⁻¹) := by
  rw [cscGaussianRatPrecRound_eq, csc_ofComplex h0, roundC]

/-- **`cot w`** is the rounding of `CSpec.cot`, for all `w`. -/
theorem cotGaussianRatPrecRound_eq : cotGaussianRatPrecRound w pRe pIm mRe mIm
    = roundCVal pRe pIm mRe mIm (CSpec.cot (CVal.ofComplex w.toComplex)) := by
  unfold cotGaussianRatPrecRound CSpec.cot roundCVal CVal.ofComplex
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), cotRatPart_eq, cotRatPart_eq, roundVal_map_neg]
  rfl

/-- **`cot w` is correctly rounded** for a Gaussian rational `w` that is not `0`. -/
theorem cotGaussianRatPrecRound_eq_roundC (h0 : w.toComplex ≠ 0) : cotGaussianRatPrecRound w pRe pIm mRe mIm
    = roundC pRe pIm mRe mIm (Complex.cos w.toComplex / Complex.sin w.toComplex) := by
  rw [cotGaussianRatPrecRound_eq, cot_ofComplex h0, roundC]

end

end Azurite.AzComplexBigExpFloat
