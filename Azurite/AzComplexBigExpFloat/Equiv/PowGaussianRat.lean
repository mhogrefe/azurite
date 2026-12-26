/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.PowGaussianRat
public import Azurite.AzComplexBigExpFloat.Equiv.Pow

@[expose] public section

/-!
# Correct rounding of `z ^ w` for Gaussian rationals

`gaussianRatPowGaussianRatPrecRound_eq`: for **all** Gaussian rationals `z` and `w` the result is the value `CSpec.pow`, that of
the function for floats, with both parts correctly rounded.  For `z ≠ 0` it is the power of `ℂ`
(`gaussianRatPowGaussianRatPrecRound_eq_roundC`).
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

/-- **`z ^ w` is correctly rounded** for Gaussian rationals `z ≠ 0` and `w`. -/
theorem gaussianRatPowGaussianRatPrecRound_eq_roundC {z : AzGaussianRat} (h0 : z ≠ 0) (w : AzGaussianRat) :
    gaussianRatPowGaussianRatPrecRound z w pRe pIm mRe mIm
      = roundC pRe pIm mRe mIm (z.toComplex ^ w.toComplex) := by
  unfold gaussianRatPowGaussianRatPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), dite_eq_right h0, roundC_eq]
  dsimp only
  rw [powRatPart_eq, powRatPart_eq]
  rfl

/-- The sign of an integer. -/
theorem signPart_spec (a : AzInt) : ∃ s : ℝ, (((if a.abs = 0 then 0 else if a.sign then 1 else -1 : AzInt).toInt : ℤ) : ℝ) = s ∧
    ((s = 0 ∧ a.toInt = 0) ∨ (s = 1 ∧ 0 < a.toInt) ∨ (s = -1 ∧ a.toInt < 0)) := by
  refine ⟨_, rfl, ?_⟩
  rcases AzInt.sign_cases a with ⟨h1, h2⟩ | ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩
  · exact Or.inl ⟨by rw [ite_eq_left h1]; simp, h2⟩
  · exact Or.inr (Or.inl ⟨by rw [ite_eq_right h1, h2]; simp, h3⟩)
  · exact Or.inr (Or.inr ⟨by rw [ite_eq_right h1, h2]; simp, h3⟩)

/-- The value of a power of `0` only depends on the signs of the parts of the exponent. -/
theorem pow_zero_congr {c d : ℂ} (h : ∀ sn : Bool, (partOf sn c = 0 ∧ partOf sn d = 0) ∨
    (0 < partOf sn c ∧ 0 < partOf sn d) ∨ (partOf sn c < 0 ∧ partOf sn d < 0)) :
    CSpec.pow (CVal.ofComplex 0) (CVal.ofComplex c) = CSpec.pow (CVal.ofComplex 0) (CVal.ofComplex d) := by
  have hL : CSpec.lnAbs false (CVal.ofComplex 0) = some ⊥ := by
    unfold CSpec.lnAbs
    rw [ite_eq_right (CSpec.not_isInf_ofComplex 0), ite_eq_left (CSpec.isFin_ofComplex 0), CSpec.val_ofComplex]
    simp [CSpec.halfLog, lnS]
  have hθ : CSpec.powArg false (CVal.ofComplex 0) = some 0 := by
    unfold CSpec.powArg
    rw [ite_eq_right (by simp)]
    simp only [CSpec.bind₂, CVal.ofComplex, Option.bind_some, Spec.atan2_coe_coe]
    rw [show (⟨(0 : ℂ).re, (0 : ℂ).im⟩ : ℂ) = 0 from rfl, Complex.arg_zero, EReal.coe_zero]
  have key : ∀ x y : ℝ, ((x = 0 ∧ y = 0) ∨ (0 < x ∧ 0 < y) ∨ (x < 0 ∧ y < 0)) →
      CSpec.mulZ (some (x : EReal)) (some ⊥) = CSpec.mulZ (some (y : EReal)) (some ⊥) := by
    rintro x y (⟨rfl, rfl⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rfl
    · unfold CSpec.mulZ
      simp [CSpec.bind₂, Spec.mul, h1.ne', h2.ne', EReal.coe_mul_bot_of_pos h1, EReal.coe_mul_bot_of_pos h2]
    · unfold CSpec.mulZ
      simp [CSpec.bind₂, Spec.mul, h1.ne, h2.ne, EReal.coe_mul_bot_of_neg h1, EReal.coe_mul_bot_of_neg h2]
  have hre := h false
  have him := h true
  have hneg : (∃ a, (CVal.ofComplex c).1 = some a ∧ a < 0) ↔ ∃ a, (CVal.ofComplex d).1 = some a ∧ a < 0 := by
    have e : ∀ c : ℂ, (∃ a, (CVal.ofComplex c).1 = some a ∧ a < 0) ↔ partOf false c < 0 := fun c =>
      ⟨fun ⟨a, h1, h2⟩ => by
        have : ((c.re : ℝ) : EReal) = a := Option.some.inj h1
        rw [← this] at h2; exact_mod_cast h2, fun h => ⟨_, rfl, by exact_mod_cast h⟩⟩
    rw [e, e]
    rcases hre with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · exact ⟨fun h => absurd h (not_lt.mpr h1.le), fun h => absurd h (not_lt.mpr h2.le)⟩
    · exact ⟨fun _ => h2, fun _ => h1⟩
  unfold CSpec.pow
  simp only [hneg]
  congr 1
  unfold CSpec.powRuleAt CSpec.powRule
  rw [hL, hθ]
  simp only [CSpec.mulZ_zero_right]
  have e1 : CSpec.mulZ (CVal.ofComplex c).1 (some ⊥) = CSpec.mulZ (CVal.ofComplex d).1 (some ⊥) := key _ _ hre
  have e2 : CSpec.mulZ (CVal.ofComplex c).2 (some ⊥) = CSpec.mulZ (CVal.ofComplex d).2 (some ⊥) := key _ _ him
  rw [e1, e2]

/-- **`z ^ w`** for all Gaussian rationals. -/
theorem gaussianRatPowGaussianRatPrecRound_eq (z w : AzGaussianRat) :
    gaussianRatPowGaussianRatPrecRound z w pRe pIm mRe mIm
      = roundCVal pRe pIm mRe mIm (CSpec.pow (CVal.ofComplex z.toComplex) (CVal.ofComplex w.toComplex)) := by
  by_cases h0 : z = 0
  swap
  · have h0' : z.toComplex ≠ 0 := (toComplex_eq_zero_iff z).not.mpr h0
    rw [gaussianRatPowGaussianRatPrecRound_eq_roundC pRe pIm mRe mIm h0]
    unfold CSpec.pow
    rw [ite_eq_right (fun h => h0' (CSpec.ofComplex_injective h.1)), powRuleAt_ofComplex false h0']
    rfl
  · have hz : z.toComplex = 0 := (toComplex_eq_zero_iff z).mpr h0
    unfold gaussianRatPowGaussianRatPrecRound gaussianIntPowGaussianIntPrecRound
    rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), dite_eq_left h0, powPrecRound_eq_liftC₂, hz]
    unfold liftC₂
    rw [toCVal_of_isFinite (ofAzGaussianInt_spec _).1, toCVal_of_isFinite (ofAzGaussianInt_spec _).1,
      (ofAzGaussianInt_spec _).2, (ofAzGaussianInt_spec _).2]
    have hzero : (⟨((0 : AzGaussianInt).re.toInt : ℝ), ((0 : AzGaussianInt).im.toInt : ℝ)⟩ : ℂ) = 0 := by
      show (⟨((0 : AzInt).toInt : ℝ), ((0 : AzInt).toInt : ℝ)⟩ : ℂ) = 0
      apply Complex.ext <;> simp
    rw [hzero]
    congr 1
    refine pow_zero_congr fun sn => ?_
    have hd := den_pos w
    have go : ∀ a : AzInt, (((((if a.abs = 0 then 0 else if a.sign then 1 else -1 : AzInt).toInt : ℤ) : ℝ) = 0 ∧
        (a.toInt : ℝ) / w.den.toNat = 0) ∨
        (0 < (((if a.abs = 0 then 0 else if a.sign then 1 else -1 : AzInt).toInt : ℤ) : ℝ) ∧
          0 < (a.toInt : ℝ) / w.den.toNat) ∨
        ((((if a.abs = 0 then 0 else if a.sign then 1 else -1 : AzInt).toInt : ℤ) : ℝ) < 0 ∧
          (a.toInt : ℝ) / w.den.toNat < 0)) := fun a => by
      obtain ⟨s, hs, h⟩ := signPart_spec a
      rw [hs]
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, by rw [h2]; simp⟩
      · exact Or.inr (Or.inl ⟨by rw [h1]; norm_num, div_pos (by exact_mod_cast h2) hd⟩)
      · exact Or.inr (Or.inr ⟨by rw [h1]; norm_num, div_neg_of_neg_of_pos (by exact_mod_cast h2) hd⟩)
    cases sn
    · have h1 : partOf false w.toComplex = (w.num.re.toInt : ℝ) / w.den.toNat := toComplex_re_eq w
      rw [h1]
      exact go w.num.re
    · have h1 : partOf true w.toComplex = (w.num.im.toInt : ℝ) / w.den.toNat := toComplex_im_eq w
      rw [h1]
      exact go w.num.im

end

end Azurite.AzComplexBigExpFloat
