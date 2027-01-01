/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.RecipHyp
public import Azurite.AzComplexBigExpFloat.Equiv.RecipTrigGaussianRat

@[expose] public section

/-!
# Correct rounding of `sech z`, `csch z` and `coth z`

* `sechPrecRound_eq_liftC`, `cschPrecRound_eq_liftC`, `cothPrecRound_eq_liftC`: for **all** operands the functions are the lifts of
  the specifications `CSpec.sech`, `CSpec.csch` and `CSpec.coth`, whose parts are those of `sec`, `csc` and `cot` with the parts of `z`
  exchanged.
* `…_eq_roundC`: for a finite `z` (`z ≠ 0` for the last two) the results are `1/cosh z`, `1/sinh z` and `cosh z/sinh z` with the two
  parts correctly rounded, independently.
* `…GaussianRatPrecRound_eq`, `…GaussianRatPrecRound_eq_roundC`: the same for a Gaussian rational.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

namespace CSpec

/-- `sech v`. -/
noncomputable def sech (v : CVal) : CVal := (secCsc false false v.2 v.1, (secCsc false true v.2 v.1).map fun x => -x)

/-- `csch v`. -/
noncomputable def csch (v : CVal) : CVal := (secCsc true true v.2 v.1, (secCsc true false v.2 v.1).map fun x => -x)

/-- `coth v`. -/
noncomputable def coth (v : CVal) : CVal := (cotPartOf true v.2 v.1, (cotPartOf false v.2 v.1).map fun x => -x)

end CSpec

theorem sinh_cosh_parts (c : ℂ) : Complex.sinh c = ⟨Real.sinh c.re * Real.cos c.im, Real.cosh c.re * Real.sin c.im⟩ ∧
    Complex.cosh c = ⟨Real.cosh c.re * Real.cos c.im, Real.sinh c.re * Real.sin c.im⟩ := by
  have e : c = (c.re : ℂ) + c.im * Complex.I := (Complex.re_add_im c).symm
  constructor
  · conv_lhs => rw [e, Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
    apply Complex.ext <;>
      simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
  · conv_lhs => rw [e, Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
    apply Complex.ext <;>
      simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]

/-- The parts of `1/cosh c`, `1/sinh c` and `cosh c/sinh c`. -/
theorem recip_hyp_parts (c : ℂ) :
    ((Complex.cosh c)⁻¹.re = recipPart false false c.im c.re ∧ (Complex.cosh c)⁻¹.im = -recipPart false true c.im c.re) ∧
    ((Complex.sinh c)⁻¹.re = recipPart true true c.im c.re ∧ (Complex.sinh c)⁻¹.im = -recipPart true false c.im c.re) ∧
    ((Complex.cosh c / Complex.sinh c).re = cotPart true c.im c.re ∧
      (Complex.cosh c / Complex.sinh c).im = -cotPart false c.im c.re) := by
  obtain ⟨hs, hc⟩ := sinh_cosh_parts c
  have h1 : (1 : ℂ) = ⟨1, 0⟩ := rfl
  have k1 := Real.sin_sq_add_cos_sq c.im
  have k2 := Real.cosh_sq c.re
  have n1 : (Real.sinh c.re * Real.cos c.im) * (Real.sinh c.re * Real.cos c.im)
      + (Real.cosh c.re * Real.sin c.im) * (Real.cosh c.re * Real.sin c.im) = Real.sin c.im ^ 2 + Real.sinh c.re ^ 2 := by
    linear_combination Real.sin c.im ^ 2 * k2 + Real.sinh c.re ^ 2 * k1
  have n2 : (Real.cosh c.re * Real.cos c.im) * (Real.cosh c.re * Real.cos c.im)
      + (Real.sinh c.re * Real.sin c.im) * (Real.sinh c.re * Real.sin c.im) = Real.cos c.im ^ 2 + Real.sinh c.re ^ 2 := by
    linear_combination Real.cos c.im ^ 2 * k2 + Real.sinh c.re ^ 2 * k1
  obtain ⟨a1, a2⟩ := div_parts h1 hc
  obtain ⟨b1, b2⟩ := div_parts h1 hs
  obtain ⟨c1, c2⟩ := div_parts hc hs
  rw [n2] at a1 a2
  rw [n1] at b1 b2 c1 c2
  rw [← one_div, ← one_div, a1, a2, b1, b2, c1, c2]
  unfold recipPart cotPart
  simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.bne_true, Bool.bne_false, Bool.not_false]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · congr 1; ring
  · rw [← neg_div]; congr 1; ring
  · congr 1; ring
  · rw [← neg_div]; congr 1; ring
  · congr 1; linear_combination Real.sinh c.re * Real.cosh c.re * k1
  · rw [← neg_div]; congr 1; linear_combination -(Real.sin c.im * Real.cos c.im) * k2

theorem sech_ofComplex (c : ℂ) : CSpec.sech (CVal.ofComplex c) = CVal.ofComplex ((Complex.cosh c)⁻¹) := by
  obtain ⟨⟨h1, h2⟩, -⟩ := recip_hyp_parts c
  unfold CSpec.sech CVal.ofComplex
  rw [secCsc_coe _ _ (by simp), secCsc_coe _ _ (by simp), h1, h2, Option.map_some, EReal.coe_neg]

theorem csch_ofComplex {c : ℂ} (h0 : c ≠ 0) : CSpec.csch (CVal.ofComplex c) = CVal.ofComplex ((Complex.sinh c)⁻¹) := by
  obtain ⟨-, ⟨h1, h2⟩, -⟩ := recip_hyp_parts c
  unfold CSpec.csch CVal.ofComplex
  rw [secCsc_coe _ _ (fun _ => (ne_zero_parts h0).symm), secCsc_coe _ _ (fun _ => (ne_zero_parts h0).symm), h1, h2, Option.map_some, EReal.coe_neg]

theorem coth_ofComplex {c : ℂ} (h0 : c ≠ 0) : CSpec.coth (CVal.ofComplex c) = CVal.ofComplex (Complex.cosh c / Complex.sinh c) := by
  obtain ⟨-, -, h1, h2⟩ := recip_hyp_parts c
  unfold CSpec.coth CVal.ofComplex
  rw [cotPartOf_coe _ (ne_zero_parts h0).symm, cotPartOf_coe _ (ne_zero_parts h0).symm, h1, h2, Option.map_some, EReal.coe_neg]

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

/-- **`sech z`** is the lift of `CSpec.sech`, for all operands. -/
theorem sechPrecRound_eq_liftC (z : AzComplexBigExpFloat) :
    sechPrecRound z pRe pIm mRe mIm = liftC CSpec.sech z pRe pIm mRe mIm := by
  unfold sechPrecRound liftC CSpec.sech roundCVal
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), recipRulePart_eq, recipRulePart_eq, roundVal_map_neg]
  rfl

/-- **`sech z` is correctly rounded.** -/
theorem sechPrecRound_eq_roundC {z : AzComplexBigExpFloat} (hz : z.isFinite = true) :
    sechPrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm ((Complex.cosh (toComplex z))⁻¹) := by
  rw [sechPrecRound_eq_liftC, liftC_finite (g := fun c => (Complex.cosh c)⁻¹) hz (sech_ofComplex _)]

/-- **`sech w`** is the rounding of `CSpec.sech`, for all Gaussian rationals `w`. -/
theorem sechGaussianRatPrecRound_eq (w : AzGaussianRat) : sechGaussianRatPrecRound w pRe pIm mRe mIm
    = roundCVal pRe pIm mRe mIm (CSpec.sech (CVal.ofComplex w.toComplex)) := by
  unfold sechGaussianRatPrecRound CSpec.sech roundCVal CVal.ofComplex
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), recipRatPart_eq, recipRatPart_eq, roundVal_map_neg]
  rfl

/-- **`sech w` is correctly rounded** for a Gaussian rational `w`. -/
theorem sechGaussianRatPrecRound_eq_roundC (w : AzGaussianRat) : sechGaussianRatPrecRound w pRe pIm mRe mIm
    = roundC pRe pIm mRe mIm ((Complex.cosh w.toComplex)⁻¹) := by
  rw [sechGaussianRatPrecRound_eq, sech_ofComplex, roundC]

/-- **`csch z`** is the lift of `CSpec.csch`, for all operands. -/
theorem cschPrecRound_eq_liftC (z : AzComplexBigExpFloat) :
    cschPrecRound z pRe pIm mRe mIm = liftC CSpec.csch z pRe pIm mRe mIm := by
  unfold cschPrecRound liftC CSpec.csch roundCVal
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), recipRulePart_eq, recipRulePart_eq, roundVal_map_neg]
  rfl

/-- **`csch z` is correctly rounded.** -/
theorem cschPrecRound_eq_roundC {z : AzComplexBigExpFloat} (hz : z.isFinite = true) (h0 : toComplex z ≠ 0) :
    cschPrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm ((Complex.sinh (toComplex z))⁻¹) := by
  rw [cschPrecRound_eq_liftC, liftC_finite (g := fun c => (Complex.sinh c)⁻¹) hz (csch_ofComplex h0)]

/-- **`csch w`** is the rounding of `CSpec.csch`, for all Gaussian rationals `w`. -/
theorem cschGaussianRatPrecRound_eq (w : AzGaussianRat) : cschGaussianRatPrecRound w pRe pIm mRe mIm
    = roundCVal pRe pIm mRe mIm (CSpec.csch (CVal.ofComplex w.toComplex)) := by
  unfold cschGaussianRatPrecRound CSpec.csch roundCVal CVal.ofComplex
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), recipRatPart_eq, recipRatPart_eq, roundVal_map_neg]
  rfl

/-- **`csch w` is correctly rounded** for a Gaussian rational `w` that is not `0`. -/
theorem cschGaussianRatPrecRound_eq_roundC (w : AzGaussianRat) (h0 : w.toComplex ≠ 0) : cschGaussianRatPrecRound w pRe pIm mRe mIm
    = roundC pRe pIm mRe mIm ((Complex.sinh w.toComplex)⁻¹) := by
  rw [cschGaussianRatPrecRound_eq, csch_ofComplex h0, roundC]

/-- **`coth z`** is the lift of `CSpec.coth`, for all operands. -/
theorem cothPrecRound_eq_liftC (z : AzComplexBigExpFloat) :
    cothPrecRound z pRe pIm mRe mIm = liftC CSpec.coth z pRe pIm mRe mIm := by
  unfold cothPrecRound liftC CSpec.coth roundCVal
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), cotRulePart_eq, cotRulePart_eq, roundVal_map_neg]
  rfl

/-- **`coth z` is correctly rounded.** -/
theorem cothPrecRound_eq_roundC {z : AzComplexBigExpFloat} (hz : z.isFinite = true) (h0 : toComplex z ≠ 0) :
    cothPrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.cosh (toComplex z) / Complex.sinh (toComplex z)) := by
  rw [cothPrecRound_eq_liftC, liftC_finite (g := fun c => Complex.cosh c / Complex.sinh c) hz (coth_ofComplex h0)]

/-- **`coth w`** is the rounding of `CSpec.coth`, for all Gaussian rationals `w`. -/
theorem cothGaussianRatPrecRound_eq (w : AzGaussianRat) : cothGaussianRatPrecRound w pRe pIm mRe mIm
    = roundCVal pRe pIm mRe mIm (CSpec.coth (CVal.ofComplex w.toComplex)) := by
  unfold cothGaussianRatPrecRound CSpec.coth roundCVal CVal.ofComplex
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), cotRatPart_eq, cotRatPart_eq, roundVal_map_neg]
  rfl

/-- **`coth w` is correctly rounded** for a Gaussian rational `w` that is not `0`. -/
theorem cothGaussianRatPrecRound_eq_roundC (w : AzGaussianRat) (h0 : w.toComplex ≠ 0) : cothGaussianRatPrecRound w pRe pIm mRe mIm
    = roundC pRe pIm mRe mIm (Complex.cosh w.toComplex / Complex.sinh w.toComplex) := by
  rw [cothGaussianRatPrecRound_eq, coth_ofComplex h0, roundC]

end

end Azurite.AzComplexBigExpFloat
