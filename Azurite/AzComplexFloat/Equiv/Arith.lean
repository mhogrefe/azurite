/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.GaussianRat
public import Azurite.AzComplexBigExpFloat.Equiv.GaussianRat
public import Azurite.AzFloat.Equiv.Misc

@[expose] public section

/-!
# Correctness of the arithmetic on `AzComplexFloat`

Every operation is the fitted (`fitC`) correct rounding of its specification (`CSpec`, on pairs of
extended reals), **for all operands**: `addPrecRound_eq`, …, `subMulGaussianRatPrecRound_eq`.  Only a
division by zero is different, since it depends on the sign of the zero (`divPrecRound_of_isZero`).

`fitC_roundC_spec` says what this means for a complex number `c`: each part of the result has a value,
and its tag compares this value with the exact part of `c`.  What the value is beyond the exponent
range is the table `AzFloat.clampReal` (`AzFloat.toVal_fitRange_finite`).

Away from infinities, the parts of a product are those of the real fused operations, signs of zeros
included (`mulPrecRound_of_not_isInfinite`).
-/

namespace Azurite.AzComplexFloat

open AzBigExpFloat

/-- The specification value of a complex float. -/
noncomputable def toCVal (z : AzComplexFloat) : AzComplexBigExpFloat.CVal := z.toBig.toCVal

section

variable (p pRe pIm : ℕ) [NeZero p] [NeZero pRe] [NeZero pIm] (mRe mIm mode : RoundingMode)

/-- **The parts of a fitted rounding** of a complex number `c` have values, and the tags compare them
with the exact parts of `c`. -/
theorem fitC_roundC_spec (c : ℂ) (sRe sIm : Bool) :
    let r := fitC (AzComplexBigExpFloat.roundC pRe pIm mRe mIm c) pRe pIm mRe mIm sRe sIm
    ∃ u v : EReal, r.1.re.toVal = some u ∧ r.1.im.toVal = some v
      ∧ r.2.1 = compare u ((c.re : ℝ) : EReal) ∧ r.2.2 = compare v ((c.im : ℝ) : EReal) := by
  obtain ⟨u, hu, hu'⟩ := AzFloat.tag_fitRange_roundVal pRe mRe sRe c.re
  obtain ⟨v, hv, hv'⟩ := AzFloat.tag_fitRange_roundVal pIm mIm sIm c.im
  exact ⟨u, v, hu, hv, hu', hv'⟩

variable (x z w : AzComplexFloat)

/-- **`z + w`.** -/
theorem addPrecRound_eq : addPrecRound z w pRe pIm mRe mIm
    = fitC (AzComplexBigExpFloat.liftC₂ AzComplexBigExpFloat.CSpec.add z.toBig w.toBig pRe pIm mRe mIm)
      pRe pIm mRe mIm (AzFloat.addZeroSign z.re w.re mRe) (AzFloat.addZeroSign z.im w.im mIm) := by
  rw [addPrecRound, AzComplexBigExpFloat.addPrecRound_eq_liftC₂]

omit [NeZero pRe] [NeZero pIm] in
/-- The parts of a sum are the sums of the parts, signs of zeros included. -/
theorem addPrecRound_eq_pair : addPrecRound z w pRe pIm mRe mIm
    = pair (z.re.addPrecRound w.re pRe mRe) (z.im.addPrecRound w.im pIm mIm) := rfl

/-- **`z − w`.** -/
theorem subPrecRound_eq : subPrecRound z w pRe pIm mRe mIm
    = fitC (AzComplexBigExpFloat.liftC₂ AzComplexBigExpFloat.CSpec.sub z.toBig w.toBig pRe pIm mRe mIm)
      pRe pIm mRe mIm (AzFloat.addZeroSign z.re (-w.re) mRe) (AzFloat.addZeroSign z.im (-w.im) mIm) := by
  rw [subPrecRound, AzComplexBigExpFloat.subPrecRound_eq_liftC₂]

omit [NeZero pRe] [NeZero pIm] in
/-- The parts of a difference are the differences of the parts, signs of zeros included. -/
theorem subPrecRound_eq_pair : subPrecRound z w pRe pIm mRe mIm
    = pair (z.re.subPrecRound w.re pRe mRe) (z.im.subPrecRound w.im pIm mIm) := rfl

/-- **`z · w`.** -/
theorem mulPrecRound_eq : mulPrecRound z w pRe pIm mRe mIm
    = fitC (AzComplexBigExpFloat.liftC₂ AzComplexBigExpFloat.CSpec.mul z.toBig w.toBig pRe pIm mRe mIm)
      pRe pIm mRe mIm (termsZeroSign [term z.re w.re, negTerm z.im w.im] mRe)
      (termsZeroSign [term z.re w.im, term z.im w.re] mIm) := by
  rw [mulPrecRound, AzComplexBigExpFloat.mulPrecRound_eq_liftC₂]

theorem termsZeroSign_two (z₁ s₁ z₂ s₂ : Bool) (mode : RoundingMode) :
    termsZeroSign [(z₁, s₁), (z₂, s₂)] mode = AzFloat.fusedZeroSign z₁ s₁ z₂ s₂ mode := by
  cases z₁ <;> cases s₁ <;> cases z₂ <;> cases s₂ <;> rfl

omit [NeZero pRe] [NeZero pIm] in
/-- When neither factor is an infinity, the parts of `z · w` are the real fused operations
`ac − bd` and `ad + bc`, signs of zeros included. -/
theorem mulPrecRound_of_not_isInfinite (hz : z.isInfinite = false) (hw : w.isInfinite = false) :
    mulPrecRound z w pRe pIm mRe mIm
      = pair (AzFloat.mulSubMulPrecRound z.re w.re z.im w.im pRe mRe)
        (AzFloat.mulAddMulPrecRound z.re w.im z.im w.re pIm mIm) := by
  have hz' : z.toBig.isInfinite = false := hz
  have hw' : w.toBig.isInfinite = false := hw
  unfold mulPrecRound AzComplexBigExpFloat.mulPrecRound
  simp only [hz', hw', Bool.or_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte, term, negTerm,
    termsZeroSign_two]
  rfl

/-- **`z²`.** -/
theorem sqrPrecRound_eq : sqrPrecRound z pRe pIm mRe mIm
    = fitC (AzComplexBigExpFloat.liftC AzComplexBigExpFloat.CSpec.sqr z.toBig pRe pIm mRe mIm)
      pRe pIm mRe mIm (termsZeroSign [term z.re z.re, negTerm z.im z.im] mRe)
      (z.re.signBit == z.im.signBit) := by
  rw [sqrPrecRound, AzComplexBigExpFloat.sqrPrecRound_eq_liftC]

/-- **`|z|²`.** -/
theorem absSquaredPrecRound_eq : absSquaredPrecRound z p mode
    = AzFloat.fitRange (AzComplexBigExpFloat.liftCR AzComplexBigExpFloat.CSpec.absSquared z.toBig p mode)
      p mode true := by
  rw [absSquaredPrecRound, AzComplexBigExpFloat.absSquaredPrecRound_eq_liftCR]

/-- **`z / w`** for `w ≠ 0`. -/
theorem divPrecRound_eq (hw : w.isZero = false) : divPrecRound z w pRe pIm mRe mIm
    = fitC (AzComplexBigExpFloat.liftC₂ AzComplexBigExpFloat.CSpec.div z.toBig w.toBig pRe pIm mRe mIm)
      pRe pIm mRe mIm (divSigns z w mRe mIm).1 (divSigns z w mRe mIm).2 := by
  rw [divPrecRound, hw, ← AzComplexBigExpFloat.divPrecRound_eq_liftC₂]
  rfl

omit [NeZero pRe] [NeZero pIm] in
/-- **Division by zero**: the parts of `z` times `±∞`, with the sign of the real part of `w`. -/
theorem divPrecRound_of_isZero (hw : w.isZero = true) : divPrecRound z w pRe pIm mRe mIm
    = pair (AzFloat.divByZero z.re w.re) (AzFloat.divByZero z.im w.re) := by
  rw [divPrecRound, hw]; rfl

/-- **`e^(ix)`** for a real float `x`. -/
theorem cisPrecRound_eq (x : AzFloat) : cisPrecRound x pRe pIm mRe mIm
    = fitC (AzComplexBigExpFloat.liftRC AzComplexBigExpFloat.CSpec.cis x.big pRe pIm mRe mIm)
      pRe pIm mRe mIm true x.signBit := by
  rw [cisPrecRound, AzComplexBigExpFloat.cisPrecRound_eq_liftRC]

/-! ### Gaussian rationals -/

variable (q : AzGaussianRat)

/-- **The conversion of a Gaussian rational.** -/
theorem ofAzGaussianRatRound_eq : ofAzGaussianRatRound q pRe pIm mRe mIm
    = fitC (AzComplexBigExpFloat.roundC pRe pIm mRe mIm q.toComplex) pRe pIm mRe mIm true true := by
  rw [ofAzGaussianRatRound, AzComplexBigExpFloat.ofAzGaussianRatRound_eq_roundC]

/-- **The conversion of a Gaussian integer.** -/
theorem ofAzGaussianIntRound_eq (n : AzGaussianInt) : ofAzGaussianIntRound n pRe pIm mRe mIm
    = fitC (AzComplexBigExpFloat.roundC pRe pIm mRe mIm ⟨(n.re.toInt : ℝ), (n.im.toInt : ℝ)⟩)
      pRe pIm mRe mIm true true := by
  rw [ofAzGaussianIntRound, AzComplexBigExpFloat.ofAzGaussianIntRound_eq_roundC]

/-- **`z + w`** for a Gaussian rational `w`. -/
theorem addGaussianRatPrecRound_eq : addGaussianRatPrecRound z q pRe pIm mRe mIm
    = fitC (AzComplexBigExpFloat.liftC (fun v => AzComplexBigExpFloat.CSpec.add v
        (AzComplexBigExpFloat.CVal.ofComplex q.toComplex)) z.toBig pRe pIm mRe mIm) pRe pIm mRe mIm
      (addRatZeroSign z.re q.num.re mRe)
      (addRatZeroSign z.im q.num.im mIm) := by
  rw [addGaussianRatPrecRound, AzComplexBigExpFloat.addGaussianRatPrecRound_eq_liftC]

/-- **`z − w`** for a Gaussian rational `w`. -/
theorem subGaussianRatPrecRound_eq : subGaussianRatPrecRound z q pRe pIm mRe mIm
    = fitC (AzComplexBigExpFloat.liftC (fun v => AzComplexBigExpFloat.CSpec.sub v
        (AzComplexBigExpFloat.CVal.ofComplex q.toComplex)) z.toBig pRe pIm mRe mIm) pRe pIm mRe mIm
      (addRatZeroSign z.re q.num.re mRe)
      (addRatZeroSign z.im q.num.im mIm) := by
  rw [subGaussianRatPrecRound, AzComplexBigExpFloat.subGaussianRatPrecRound_eq_liftC]

/-- **`z · w`** for a Gaussian rational `w`. -/
theorem mulGaussianRatPrecRound_eq : mulGaussianRatPrecRound z q pRe pIm mRe mIm
    = fitC (AzComplexBigExpFloat.liftC (fun v => AzComplexBigExpFloat.CSpec.mul v
        (AzComplexBigExpFloat.CVal.ofComplex q.toComplex)) z.toBig pRe pIm mRe mIm) pRe pIm mRe mIm
      (termsZeroSign [ratTerm z.re q.num.re, negRatTerm z.im q.num.im] mRe)
      (termsZeroSign [ratTerm z.re q.num.im, ratTerm z.im q.num.re] mIm) := by
  rw [mulGaussianRatPrecRound, AzComplexBigExpFloat.mulGaussianRatPrecRound_eq_liftC]

/-- **`z / w`** for a Gaussian rational `w ≠ 0`. -/
theorem divGaussianRatPrecRound_eq (hq : q ≠ 0) : divGaussianRatPrecRound z q pRe pIm mRe mIm
    = fitC (AzComplexBigExpFloat.liftC (fun v => AzComplexBigExpFloat.CSpec.div v
        (AzComplexBigExpFloat.CVal.ofComplex q.toComplex)) z.toBig pRe pIm mRe mIm) pRe pIm mRe mIm
      (termsZeroSign [ratTerm z.re q.num.re, ratTerm z.im q.num.im] mRe)
      (termsZeroSign [ratTerm z.im q.num.re, negRatTerm z.re q.num.im] mIm) := by
  rw [divGaussianRatPrecRound, ite_eq_right hq,
    AzComplexBigExpFloat.divGaussianRatPrecRound_eq_liftC]

/-- **`w / z`** for a Gaussian rational `w` and `z ≠ 0`, up to the signs of exact zeros. -/
theorem gaussianRatDivPrecRound_eq (hz : z.isZero = false) :
    ∃ sRe sIm, gaussianRatDivPrecRound q z pRe pIm mRe mIm
      = fitC (AzComplexBigExpFloat.liftC (fun v => AzComplexBigExpFloat.CSpec.div
        (AzComplexBigExpFloat.CVal.ofComplex q.toComplex) v) z.toBig pRe pIm mRe mIm) pRe pIm mRe mIm
        sRe sIm := by
  rw [gaussianRatDivPrecRound, hz, ← AzComplexBigExpFloat.gaussianRatDivPrecRound_eq_liftC]
  exact ⟨_, _, rfl⟩

/-- **`x + z · w`** for a Gaussian rational `w`. -/
theorem addMulGaussianRatPrecRound_eq : addMulGaussianRatPrecRound x z q pRe pIm mRe mIm
    = fitC (AzComplexBigExpFloat.liftC₂ (fun u v => AzComplexBigExpFloat.CSpec.addMul u v
        (AzComplexBigExpFloat.CVal.ofComplex q.toComplex)) x.toBig z.toBig pRe pIm mRe mIm)
      pRe pIm mRe mIm
      (termsZeroSign [(x.re.isZero, x.re.signBit), ratTerm z.re q.num.re, negRatTerm z.im q.num.im] mRe)
      (termsZeroSign [(x.im.isZero, x.im.signBit), ratTerm z.re q.num.im, ratTerm z.im q.num.re]
        mIm) := by
  rw [addMulGaussianRatPrecRound, AzComplexBigExpFloat.addMulGaussianRatPrecRound_eq_liftC₂]

/-- **`x − z · w`** for a Gaussian rational `w`. -/
theorem subMulGaussianRatPrecRound_eq : subMulGaussianRatPrecRound x z q pRe pIm mRe mIm
    = fitC (AzComplexBigExpFloat.liftC₂ (fun u v => AzComplexBigExpFloat.CSpec.subMul u v
        (AzComplexBigExpFloat.CVal.ofComplex q.toComplex)) x.toBig z.toBig pRe pIm mRe mIm)
      pRe pIm mRe mIm
      (termsZeroSign [(x.re.isZero, x.re.signBit), negRatTerm z.re q.num.re, ratTerm z.im q.num.im] mRe)
      (termsZeroSign [(x.im.isZero, x.im.signBit), negRatTerm z.re q.num.im, negRatTerm z.im q.num.re]
        mIm) := by
  rw [subMulGaussianRatPrecRound, AzComplexBigExpFloat.subMulGaussianRatPrecRound_eq_liftC₂]

/-- **`|w|`** for a Gaussian rational `w`. -/
theorem absGaussianRatPrecRound_eq : absGaussianRatPrecRound q p mode
    = AzFloat.fitRange (roundVal p mode (some ((‖q.toComplex‖ : ℝ) : EReal))) p mode true := by
  rw [absGaussianRatPrecRound, AzComplexBigExpFloat.absGaussianRatPrecRound_eq]

/-- **The argument** of a Gaussian rational `w`. -/
theorem argGaussianRatPrecRound_eq : argGaussianRatPrecRound q p mode
    = AzFloat.fitRange (roundVal p mode (some ((Complex.arg q.toComplex : ℝ) : EReal))) p mode true := by
  rw [argGaussianRatPrecRound, AzComplexBigExpFloat.argGaussianRatPrecRound_eq]

end

end Azurite.AzComplexFloat
