/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Tan
public import Azurite.AzComplexBigExpFloat.Equiv.SinCos
public import Azurite.AzBigExpFloat.Equiv.Tan
public import Azurite.AzBigExpFloat.Equiv.Tanh

@[expose] public section

/-!
# Correct rounding of `tan z` and `tanh z`

* `tanhPrecRound_eq_liftC`, `tanPrecRound_eq_liftC`: for **all** operands the functions are the lifts of the specifications
  `CSpec.tanh` and `CSpec.tan`, whose parts are `CSpec.tanhRe` and `CSpec.tanhIm` (the table in `Tan.lean`).
* `tanhPrecRound_eq_roundC`, `tanPrecRound_eq_roundC`: for a finite `z` the results are `Complex.tanh z` and `Complex.tan z`
  with the two parts correctly rounded, independently, in every pair of precisions and modes.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

namespace CSpec

open Classical in
/-- The real part of `tanh (a + ib)`, by the rules. -/
noncomputable def tanhRe (a b : Option EReal) : Option EReal :=
  if a = some 0 ∨ b = some 0 ∨ a = some ⊤ ∨ a = some ⊥ then a.bind AzBigExpFloat.Spec.tanh
  else if (∃ x : ℝ, a = some (x : EReal)) ∧ ∃ y : ℝ, b = some (y : EReal) then
    some ((tanhPart false (a.getD 0).toReal (b.getD 0).toReal : ℝ) : EReal)
  else none

open Classical in
/-- The imaginary part of `tanh (a + ib)`, by the rules. -/
noncomputable def tanhIm (a b : Option EReal) : Option EReal :=
  if b = some 0 ∨ a = some ⊤ ∨ a = some ⊥ then some 0
  else if a = some 0 then b.bind AzBigExpFloat.Spec.tan
  else if (∃ x : ℝ, a = some (x : EReal)) ∧ ∃ y : ℝ, b = some (y : EReal) then
    some ((tanhPart true (a.getD 0).toReal (b.getD 0).toReal : ℝ) : EReal)
  else none

/-- `tanh v`. -/
noncomputable def tanh (v : CVal) : CVal := (tanhRe v.1 v.2, tanhIm v.1 v.2)

/-- `tan v`. -/
noncomputable def tan (v : CVal) : CVal := (tanhIm v.2 v.1, tanhRe v.2 v.1)

end CSpec

theorem isInfinite_iff_toVal (x : AzBigExpFloat) : x.isInfinite = true ↔ x.toVal = some ⊤ ∨ x.toVal = some ⊥ := by
  cases x with
  | nan => simp [AzBigExpFloat.isInfinite]
  | infinity s => cases s <;> simp [AzBigExpFloat.isInfinite]
  | zero => simp [AzBigExpFloat.isInfinite]
  | finite s e q m hv => simp [AzBigExpFloat.isInfinite, -EReal.coe_mul]

theorem isNormal_iff_toVal (x : AzBigExpFloat) (hx : x.isZero = false) :
    x.isNormal = true ↔ ∃ r : ℝ, x.toVal = some (r : EReal) := by
  rw [← isFinite_iff_exists]
  cases x <;> simp_all [AzBigExpFloat.isNormal, AzBigExpFloat.isFinite, AzBigExpFloat.isZero]

/-- **The real part of `tanh` follows the rules**, for all operands. -/
theorem tanhRe_eq (a b : AzBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    tanhRe a b p mode = roundVal p mode (CSpec.tanhRe a.toVal b.toVal) := by
  unfold tanhRe CSpec.tanhRe
  by_cases h : (a.isZero || b.isZero || a.isInfinite) = true
  · rw [ite_eq_left h, ite_eq_left (by
      simpa only [Bool.or_eq_true, isZero_iff_toVal', isInfinite_iff_toVal, or_assoc] using h),
      tanhPrecRound_eq_liftVal]
    rfl
  · have h' : ¬ (a.toVal = some 0 ∨ b.toVal = some 0 ∨ a.toVal = some ⊤ ∨ a.toVal = some ⊥) := fun h2 => h (by
      simpa only [Bool.or_eq_true, isZero_iff_toVal', isInfinite_iff_toVal, or_assoc] using h2)
    rw [ite_eq_right h, ite_eq_right h']
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
    by_cases hn : a.isNormal = true ∧ b.isNormal = true
    · rw [dite_eq_left hn, ite_eq_left ⟨(isNormal_iff_toVal a h.1.1).mp hn.1, (isNormal_iff_toVal b h.1.2).mp hn.2⟩,
        tanhPartRound_eq, toVal_of_isFinite ((isNormal_iff_isFinite_ne_zero a).mp hn.1).1,
        toVal_of_isFinite ((isNormal_iff_isFinite_ne_zero b).mp hn.2).1, Option.getD_some, Option.getD_some,
        EReal.toReal_coe, EReal.toReal_coe]
    · rw [dite_eq_right hn, ite_eq_right (by
        rwa [← isNormal_iff_toVal a h.1.1, ← isNormal_iff_toVal b h.1.2])]
      rfl

/-- **The imaginary part of `tanh` follows the rules**, for all operands. -/
theorem tanhIm_eq (a b : AzBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    tanhIm a b p mode = roundVal p mode (CSpec.tanhIm a.toVal b.toVal) := by
  unfold tanhIm CSpec.tanhIm
  by_cases h : (b.isZero || a.isInfinite) = true
  · rw [ite_eq_left h, ite_eq_left (by
      simpa only [Bool.or_eq_true, isZero_iff_toVal', isInfinite_iff_toVal] using h), roundVal_zero]
  · have h' : ¬ (b.toVal = some 0 ∨ a.toVal = some ⊤ ∨ a.toVal = some ⊥) := fun h2 => h (by
      simpa only [Bool.or_eq_true, isZero_iff_toVal', isInfinite_iff_toVal] using h2)
    rw [ite_eq_right h, ite_eq_right h']
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
    by_cases h0 : a.isZero = true
    · rw [ite_eq_left h0, ite_eq_left ((isZero_iff_toVal' a).mp h0), tanPrecRound_eq_liftVal]
      rfl
    · rw [ite_eq_right h0, ite_eq_right (fun h2 => h0 ((isZero_iff_toVal' a).mpr h2))]
      rw [Bool.not_eq_true] at h0
      by_cases hn : a.isNormal = true ∧ b.isNormal = true
      · rw [dite_eq_left hn, ite_eq_left ⟨(isNormal_iff_toVal a h0).mp hn.1, (isNormal_iff_toVal b h.1).mp hn.2⟩,
          tanhPartRound_eq, toVal_of_isFinite ((isNormal_iff_isFinite_ne_zero a).mp hn.1).1,
          toVal_of_isFinite ((isNormal_iff_isFinite_ne_zero b).mp hn.2).1, Option.getD_some, Option.getD_some,
          EReal.toReal_coe, EReal.toReal_coe]
      · rw [dite_eq_right hn, ite_eq_right (by
          rwa [← isNormal_iff_toVal a h0, ← isNormal_iff_toVal b h.1])]
        rfl

/-! ### The complex functions -/

theorem tanhRe_coe (x y : ℝ) :
    CSpec.tanhRe (some (x : EReal)) (some (y : EReal)) = some ((tanhPart false x y : ℝ) : EReal) := by
  unfold CSpec.tanhRe
  split_ifs with h h2
  · rw [Option.bind_some, Spec.tanh_coe]
    congr 2
    unfold tanhPart
    simp only [Option.some.injEq, EReal.coe_eq_zero, EReal.coe_ne_top, EReal.coe_ne_bot, or_false] at h
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases h with rfl | rfl
    · simp
    · have := (Real.cosh_pos x).ne'
      rw [Real.cos_zero, one_pow, ← Real.cosh_sq, Real.tanh_eq_sinh_div_cosh]
      field_simp
  · simp
  · exact absurd ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ h2

theorem tanhIm_coe (x y : ℝ) :
    CSpec.tanhIm (some (x : EReal)) (some (y : EReal)) = some ((tanhPart true x y : ℝ) : EReal) := by
  unfold CSpec.tanhIm
  split_ifs with h h1 h2
  · simp only [Option.some.injEq, EReal.coe_eq_zero, EReal.coe_ne_top, EReal.coe_ne_bot, or_false] at h
    subst h
    simp [tanhPart]
  · rw [Option.bind_some, Spec.tan_coe]
    congr 2
    unfold tanhPart
    rw [Option.some.injEq, EReal.coe_eq_zero] at h1
    subst h1
    simp only [↓reduceIte, Real.sinh_zero, Real.tan_eq_sin_div_cos]
    by_cases hc : Real.cos y = 0
    · simp [hc]
    · field_simp
      ring
  · simp
  · exact absurd ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ h2

theorem normSq_cosh (x y : ℝ) : (Real.cosh x * Real.cos y) * (Real.cosh x * Real.cos y)
    + (Real.sinh x * Real.sin y) * (Real.sinh x * Real.sin y) = Real.sinh x ^ 2 + Real.cos y ^ 2 := by
  have h1 := Real.cosh_sq x
  have h2 := Real.sin_sq_add_cos_sq y
  linear_combination Real.cos y ^ 2 * h1 + Real.sinh x ^ 2 * h2

/-- The parts of a quotient of numbers with given parts. -/
theorem div_parts {u v : ℂ} {a b c d : ℝ} (hu : u = ⟨a, b⟩) (hv : v = ⟨c, d⟩) :
    (u / v).re = (a * c + b * d) / (c * c + d * d) ∧ (u / v).im = (b * c - a * d) / (c * c + d * d) := by
  subst hu; subst hv
  constructor
  · rw [Complex.div_re, Complex.normSq_mk, add_div]
  · rw [Complex.div_im, Complex.normSq_mk, sub_div]

theorem tanh_ofComplex (c : ℂ) : CSpec.tanh (CVal.ofComplex c) = CVal.ofComplex (Complex.tanh c) := by
  unfold CSpec.tanh CVal.ofComplex
  rw [tanhRe_coe, tanhIm_coe]
  have e : c = (c.re : ℂ) + c.im * Complex.I := (Complex.re_add_im c).symm
  have hs : Complex.sinh c = ⟨Real.sinh c.re * Real.cos c.im, Real.cosh c.re * Real.sin c.im⟩ := by
    conv_lhs => rw [e, Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
    apply Complex.ext <;>
      simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
  have hc : Complex.cosh c = ⟨Real.cosh c.re * Real.cos c.im, Real.sinh c.re * Real.sin c.im⟩ := by
    conv_lhs => rw [e, Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]
    apply Complex.ext <;>
      simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
  obtain ⟨h1, h2⟩ := div_parts hs hc
  have k1 := Real.cosh_sq c.re
  have k2 := Real.sin_sq_add_cos_sq c.im
  rw [Complex.tanh_eq_sinh_div_cosh, h1, h2, normSq_cosh]
  unfold tanhPart
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine Prod.ext ?_ ?_
  · refine congrArg (fun t : ℝ => some (t : EReal)) (congrArg (fun t : ℝ => t / _) ?_)
    linear_combination -(Real.sinh c.re * Real.cosh c.re) * k2
  · refine congrArg (fun t : ℝ => some (t : EReal)) (congrArg (fun t : ℝ => t / _) ?_)
    linear_combination -(Real.sin c.im * Real.cos c.im) * k1

theorem tan_ofComplex (c : ℂ) : CSpec.tan (CVal.ofComplex c) = CVal.ofComplex (Complex.tan c) := by
  unfold CSpec.tan CVal.ofComplex
  rw [tanhRe_coe, tanhIm_coe]
  have e : c = (c.re : ℂ) + c.im * Complex.I := (Complex.re_add_im c).symm
  have hs : Complex.sin c = ⟨Real.sin c.re * Real.cosh c.im, Real.cos c.re * Real.sinh c.im⟩ := by
    conv_lhs => rw [e, Complex.sin_add_mul_I]
    apply Complex.ext <;>
      simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
  have hc : Complex.cos c = ⟨Real.cosh c.im * Real.cos c.re, -(Real.sinh c.im * Real.sin c.re)⟩ := by
    conv_lhs => rw [e, Complex.cos_add_mul_I]
    apply Complex.ext <;>
      simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, mul_comm]
  obtain ⟨h1, h2⟩ := div_parts hs hc
  have k1 := Real.cosh_sq c.im
  have k2 := Real.sin_sq_add_cos_sq c.re
  rw [Complex.tan_eq_sin_div_cos, h1, h2, neg_mul_neg, normSq_cosh]
  unfold tanhPart
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine Prod.ext ?_ ?_
  · refine congrArg (fun t : ℝ => some (t : EReal)) (congrArg (fun t : ℝ => t / _) ?_)
    linear_combination -(Real.sin c.re * Real.cos c.re) * k1
  · refine congrArg (fun t : ℝ => some (t : EReal)) (congrArg (fun t : ℝ => t / _) ?_)
    linear_combination -(Real.sinh c.im * Real.cosh c.im) * k2

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

/-- **`tanh z`** is the lift of `CSpec.tanh`, for all operands. -/
theorem tanhPrecRound_eq_liftC (z : AzComplexBigExpFloat) :
    tanhPrecRound z pRe pIm mRe mIm = liftC CSpec.tanh z pRe pIm mRe mIm := by
  unfold tanhPrecRound liftC CSpec.tanh
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), tanhRe_eq, tanhIm_eq]
  rfl

/-- **`tan z`** is the lift of `CSpec.tan`, for all operands. -/
theorem tanPrecRound_eq_liftC (z : AzComplexBigExpFloat) :
    tanPrecRound z pRe pIm mRe mIm = liftC CSpec.tan z pRe pIm mRe mIm := by
  unfold tanPrecRound liftC CSpec.tan
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), tanhRe_eq, tanhIm_eq]
  rfl

variable {z : AzComplexBigExpFloat}

/-- **`tanh z` is correctly rounded.** -/
theorem tanhPrecRound_eq_roundC (hz : z.isFinite = true) :
    tanhPrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.tanh (toComplex z)) := by
  rw [tanhPrecRound_eq_liftC, liftC_finite (g := Complex.tanh) hz (tanh_ofComplex _)]

/-- **`tan z` is correctly rounded.** -/
theorem tanPrecRound_eq_roundC (hz : z.isFinite = true) :
    tanPrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.tan (toComplex z)) := by
  rw [tanPrecRound_eq_liftC, liftC_finite (g := Complex.tan) hz (tan_ofComplex _)]

end

end Azurite.AzComplexBigExpFloat
