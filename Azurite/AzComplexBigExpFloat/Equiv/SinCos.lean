/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.SinCos
public import Azurite.AzComplexBigExpFloat.Equiv.Exp
public import Azurite.AzBigExpFloat.Equiv.Sin
public import Azurite.AzBigExpFloat.Equiv.Cos
public import Azurite.AzBigExpFloat.Equiv.Sinh
public import Azurite.AzBigExpFloat.Equiv.Cosh
public import Azurite.AzBigExpFloat.Equiv.TreeT

@[expose] public section

/-!
# Correct rounding of `sin z` and `cos z`

* `sinPrecRound_eq_liftC`, `cosPrecRound_eq_liftC`: for **all** operands the functions are the lifts of the specifications
  `CSpec.sin` and `CSpec.cos`, whose parts are `CSpec.trigHyp`: the product of a trigonometric and a hyperbolic factor in
  extended real numbers, with the three rules of `SinCos.lean`.
* `sinPrecRound_eq_roundC`, `cosPrecRound_eq_roundC`: for a finite `z` the results are `Complex.sin z` and `Complex.cos z` with
  the two parts correctly rounded, independently, in every pair of precisions and modes.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

namespace CSpec

open Classical in
/-- `f(a) h(b)`, `f` the sine (`sn`) or the cosine, `h` the hyperbolic sine (`sh`) or cosine, by the rules. -/
noncomputable def trigHyp (sn sh : Bool) (a b : Option EReal) : Option EReal :=
  if (sn = true ∧ a = some 0) ∨ (sh = true ∧ b = some 0) then some 0
  else if ∃ x : ℝ, a = some (x : EReal) then
    if b = none then none
    else if b = some ⊤ then
      infReal (if sn then Real.sin (a.getD 0).toReal else Real.cos (a.getD 0).toReal)
    else if b = some ⊥ then
      infReal ((if sh then -1 else 1) * if sn then Real.sin (a.getD 0).toReal else Real.cos (a.getD 0).toReal)
    else some ((trigHypVal sn sh (a.getD 0).toReal (b.getD 0).toReal : ℝ) : EReal)
  else if sn = false ∧ (b = some ⊤ ∨ b = some ⊥) then some (if sh = true ∧ b = some ⊥ then ⊥ else ⊤)
  else none

/-- `sin v`. -/
noncomputable def sin (v : CVal) : CVal := (trigHyp true false v.1 v.2, trigHyp false true v.1 v.2)

/-- `cos v`. -/
noncomputable def cos (v : CVal) : CVal :=
  (trigHyp false false v.1 v.2, (trigHyp true true v.1 v.2).map fun x => -x)

end CSpec

theorem isZero_iff_toVal' (x : AzBigExpFloat) : x.isZero = true ↔ x.toVal = some 0 := by
  rw [toVal_eq_zero_iff]
  cases x <;> simp [AzBigExpFloat.isZero]

theorem trigRound_eq (sn : Bool) {a : AzBigExpFloat} (ha : a.isFinite = true) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    trigRound sn a p mode
      = roundVal p mode (some (((if sn then Real.sin (fval a) else Real.cos (fval a)) : ℝ) : EReal)) := by
  unfold trigRound
  cases sn
  · rw [ite_eq_right Bool.false_ne_true, cosPrecRound_eq_liftVal, liftVal, toVal_of_isFinite ha, Option.bind_some,
      Spec.cos_coe]
    rfl
  · rw [ite_eq_left rfl, sinPrecRound_eq_liftVal, liftVal, toVal_of_isFinite ha, Option.bind_some, Spec.sin_coe]
    rfl

theorem hypRound_eq (sh : Bool) {b : AzBigExpFloat} (hb : b.isFinite = true) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    hypRound sh b p mode
      = roundVal p mode (some (((if sh then Real.sinh (fval b) else Real.cosh (fval b)) : ℝ) : EReal)) := by
  unfold hypRound
  cases sh
  · rw [ite_eq_right Bool.false_ne_true, coshPrecRound_eq_liftVal, liftVal, toVal_of_isFinite hb, Option.bind_some,
      Spec.cosh_coe]
    rfl
  · rw [ite_eq_left rfl, sinhPrecRound_eq_liftVal, liftVal, toVal_of_isFinite hb, Option.bind_some, Spec.sinh_coe]
    rfl

/-- **Every part follows the rules**, for all operands. -/
theorem sinCosPart_eq (sn sh : Bool) (a b : AzBigExpFloat) (p : ℕ) [NeZero p] (mode : RoundingMode) :
    sinCosPart sn sh a b p mode = roundVal p mode (CSpec.trigHyp sn sh a.toVal b.toVal) := by
  unfold sinCosPart CSpec.trigHyp
  by_cases hz : ((sn && a.isZero) || (sh && b.isZero)) = true
  · rw [ite_eq_left hz, ite_eq_left (by
      simp only [Bool.or_eq_true, Bool.and_eq_true, isZero_iff_toVal'] at hz
      exact hz), roundVal_zero]
  have hz' : ¬ ((sn = true ∧ a.toVal = some 0) ∨ (sh = true ∧ b.toVal = some 0)) := fun h => hz (by
    simp only [Bool.or_eq_true, Bool.and_eq_true, isZero_iff_toVal']
    exact h)
  rw [ite_eq_right hz, ite_eq_right hz']
  by_cases ha : a.isFinite = true
  · have hav := toVal_of_isFinite ha
    rw [ite_eq_left ha, ite_eq_left ((isFinite_iff_exists a).mp ha), hav, Option.getD_some, EReal.toReal_coe]
    cases b with
    | nan => simp [AzBigExpFloat.isNaN]
    | infinity s =>
      have h1 : AzBigExpFloat.isNaN (.infinity s) = false := rfl
      have h2 : AzBigExpFloat.isInfinite (.infinity s) = true := rfl
      rw [h1, ite_eq_right Bool.false_ne_true, h2, ite_eq_left rfl, toVal_infinity,
        ite_eq_right (by simp)]
      cases s
      · -- `−∞`
        rw [ite_eq_right (by simp), ite_eq_left (by simp)]
        refine infWithSign_eq (fun m => ?_) p mode
        show (if (sh && true) = true then negRounded (trigRound sn a 1 (-m)) else trigRound sn a 1 m) = _
        cases sh
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_mul]
          exact trigRound_eq sn ha 1 m
        · simp only [Bool.true_and, ↓reduceIte, neg_one_mul]
          rw [trigRound_eq sn ha 1 (-m), roundVal_neg]
          rfl
      · -- `+∞`
        rw [ite_eq_left (by simp)]
        refine infWithSign_eq (fun m => ?_) p mode
        show (if (sh && false) = true then negRounded (trigRound sn a 1 (-m)) else trigRound sn a 1 m) = _
        rw [Bool.and_false, ite_eq_right Bool.false_ne_true]
        exact trigRound_eq sn ha 1 m
    | zero =>
      have hsh : sh = false := by
        by_contra hc
        exact hz' (Or.inr ⟨by simpa using hc, rfl⟩)
      subst hsh
      simp only [AzBigExpFloat.isNaN, AzBigExpFloat.isInfinite, AzBigExpFloat.isZero, Bool.false_eq_true, ↓reduceIte,
        toVal_zero, reduceCtorEq, Option.getD_some, EReal.toReal_zero]
      rw [ite_eq_right (by simp), ite_eq_right (by simp), trigRound_eq sn ha]
      unfold trigHypVal
      simp
    | finite s e q m hv =>
      have hbn : AzBigExpFloat.isNormal (.finite s e q m hv) = true := rfl
      have hbf : AzBigExpFloat.isFinite (.finite s e q m hv) = true := rfl
      have hbv := toVal_of_isFinite hbf
      have h1 : AzBigExpFloat.isNaN (.finite s e q m hv) = false := rfl
      have h2 : AzBigExpFloat.isInfinite (.finite s e q m hv) = false := rfl
      have h3 : AzBigExpFloat.isZero (.finite s e q m hv) = false := rfl
      rw [h1, h2, h3]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hbv]
      simp only [reduceCtorEq, Option.some.injEq, EReal.coe_ne_top, EReal.coe_ne_bot, ↓reduceIte, Option.getD_some,
        EReal.toReal_coe]
      by_cases ha0 : a.isZero = true
      · have hsn : sn = false := by
          by_contra hc
          exact hz' (Or.inl ⟨by simpa using hc, (isZero_iff_toVal' a).mp ha0⟩)
        subst hsn
        have hfa : fval a = 0 := by
          have := (isZero_iff_toVal' a).mp ha0
          rw [hav, ← EReal.coe_zero, Option.some.injEq, EReal.coe_eq_coe_iff] at this
          exact this
        rw [ite_eq_left ha0, hypRound_eq sh hbf]
        unfold trigHypVal
        simp [hfa]
      · have han : a.isNormal = true := by
          cases a <;> simp_all [AzBigExpFloat.isFinite, AzBigExpFloat.isNormal, AzBigExpFloat.isZero]
        rw [ite_eq_right ha0, dite_eq_left ⟨han, hbn⟩, trigHypPart_eq]
  · rw [ite_eq_right ha, ite_eq_right (fun h => ha ((isFinite_iff_exists a).mpr h))]
    cases b with
    | infinity s =>
      cases sn <;> cases sh <;> cases s <;>
        simp [AzBigExpFloat.isInfinite, AzBigExpFloat.isNegative]
    | nan => cases sn <;> simp [AzBigExpFloat.isInfinite]
    | zero => cases sn <;> simp [AzBigExpFloat.isInfinite]
    | finite s e q m hv => cases sn <;> simp [AzBigExpFloat.isInfinite]

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

/-- **`sin z`** is the lift of `CSpec.sin`, for all operands. -/
theorem sinPrecRound_eq_liftC (z : AzComplexBigExpFloat) :
    sinPrecRound z pRe pIm mRe mIm = liftC CSpec.sin z pRe pIm mRe mIm := by
  unfold sinPrecRound liftC CSpec.sin
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), sinCosPart_eq, sinCosPart_eq]
  rfl

/-- **`cos z`** is the lift of `CSpec.cos`, for all operands. -/
theorem cosPrecRound_eq_liftC (z : AzComplexBigExpFloat) :
    cosPrecRound z pRe pIm mRe mIm = liftC CSpec.cos z pRe pIm mRe mIm := by
  unfold cosPrecRound liftC CSpec.cos roundCVal
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), sinCosPart_eq, sinCosPart_eq, roundVal_map_neg]
  rfl

theorem trigHyp_coe (sn sh : Bool) (x y : ℝ) :
    CSpec.trigHyp sn sh (some (x : EReal)) (some (y : EReal)) = some ((trigHypVal sn sh x y : ℝ) : EReal) := by
  unfold CSpec.trigHyp
  by_cases hz : (sn = true ∧ (some (x : EReal) : Option EReal) = some 0) ∨ (sh = true ∧ (some (y : EReal) : Option EReal) = some 0)
  · rw [ite_eq_left hz]
    unfold trigHypVal
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Option.some.injEq, EReal.coe_eq_zero] at h2
      simp [h1, h2]
    · rw [Option.some.injEq, EReal.coe_eq_zero] at h2
      simp [h1, h2]
  · rw [ite_eq_right hz, ite_eq_left ⟨x, rfl⟩, ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_right (by simp)]
    rfl

theorem sin_ofComplex (c : ℂ) : CSpec.sin (CVal.ofComplex c) = CVal.ofComplex (Complex.sin c) := by
  unfold CSpec.sin CVal.ofComplex
  rw [trigHyp_coe, trigHyp_coe]
  have e : c = (c.re : ℂ) + c.im * Complex.I := (Complex.re_add_im c).symm
  conv_rhs => rw [e, Complex.sin_add_mul_I]
  unfold trigHypVal
  refine Prod.ext ?_ ?_
  · simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
  · simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]

theorem cos_ofComplex (c : ℂ) : CSpec.cos (CVal.ofComplex c) = CVal.ofComplex (Complex.cos c) := by
  unfold CSpec.cos CVal.ofComplex
  rw [trigHyp_coe, trigHyp_coe]
  have e : c = (c.re : ℂ) + c.im * Complex.I := (Complex.re_add_im c).symm
  conv_rhs => rw [e, Complex.cos_add_mul_I]
  unfold trigHypVal
  refine Prod.ext ?_ ?_
  · simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
  · simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]

variable {z : AzComplexBigExpFloat}

/-- **`sin z` is correctly rounded.** -/
theorem sinPrecRound_eq_roundC (hz : z.isFinite = true) :
    sinPrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.sin (toComplex z)) := by
  rw [sinPrecRound_eq_liftC, liftC_finite (g := Complex.sin) hz (sin_ofComplex _)]

/-- **`cos z` is correctly rounded.** -/
theorem cosPrecRound_eq_roundC (hz : z.isFinite = true) :
    cosPrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.cos (toComplex z)) := by
  rw [cosPrecRound_eq_liftC, liftC_finite (g := Complex.cos) hz (cos_ofComplex _)]

omit [NeZero pRe] [NeZero pIm] in
/-- **`sinCosPrecRound`** gives the values of the two functions. -/
theorem sinCosPrecRound_eq (z : AzComplexBigExpFloat) : sinCosPrecRound z pRe pIm mRe mIm
    = (sinPrecRound z pRe pIm mRe mIm, cosPrecRound z pRe pIm mRe mIm) := rfl

end

end Azurite.AzComplexBigExpFloat
