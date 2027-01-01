/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Exp
public import Azurite.AzComplexBigExpFloat.Equiv.Arith
public import Azurite.AzBigExpFloat.Equiv.Exp
public import Azurite.AzBigExpFloat.Equiv.ExpM1

@[expose] public section

/-!
# Correct rounding of `e^z` and `e^z − 1`

* `expPrecRound_eq_liftC`, `expM1PrecRound_eq_liftC`: for **all** operands the functions are the lifts
  of the specifications `CSpec.exp` and `CSpec.expM1`.
* `expPrecRound_eq_roundC`, `expM1PrecRound_eq_roundC`: for a finite `z` the results are the exact
  values `Complex.exp z` and `Complex.exp z − 1` with the two parts correctly rounded, independently,
  in every pair of precisions and modes.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

namespace CSpec

open Classical in
/-- `f(∞ + ib)`, `b ≠ 0`: `±∞ ± ∞i` with the signs of `cos b` and `sin b` for a real `b`, and
`∞ + NaN i` otherwise. -/
noncomputable def expAtTop (b : Option EReal) : CVal :=
  if ∃ r : ℝ, b = some (r : EReal) then
    (infReal (Real.cos (b.getD 0).toReal), infReal (Real.sin (b.getD 0).toReal))
  else (some ⊤, none)

open Classical in
/-- `e^v`. -/
noncomputable def exp (v : CVal) : CVal :=
  if v.2 = some 0 then (v.1.bind Spec.exp, some 0)
  else if v.1 = some ⊥ then (some 0, some 0)
  else if v.1 = some ⊤ then expAtTop v.2
  else if IsFin v then CVal.ofComplex (Complex.exp (val v))
  else (none, none)

open Classical in
/-- `e^v − 1`. -/
noncomputable def expM1 (v : CVal) : CVal :=
  if v.2 = some 0 then (v.1.bind Spec.expM1, some 0)
  else if v.1 = some ⊥ then (some ((-1 : ℝ) : EReal), some 0)
  else if v.1 = some ⊤ then expAtTop v.2
  else if IsFin v then CVal.ofComplex (Complex.exp (val v) - 1)
  else (none, none)

end CSpec

theorem toVal_eq_zero_iff (x : AzBigExpFloat) : x.toVal = some 0 ↔ x = .zero := by
  rw [← isZero_iff_toVal]
  cases x <;> simp [AzBigExpFloat.isZero]

theorem toVal_eq_bot_iff (x : AzBigExpFloat) : x.toVal = some ⊥ ↔ x = .infinity false := by
  cases x with
  | infinity s => cases s <;> simp [toVal]
  | _ => simp [toVal]

theorem toVal_eq_top_iff (x : AzBigExpFloat) : x.toVal = some ⊤ ↔ x = .infinity true := by
  cases x with
  | infinity s => cases s <;> simp [toVal]
  | _ => simp [toVal]

theorem isFinite_iff_exists (x : AzBigExpFloat) :
    x.isFinite = true ↔ ∃ r : ℝ, x.toVal = some (r : EReal) :=
  ⟨fun h => ⟨_, toVal_of_isFinite h⟩, fun ⟨_, h⟩ => isFinite_of_toVal_coe h⟩

theorem infReal_congr {x y : ℝ} (h1 : 0 < x ↔ 0 < y) (h2 : x < 0 ↔ y < 0) :
    CSpec.infReal x = CSpec.infReal y := by
  unfold CSpec.infReal
  simp only [h1, h2]

theorem infWithSign_eq {f : ℕ → RoundingMode → AzBigExpFloat × Ordering} {v : ℝ}
    (hf : ∀ mode, f 1 mode = roundVal 1 mode (some (v : EReal))) (p : ℕ) [NeZero p]
    (mode : RoundingMode) : infWithSign f = roundVal p mode (CSpec.infReal v) := by
  obtain ⟨l, hl, l1, l2⟩ := roundVal_floor_spec 1 v
  obtain ⟨u, hu, u1⟩ := roundVal_ceiling_spec 1 v
  obtain ⟨l', hl', l3⟩ := roundVal_floor_spec 1 (-v)
  have hu2 : v ≤ 0 → u ≤ 0 := fun h => by
    have hn := roundVal_neg 1 .Ceiling (-v)
    rw [neg_neg] at hn
    rw [hn] at hu
    have e : (-(roundVal 1 (-RoundingMode.Ceiling) (some ((-v : ℝ) : EReal))).1).toVal
        = some ((-l' : ℝ) : EReal) := toVal_neg_of_coe hl'
    rw [e, Option.some.injEq, EReal.coe_eq_coe_iff] at hu
    have := l3.2 (by linarith)
    linarith
  rw [← hf] at hl hu
  unfold infWithSign
  rw [infDiff_eq hl (toVal_neg_of_coe hu) p mode, sub_neg_eq_add]
  congr 1
  refine infReal_congr ⟨fun h => ?_, fun h => ?_⟩ ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hc
    have := hu2 (not_lt.mp hc)
    linarith [not_lt.mp hc]
  · linarith [l2 h.le]
  · by_contra hc
    have h0 := l2 (not_lt.mp hc)
    linarith [not_lt.mp hc]
  · linarith [hu2 h.le]

section

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

theorem expAtTop_eq (b : AzBigExpFloat) :
    expAtTop b = roundCVal pRe pIm mRe mIm (CSpec.expAtTop b.toVal) := by
  unfold expAtTop CSpec.expAtTop
  by_cases h : b.isFinite = true
  · have hv := toVal_of_isFinite h
    rw [ite_eq_left h, ite_eq_left ((isFinite_iff_exists b).mp h), hv, Option.getD_some,
      EReal.toReal_coe]
    have hc : ∀ mode, AzBigExpFloat.cosPrecRound b 1 mode
        = roundVal 1 mode (some ((Real.cos (fval b) : ℝ) : EReal)) := fun mode => by
      rw [cosPrecRound_eq_liftVal, liftVal, hv, Option.bind_some, Spec.cos_coe]
    have hs : ∀ mode, AzBigExpFloat.sinPrecRound b 1 mode
        = roundVal 1 mode (some ((Real.sin (fval b) : ℝ) : EReal)) := fun mode => by
      rw [sinPrecRound_eq_liftVal, liftVal, hv, Option.bind_some, Spec.sin_coe]
    rw [infWithSign_eq hc pRe mRe, infWithSign_eq hs pIm mIm]
    rfl
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((isFinite_iff_exists b).mpr h'))]
    refine Prod.ext ?_ ?_
    · simp only [roundCVal, pair, roundVal_none]
      rw [show (some ⊤ : Option EReal) = some (if true then ⊤ else ⊥) from rfl, roundVal_inf]
    · simp only [roundCVal, pair, roundVal_none]
      rw [show (some ⊤ : Option EReal) = some (if true then ⊤ else ⊥) from rfl, roundVal_inf]

theorem isFin_iff_of_ne {z : AzComplexBigExpFloat} (h0 : z.im ≠ .zero) :
    (z.re.isFinite = true ∧ z.im.isNormal = true) ↔ CSpec.IsFin (toCVal z) := by
  rw [isFin_toCVal, isFinite_iff, isNormal_iff_isFinite_ne_zero]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, h0⟩⟩

/-- **`e^z`** is the lift of `CSpec.exp`, for all operands. -/
theorem expPrecRound_eq_liftC (z : AzComplexBigExpFloat) :
    expPrecRound z pRe pIm mRe mIm = liftC CSpec.exp z pRe pIm mRe mIm := by
  unfold expPrecRound liftC CSpec.exp
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]
  have h1 : (toCVal z).1 = z.re.toVal := rfl
  have h2 : (toCVal z).2 = z.im.toVal := rfl
  by_cases c1 : z.im = .zero
  · rw [ite_eq_left c1, ite_eq_left (h2.trans ((toVal_eq_zero_iff _).mpr c1)),
      expPrecRound_eq_liftVal]
    simp only [roundCVal, roundVal_zero]
    rfl
  rw [ite_eq_right c1, ite_eq_right (fun h => c1 ((toVal_eq_zero_iff _).mp (h2.symm.trans h)))]
  by_cases c2 : z.re = .infinity false
  · rw [ite_eq_left c2, ite_eq_left (h1.trans ((toVal_eq_bot_iff _).mpr c2))]
    simp only [roundCVal, roundVal_zero]
    rfl
  rw [ite_eq_right c2, ite_eq_right (fun h => c2 ((toVal_eq_bot_iff _).mp (h1.symm.trans h)))]
  by_cases c3 : z.re = .infinity true
  · rw [ite_eq_left c3, ite_eq_left (h1.trans ((toVal_eq_top_iff _).mpr c3)),
      expAtTop_eq pRe pIm mRe mIm, h2]
  rw [ite_eq_right c3, ite_eq_right (fun h => c3 ((toVal_eq_top_iff _).mp (h1.symm.trans h)))]
  by_cases c4 : z.re.isFinite = true ∧ z.im.isNormal = true
  · have hf := (isFin_iff_of_ne c1).mp c4
    rw [dite_eq_left c4, ite_eq_left hf, expRePrecRound_eq, expImPrecRound_eq,
      toCVal_of_isFinite ((isFin_toCVal z).mp hf), CSpec.val_ofComplex]
    simp only [roundCVal, CVal.ofComplex, Complex.exp_re, Complex.exp_im, toComplex_re, toComplex_im]
  · rw [dite_eq_right c4, ite_eq_right (fun h => c4 ((isFin_iff_of_ne c1).mpr h))]
    rfl

/-- **`e^z − 1`** is the lift of `CSpec.expM1`, for all operands. -/
theorem expM1PrecRound_eq_liftC (z : AzComplexBigExpFloat) :
    expM1PrecRound z pRe pIm mRe mIm = liftC CSpec.expM1 z pRe pIm mRe mIm := by
  unfold expM1PrecRound liftC CSpec.expM1
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]
  have h1 : (toCVal z).1 = z.re.toVal := rfl
  have h2 : (toCVal z).2 = z.im.toVal := rfl
  by_cases c1 : z.im = .zero
  · rw [ite_eq_left c1, ite_eq_left (h2.trans ((toVal_eq_zero_iff _).mpr c1)),
      expM1PrecRound_eq_liftVal]
    simp only [roundCVal, roundVal_zero]
    rfl
  rw [ite_eq_right c1, ite_eq_right (fun h => c1 ((toVal_eq_zero_iff _).mp (h2.symm.trans h)))]
  by_cases c2 : z.re = .infinity false
  · have hb := (toVal_eq_bot_iff _).mpr c2
    rw [ite_eq_left c2, ite_eq_left (h1.trans hb), expM1PrecRound_eq_liftVal, liftVal, hb,
      Option.bind_some, Spec.expM1_bot]
    simp only [roundCVal, roundVal_zero]
  rw [ite_eq_right c2, ite_eq_right (fun h => c2 ((toVal_eq_bot_iff _).mp (h1.symm.trans h)))]
  by_cases c3 : z.re = .infinity true
  · rw [ite_eq_left c3, ite_eq_left (h1.trans ((toVal_eq_top_iff _).mpr c3)),
      expAtTop_eq pRe pIm mRe mIm, h2]
  rw [ite_eq_right c3, ite_eq_right (fun h => c3 ((toVal_eq_top_iff _).mp (h1.symm.trans h)))]
  by_cases c4 : z.re.isFinite = true ∧ z.im.isNormal = true
  · have hf := (isFin_iff_of_ne c1).mp c4
    rw [dite_eq_left c4, ite_eq_left hf, expM1RePrecRound_eq, expImPrecRound_eq,
      toCVal_of_isFinite ((isFin_toCVal z).mp hf), CSpec.val_ofComplex]
    simp only [roundCVal, CVal.ofComplex, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, sub_zero, Complex.exp_re, Complex.exp_im, toComplex_re, toComplex_im]
  · rw [dite_eq_right c4, ite_eq_right (fun h => c4 ((isFin_iff_of_ne c1).mpr h))]
    rfl

theorem exp_ofComplex (c : ℂ) : CSpec.exp (CVal.ofComplex c) = CVal.ofComplex (Complex.exp c) := by
  unfold CSpec.exp
  by_cases h : c.im = 0
  · have h2 : (CVal.ofComplex c).2 = some 0 := by simp [CVal.ofComplex, h]
    rw [ite_eq_left h2]
    simp [CVal.ofComplex, Spec.exp_coe, Complex.exp_re, Complex.exp_im, h]
  · rw [ite_eq_right (by simpa [CVal.ofComplex] using h), ite_eq_right (by simp [CVal.ofComplex]),
      ite_eq_right (by simp [CVal.ofComplex]), ite_eq_left (CSpec.isFin_ofComplex c),
      CSpec.val_ofComplex]

theorem expM1_ofComplex (c : ℂ) :
    CSpec.expM1 (CVal.ofComplex c) = CVal.ofComplex (Complex.exp c - 1) := by
  unfold CSpec.expM1
  by_cases h : c.im = 0
  · have h2 : (CVal.ofComplex c).2 = some 0 := by simp [CVal.ofComplex, h]
    rw [ite_eq_left h2]
    simp only [CVal.ofComplex, Option.bind_some, Spec.expM1_coe, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.exp_re, Complex.exp_im, h, Real.cos_zero, Real.sin_zero,
      mul_one, mul_zero, sub_zero, EReal.coe_zero]
  · rw [ite_eq_right (by simpa [CVal.ofComplex] using h), ite_eq_right (by simp [CVal.ofComplex]),
      ite_eq_right (by simp [CVal.ofComplex]), ite_eq_left (CSpec.isFin_ofComplex c),
      CSpec.val_ofComplex]

variable {z : AzComplexBigExpFloat}

/-- **`e^z` is correctly rounded.** -/
theorem expPrecRound_eq_roundC (hz : z.isFinite = true) :
    expPrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.exp (toComplex z)) := by
  rw [expPrecRound_eq_liftC, liftC_finite (g := Complex.exp) hz (exp_ofComplex _)]

/-- **`e^z − 1` is correctly rounded.** -/
theorem expM1PrecRound_eq_roundC (hz : z.isFinite = true) :
    expM1PrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.exp (toComplex z) - 1) := by
  rw [expM1PrecRound_eq_liftC, liftC_finite (g := fun c => Complex.exp c - 1) hz (expM1_ofComplex _)]

end

end Azurite.AzComplexBigExpFloat
