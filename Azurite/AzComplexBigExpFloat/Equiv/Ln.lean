/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.Ln
public import Azurite.AzComplexBigExpFloat.Equiv.Exp
public import Azurite.AzComplexBigExpFloat.Equiv.GaussianRat
public import Azurite.AzBigExpFloat.Equiv.Atan2
public import Azurite.AzBigExpFloat.Equiv.LnRat

@[expose] public section

/-!
# Correct rounding of `ln z` and `ln(1 + z)`

* `lnPrecRound_eq_liftC`, `lnP1PrecRound_eq_liftC`: for **all** operands the functions are the lifts of
  the specifications `CSpec.ln` and `CSpec.lnP1`.
* `lnPrecRound_eq_roundC`, `lnP1PrecRound_eq_roundC`: for a finite argument `z ≠ 0`, respectively
  `z ≠ −1`, the results are `Complex.log z` and `Complex.log (1 + z)` with the two parts correctly
  rounded, independently, in every pair of precisions and modes.
* `lnGaussianRatPrecRound_eq_roundC`, `lnP1GaussianRatPrecRound_eq_roundC`: the same for a Gaussian
  rational.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

namespace CSpec

/-- `ln S / 2`, and `−∞` for `S = 0`. -/
noncomputable def halfLog (s : ℝ) : EReal := if s = 0 then ⊥ else ((Real.log s / 2 : ℝ) : EReal)

open Classical in
/-- `ln |v|`, or `ln |1 + v|` (`plus`): `+∞` for an infinity. -/
noncomputable def lnAbs (plus : Bool) (v : CVal) : Option EReal :=
  if IsInf v then some ⊤ else if IsFin v then some (halfLog (lnS plus (val v).re (val v).im)) else none

/-- `ln v`. -/
noncomputable def ln (v : CVal) : CVal := (lnAbs false v, bind₂ Spec.atan2 v.2 v.1)

open Classical in
/-- `ln(1 + v)`. -/
noncomputable def lnP1 (v : CVal) : CVal :=
  (lnAbs true v, if IsFin v then some ((Complex.arg (1 + val v) : ℝ) : EReal)
    else bind₂ Spec.atan2 v.2 v.1)

end CSpec

section

variable (p pRe pIm : ℕ) [NeZero p] [NeZero pRe] [NeZero pIm] (mRe mIm mode : RoundingMode)
  (z : AzComplexBigExpFloat)

theorem lnAbsPrecRound_eq (plus : Bool) : lnAbsPrecRound plus z p mode
    = roundVal p mode (CSpec.lnAbs plus (toCVal z)) := by
  unfold lnAbsPrecRound CSpec.lnAbs
  by_cases hi : z.isInfinite = true
  · rw [ite_eq_left hi, ite_eq_left ((isInf_toCVal z).mpr hi)]
    exact (roundVal_of_toVal p mode (infinity true) ⊤ (Or.inr rfl) rfl).symm
  rw [ite_eq_right hi, ite_eq_right (fun h => hi ((isInf_toCVal z).mp h))]
  by_cases hf : z.isFinite = true
  · rw [dite_eq_left ((isFinite_iff z).mp hf), ite_eq_left ((isFin_toCVal z).mpr hf),
      AzBigExpFloat.lnAbsPrecRound_eq, toCVal_of_isFinite hf, CSpec.val_ofComplex]
    rfl
  · rw [dite_eq_right (fun h => hf ((isFinite_iff z).mpr h)),
      ite_eq_right (fun h => hf ((isFin_toCVal z).mp h))]
    rfl

/-- **`ln z`** is the lift of `CSpec.ln`, for all operands. -/
theorem lnPrecRound_eq_liftC :
    lnPrecRound z pRe pIm mRe mIm = liftC CSpec.ln z pRe pIm mRe mIm := by
  unfold lnPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), lnAbsPrecRound_eq,
    atan2PrecRound_eq_liftVal₂]
  rfl

theorem arg_signOnePlus {a : AzBigExpFloat} {x y : ℝ} (ha : a.toVal = some (x : EReal))
    (h : y = 0 ∨ 1 + x = 0) :
    ∃ s : ℝ, (signOnePlus a).toVal = some (s : EReal) ∧
      Complex.arg ⟨s, y⟩ = Complex.arg ⟨1 + x, y⟩ := by
  have h1 := toVal_one'
  have hn := toVal_neg_of_coe h1
  unfold signOnePlus
  have k1 : AzBigExpFloat.lt a (-AzBigExpFloat.one) = true ↔ x < -1 := lt_eq_true_iff ha hn
  have k2 : AzBigExpFloat.lt (-AzBigExpFloat.one) a = true ↔ -1 < x := lt_eq_true_iff hn ha
  split_ifs with c1 c2
  · have hx := k1.mp c1
    refine ⟨-1, hn, ?_⟩
    rcases h with rfl | h
    · rw [show (⟨-1, 0⟩ : ℂ) = ((-1 : ℝ) : ℂ) from rfl, show (⟨1 + x, 0⟩ : ℂ) = ((1 + x : ℝ) : ℂ) from rfl,
        Complex.arg_ofReal_of_neg (by norm_num), Complex.arg_ofReal_of_neg (by linarith)]
    · linarith
  · have hx := k2.mp c2
    refine ⟨1, h1, ?_⟩
    rcases h with rfl | h
    · rw [show (⟨1, 0⟩ : ℂ) = ((1 : ℝ) : ℂ) from rfl, show (⟨1 + x, 0⟩ : ℂ) = ((1 + x : ℝ) : ℂ) from rfl,
        Complex.arg_ofReal_of_nonneg (by norm_num), Complex.arg_ofReal_of_nonneg (by linarith)]
    · linarith
  · have hx : 1 + x = 0 := by
      have a1 := not_lt.mp fun h' => c1 (k1.mpr h')
      have a2 := not_lt.mp fun h' => c2 (k2.mpr h')
      linarith
    exact ⟨0, by rw [toVal_zero, EReal.coe_zero], by rw [hx]⟩

theorem argOnePlusPrecRound_eq : argOnePlusPrecRound z p mode
    = roundVal p mode (CSpec.lnP1 (toCVal z)).2 := by
  unfold argOnePlusPrecRound CSpec.lnP1
  dsimp only
  by_cases hf : z.isFinite = true
  · obtain ⟨hz1, hz2⟩ := (isFinite_iff z).mp hf
    have hv1 := toVal_of_isFinite hz1
    have hv2 := toVal_of_isFinite hz2
    rw [ite_eq_left ((isFin_toCVal z).mpr hf), toCVal_of_isFinite hf, CSpec.val_ofComplex]
    have e : 1 + toComplex z = ⟨1 + fval z.re, fval z.im⟩ := Complex.ext (by simp) (by simp)
    rw [e]
    split_ifs with h
    · exact AzBigExpFloat.argOnePlusPrecRound_eq _ _ _ p mode
    · have hor : fval z.im = 0 ∨ 1 + fval z.re = 0 := by
        by_contra hc
        rw [not_or] at hc
        refine h ⟨hz1, (isNormal_iff_isFinite_ne_zero _).mpr ⟨hz2, fun h0 => hc.1 ?_⟩, fun heq => hc.2 ?_⟩
        · rw [h0]; rfl
        · rw [partialCompare_eq, hv1, toVal_neg_of_coe toVal_one'] at heq
          have := compare_eq_iff_eq.mp (Option.some.inj heq)
          rw [EReal.coe_eq_coe_iff] at this
          linarith
      obtain ⟨s, hs, harg⟩ := arg_signOnePlus hv1 hor
      rw [atan2PrecRound_eq_liftVal₂, liftVal₂, hv2, hs, Option.bind_some, Option.bind_some,
        Spec.atan2_coe_coe, harg]
  · rw [dite_eq_right (fun h => hf ((isFinite_iff z).mpr
      ⟨h.1, ((isNormal_iff_isFinite_ne_zero _).mp h.2.1).1⟩)), ite_eq_right hf,
      ite_eq_right (fun h => hf ((isFin_toCVal z).mp h)), atan2PrecRound_eq_liftVal₂]
    rfl

/-- **`ln(1 + z)`** is the lift of `CSpec.lnP1`, for all operands. -/
theorem lnP1PrecRound_eq_liftC :
    lnP1PrecRound z pRe pIm mRe mIm = liftC CSpec.lnP1 z pRe pIm mRe mIm := by
  unfold lnP1PrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), lnAbsPrecRound_eq,
    argOnePlusPrecRound_eq]
  rfl

theorem halfLog_normSq {c : ℂ} (hc : c ≠ 0) :
    CSpec.halfLog (c.re ^ 2 + c.im ^ 2) = (((Complex.log c).re : ℝ) : EReal) := by
  have h : c.re ^ 2 + c.im ^ 2 = ‖c‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  unfold CSpec.halfLog
  rw [h, ite_eq_right (by positivity), Real.log_pow, Complex.log_re]
  congr 1
  push_cast
  ring

theorem ln_ofComplex {c : ℂ} (hc : c ≠ 0) :
    CSpec.ln (CVal.ofComplex c) = CVal.ofComplex (Complex.log c) := by
  unfold CSpec.ln CSpec.lnAbs
  rw [ite_eq_right (CSpec.not_isInf_ofComplex c), ite_eq_left (CSpec.isFin_ofComplex c),
    CSpec.val_ofComplex]
  refine Prod.ext ?_ ?_
  · exact congrArg some (halfLog_normSq hc)
  · simp only [CSpec.bind₂, CVal.ofComplex, Option.bind_some, Spec.atan2_coe_coe, Complex.log_im]

theorem lnP1_ofComplex {c : ℂ} (hc : 1 + c ≠ 0) :
    CSpec.lnP1 (CVal.ofComplex c) = CVal.ofComplex (Complex.log (1 + c)) := by
  unfold CSpec.lnP1 CSpec.lnAbs
  rw [ite_eq_right (CSpec.not_isInf_ofComplex c), ite_eq_left (CSpec.isFin_ofComplex c),
    ite_eq_left (CSpec.isFin_ofComplex c), CSpec.val_ofComplex]
  refine Prod.ext ?_ ?_
  · have h := halfLog_normSq hc
    rw [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add] at h
    exact congrArg some h
  · simp only [CVal.ofComplex, Complex.log_im]

variable {z}

/-- **`ln z` is correctly rounded.** -/
theorem lnPrecRound_eq_roundC (hz : z.isFinite = true) (h0 : toComplex z ≠ 0) :
    lnPrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.log (toComplex z)) := by
  rw [lnPrecRound_eq_liftC, liftC_finite (g := Complex.log) hz (ln_ofComplex h0)]

/-- **`ln(1 + z)` is correctly rounded.** -/
theorem lnP1PrecRound_eq_roundC (hz : z.isFinite = true) (h0 : 1 + toComplex z ≠ 0) :
    lnP1PrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.log (1 + toComplex z)) := by
  rw [lnP1PrecRound_eq_liftC,
    liftC_finite (g := fun c => Complex.log (1 + c)) hz (lnP1_ofComplex h0)]

/-! ### Gaussian rationals -/

variable (w : AzGaussianRat)

theorem toRat_absSquared_eq : ((AzRat.toRat w.absSquared : ℚ) : ℝ) = Complex.normSq w.toComplex := by
  rw [AzGaussianRat.toRat_absSquared, QuadraticAlgebra.norm_def, Complex.normSq_apply]
  show _ = ((AzRat.toRat w.re : ℚ) : ℝ) * ((AzRat.toRat w.re : ℚ) : ℝ)
    + ((AzRat.toRat w.im : ℚ) : ℝ) * ((AzRat.toRat w.im : ℚ) : ℝ)
  rw [AzGaussianRat.toRat_re, AzGaussianRat.toRat_im]
  push_cast
  ring

/-- **`ln w`** is correctly rounded for a Gaussian rational `w ≠ 0`. -/
theorem lnGaussianRatPrecRound_eq_roundC (hw : w ≠ 0) :
    lnGaussianRatPrecRound w pRe pIm mRe mIm
      = roundC pRe pIm mRe mIm (Complex.log w.toComplex) := by
  have h0 : w.toComplex ≠ 0 := fun h => hw ((toComplex_eq_zero_iff w).mp h)
  have hS : 0 < Complex.normSq w.toComplex := Complex.normSq_pos.mpr h0
  unfold lnGaussianRatPrecRound
  rw [ite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), lnRatPrecRound_eq, toRat_absSquared_eq,
    Spec.log_coe _ hS, atan2RatPrecRound_eq, Spec.atan2_coe_coe, roundC_eq, Complex.log_im]
  have h := roundVal_mul_two_zpow pRe mRe (Real.log (Complex.normSq w.toComplex)) (AzInt.ofInt (-1))
  have e : Real.log (Complex.normSq w.toComplex) * 2 ^ (AzInt.ofInt (-1)).toInt
      = (Complex.log w.toComplex).re := by
    rw [AzInt.toInt_ofInt, zpow_neg_one, Complex.log_re, Complex.normSq_eq_norm_sq, Real.log_pow]
    push_cast
    ring
  rw [e] at h
  dsimp only
  rw [← h]
  rfl

theorem toComplex_one_add : (1 + w).toComplex = 1 + w.toComplex := by
  apply Complex.ext
  · show ((AzRat.toRat (1 + w).re : ℚ) : ℝ) = 1 + ((AzRat.toRat w.re : ℚ) : ℝ)
    rw [AzGaussianRat.toRat_re, AzGaussianRat.toRat_re, AzGaussianRat.toGaussianRat_add,
      AzGaussianRat.toGaussianRat_one]
    simp [QuadraticAlgebra.re_one]
  · show ((AzRat.toRat (1 + w).im : ℚ) : ℝ) = 0 + ((AzRat.toRat w.im : ℚ) : ℝ)
    rw [AzGaussianRat.toRat_im, AzGaussianRat.toRat_im, AzGaussianRat.toGaussianRat_add,
      AzGaussianRat.toGaussianRat_one]
    simp [QuadraticAlgebra.im_one]

/-- **`ln(1 + w)`** is correctly rounded for a Gaussian rational `w ≠ −1`. -/
theorem lnP1GaussianRatPrecRound_eq_roundC (hw : 1 + w ≠ 0) :
    lnP1GaussianRatPrecRound w pRe pIm mRe mIm
      = roundC pRe pIm mRe mIm (Complex.log (1 + w.toComplex)) := by
  rw [lnP1GaussianRatPrecRound, lnGaussianRatPrecRound_eq_roundC _ _ _ _ _ hw, toComplex_one_add]

end

end Azurite.AzComplexBigExpFloat
