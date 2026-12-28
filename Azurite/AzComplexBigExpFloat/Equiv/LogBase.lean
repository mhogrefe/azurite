/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexBigExpFloat.LogBase
public import Azurite.AzComplexBigExpFloat.Equiv.Ln

@[expose] public section

/-!
# Complex logarithms in a base `β`: correctness

* `logIn_eq`: for **all** `z` and every base `β > 0`, `β ≠ 1`, the parts are the correct roundings of those of `CSpec.logIn`, which are the values of
  `CSpec.ln` or `CSpec.lnP1` divided by `ln β`.
* `logIn_eq_roundC`, `logInP1_eq_roundC`: for a finite `z` that is no zero of the argument these are `Complex.log z/ln β` and
  `Complex.log (1 + z)/ln β` with both parts correctly rounded; `logInRat_eq_roundC` for Gaussian rationals.
* The theorems `…PrecRound_eq_roundC` for the named functions are the instances for their bases.
-/

namespace Azurite.AzComplexBigExpFloat

open AzBigExpFloat

/-- `log_β v`, or `log_β (1 + v)` for `plus`, for `lb = ln β`. -/
noncomputable def CSpec.logIn (lb : ℝ) (plus : Bool) (v : CVal) : CVal :=
  ((CSpec.lnAbs plus v).map fun x => x / (lb : EReal), (argVal plus v).map fun x => x / (lb : EReal))

section

variable (p pRe pIm : ℕ) [NeZero p] [NeZero pRe] [NeZero pIm] (mRe mIm mode : RoundingMode) {B : LogBaseKind}

/-- The sign of `ln β`. -/
theorem log_val_sign (hB : B.ok = true) : if B.below then Real.log B.val < 0 else 0 < Real.log B.val := by
  obtain ⟨h0, h1⟩ := LogBaseKind.val_pos hB
  split_ifs with h
  · exact Real.log_neg h0 ((LogBaseKind.below_iff hB).mp h)
  · exact Real.log_pos (lt_of_le_of_ne (not_lt.mp fun h' => h ((LogBaseKind.below_iff hB).mpr h')) (Ne.symm h1))

theorem inf_div (hB : B.ok = true) : (⊤ : EReal) / ((Real.log B.val : ℝ) : EReal) = (if !B.below then ⊤ else ⊥) ∧
    (⊥ : EReal) / ((Real.log B.val : ℝ) : EReal) = if B.below then ⊤ else ⊥ := by
  have h := log_val_sign hB
  cases hb : B.below
  · rw [hb] at h
    have h' : (0 : EReal) < ((Real.log B.val : ℝ) : EReal) := by exact_mod_cast (h : 0 < Real.log B.val)
    exact ⟨EReal.top_div_of_pos_ne_top h' (EReal.coe_ne_top _), EReal.bot_div_of_pos_ne_top h' (EReal.coe_ne_top _)⟩
  · rw [hb] at h
    have h' : ((Real.log B.val : ℝ) : EReal) < 0 := by exact_mod_cast (h : Real.log B.val < 0)
    exact ⟨EReal.top_div_of_neg_ne_bot h' (EReal.coe_ne_bot _), EReal.bot_div_of_neg_ne_bot h' (EReal.coe_ne_bot _)⟩

theorem logInRe_eq (hB : B.ok = true) (plus : Bool) (z : AzComplexBigExpFloat) :
    logInRe B plus z p mode = roundVal p mode (CSpec.logIn (Real.log B.val) plus (toCVal z)).1 := by
  unfold logInRe CSpec.logIn CSpec.lnAbs
  rw [ite_eq_left hB]
  dsimp only
  by_cases hi : z.isInfinite = true
  · rw [ite_eq_left hi, ite_eq_left ((isInf_toCVal z).mpr hi), Option.map_some, (inf_div hB).1]
    exact (roundVal_inf p mode (!B.below)).symm
  · rw [ite_eq_right hi, ite_eq_right (fun h => hi ((isInf_toCVal z).mp h))]
    by_cases hf : z.isFinite = true
    · obtain ⟨h1, h2⟩ := (isFinite_iff z).mp hf
      obtain ⟨t1, t2⟩ := lnTerms_spec plus h1 h2
      have hS : 0 ≤ lnS plus (fval z.re) (fval z.im) := by unfold lnS; split_ifs <;> positivity
      rw [ite_eq_left hf, ite_eq_left ((isFin_toCVal z).mpr hf), toCVal_of_isFinite hf, CSpec.val_ofComplex, Option.map_some,
        logAbsRound_eq p mode hB t1 (by rw [t2]; exact hS), t2]
      unfold CSpec.halfLog
      rw [toComplex_re, toComplex_im]
      split_ifs with h0 hb
      · rw [(inf_div hB).2, ite_eq_left hb]
      · rw [(inf_div hB).2, ite_eq_right hb]
      · rw [← EReal.coe_div]; congr 3; ring
    · rw [ite_eq_right hf, ite_eq_right (fun h => hf ((isFin_toCVal z).mp h))]
      exact (roundVal_none p mode).symm

theorem logInIm_eq (hB : B.ok = true) (plus : Bool) (z : AzComplexBigExpFloat) :
    logInIm B plus z p mode = roundVal p mode (CSpec.logIn (Real.log B.val) plus (toCVal z)).2 := by
  unfold logInIm CSpec.logIn
  rw [dite_eq_left hB]
  dsimp only
  rcases argVal_angle plus z with ⟨θ, h, ha⟩ | h
  · rw [h, Option.map_some, ← EReal.coe_div]
    exact logArgRound_eq p mode hB _ (fun p _ mode => by rw [argFn_eq, h]) ha
  · rw [h, Option.map_none, roundVal_none]
    exact logArgRound_nan p mode hB _ fun p _ mode => by rw [argFn_eq, h, roundVal_none]

/-- **All operands.** -/
theorem logIn_eq (hB : B.ok = true) (plus : Bool) (z : AzComplexBigExpFloat) :
    logIn B plus z pRe pIm mRe mIm = liftC (CSpec.logIn (Real.log B.val) plus) z pRe pIm mRe mIm := by
  unfold logIn liftC roundCVal
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), logInRe_eq pRe mRe hB, logInIm_eq pIm mIm hB]

theorem divReal_ofComplex (lb : ℝ) (c : ℂ) : ((CVal.ofComplex c).1.map (fun x => x / (lb : EReal)), (CVal.ofComplex c).2.map fun x => x / (lb : EReal))
    = CVal.ofComplex (c / lb) := by
  unfold CVal.ofComplex
  rw [Complex.div_ofReal_re, Complex.div_ofReal_im, EReal.coe_div, EReal.coe_div]
  rfl

variable {z : AzComplexBigExpFloat}

/-- **`log_β z` is correctly rounded.** -/
theorem logIn_eq_roundC (hB : B.ok = true) (hz : z.isFinite = true) (h0 : toComplex z ≠ 0) :
    logIn B false z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.log (toComplex z) / Real.log B.val) := by
  rw [logIn_eq pRe pIm mRe mIm hB, liftC_finite (g := fun c => Complex.log c / Real.log B.val) hz]
  rw [← divReal_ofComplex, ← ln_ofComplex h0]
  rfl

/-- **`log_β (1 + z)` is correctly rounded.** -/
theorem logInP1_eq_roundC (hB : B.ok = true) (hz : z.isFinite = true) (h0 : 1 + toComplex z ≠ 0) :
    logIn B true z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.log (1 + toComplex z) / Real.log B.val) := by
  rw [logIn_eq pRe pIm mRe mIm hB, liftC_finite (g := fun c => Complex.log (1 + c) / Real.log B.val) hz]
  rw [← divReal_ofComplex, ← lnP1_ofComplex h0]
  rfl

/-- **`log_β w` is correctly rounded** for a Gaussian rational `w ≠ 0`. -/
theorem logInRat_eq_roundC (hB : B.ok = true) {w : AzGaussianRat} (hw : w ≠ 0) :
    logInRat B w pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.log w.toComplex / Real.log B.val) := by
  have h0 : w.toComplex ≠ 0 := fun h => hw ((toComplex_eq_zero_iff w).mp h)
  have hS : 0 < Complex.normSq w.toComplex := Complex.normSq_pos.mpr h0
  have hA := toRat_absSquared_eq w
  have hn : w.absSquared.num ≠ 0 := fun h => by
    rw [toRat_num_zero h] at hA; exact hS.ne hA
  unfold logInRat
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), dite_eq_left hB, ite_eq_right hn, roundC_eq, Complex.div_ofReal_re,
    Complex.div_ofReal_im]
  congr 1
  · rw [halfR_eq pRe mRe (B.ofRat_eq pRe mRe hB (by rw [hA]; exact hS)), hA, Complex.log_re, Complex.normSq_eq_norm_sq, Real.log_pow]
    congr 3
    push_cast; ring
  · rw [Complex.log_im]
    refine logArgRound_eq pIm mIm hB _ (θ := Complex.arg w.toComplex) (fun p _ mode => ?_) (isAlgebraic_exp_arg_rat _ _)
    show AzBigExpFloat.atan2RatPrecRound w.im w.re p mode = _
    rw [atan2RatPrecRound_eq, Spec.atan2_coe_coe]; rfl

theorem logInRat_zero (hB : B.ok = true) : logInRat B 0 pRe pIm mRe mIm = (⟨.infinity B.below, .zero⟩, .eq, .eq) := by
  have hn : (0 : AzGaussianRat).absSquared.num = 0 := by
    refine (AzRat.toRat_eq_zero_iff _).mp ?_
    rw [toRat_absSquared_eq, (toComplex_eq_zero_iff _).mpr rfl, map_zero]
  unfold logInRat
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩), dite_eq_left hB, ite_eq_left hn]
  have h : logArgRound B hB _ (argData_rat 0) pIm mIm = (.zero, .eq) := by
    rw [logArgRound_eq pIm mIm hB _ (θ := 0) (fun p _ mode => ?_) (isAlgebraic_exp_quarter (k := 0) (by push_cast; ring)), zero_div, EReal.coe_zero,
      roundVal_zero]
    show AzBigExpFloat.atan2RatPrecRound (0 : AzGaussianRat).im (0 : AzGaussianRat).re p mode = _
    rw [atan2RatPrecRound_eq, Spec.atan2_coe_coe]
    have : (⟨((AzRat.toRat (0 : AzGaussianRat).re : ℚ) : ℝ), ((AzRat.toRat (0 : AzGaussianRat).im : ℚ) : ℝ)⟩ : ℂ) = 0 :=
      (toComplex_eq_zero_iff _).mpr rfl
    rw [this, Complex.arg_zero]
  rw [h]; rfl

/-! ### The named functions -/

theorem log2PrecRound_eq_roundC (hz : z.isFinite = true) (h0 : toComplex z ≠ 0) :
    log2PrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.log (toComplex z) / (Real.log 2 : ℝ)) := by
  rw [show (Real.log 2 : ℝ) = Real.log (LogBaseKind.val (.pow2 1)) by rw [show LogBaseKind.val (.pow2 1) = (2 : ℝ) from by norm_num [LogBaseKind.val, AzInt.toInt_one]]]
  exact logIn_eq_roundC pRe pIm mRe mIm (B := .pow2 1) (by decide) hz h0

theorem log2P1PrecRound_eq_roundC (hz : z.isFinite = true) (h0 : 1 + toComplex z ≠ 0) :
    log2P1PrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.log (1 + toComplex z) / (Real.log 2 : ℝ)) := by
  rw [show (Real.log 2 : ℝ) = Real.log (LogBaseKind.val (.pow2 1)) by rw [show LogBaseKind.val (.pow2 1) = (2 : ℝ) from by norm_num [LogBaseKind.val, AzInt.toInt_one]]]
  exact logInP1_eq_roundC pRe pIm mRe mIm (B := .pow2 1) (by decide) hz h0

theorem log2GaussianRatPrecRound_eq_roundC {w : AzGaussianRat} (hw : w ≠ 0) :
    log2GaussianRatPrecRound w pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.log w.toComplex / (Real.log 2 : ℝ)) := by
  rw [show (Real.log 2 : ℝ) = Real.log (LogBaseKind.val (.pow2 1)) by rw [show LogBaseKind.val (.pow2 1) = (2 : ℝ) from by norm_num [LogBaseKind.val, AzInt.toInt_one]]]
  exact logInRat_eq_roundC pRe pIm mRe mIm (B := .pow2 1) (by decide) hw

theorem log2P1GaussianRatPrecRound_eq_roundC {w : AzGaussianRat} (hw : 1 + w ≠ 0) :
    log2P1GaussianRatPrecRound w pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.log (1 + w.toComplex) / (Real.log 2 : ℝ)) := by
  rw [show (Real.log 2 : ℝ) = Real.log (LogBaseKind.val (.pow2 1)) by rw [show LogBaseKind.val (.pow2 1) = (2 : ℝ) from by norm_num [LogBaseKind.val, AzInt.toInt_one]]]
  exact (toComplex_one_add w ▸ logInRat_eq_roundC pRe pIm mRe mIm (B := .pow2 1) (by decide) hw :)

theorem log10PrecRound_eq_roundC (hz : z.isFinite = true) (h0 : toComplex z ≠ 0) :
    log10PrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.log (toComplex z) / (Real.log 10 : ℝ)) := by
  rw [show (Real.log 10 : ℝ) = Real.log (LogBaseKind.val (.nat 10)) by rw [show LogBaseKind.val (.nat 10) = (10 : ℝ) from by unfold LogBaseKind.val; norm_num]]
  exact logIn_eq_roundC pRe pIm mRe mIm (B := .nat 10) (by decide) hz h0

theorem log10P1PrecRound_eq_roundC (hz : z.isFinite = true) (h0 : 1 + toComplex z ≠ 0) :
    log10P1PrecRound z pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.log (1 + toComplex z) / (Real.log 10 : ℝ)) := by
  rw [show (Real.log 10 : ℝ) = Real.log (LogBaseKind.val (.nat 10)) by rw [show LogBaseKind.val (.nat 10) = (10 : ℝ) from by unfold LogBaseKind.val; norm_num]]
  exact logInP1_eq_roundC pRe pIm mRe mIm (B := .nat 10) (by decide) hz h0

theorem log10GaussianRatPrecRound_eq_roundC {w : AzGaussianRat} (hw : w ≠ 0) :
    log10GaussianRatPrecRound w pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.log w.toComplex / (Real.log 10 : ℝ)) := by
  rw [show (Real.log 10 : ℝ) = Real.log (LogBaseKind.val (.nat 10)) by rw [show LogBaseKind.val (.nat 10) = (10 : ℝ) from by unfold LogBaseKind.val; norm_num]]
  exact logInRat_eq_roundC pRe pIm mRe mIm (B := .nat 10) (by decide) hw

theorem log10P1GaussianRatPrecRound_eq_roundC {w : AzGaussianRat} (hw : 1 + w ≠ 0) :
    log10P1GaussianRatPrecRound w pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.log (1 + w.toComplex) / (Real.log 10 : ℝ)) := by
  rw [show (Real.log 10 : ℝ) = Real.log (LogBaseKind.val (.nat 10)) by rw [show LogBaseKind.val (.nat 10) = (10 : ℝ) from by unfold LogBaseKind.val; norm_num]]
  exact (toComplex_one_add w ▸ logInRat_eq_roundC pRe pIm mRe mIm (B := .nat 10) (by decide) hw :)

theorem logBasePrecRound_eq_roundC {b : UInt64} (hb : 2 ≤ b.toNat) (hz : z.isFinite = true) (h0 : toComplex z ≠ 0) :
    logBasePrecRound z b pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.log (toComplex z) / (Real.log (b.toNat : ℝ) : ℝ)) := by
  exact logIn_eq_roundC pRe pIm mRe mIm (B := .nat b) (decide_eq_true hb) hz h0

theorem logBaseP1PrecRound_eq_roundC {b : UInt64} (hb : 2 ≤ b.toNat) (hz : z.isFinite = true) (h0 : 1 + toComplex z ≠ 0) :
    logBaseP1PrecRound z b pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.log (1 + toComplex z) / (Real.log (b.toNat : ℝ) : ℝ)) := by
  exact logInP1_eq_roundC pRe pIm mRe mIm (B := .nat b) (decide_eq_true hb) hz h0

theorem logBaseGaussianRatPrecRound_eq_roundC {b : UInt64} (hb : 2 ≤ b.toNat) {w : AzGaussianRat} (hw : w ≠ 0) :
    logBaseGaussianRatPrecRound w b pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.log w.toComplex / (Real.log (b.toNat : ℝ) : ℝ)) := by
  exact logInRat_eq_roundC pRe pIm mRe mIm (B := .nat b) (decide_eq_true hb) hw

theorem logBaseP1GaussianRatPrecRound_eq_roundC {b : UInt64} (hb : 2 ≤ b.toNat) {w : AzGaussianRat} (hw : 1 + w ≠ 0) :
    logBaseP1GaussianRatPrecRound w b pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.log (1 + w.toComplex) / (Real.log (b.toNat : ℝ) : ℝ)) := by
  exact (toComplex_one_add w ▸ logInRat_eq_roundC pRe pIm mRe mIm (B := .nat b) (decide_eq_true hb) hw :)

theorem logBasePow2PrecRound_eq_roundC {k : AzInt} (hk : k ≠ 0) (hz : z.isFinite = true) (h0 : toComplex z ≠ 0) :
    logBasePow2PrecRound z k pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.log (toComplex z) / (Real.log (2 ^ k.toInt : ℝ) : ℝ)) := by
  exact logIn_eq_roundC pRe pIm mRe mIm (B := .pow2 k) (decide_eq_true hk) hz h0

theorem logBasePow2P1PrecRound_eq_roundC {k : AzInt} (hk : k ≠ 0) (hz : z.isFinite = true) (h0 : 1 + toComplex z ≠ 0) :
    logBasePow2P1PrecRound z k pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.log (1 + toComplex z) / (Real.log (2 ^ k.toInt : ℝ) : ℝ)) := by
  exact logInP1_eq_roundC pRe pIm mRe mIm (B := .pow2 k) (decide_eq_true hk) hz h0

theorem logBasePow2GaussianRatPrecRound_eq_roundC {k : AzInt} (hk : k ≠ 0) {w : AzGaussianRat} (hw : w ≠ 0) :
    logBasePow2GaussianRatPrecRound w k pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.log w.toComplex / (Real.log (2 ^ k.toInt : ℝ) : ℝ)) := by
  exact logInRat_eq_roundC pRe pIm mRe mIm (B := .pow2 k) (decide_eq_true hk) hw

theorem logBasePow2P1GaussianRatPrecRound_eq_roundC {k : AzInt} (hk : k ≠ 0) {w : AzGaussianRat} (hw : 1 + w ≠ 0) :
    logBasePow2P1GaussianRatPrecRound w k pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.log (1 + w.toComplex) / (Real.log (2 ^ k.toInt : ℝ) : ℝ)) := by
  exact (toComplex_one_add w ▸ logInRat_eq_roundC pRe pIm mRe mIm (B := .pow2 k) (decide_eq_true hk) hw :)

theorem logBaseFloatPrecRound_eq_roundC {b : AzBigExpFloat} (hb : (LogBaseKind.float b).ok = true) (hz : z.isFinite = true) (h0 : toComplex z ≠ 0) :
    logBaseFloatPrecRound z b pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.log (toComplex z) / (Real.log (fval b) : ℝ)) := by
  exact logIn_eq_roundC pRe pIm mRe mIm (B := .float b) hb hz h0

theorem logBaseFloatP1PrecRound_eq_roundC {b : AzBigExpFloat} (hb : (LogBaseKind.float b).ok = true) (hz : z.isFinite = true) (h0 : 1 + toComplex z ≠ 0) :
    logBaseFloatP1PrecRound z b pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.log (1 + toComplex z) / (Real.log (fval b) : ℝ)) := by
  exact logInP1_eq_roundC pRe pIm mRe mIm (B := .float b) hb hz h0

theorem logBaseFloatGaussianRatPrecRound_eq_roundC {b : AzBigExpFloat} (hb : (LogBaseKind.float b).ok = true) {w : AzGaussianRat} (hw : w ≠ 0) :
    logBaseFloatGaussianRatPrecRound w b pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.log w.toComplex / (Real.log (fval b) : ℝ)) := by
  exact logInRat_eq_roundC pRe pIm mRe mIm (B := .float b) hb hw

theorem logBaseFloatP1GaussianRatPrecRound_eq_roundC {b : AzBigExpFloat} (hb : (LogBaseKind.float b).ok = true) {w : AzGaussianRat} (hw : 1 + w ≠ 0) :
    logBaseFloatP1GaussianRatPrecRound w b pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.log (1 + w.toComplex) / (Real.log (fval b) : ℝ)) := by
  exact (toComplex_one_add w ▸ logInRat_eq_roundC pRe pIm mRe mIm (B := .float b) hb hw :)

theorem logBaseRatBasePrecRound_eq_roundC {b : AzRat} (hb : (LogBaseKind.rat b).ok = true) (hz : z.isFinite = true) (h0 : toComplex z ≠ 0) :
    logBaseRatBasePrecRound z b pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.log (toComplex z) / (Real.log ((AzRat.toRat b : ℚ) : ℝ) : ℝ)) := by
  exact logIn_eq_roundC pRe pIm mRe mIm (B := .rat b) hb hz h0

theorem logBaseRatBaseP1PrecRound_eq_roundC {b : AzRat} (hb : (LogBaseKind.rat b).ok = true) (hz : z.isFinite = true) (h0 : 1 + toComplex z ≠ 0) :
    logBaseRatBaseP1PrecRound z b pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.log (1 + toComplex z) / (Real.log ((AzRat.toRat b : ℚ) : ℝ) : ℝ)) := by
  exact logInP1_eq_roundC pRe pIm mRe mIm (B := .rat b) hb hz h0

theorem logBaseRatBaseGaussianRatPrecRound_eq_roundC {b : AzRat} (hb : (LogBaseKind.rat b).ok = true) {w : AzGaussianRat} (hw : w ≠ 0) :
    logBaseRatBaseGaussianRatPrecRound w b pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.log w.toComplex / (Real.log ((AzRat.toRat b : ℚ) : ℝ) : ℝ)) := by
  exact logInRat_eq_roundC pRe pIm mRe mIm (B := .rat b) hb hw

theorem logBaseRatBaseP1GaussianRatPrecRound_eq_roundC {b : AzRat} (hb : (LogBaseKind.rat b).ok = true) {w : AzGaussianRat} (hw : 1 + w ≠ 0) :
    logBaseRatBaseP1GaussianRatPrecRound w b pRe pIm mRe mIm = roundC pRe pIm mRe mIm (Complex.log (1 + w.toComplex) / (Real.log ((AzRat.toRat b : ℚ) : ℝ) : ℝ)) := by
  exact (toComplex_one_add w ▸ logInRat_eq_roundC pRe pIm mRe mIm (B := .rat b) hb hw :)

end

end Azurite.AzComplexBigExpFloat
