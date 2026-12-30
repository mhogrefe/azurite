/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzComplexFloat.WrightOmega
public import Azurite.AzComplexFloat.Equiv.Exp
public import Azurite.AzComplexBigExpFloat.Equiv.WrightOmega
public import Azurite.AzBigExpFloat.Equiv.CosRat

@[expose] public section

/-!
# The complex Wright `ω` function on `AzComplexFloat`: correctness

* `wrightOmegaPrecRound_eq`: for all `z` the result is the fitted correct rounding of `CSpec.wrightOmega` of
  `AzComplexBigExpFloat/Equiv/WrightOmega.lean`; `wrightOmegaPrecRound_eq_roundC` for a finite `z`.
* `wrightOmegaGaussianRatPrecRound_eq`: the same for a Gaussian rational.
* `omega_tiny`: the size and the signs of the parts for a very negative real part.

The signs of exact zeros are definitions.
-/

namespace Azurite

open Complex
open scoped Real ComplexConjugate

/-! ### Very negative real parts -/

theorem exp_neg_nat_le (n : ℕ) : Real.exp (-(n : ℝ)) ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
  rw [show -(n : ℝ) = n * (-1) by ring, Real.exp_natCast_mul, zpow_neg, zpow_natCast, ← inv_pow]
  refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ n
  rw [Real.exp_neg]
  exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])

/-- For `A ≤ −n − 3` and `|b| < π` the parts of `ω(A + bi)` are at most `2^(−n)`, and they have the signs of `cos b` and `sin b` if
`|cos b| > 2^(−n)`. -/
theorem omega_tiny {A b : ℝ} {n : ℕ} (hA : A ≤ -((n + 3 : ℕ) : ℝ)) (hb : |b| < π) :
    |(DLMF.wrightOmega ⟨A, b⟩).re| ≤ (2 : ℝ) ^ (-(n : ℤ)) ∧ |(DLMF.wrightOmega ⟨A, b⟩).im| ≤ (2 : ℝ) ^ (-(n : ℤ)) ∧
      (b ≠ 0 → (DLMF.wrightOmega ⟨A, b⟩).im ≠ 0 ∧ (0 < (DLMF.wrightOmega ⟨A, b⟩).im ↔ 0 < b)) ∧
      ((2 : ℝ) ^ (-(n : ℤ)) < |Real.cos b| → (DLMF.wrightOmega ⟨A, b⟩).re ≠ 0 ∧ (0 < (DLMF.wrightOmega ⟨A, b⟩).re ↔ 0 < Real.cos b)) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
  have he : Real.exp A ≤ (2 : ℝ) ^ (-(n : ℤ)) / 8 := by
    refine (Real.exp_le_exp.mpr hA).trans ((exp_neg_nat_le _).trans_eq ?_)
    rw [show -((n + 3 : ℕ) : ℤ) = -(n : ℤ) - 3 by push_cast; ring, zpow_sub₀ two_ne_zero]
    norm_num
  have h1 : (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have key : ∀ {b : ℝ}, 0 < b → b < π → ‖DLMF.wrightOmega ⟨A, b⟩‖ ≤ (2 : ℝ) ^ (-(n : ℤ)) ∧ 0 < (DLMF.wrightOmega ⟨A, b⟩).im ∧
      ((2 : ℝ) ^ (-(n : ℤ)) < |Real.cos b| → (DLMF.wrightOmega ⟨A, b⟩).re ≠ 0 ∧ (0 < (DLMF.wrightOmega ⟨A, b⟩).re ↔ 0 < Real.cos b)) :=
    fun {b} hb0 hbp => by
      have hn : ‖DLMF.wrightOmega ⟨A, b⟩‖ ≤ (2 : ℝ) ^ (-(n : ℤ)) :=
        (norm_wrightOmega_le (by rw [abs_of_pos hb0]; exact hbp) (by linarith)).trans (by linarith)
      have hP := lamPt_wrightOmega (a := A) hb0 hbp.ne
      set w := DLMF.wrightOmega ⟨A, b⟩
      refine ⟨hn, hP.hw, fun hc => ?_⟩
      have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr fun h => by have := hP.hw; rw [h] at this; simp at this
      have hre : w.re = ‖w‖ * Real.cos (b - w.im) := by rw [← hP.arg_eq]; exact (norm_mul_cos_arg w).symm
      have hd := Real.abs_cos_sub_cos_le (b - w.im) b
      rw [sub_sub_cancel_left, abs_neg] at hd
      have hv : |w.im| ≤ ‖w‖ := abs_im_le_norm w
      obtain ⟨d1, d2⟩ := abs_le.mp (hd.trans (hv.trans hn))
      rw [hre]
      rcases lt_or_ge 0 (Real.cos b) with g | g
      · rw [abs_of_pos g] at hc
        have : 0 < Real.cos (b - w.im) := by linarith
        exact ⟨(mul_pos hw0 this).ne', fun _ => g, fun _ => mul_pos hw0 this⟩
      · rw [abs_of_nonpos g] at hc
        have : Real.cos (b - w.im) < 0 := by linarith
        have h3 := mul_neg_of_pos_of_neg hw0 this
        exact ⟨h3.ne, fun h => absurd h (not_lt.mpr h3.le), fun h => absurd h (not_lt.mpr g)⟩
  rcases lt_trichotomy b 0 with hb0 | rfl | hb0
  · rw [abs_of_neg hb0] at hb
    obtain ⟨k1, k2, k3⟩ := key (b := -b) (by linarith) hb
    have e : DLMF.wrightOmega ⟨A, b⟩ = conj (DLMF.wrightOmega ⟨A, -b⟩) := by
      rw [← wrightOmega_conj (by linarith) hb.ne, neg_neg]
    rw [e, conj_re, conj_im, abs_neg]
    rw [Real.cos_neg] at k3
    exact ⟨(abs_re_le_norm _).trans k1, (abs_im_le_norm _).trans k1,
      fun _ => ⟨by linarith [k2] |> fun h : -(DLMF.wrightOmega ⟨A, -b⟩).im < 0 => h.ne, fun h => by linarith, fun h => by linarith⟩, k3⟩
  · have hn : ‖DLMF.wrightOmega ⟨A, 0⟩‖ ≤ (2 : ℝ) ^ (-(n : ℤ)) := (norm_wrightOmega_le hb (by linarith)).trans (by linarith)
    refine ⟨(abs_re_le_norm _).trans hn, (abs_im_le_norm _).trans hn, fun h => absurd rfl h, fun _ => ?_⟩
    rw [AzComplexBigExpFloat.wrightOmega_real, ofReal_re, Real.cos_zero]
    have : 0 < DLMF.wrightOmegaReal A := (DLMF.dlmf_4_13_1_nonneg (Real.exp_pos A).le).2.lt_of_ne fun h => by
      have h3 := Azurite.WrightOmega.wrightOmegaReal_mul_exp A
      rw [show DLMF.wrightOmegaReal A = 0 from h.symm, zero_mul] at h3
      exact (Real.exp_pos A).ne h3
    exact ⟨this.ne', fun _ => one_pos, fun _ => this⟩
  · rw [abs_of_pos hb0] at hb
    obtain ⟨k1, k2, k3⟩ := key hb0 hb
    exact ⟨(abs_re_le_norm _).trans k1, (abs_im_le_norm _).trans k1, fun _ => ⟨k2.ne', fun _ => hb0, fun _ => k2⟩, k3⟩

namespace AzComplexFloat

open AzBigExpFloat AzComplexBigExpFloat

/-- A number far below the smallest positive one is fitted to a value that depends on its sign only. -/
theorem omegaTiny_eq {v : ℝ} (hv0 : v ≠ 0) (hv : |v| ≤ AzFloat.tinyBound) (p : ℕ) [NeZero p] (mode : RoundingMode) (zs : Bool) :
    AzFloat.fitRange (roundVal p mode (some (v : EReal))) p mode zs = omegaTiny (decide (0 < v)) p mode := by
  have hT : 0 < AzFloat.tinyBound := zpow_pos (by norm_num) _
  have hc : (powerOf2 (AzInt.ofInt (-1073741826))).toVal = some ((AzFloat.tinyBound : ℝ) : EReal) := by
    rw [toVal_powerOf2, AzInt.toInt_ofInt]; rfl
  rw [AzFloat.fitRange_roundVal_sign p mode hv0 zs, AzFloat.fitRange_of_under p mode hv0 hv]
  unfold omegaTiny
  dsimp only
  by_cases h : 0 < v
  · rw [decide_eq_true h, ite_eq_left rfl, setPrecRound_eq_roundVal hc, AzFloat.fitRange_of_under p mode hT.ne' (by rw [abs_of_pos hT]),
      decide_eq_true hT]
  · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true, setPrecRound_eq_roundVal (toVal_neg_of_coe hc),
      AzFloat.fitRange_of_under p mode (neg_ne_zero.mpr hT.ne') (by rw [abs_neg, abs_of_pos hT]),
      decide_eq_false (by linarith : ¬0 < -AzFloat.tinyBound)]

/-- What `omegaIsTiny` shows, for a rounding `c` of `cos B` and a float `b` with `|B| ≤ |b|`. -/
theorem omegaIsTiny_spec {low : Bool} {b : AzBigExpFloat} {c : Unit → AzBigExpFloat} {A B : ℝ} (hlow : low = true → A < -2 ^ 41)
    (hB : b.isFinite = true → |B| ≤ |fval b|) (hc : c () = (roundVal 2 .Nearest (some ((Real.cos B : ℝ) : EReal))).1)
    (h : omegaIsTiny low b c = true) :
    ((DLMF.wrightOmega ⟨A, B⟩).re ≠ 0 ∧ |(DLMF.wrightOmega ⟨A, B⟩).re| ≤ AzFloat.tinyBound ∧
      (c ()).isPositive = decide (0 < (DLMF.wrightOmega ⟨A, B⟩).re)) ∧
    (B ≠ 0 → (DLMF.wrightOmega ⟨A, B⟩).im ≠ 0 ∧ |(DLMF.wrightOmega ⟨A, B⟩).im| ≤ AzFloat.tinyBound ∧
      (0 < (DLMF.wrightOmega ⟨A, B⟩).im ↔ 0 < B)) := by
  unfold omegaIsTiny at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hA := hlow h1
  split_ifs at h2 with hb
  have hBπ : |B| < π := (hB hb).trans_lt ((belowPi_iff hb).mp h2)
  obtain ⟨v, hv, e⟩ := roundVal_nearest_abs 2 (Real.cos B)
  rw [← hc] at hv
  have hav := toVal_abs_of_isFinite (isFinite_of_toVal_coe hv)
  rw [fval_of_toVal_coe hv] at hav
  have h4 := (lt_eq_true_iff (toVal_powerOf2 _) hav).mp h3
  rw [AzInt.toInt_ofInt] at h4
  have e' : |v| ≤ 3 / 2 * |Real.cos B| := by
    have h5 := abs_sub_abs_le_abs_sub v (Real.cos B)
    have h6 : 2 * |Real.cos B| * (1 / 2 : ℝ) ^ 2 = |Real.cos B| / 2 := by ring
    linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 1099511627777 := ⟨_, rfl⟩
  have hn1 : (2 : ℝ) ^ (-(n : ℤ)) = (2 : ℝ) ^ (-1099511627776 : ℤ) / 2 := by
    rw [hn, show -((1099511627777 : ℕ) : ℤ) = -1099511627776 - 1 by norm_num, zpow_sub₀ two_ne_zero, zpow_one]
  have hP : (0 : ℝ) < (2 : ℝ) ^ (-1099511627776 : ℤ) := zpow_pos two_pos _
  have hcos : (2 : ℝ) ^ (-(n : ℤ)) < |Real.cos B| := by rw [hn1]; linarith
  have hT : (2 : ℝ) ^ (-(n : ℤ)) ≤ AzFloat.tinyBound := zpow_le_zpow_right₀ (by norm_num) (by rw [hn]; norm_num)
  obtain ⟨t1, t2, t3, t4⟩ := omega_tiny (A := A) (b := B) (n := n) (by rw [hn]; push_cast; norm_num at hA ⊢; linarith) hBπ
  obtain ⟨g1, g2⟩ := t4 hcos
  refine ⟨⟨g1, t1.trans hT, ?_⟩, fun h0 => ⟨(t3 h0).1, t2.trans hT, (t3 h0).2⟩⟩
  -- the rounded cosine has the sign of the cosine
  have hs := toVal_sign_of_isPositive hv
  have hr2 : |v - Real.cos B| ≤ |Real.cos B| / 2 := by
    have h6 : 2 * |Real.cos B| * (1 / 2 : ℝ) ^ 2 = |Real.cos B| / 2 := by ring
    linarith
  obtain ⟨d1, d2⟩ := abs_le.mp hr2
  have hc0 : Real.cos B ≠ 0 := fun h => by rw [h, abs_zero] at hcos; linarith [zpow_pos (two_pos : (0 : ℝ) < 2) (-(n : ℤ))]
  rcases lt_or_gt_of_ne hc0 with g | g
  · rw [abs_of_neg g] at d1 d2
    rw [decide_eq_false (fun h => absurd (g2.mp h) (not_lt.mpr g.le))]
    by_contra hc
    linarith [hs.1 (by simpa using hc)]
  · rw [abs_of_pos g] at d1 d2
    rw [decide_eq_true (g2.mpr g)]
    by_contra hc
    linarith [hs.2 (by simpa using hc)]

variable (pRe pIm : ℕ) [NeZero pRe] [NeZero pIm] (mRe mIm : RoundingMode)

theorem signBit_of_normal {x : AzFloat} (hx : x.big.isNormal = true) : x.signBit = decide (0 < fval x.big) := by
  unfold AzFloat.signBit AzFloat.signBit?
  cases hb : x.big with
  | finite s e q m hv =>
    rw [fval_of_toVal_coe (toVal_finite s e q m hv)]
    exact AzFloat.sign_of_finiteVal hv
  | nan => rw [hb] at hx; exact absurd hx Bool.false_ne_true
  | infinity s => rw [hb] at hx; exact absurd hx Bool.false_ne_true
  | zero => rw [hb] at hx; exact absurd hx Bool.false_ne_true

theorem cosTwo_eq {b : AzBigExpFloat} (hb : b.isFinite = true) :
    cosTwo b = (roundVal 2 .Nearest (some ((Real.cos (fval b) : ℝ) : EReal))).1 := by
  unfold cosTwo
  rw [cosPrecRound_eq_liftVal, liftVal, toVal_of_isFinite hb, Option.bind_some, Spec.cos_coe]

theorem lt_neg_expClamp {a : AzBigExpFloat} (ha : a.isFinite = true) (h : lt a (-expClamp) = true) : fval a < -2 ^ 41 := by
  have h1 : (-expClamp).toVal = some ((-(2 : ℝ) ^ (41 : ℤ) : ℝ) : EReal) := by
    refine toVal_neg_of_coe ?_
    unfold expClamp
    rw [toVal_powerOf2, AzInt.toInt_ofInt]
  have := (lt_eq_true_iff (toVal_of_isFinite ha) h1).mp h
  exact_mod_cast this

/-- **`ω(z)`** is the fitted correct rounding of `CSpec.wrightOmega`, for all `z`. -/
theorem wrightOmegaPrecRound_eq (z : AzComplexFloat) : wrightOmegaPrecRound z pRe pIm mRe mIm
    = fitC (liftC CSpec.wrightOmega z.toBig pRe pIm mRe mIm) pRe pIm mRe mIm (omegaReSign z) z.im.signBit := by
  unfold wrightOmegaPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]
  by_cases h : (z.re.big.isFinite && omegaIsTiny (lt z.re.big (-expClamp)) z.im.big fun _ => cosTwo z.im.big) = true
  · rw [ite_eq_left h]
    rw [Bool.and_eq_true] at h
    have hbf : z.im.big.isFinite = true := by
      have h1 := h.2
      unfold omegaIsTiny at h1
      rw [Bool.and_eq_true, Bool.and_eq_true] at h1
      by_contra hc
      have := h1.1.2
      rw [dite_eq_right hc] at this
      exact Bool.false_ne_true this
    have hz : z.toBig.isFinite = true := (isFinite_iff _).mpr ⟨h.1, hbf⟩
    obtain ⟨⟨r1, r2, r3⟩, hI⟩ := omegaIsTiny_spec (A := fval z.re.big) (B := fval z.im.big) (fun hl => lt_neg_expClamp h.1 hl)
      (fun _ => le_rfl) (cosTwo_eq hbf) h.2
    rw [liftC_finite (g := DLMF.wrightOmega) hz (wrightOmega_ofComplex _), roundC_eq, r3,
      ← omegaTiny_eq r1 r2 pRe mRe (omegaReSign z)]
    by_cases h0 : z.im.isZero = true
    · have hb0 : fval z.im.big = 0 := by rw [fval_isZero h0]; rfl
      have hi : (DLMF.wrightOmega (toComplex z.toBig)).im = 0 := by
        have : toComplex z.toBig = ⟨fval z.re.big, 0⟩ := Complex.ext rfl hb0
        rw [this, wrightOmega_real, Complex.ofReal_im]
      rw [ite_eq_left h0, hi, EReal.coe_zero, roundVal_zero]
      rfl
    · have hbn : z.im.big.isNormal = true := (isNormal_iff_isFinite_ne_zero _).mpr ⟨hbf, fun hc => h0 (by
        show z.im.big.isZero = true; rw [hc]; rfl)⟩
      obtain ⟨i1, i2, i3⟩ := hI (fval_normal_ne_zero hbn)
      rw [ite_eq_right h0, signBit_of_normal hbn, ← decide_eq_decide.mpr i3, ← omegaTiny_eq i1 i2 pIm mIm
        (decide (0 < (DLMF.wrightOmega ⟨fval z.re.big, fval z.im.big⟩).im))]
      rfl
  · rw [ite_eq_right h]
    have h1 := wrightOmegaPart_eq false z.toBig pRe mRe
    have h2 := wrightOmegaPart_eq true z.toBig pIm mIm
    rw [ite_eq_right Bool.false_ne_true] at h1
    rw [ite_eq_left rfl] at h2
    rw [show wrightOmegaPart false z.re.big z.im.big pRe mRe = _ from h1, show wrightOmegaPart true z.re.big z.im.big pIm mIm = _ from h2]
    rfl

/-- **`ω(z)` is correctly rounded** for every finite `z`. -/
theorem wrightOmegaPrecRound_eq_roundC {z : AzComplexFloat} (hz : z.toBig.isFinite = true) :
    wrightOmegaPrecRound z pRe pIm mRe mIm = fitC (roundC pRe pIm mRe mIm (DLMF.wrightOmega (toComplex z.toBig))) pRe pIm mRe mIm
      (omegaReSign z) z.im.signBit := by
  rw [wrightOmegaPrecRound_eq, liftC_finite (g := DLMF.wrightOmega) hz (wrightOmega_ofComplex _)]

theorem omegaRat_tiny {w : AzGaussianRat} (h : omegaIsTiny (decide (w.re < -expClampRat)) (ofAzRatRound w.im.abs 64 .Ceiling).1
    (fun _ => (cosRatPrecRound w.im 2 .Nearest).1) = true) :
    ((DLMF.wrightOmega w.toComplex).re ≠ 0 ∧ |(DLMF.wrightOmega w.toComplex).re| ≤ AzFloat.tinyBound ∧
      (cosRatPrecRound w.im 2 .Nearest).1.isPositive = decide (0 < (DLMF.wrightOmega w.toComplex).re)) ∧
    (((AzRat.toRat w.im : ℚ) : ℝ) ≠ 0 → (DLMF.wrightOmega w.toComplex).im ≠ 0 ∧
      |(DLMF.wrightOmega w.toComplex).im| ≤ AzFloat.tinyBound ∧
      (0 < (DLMF.wrightOmega w.toComplex).im ↔ 0 < ((AzRat.toRat w.im : ℚ) : ℝ))) :=
  omegaIsTiny_spec (A := ((AzRat.toRat w.re : ℚ) : ℝ)) (B := ((AzRat.toRat w.im : ℚ) : ℝ)) (c := fun _ => (cosRatPrecRound w.im 2 .Nearest).1)
    (low := decide (w.re < -expClampRat)) (b := (ofAzRatRound w.im.abs 64 .Ceiling).1)
    (fun hl => by
      have h1 := (AzRat.lt_iff_toRat_lt _ _).mp (of_decide_eq_true hl)
      have h2 : AzRat.toRat (-expClampRat) = -2 ^ 41 := by
        rw [AzRat.toRat_neg]; unfold expClampRat; rw [AzRat.toRat_toAzRat_int, AzInt.toInt_ofInt]; norm_num
      rw [h2] at h1
      exact_mod_cast h1)
    (fun hb => by
      obtain ⟨v, hv, h1, -⟩ := roundVal_ceiling_abs 64 (((AzRat.toRat w.im.abs : ℚ)) : ℝ)
      have h2 : (ofAzRatRound w.im.abs 64 .Ceiling).1.toVal = some (v : EReal) := by rw [ofAzRatRound_eq_roundVal]; exact hv
      rw [fval_of_toVal_coe h2]
      have h3 : ((AzRat.toRat w.im.abs : ℚ) : ℝ) = |((AzRat.toRat w.im : ℚ) : ℝ)| := by rw [AzRat.toRat_abs, Rat.cast_abs]
      rw [h3] at h1
      exact h1.trans (le_abs_self v))
    (by rw [cosRatPrecRound_eq, Spec.cos_coe]) h

/-- **`ω(w)`** is the fitted correct rounding, for every Gaussian rational `w`. -/
theorem wrightOmegaGaussianRatPrecRound_eq (w : AzGaussianRat) : wrightOmegaGaussianRatPrecRound w pRe pIm mRe mIm
    = fitC (roundC pRe pIm mRe mIm (DLMF.wrightOmega w.toComplex)) pRe pIm mRe mIm true true := by
  unfold wrightOmegaGaussianRatPrecRound
  rw [dite_eq_right (not_or.mpr ⟨NeZero.ne pRe, NeZero.ne pIm⟩)]
  dsimp only
  split_ifs with h h0
  · obtain ⟨⟨r1, r2, r3⟩, -⟩ := omegaRat_tiny h
    have hi : (DLMF.wrightOmega w.toComplex).im = 0 := by
      have : w.toComplex.im = 0 := toComplex_im_of_num_eq_zero w h0
      rw [show w.toComplex = ⟨w.toComplex.re, 0⟩ from Complex.ext rfl this, wrightOmega_real, Complex.ofReal_im]
    rw [roundC_eq, hi, EReal.coe_zero, roundVal_zero, r3, ← omegaTiny_eq r1 r2 pRe mRe true]
    rfl
  · obtain ⟨⟨r1, r2, r3⟩, hI⟩ := omegaRat_tiny h
    have hr0 := toRat_ne_zero h0
    obtain ⟨i1, i2, i3⟩ := hI (by exact_mod_cast hr0)
    have hs : w.im.sign = decide (0 < (DLMF.wrightOmega w.toComplex).im) := by
      rw [decide_eq_decide.mpr i3]
      have := toRat_sign_iff w.im h0
      by_cases hc : w.im.sign = true
      · rw [hc, decide_eq_true (this.mp hc)]
      · rw [decide_eq_false (fun h' => hc (this.mpr h'))]; simpa using hc
    rw [roundC_eq, r3, hs, ← omegaTiny_eq r1 r2 pRe mRe true, ← omegaTiny_eq i1 i2 pIm mIm true]
    rfl
  · rw [AzComplexBigExpFloat.wrightOmegaGaussianRatPrecRound_eq_roundC]

end AzComplexFloat

end Azurite
