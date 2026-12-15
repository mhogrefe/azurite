/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12WHp

@[expose] public section

/-!
# DLMF §8.12: limits of `Q(a, a e^w)` on the Riemann surface

`Γ(a, e^W)` (`incGammaUpperW a W`) has `W`-derivative `−e^{−e^W} e^{aW}`, of modulus
`exp(−e^{ℜW} cos ℑW + ℜa ℜW − ℑa ℑW)` (`norm_fW`). Moving vertically from a line on which the
limit is known:

* `tendsto_incGammaUpperW_right`: `Γ(a, e^{W + t}) → 0` as `t → +∞` for `|ℑW| < π/2`;
* `tendsto_etaQU_right`, `tendsto_etaQU_right_two_pi`: `Q → 0` on a horizontal line with
  `|ph a + ℑw| < π/2`, and `Q → 1 − e^{2πia}` on the line `2πi` higher (8.2.9);
* `tendsto_etaQU_left`: `Q → 1` as `ℜw → −∞` for `ℜa > 0`;
* `tendsto_etaQU_up`: `Q → 1` as `ℑw → +∞` for `ℑa > 0` (the connection formula 8.2.9 across
  the sheets, with `|e^{2πia}| < 1`).
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace Azurite.DLMF

/-! ### The derivative of `Γ(a, e^W)` -/

theorem norm_fW (a v : ℂ) : ‖cexp (-cexp v) * cexp (a * v)‖ =
    Real.exp (-(Real.exp v.re * Real.cos v.im) + (a.re * v.re - a.im * v.im)) := by
  rw [norm_mul, Complex.norm_exp, Complex.norm_exp, neg_re, Complex.exp_re, mul_re,
    ← Real.exp_add]

/-- The variation of `Γ(a, e^W)` along a vertical segment. -/
theorem norm_incGammaUpperW_vert_le (a : ℂ) {U Y₁ Y₂ M : ℝ} (h12 : Y₁ ≤ Y₂)
    (hM : ∀ y ∈ Icc Y₁ Y₂,
      Real.exp (-(Real.exp U * Real.cos y) + (a.re * U - a.im * y)) ≤ M) :
    ‖incGammaUpperW a ((U : ℂ) + (Y₂ : ℂ) * I) - incGammaUpperW a ((U : ℂ) + (Y₁ : ℂ) * I)‖ ≤
      M * (Y₂ - Y₁) := by
  set f : ℝ → ℂ := fun y => incGammaUpperW a ((U : ℂ) + (y : ℂ) * I) with hf
  have hd : ∀ y : ℝ, HasDerivAt f
      (I • -(cexp (-cexp ((U : ℂ) + (y : ℂ) * I)) * cexp (a * ((U : ℂ) + (y : ℂ) * I)))) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => (U : ℂ) + (y : ℂ) * I) I y := by
      have := (((hasDerivAt_id' y).ofReal_comp).mul_const I).const_add (U : ℂ)
      simpa using this
    exact (hasDerivAt_incGammaUpperW a _).scomp y h1
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := f) (a := Y₁) (b := Y₂) (C := M)
    (fun y _ => (hd y).hasDerivWithinAt) (fun y hy => by
      rw [norm_smul, Complex.norm_I, one_mul, norm_neg, norm_fW]
      simpa using hM y (Ico_subset_Icc_self hy)) Y₂ (right_mem_Icc.mpr h12)
  exact this

/-! ### Exponents tending to `−∞` -/

theorem tendsto_exp_neg_mul_exp_add {c : ℝ} (hc : 0 < c) (r k : ℝ) :
    Tendsto (fun U : ℝ => Real.exp (-(c * Real.exp U) + r * U + k)) atTop (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp (tendsto_atBot_mono' atTop ?_ tendsto_neg_atTop_atBot)
  filter_upwards [eventually_ge_atTop (max 1 (2 * (|r| + 1 + |k|) / c))] with U hU
  have hU1 : 1 ≤ U := le_trans (le_max_left _ _) hU
  have hU2 : 2 * (|r| + 1 + |k|) / c ≤ U := le_trans (le_max_right _ _) hU
  rw [div_le_iff₀ hc] at hU2
  have hq := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ U)
  have hr := le_abs_self r
  have hk := le_abs_self k
  have h1 : c * (U ^ 2 / 2) ≤ c * Real.exp U := by
    apply mul_le_mul_of_nonneg_left _ hc.le; linarith
  have h2 : (|r| + 1 + |k|) * U ≤ c * (U ^ 2 / 2) := by nlinarith
  have h3 : r * U ≤ |r| * U := by nlinarith
  have h4 : k ≤ |k| * U := by nlinarith [abs_nonneg k]
  nlinarith

theorem tendsto_exp_exp_add_mul {r : ℝ} (hr : 0 < r) (k : ℝ) :
    Tendsto (fun U : ℝ => Real.exp (Real.exp U + r * U + k)) atBot (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp (tendsto_atBot_mono' atBot ?_
    (tendsto_atBot_add_const_right atBot (1 + k) (tendsto_id.const_mul_atBot hr)))
  filter_upwards [eventually_le_atBot 0] with U hU
  have : Real.exp U ≤ 1 := Real.exp_le_one_iff.mpr hU
  simp only [id]
  linarith

/-! ### To the right -/

/-- `Γ(a, e^{W + t}) → 0` as `t → +∞` when `|ℑW| < π/2`. -/
theorem tendsto_incGammaUpperW_right (a : ℂ) {W : ℂ} (hW : |W.im| < π / 2) :
    Tendsto (fun t : ℝ => incGammaUpperW a (W + t)) atTop (𝓝 0) := by
  set Y := W.im with hY
  have hcosY : 0 < Real.cos Y := Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hW).1],
    (abs_lt.mp hW).2⟩
  have hbase : Tendsto (fun t : ℝ => incGammaUpperW a ((W.re + t : ℝ) : ℂ)) atTop (𝓝 0) :=
    (tendsto_eiP_atTop (1 - a)).comp (tendsto_atTop_add_const_left atTop W.re tendsto_id)
  have hM : Tendsto (fun t : ℝ => Real.exp (-(Real.cos Y * Real.exp (W.re + t)) +
      a.re * (W.re + t) + |a.im| * |Y|) * |Y|) atTop (𝓝 0) := by
    have := ((tendsto_exp_neg_mul_exp_add hcosY a.re (|a.im| * |Y|)).comp
      (tendsto_atTop_add_const_left atTop W.re tendsto_id)).mul_const |Y|
    simpa using this
  have hdiff : Tendsto (fun t : ℝ => incGammaUpperW a (W + t) -
      incGammaUpperW a ((W.re + t : ℝ) : ℂ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun t => ?_) hM
    have hWt : W + (t : ℂ) = ((W.re + t : ℝ) : ℂ) + (Y : ℂ) * I := by
      apply Complex.ext <;> simp [hY]
    have h0 : ((W.re + t : ℝ) : ℂ) = ((W.re + t : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I := by simp
    have hbound : ∀ y : ℝ, |y| ≤ |Y| →
        Real.exp (-(Real.exp (W.re + t) * Real.cos y) + (a.re * (W.re + t) - a.im * y)) ≤
          Real.exp (-(Real.cos Y * Real.exp (W.re + t)) + a.re * (W.re + t) + |a.im| * |Y|) := by
      intro y hy
      refine Real.exp_le_exp.mpr ?_
      have hc : Real.cos Y ≤ Real.cos y := by
        rw [← Real.cos_abs Y, ← Real.cos_abs y]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg y) (by linarith [Real.pi_pos]) hy
      have h1 : -(a.im * y) ≤ |a.im| * |Y| := by
        calc -(a.im * y) ≤ |a.im * y| := neg_le_abs _
          _ = |a.im| * |y| := abs_mul _ _
          _ ≤ |a.im| * |Y| := by gcongr
      nlinarith [Real.exp_pos (W.re + t)]
    rw [hWt]
    rcases le_total 0 Y with hY0 | hY0
    · nth_rewrite 2 [h0]
      have := norm_incGammaUpperW_vert_le a (U := W.re + t) hY0 (fun y hy =>
        hbound y (by rw [abs_of_nonneg hy.1, abs_of_nonneg hY0]; exact hy.2))
      refine this.trans (le_of_eq ?_)
      rw [sub_zero, abs_of_nonneg hY0]
    · nth_rewrite 2 [h0]
      have := norm_incGammaUpperW_vert_le a (U := W.re + t) hY0 (fun y hy =>
        hbound y (by rw [abs_of_nonpos hy.2, abs_of_nonpos hY0]; linarith [hy.1]))
      rw [norm_sub_rev]
      refine this.trans (le_of_eq ?_)
      rw [zero_sub, abs_of_nonpos hY0]
  have := hdiff.add hbase
  simpa using this

/-- `Q(a, a e^{w + t}) → 0` as `t → +∞` when `|ph a + ℑw| < π/2`. -/
theorem tendsto_etaQU_right (a : ℂ) {w : ℂ} (hw : |arg a + w.im| < π / 2) :
    Tendsto (fun t : ℝ => etaQU a (w + t)) atTop (𝓝 0) := by
  have h := (tendsto_incGammaUpperW_right a (W := Complex.log a + w)
    (by simpa [log_im] using hw)).div_const (Gamma a)
  rw [zero_div] at h
  refine h.congr fun t => ?_
  rw [etaQU, add_assoc]

/-- `Q → 1 − e^{2πia}` on the horizontal line with `ph a + ℑw ∈ 2π + (−π/2, π/2)`. -/
theorem tendsto_etaQU_right_two_pi (a : ℂ) {w : ℂ}
    (hw : |arg a + w.im - 2 * π| < π / 2) :
    Tendsto (fun t : ℝ => etaQU a (w + t)) atTop (𝓝 (1 - cexp (2 * π * I * a))) := by
  have h0 := tendsto_etaQU_right a (w := w - 2 * π * I) (by
    have : (w - 2 * π * I).im = w.im - 2 * π := by simp
    rw [this]; rwa [show arg a + (w.im - 2 * π) = arg a + w.im - 2 * π by ring])
  have h1 : Tendsto (fun t : ℝ => 1 - cexp (2 * π * I * a) * (1 - etaQU a (w - 2 * π * I + t)))
      atTop (𝓝 (1 - cexp (2 * π * I * a) * (1 - 0))) :=
    ((h0.const_sub 1).const_mul _).const_sub 1
  rw [sub_zero, mul_one] at h1
  refine h1.congr fun t => ?_
  have hc := one_sub_incGammaUpperW_add_two_pi_I a (Complex.log a + (w - 2 * π * I + t))
  rw [show Complex.log a + (w - 2 * π * I + t) + 2 * π * I = Complex.log a + (w + t) by ring]
    at hc
  rw [etaQU, etaQU, div_eq_mul_inv, div_eq_mul_inv]
  linear_combination hc

/-! ### To the left -/

theorem etaQU_ofReal {a : ℂ} (ha : 0 < a.re) (x : ℝ) :
    etaQU a x = incGammaQ a (a * (Real.exp x : ℝ)) := by
  have ha0 : a ≠ 0 := fun h => by rw [h] at ha; simp at ha
  have hz : a * ((Real.exp x : ℝ) : ℂ) ∈ slitPlane := by
    left; rw [re_mul_ofReal]; exact mul_pos ha (Real.exp_pos x)
  rw [etaQU, incGammaQ, ← incGammaUpperW_log a hz, mul_comm a,
    Complex.log_ofReal_mul (Real.exp_pos x) ha0, Real.log_exp, add_comm]

/-- `Q(a, a e^{w − t}) → 1` as `t → +∞` for `ℜa > 0`. -/
theorem tendsto_etaQU_left {a : ℂ} (ha : 0 < a.re) (w : ℂ) :
    Tendsto (fun t : ℝ => etaQU a (w - t)) atTop (𝓝 1) := by
  have hbase : Tendsto (fun t : ℝ => etaQU a ((w.re - t : ℝ) : ℂ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ => Real.exp (w.re - t)) atTop (𝓝[>] 0) :=
      Real.tendsto_exp_atBot_nhdsGT.comp (tendsto_atBot_add_const_left atTop w.re
        tendsto_neg_atTop_atBot)
    have := (tendsto_incGammaQ_ray_zero ha).comp h1
    refine this.congr fun t => ?_
    rw [etaQU_ofReal ha]; rfl
  set L := Complex.log a with hL
  set Y₀ := arg a with hY₀
  set Ym := |Y₀| + |w.im| with hYm
  have hM : Tendsto (fun t : ℝ => Real.exp (Real.exp (L.re + (w.re - t)) +
      a.re * (L.re + (w.re - t)) + |a.im| * Ym) * |w.im| / ‖Gamma a‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => L.re + (w.re - t)) atTop atBot :=
      tendsto_atBot_add_const_left atTop L.re
        (tendsto_atBot_add_const_left atTop w.re tendsto_neg_atTop_atBot)
    have := (((tendsto_exp_exp_add_mul ha (|a.im| * Ym)).comp h1).mul_const |w.im|).div_const
      ‖Gamma a‖
    simpa using this
  have hdiff : Tendsto (fun t : ℝ => etaQU a (w - t) - etaQU a ((w.re - t : ℝ) : ℂ)) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm (fun t => ?_) hM
    set U := L.re + (w.re - t) with hU
    have e1 : L + (w - (t : ℂ)) = (U : ℂ) + ((Y₀ + w.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [hU, hL, hY₀, log_im]
    have e2 : L + ((w.re - t : ℝ) : ℂ) = (U : ℂ) + ((Y₀ : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [hU, hL, hY₀, log_im]
    rw [etaQU, etaQU, ← sub_div, norm_div, ← hL, e1, e2]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    have hbound : ∀ y : ℝ, |y| ≤ Ym →
        Real.exp (-(Real.exp U * Real.cos y) + (a.re * U - a.im * y)) ≤
          Real.exp (Real.exp U + a.re * U + |a.im| * Ym) := by
      intro y hy
      refine Real.exp_le_exp.mpr ?_
      have hc : -1 ≤ Real.cos y := Real.neg_one_le_cos y
      have h1 : -(a.im * y) ≤ |a.im| * Ym := by
        calc -(a.im * y) ≤ |a.im * y| := neg_le_abs _
          _ = |a.im| * |y| := abs_mul _ _
          _ ≤ |a.im| * Ym := by gcongr
      nlinarith [Real.exp_pos U]
    have hYm0 : |Y₀| ≤ Ym := by rw [hYm]; linarith [abs_nonneg w.im]
    rcases le_total 0 w.im with hv | hv
    · have := norm_incGammaUpperW_vert_le a (U := U) (Y₁ := Y₀) (Y₂ := Y₀ + w.im) (by linarith)
        (fun y hy => hbound y (by
          have h1 := le_abs_self Y₀
          have h2 := neg_abs_le Y₀
          have h3 := abs_of_nonneg hv
          rw [abs_le]
          constructor <;> linarith [hy.1, hy.2]))
      refine this.trans (le_of_eq ?_)
      rw [add_sub_cancel_left, abs_of_nonneg hv]
    · have := norm_incGammaUpperW_vert_le a (U := U) (Y₁ := Y₀ + w.im) (Y₂ := Y₀) (by linarith)
        (fun y hy => hbound y (by
          have h1 := le_abs_self Y₀
          have h2 := neg_abs_le Y₀
          have h3 := abs_of_nonpos hv
          rw [abs_le]
          constructor <;> linarith [hy.1, hy.2]))
      rw [norm_sub_rev]
      refine this.trans (le_of_eq ?_)
      rw [show Y₀ - (Y₀ + w.im) = -w.im by ring, abs_of_nonpos hv]
  have := hdiff.add hbase
  simpa using this

/-! ### Upwards -/

/-- `Q(a, a e^{w + iτ}) → 1` as `τ → +∞` for `ℑa > 0`: by 8.2.9, a shift by `2πi` multiplies
`1 − Q` by `e^{2πia}`, of modulus `< 1`, while `Γ(a, e^W)` changes little. -/
theorem tendsto_etaQU_up {a : ℂ} (ha : 0 < a.im) (w : ℂ) :
    Tendsto (fun τ : ℝ => etaQU a (w + τ * I)) atTop (𝓝 1) := by
  set W₀ := Complex.log a + w with hW₀
  set U := W₀.re with hU
  set Y := W₀.im with hY
  set q := cexp (2 * π * I * a) with hq
  have hqn : ‖q‖ = Real.exp (-(2 * π * a.im)) := by
    rw [hq, Complex.norm_exp]; congr 1; simp
  have hq1 : Real.exp (-(2 * π * a.im)) < 1 := by
    have : -(2 * π * a.im) < 0 := by have := Real.pi_pos; nlinarith
    simpa using Real.exp_lt_exp.mpr this
  set d := 1 - Real.exp (-(2 * π * a.im)) with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  have hqd : d ≤ ‖q - 1‖ := by
    have := norm_sub_norm_le (1 : ℂ) q
    rw [norm_one, hqn, norm_sub_rev] at this
    exact this
  have key : ∀ τ : ℝ, ‖etaQU a (w + τ * I) - 1‖ ≤
      Real.exp (Real.exp U + a.re * U - a.im * Y + -a.im * τ) * (2 * π) / ‖Gamma a‖ / d := by
    intro τ
    have e1 : Complex.log a + (w + τ * I) = (U : ℂ) + ((Y + τ : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [hU, hY, hW₀]
      ring
    have e2 : Complex.log a + (w + τ * I) + 2 * π * I =
        (U : ℂ) + ((Y + τ + 2 * π : ℝ) : ℂ) * I := by
      rw [e1]; push_cast; ring
    have hc := one_sub_incGammaUpperW_add_two_pi_I a (Complex.log a + (w + τ * I))
    rw [← hq, e2, e1] at hc
    set g1 := incGammaUpperW a ((U : ℂ) + ((Y + τ : ℝ) : ℂ) * I) with hg1
    set g2 := incGammaUpperW a ((U : ℂ) + ((Y + τ + 2 * π : ℝ) : ℂ) * I) with hg2
    have hv := norm_incGammaUpperW_vert_le a (U := U) (Y₁ := Y + τ) (Y₂ := Y + τ + 2 * π)
      (M := Real.exp (Real.exp U + a.re * U - a.im * Y + -a.im * τ))
      (by linarith [Real.pi_pos]) (fun y hy => by
        refine Real.exp_le_exp.mpr ?_
        have hc : -1 ≤ Real.cos y := Real.neg_one_le_cos y
        nlinarith [Real.exp_pos U, hy.1])
    rw [← hg1, ← hg2, add_sub_cancel_left] at hv
    have hid : (q - 1) * (1 - g1 * (Gamma a)⁻¹) = (g1 - g2) * (Gamma a)⁻¹ := by
      linear_combination (-1 : ℂ) * hc
    have hn := congrArg norm hid
    rw [norm_mul, norm_mul, norm_inv] at hn
    have hD : etaQU a (w + τ * I) - 1 = -(1 - g1 * (Gamma a)⁻¹) := by
      rw [etaQU, e1, ← hg1, div_eq_mul_inv]; ring
    rw [hD, norm_neg]
    have h1 : d * ‖1 - g1 * (Gamma a)⁻¹‖ ≤ ‖g1 - g2‖ * ‖Gamma a‖⁻¹ := by
      rw [← hn]; exact mul_le_mul_of_nonneg_right hqd (norm_nonneg _)
    rw [le_div_iff₀ hd0, mul_comm, div_eq_mul_inv]
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (norm_nonneg _)))
    rw [norm_sub_rev]
    exact hv
  have hlim : Tendsto (fun τ : ℝ => Real.exp (Real.exp U + a.re * U - a.im * Y + -a.im * τ) *
      (2 * π) / ‖Gamma a‖ / d) atTop (𝓝 0) := by
    have h1 : Tendsto (fun τ : ℝ => Real.exp U + a.re * U - a.im * Y + -a.im * τ) atTop atBot :=
      tendsto_atBot_add_const_left atTop _
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos ha))
    have := (((Real.tendsto_exp_atBot.comp h1).mul_const (2 * π)).div_const ‖Gamma a‖).div_const d
    simpa using this
  have h0 : Tendsto (fun τ : ℝ => etaQU a (w + τ * I) - 1) atTop (𝓝 0) :=
    squeeze_zero_norm key hlim
  have := h0.add_const 1
  simpa using this

end Azurite.DLMF
