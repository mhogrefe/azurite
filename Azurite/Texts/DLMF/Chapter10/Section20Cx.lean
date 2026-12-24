/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20Zeta
public import Azurite.Texts.DLMF.Chapter1.Section10ContourIntegrals
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

/-!
# `ζ(z)` for complex `z`: the right half-plane (§10.20(ii))

`G(s) = ∫₀¹ t²/(1 − st²) dt` is analytic on `ℂ \ [1, ∞)` and takes values in the slit plane
(`ℑG` has the sign of `ℑs`; `G > 0` for real `s < 1`), so on `ℜz > 0`
`ζ(z) = (3/2)^{2/3}(1 − z²)G(1 − z²)^{2/3}` (principal power) is analytic (`zetaR`). On `(0, ∞)` it is
the real `ζ` of 10.20.2–10.20.3 (`zetaR_ofReal`): `G(s) = (artanh √s − √s)/s^{3/2}` for `0 < s < 1`,
`G(s) = (√−s − arctan √−s)/(−s)^{3/2}` for `s < 0`.
-/

open Filter Topology Set Complex
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### `G(s)` -/

/-- `ℂ \ [1, ∞)`, i.e. `1 − s ∈ slitPlane`. -/
def gDom : Set ℂ := {s | 1 - s ∈ slitPlane}

theorem isOpen_gDom : IsOpen gDom :=
  isOpen_slitPlane.preimage (continuous_const.sub continuous_id)

theorem one_sub_mul_sq_mem {s : ℂ} (hs : s ∈ gDom) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    1 - s * (t : ℂ) ^ 2 ∈ slitPlane := by
  have h0 : (0 : ℝ) ≤ t ^ 2 := by positivity
  have h1 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have := starConvex_one_slitPlane hs (sub_nonneg.2 h1) h0 (by ring)
  convert this using 1
  simp only [real_smul]; push_cast; ring

/-- `G(s) = ∫₀¹ t²/(1 − st²) dt`. -/
noncomputable def ucG (s : ℂ) : ℂ := ∫ t in (0 : ℝ)..1, (t : ℂ) ^ 2 / (1 - s * (t : ℂ) ^ 2)

theorem differentiableOn_ucG : DifferentiableOn ℂ ucG gDom := by
  have h := dlmf_1_10_18 (f := fun s (t : ℝ) => (t : ℂ) ^ 2 / (1 - s * (t : ℂ) ^ 2)) zero_le_one
    isOpen_gDom (fun t ht => by
      refine DifferentiableOn.div (differentiableOn_const _)
        ((differentiableOn_const _).sub (differentiableOn_id.mul (differentiableOn_const _)))
        fun s hs => slitPlane_ne_zero (one_sub_mul_sq_mem hs ht))
    (by
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_
      exact slitPlane_ne_zero (one_sub_mul_sq_mem hp.1 hp.2))
  exact h.1.differentiableOn

theorem continuousOn_integrand {s : ℂ} (hs : s ∈ gDom) :
    ContinuousOn (fun t : ℝ => (t : ℂ) ^ 2 / (1 - s * (t : ℂ) ^ 2)) (Icc 0 1) :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => slitPlane_ne_zero (one_sub_mul_sq_mem hs ht)

theorem intervalIntegrable_integrand {s : ℂ} (hs : s ∈ gDom) :
    IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ 2 / (1 - s * (t : ℂ) ^ 2)) MeasureTheory.volume 0 1 :=
  (continuousOn_integrand hs).intervalIntegrable_of_Icc zero_le_one

theorem ucG_im {s : ℂ} (hs : s ∈ gDom) :
    (ucG s).im = ∫ t in (0 : ℝ)..1, t ^ 4 * s.im / normSq (1 - s * (t : ℂ) ^ 2) := by
  have h := (Complex.imCLM.intervalIntegral_comp_comm (intervalIntegrable_integrand hs)).symm
  simp only [imCLM_apply] at h
  rw [ucG, h]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [div_im, ← ofReal_pow, ofReal_im, ofReal_re, Complex.sub_im, Complex.one_im,
    Complex.mul_im, Complex.sub_re, Complex.mul_re]
  ring

theorem ucG_re {s : ℂ} (hs : s ∈ gDom) :
    (ucG s).re = ∫ t in (0 : ℝ)..1, t ^ 2 * (1 - s.re * t ^ 2) / normSq (1 - s * (t : ℂ) ^ 2) := by
  have h := (Complex.reCLM.intervalIntegral_comp_comm (intervalIntegrable_integrand hs)).symm
  simp only [reCLM_apply] at h
  rw [ucG, h]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [div_re, ← ofReal_pow, ofReal_im, ofReal_re, Complex.sub_im, Complex.one_im,
    Complex.mul_im, Complex.sub_re, Complex.mul_re, Complex.one_re]
  ring

theorem normSq_pos_of_mem {s : ℂ} (hs : s ∈ gDom) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < normSq (1 - s * (t : ℂ) ^ 2) := normSq_pos.2 (slitPlane_ne_zero (one_sub_mul_sq_mem hs ht))

theorem continuousOn_normSq {s : ℂ} : ContinuousOn (fun t : ℝ => normSq (1 - s * (t : ℂ) ^ 2)) (Icc 0 1) :=
  (Complex.continuous_normSq.comp (by fun_prop)).continuousOn

/-- `ℑG` has the sign of `ℑs`. -/
theorem ucG_im_pos {s : ℂ} (hs : s ∈ gDom) (him : 0 < s.im) : 0 < (ucG s).im := by
  rw [ucG_im hs]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun t ht => ?_) zero_lt_one
  · exact (ContinuousOn.div (by fun_prop) continuousOn_normSq fun t ht =>
      (normSq_pos_of_mem hs ht).ne').intervalIntegrable_of_Icc zero_le_one
  · have := normSq_pos_of_mem hs (Ioo_subset_Icc_self ht)
    have : 0 < t := ht.1
    positivity

theorem ucG_re_pos_of_real {s : ℂ} (hs : s ∈ gDom) (him : s.im = 0) : 0 < (ucG s).re := by
  have hre : s.re < 1 := by
    have : 1 - s ∈ slitPlane := hs
    simp only [mem_slitPlane_iff, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, him] at this
    rcases this with h | h
    · linarith
    · simp at h
  rw [ucG_re hs]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun t ht => ?_) zero_lt_one
  · exact (ContinuousOn.div (by fun_prop) continuousOn_normSq fun t ht =>
      (normSq_pos_of_mem hs ht).ne').intervalIntegrable_of_Icc zero_le_one
  · have := normSq_pos_of_mem hs (Ioo_subset_Icc_self ht)
    have h0 : 0 < t := ht.1
    have h1 : t < 1 := ht.2
    have : 0 < 1 - s.re * t ^ 2 := by
      rcases le_or_gt s.re 0 with h | h
      · nlinarith [sq_nonneg t]
      · nlinarith [mul_lt_mul_of_pos_left (show t ^ 2 < 1 by nlinarith) h]
    positivity

/-- **`G(s)` lies in the slit plane** for `s ∉ [1, ∞)`. -/
theorem ucG_mem_slitPlane {s : ℂ} (hs : s ∈ gDom) : ucG s ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  rcases lt_trichotomy s.im 0 with h | h | h
  · right
    have hs' : conj s ∈ gDom := by
      have h1 : 1 - s ∈ slitPlane := hs
      show 1 - conj s ∈ slitPlane
      rw [mem_slitPlane_iff] at h1 ⊢
      simpa using h1
    have h1 := ucG_im_pos hs' (by simpa using h)
    have h2 : (ucG (conj s)).im = -(ucG s).im := by
      rw [ucG_im hs', ucG_im hs, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have e : 1 - conj s * (t : ℂ) ^ 2 = conj (1 - s * (t : ℂ) ^ 2) := by
        simp [map_sub, map_mul, conj_ofReal]
      rw [e, Complex.normSq_conj, conj_im]
      ring
    linarith
  · left; exact ucG_re_pos_of_real hs h
  · right; exact (ucG_im_pos hs h).ne'

/-! ### Real `s` -/

/-- `G(s)` for real `s < 1`. -/
noncomputable def ucGR (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, t ^ 2 / (1 - s * t ^ 2)

theorem ucG_ofReal (s : ℝ) : ucG s = ucGR s := by
  rw [ucG, ucGR, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun t _ => ?_
  push_cast; rfl

theorem ucGR_pos_of_lt (a : ℝ) (ha : 0 < a) : ucGR (-a ^ 2) = (a - Real.arctan a) / a ^ 3 := by
  have hF : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => t / a ^ 2 - Real.arctan (a * t) / a ^ 3)
      (t ^ 2 / (1 - (-a ^ 2) * t ^ 2)) t := by
    intro t _
    have h1 := (Real.hasDerivAt_arctan (a * t)).comp t ((hasDerivAt_id t).const_mul a)
    refine (((hasDerivAt_id t).div_const (a ^ 2)).sub (h1.div_const (a ^ 3))).congr_deriv ?_
    simp only [mul_one]
    have hX : (0 : ℝ) < 1 + a ^ 2 * t ^ 2 := by positivity
    rw [show 1 - -a ^ 2 * t ^ 2 = 1 + a ^ 2 * t ^ 2 by ring, mul_pow,
      eq_div_iff hX.ne']
    field_simp
    ring
  rw [ucGR, intervalIntegral.integral_eq_sub_of_hasDerivAt hF]
  · simp only [mul_one, mul_zero, Real.arctan_zero, zero_div, sub_zero]
    field_simp
  · refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t _ =>
      (by nlinarith [sq_nonneg (a * t)] : (0 : ℝ) < 1 - -a ^ 2 * t ^ 2).ne'

theorem ucGR_eq_unifG {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : ucGR s = unifG s := by
  set a := √s
  have ha : 0 < a := Real.sqrt_pos.2 hs0
  have ha2 : a ^ 2 = s := Real.sq_sqrt hs0.le
  have ha1 : a < 1 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt hs0.le hs1
  have hF : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun t => -t / s + (Real.log (1 + a * t) - Real.log (1 - a * t)) / (2 * a ^ 3))
      (t ^ 2 / (1 - s * t ^ 2)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have h1 : 0 < 1 + a * t := by nlinarith [ht.1]
    have h2 : 0 < 1 - a * t := by nlinarith [ht.2]
    have d1 := ((hasDerivAt_id t).const_mul a).const_add 1 |>.log h1.ne'
    have d2 := (((hasDerivAt_id t).const_mul a).const_sub 1).log h2.ne'
    refine (((hasDerivAt_id t).neg.div_const s).add ((d1.sub d2).div_const (2 * a ^ 3))).congr_deriv ?_
    have h3 : 0 < 1 - s * t ^ 2 := by rw [← ha2]; nlinarith
    have h4 : (1 - a ^ 2 * t ^ 2) ≠ 0 := by rw [ha2]; exact h3.ne'
    simp only [id, mul_one]
    rw [← ha2]
    field_simp
    ring
  rw [ucGR, intervalIntegral.integral_eq_sub_of_hasDerivAt hF]
  · have h := artanh_sub_eq ha.le ha1
    rw [ha2] at h
    simp only [mul_one, mul_zero, add_zero, sub_zero, Real.log_one, sub_self, zero_div, neg_zero]
    have : unifG s = ((Real.log (1 + a) - Real.log (1 - a)) / 2 - a) / a ^ 3 := by
      rw [h]; field_simp
    rw [this, ← ha2]
    field_simp
    ring
  · refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
    nlinarith

theorem ucGR_zero : ucGR 0 = 1 / 3 := by
  simp only [ucGR, zero_mul, sub_zero, div_one]
  rw [integral_pow]; norm_num

/-! ### `ζ` on the right half-plane -/

/-- `(3/2)^{2/3}`. -/
noncomputable def zc : ℝ := (3 / 2 : ℝ) ^ (2 / 3 : ℝ)

/-- **`ζ(z)` for `ℜz > 0`**: `(3/2)^{2/3}(1 − z²)G(1 − z²)^{2/3}`. -/
noncomputable def zetaRH (z : ℂ) : ℂ := (zc : ℂ) * (1 - z ^ 2) * ucG (1 - z ^ 2) ^ (2 / 3 : ℂ)

/-- The open right half-plane. -/
def ucRhp : Set ℂ := {z | 0 < z.re}

theorem isOpen_ucRhp : IsOpen ucRhp := isOpen_lt continuous_const Complex.continuous_re

theorem uc_sq_mem_slitPlane {z : ℂ} (hz : 0 < z.re) : z ^ 2 ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases h : z.im = 0
  · left; simp only [pow_two, Complex.mul_re, h, mul_zero, sub_zero]; nlinarith
  · right; simp only [pow_two, Complex.mul_im]
    intro h'; apply h; nlinarith [h']

theorem one_sub_sq_mem_gDom {z : ℂ} (hz : 0 < z.re) : 1 - z ^ 2 ∈ gDom := by
  show 1 - (1 - z ^ 2) ∈ slitPlane
  rw [sub_sub_cancel]; exact uc_sq_mem_slitPlane hz

theorem differentiableOn_zetaRH : DifferentiableOn ℂ zetaRH ucRhp := by
  intro z hz
  have hd := one_sub_sq_mem_gDom hz
  have h1 : DifferentiableAt ℂ (fun z : ℂ => 1 - z ^ 2) z := by fun_prop
  have hg : DifferentiableAt ℂ (fun z => ucG (1 - z ^ 2)) z :=
    DifferentiableAt.comp (g := ucG) z (differentiableOn_ucG.differentiableAt
      (isOpen_gDom.mem_nhds hd)) h1
  exact ((differentiableAt_const (zc : ℂ)).mul h1).mul
    (hg.cpow_const (ucG_mem_slitPlane hd)) |>.differentiableWithinAt

/-- **`ζ` on `(0, ∞)`**: the complex `ζ` restricts to the real `ζ` of 10.20.2–10.20.3. -/
theorem zeta_real_formula {x : ℝ} (hx : 0 < x) :
    zc * (1 - x ^ 2) * ucGR (1 - x ^ 2) ^ (2 / 3 : ℝ) = unifZeta x := by
  rcases lt_trichotomy x 1 with h | rfl | h
  · rw [unifZeta_eq_G hx (by nlinarith), ucGR_eq_unifG (by nlinarith) (by nlinarith), zc]
  · simp [unifZeta_one]
  · set a := √(x ^ 2 - 1)
    have ha : 0 < a := Real.sqrt_pos.2 (by nlinarith)
    have ha2 : a ^ 2 = x ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    have hs : 1 - x ^ 2 = -a ^ 2 := by rw [ha2]; ring
    have hat := Real.arctan_lt_self ha
    have h3 : (a ^ 3) ^ (2 / 3 : ℝ) = a ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num
    rw [unifZeta_of_gt h, unifPhiN, arccos_inv_eq_arctan h.le, hs, ucGR_pos_of_lt a ha, zc,
      Real.div_rpow (by linarith : 0 ≤ a - Real.arctan a) (by positivity : (0 : ℝ) ≤ a ^ 3), h3,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2) (by linarith)]
    have : (0 : ℝ) < a ^ 2 := by positivity
    field_simp
    rfl

/-- **`ζ` on `(0, ∞)`**: the complex `ζ` restricts to the real `ζ` of 10.20.2–10.20.3. -/
theorem zetaRH_ofReal {x : ℝ} (hx : 0 < x) : zetaRH x = unifZeta x := by
  have hd : (1 : ℂ) - (x : ℂ) ^ 2 = ((1 - x ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have hG : 0 < ucGR (1 - x ^ 2) := by
    have := ucG_re_pos_of_real (one_sub_sq_mem_gDom (z := x) (by simpa using hx))
      (by rw [hd]; exact ofReal_im _)
    rwa [hd, ucG_ofReal, ofReal_re] at this
  rw [zetaRH, hd, ucG_ofReal, show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; rfl,
    ← ofReal_cpow hG.le, ← zeta_real_formula hx]
  push_cast; ring

end Azurite.DLMF
