/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20Cx
public import Azurite.Texts.DLMF.Chapter9.HalfPlaneLog

@[expose] public section

/-!
# `ζ(z)` on the cut plane (§10.20(ii))

With `w = (1 − z²)^{1/2}` (principal) and `φ(z) = ln(1 + w) − ln z − w`, analytic off
`(−∞, 0] ∪ [1, ∞)`, `ζ³ = (9/4)φ²`. On `ℜz > 0` this agrees with `ζ_RH³` (identity theorem from
`(0, 1)`), which crosses `[1, ∞)` analytically; on `ℜz ≤ 0`, `φ ≠ 0` (`ℑφ ≤ arg(1 + w) − arg z`).
Hence `ζ³/(1 − z)³` is analytic and zero-free on the cut plane, and its holomorphic cube root
(through a logarithm on the simply connected slit plane) gives `ζ` (`zetaCut`), equal to `ζ_RH` on
`ℜz > 0` and to the real `ζ` on `(0, ∞)`.
-/

open Filter Topology Set Complex
open scoped Real

namespace Azurite.DLMF

/-! ### `w` and `φ` -/

/-- `w = (1 − z²)^{1/2}` (principal). -/
noncomputable def cw (z : ℂ) : ℂ := (1 - z ^ 2) ^ (1 / 2 : ℂ)

/-- `φ(z) = ln(1 + w) − ln z − w`, `(2/3)ζ^{3/2}` for `0 < z < 1`. -/
noncomputable def phiC (z : ℂ) : ℂ := log (1 + cw z) - log z - cw z

/-- Where `φ` is analytic: `z ∉ (−∞, 0]`, `z² ∉ [1, ∞)`. -/
def om0 : Set ℂ := {z | z ∈ slitPlane ∧ 1 - z ^ 2 ∈ slitPlane}

theorem isOpen_om0 : IsOpen om0 :=
  isOpen_slitPlane.inter (isOpen_slitPlane.preimage (by fun_prop))

theorem cpow_half_re_im {x : ℂ} (hx : x ≠ 0) :
    (x ^ (1 / 2 : ℂ)).re = Real.exp ((log x).re / 2) * Real.cos (arg x / 2) ∧
      (x ^ (1 / 2 : ℂ)).im = Real.exp ((log x).re / 2) * Real.sin (arg x / 2) := by
  rw [cpow_def_of_ne_zero hx, exp_re, exp_im]
  have h1 : (log x * (1 / 2)).re = (log x).re / 2 := by simp; ring
  have h2 : (log x * (1 / 2)).im = arg x / 2 := by simp [log_im]; ring
  rw [h1, h2]; exact ⟨rfl, rfl⟩

theorem cw_re_pos {z : ℂ} (hz : 1 - z ^ 2 ∈ slitPlane) : 0 < (cw z).re := by
  rw [cw, (cpow_half_re_im (slitPlane_ne_zero hz)).1]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
  · have := neg_pi_lt_arg (1 - z ^ 2); linarith
  · have := (mem_slitPlane_iff_arg.1 hz).1
    have := arg_le_pi (1 - z ^ 2)
    have hne : arg (1 - z ^ 2) ≠ π := (mem_slitPlane_iff_arg.1 hz).1
    have : arg (1 - z ^ 2) < π := lt_of_le_of_ne (arg_le_pi _) hne
    linarith

theorem one_add_cw_mem {z : ℂ} (hz : 1 - z ^ 2 ∈ slitPlane) : 1 + cw z ∈ slitPlane := by
  rw [mem_slitPlane_iff]; left
  have := cw_re_pos hz
  simp; linarith

theorem differentiableOn_cw : DifferentiableOn ℂ cw om0 := fun z hz => by
  have h : DifferentiableAt ℂ (fun z : ℂ => 1 - z ^ 2) z := by fun_prop
  exact (h.cpow_const hz.2).differentiableWithinAt

theorem differentiableOn_phiC : DifferentiableOn ℂ phiC om0 := fun z hz => by
  have hw := (differentiableOn_cw z hz).differentiableAt (isOpen_om0.mem_nhds hz)
  exact (((hw.const_add 1).clog (one_add_cw_mem hz.2)).sub
    (differentiableAt_id.clog hz.1)).sub hw |>.differentiableWithinAt

theorem phiC_ofReal {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : phiC x = unifPhiP x := by
  have hs : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hw : cw x = (√(1 - x ^ 2) : ℝ) := by
    rw [cw, show (1 : ℂ) - (x : ℂ) ^ 2 = ((1 - x ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow hs,
      Real.sqrt_eq_rpow]
  rw [phiC, hw, unifPhiP, Real.log_div (by positivity) hx0.ne',
    show (1 : ℂ) + (√(1 - x ^ 2) : ℝ) = ((1 + √(1 - x ^ 2) : ℝ) : ℂ) by push_cast; rfl,
    ← ofReal_log (by positivity), ← ofReal_log hx0.le]
  push_cast; ring

/-! ### `φ ≠ 0` off the right half-plane -/

theorem pi_div_two_le_abs_arg {z : ℂ} (hre : z.re ≤ 0) (hz : z ≠ 0) : π / 2 ≤ |arg z| := by
  by_contra h
  push Not at h
  have := (abs_arg_lt_pi_div_two_iff.1 h)
  rcases this with h' | h'
  · linarith
  · exact hz h'

theorem cw_im_nonneg {z : ℂ} (hz : 1 - z ^ 2 ∈ slitPlane) (him : 0 ≤ (1 - z ^ 2).im) :
    0 ≤ (cw z).im := by
  rw [cw, (cpow_half_re_im (slitPlane_ne_zero hz)).2]
  refine mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
  · have := arg_nonneg_iff.2 him; linarith
  · have := arg_le_pi (1 - z ^ 2); linarith [Real.pi_pos]

theorem cw_im_nonpos {z : ℂ} (hz : 1 - z ^ 2 ∈ slitPlane) (him : (1 - z ^ 2).im ≤ 0) :
    (cw z).im ≤ 0 := by
  rw [cw, (cpow_half_re_im (slitPlane_ne_zero hz)).2]
  refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (Real.sin_nonpos_of_nonpos_of_neg_pi_le ?_ ?_)
  · have : arg (1 - z ^ 2) ≤ 0 := by
      rcases him.lt_or_eq with h | h
      · exact (arg_neg_iff.2 h).le
      · have h0 := (mem_slitPlane_iff.1 hz)
        rcases h0 with h0 | h0
        · rw [arg_eq_zero_iff.2 ⟨h0.le, h⟩]
        · exact absurd h h0
    linarith
  · have := neg_pi_lt_arg (1 - z ^ 2); linarith [Real.pi_pos]

theorem one_sub_sq_mem_of_re_nonpos {z : ℂ} (hre : z.re ≤ 0) (him : z.im ≠ 0) :
    1 - z ^ 2 ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  rcases hre.lt_or_eq with h | h
  · right; simp only [pow_two, Complex.sub_im, Complex.one_im, Complex.mul_im]
    intro h'; apply him; nlinarith [h']
  · left; simp only [pow_two, Complex.sub_re, Complex.one_re, Complex.mul_re, h]; nlinarith [sq_nonneg z.im]

theorem mem_om0_of_re_nonpos {z : ℂ} (hre : z.re ≤ 0) (him : z.im ≠ 0) : z ∈ om0 :=
  ⟨by rw [mem_slitPlane_iff]; right; exact him, one_sub_sq_mem_of_re_nonpos hre him⟩

theorem phiC_im (z : ℂ) :
    (phiC z).im = arg (1 + cw z) - arg z - (cw z).im := by
  simp [phiC, log_im]

theorem abs_arg_one_add_cw {z : ℂ} (hz : z ∈ om0) : |arg (1 + cw z)| < π / 2 := by
  refine abs_arg_lt_pi_div_two_iff.2 (Or.inl ?_)
  have := cw_re_pos hz.2; simp; linarith

/-- **`ℑφ < 0`** for `ℜz ≤ 0 < ℑz`. -/
theorem phiC_im_neg {z : ℂ} (hre : z.re ≤ 0) (him : 0 < z.im) : (phiC z).im < 0 := by
  have hz := mem_om0_of_re_nonpos hre him.ne'
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz.1
  have h1 := abs_arg_one_add_cw hz
  have h2 := pi_div_two_le_abs_arg hre hz0
  have h3 : 0 ≤ arg z := arg_nonneg_iff.2 him.le
  have h4 : 0 ≤ (cw z).im := cw_im_nonneg hz.2 (by
    simp only [pow_two, Complex.sub_im, Complex.one_im, Complex.mul_im]; nlinarith)
  rw [phiC_im z, abs_of_nonneg h3] at *
  have := (abs_lt.1 h1).2
  linarith

/-- **`ℑφ > 0`** for `ℜz ≤ 0`, `ℑz < 0`. -/
theorem phiC_im_pos {z : ℂ} (hre : z.re ≤ 0) (him : z.im < 0) : 0 < (phiC z).im := by
  have hz := mem_om0_of_re_nonpos hre him.ne
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz.1
  have h1 := abs_arg_one_add_cw hz
  have h2 := pi_div_two_le_abs_arg hre hz0
  have h3 : arg z < 0 := arg_neg_iff.2 him
  have h4 : (cw z).im ≤ 0 := cw_im_nonpos hz.2 (by
    simp only [pow_two, Complex.sub_im, Complex.one_im, Complex.mul_im]; nlinarith)
  rw [phiC_im z, abs_of_neg h3] at *
  have := (abs_lt.1 h1).1
  linarith

/-! ### The overlap with the right half-plane -/

theorem one_sub_sq_mem_iff {z : ℂ} (hz : 0 < z.re) :
    1 - z ^ 2 ∈ slitPlane ↔ ¬(z.im = 0 ∧ 1 ≤ z.re) := by
  rw [mem_slitPlane_iff]
  simp only [pow_two, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.sub_im,
    Complex.one_im, Complex.mul_im]
  constructor
  · rintro (h | h) ⟨h1, h2⟩
    · rw [h1] at h; nlinarith
    · apply h; rw [h1]; ring
  · intro h
    by_cases h1 : z.im = 0
    · left; rw [h1]; have : z.re < 1 := by by_contra h'; exact h ⟨h1, not_lt.1 h'⟩
      nlinarith
    · right; intro h'; apply h1; nlinarith [h']

/-- The overlap `ℜz > 0`, `z ∉ [1, ∞)`. -/
def ovl : Set ℂ := ucRhp ∩ om0

theorem isOpen_ovl : IsOpen ovl := isOpen_ucRhp.inter isOpen_om0

theorem mem_ovl_iff {z : ℂ} : z ∈ ovl ↔ 0 < z.re ∧ ¬(z.im = 0 ∧ 1 ≤ z.re) := by
  constructor
  · rintro ⟨h1, -, h2⟩; exact ⟨h1, (one_sub_sq_mem_iff h1).1 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [mem_slitPlane_iff]; left; exact h1, (one_sub_sq_mem_iff h1).2 h2⟩

theorem half_mem_ovl : ((1 / 2 : ℝ) : ℂ) ∈ ovl := by
  rw [mem_ovl_iff]; simp; norm_num

theorem ovl_star_aux {z : ℂ} (hz : z ∈ ovl) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • ((1 / 2 : ℝ) : ℂ) + b • z ∈ ovl := by
  rw [mem_ovl_iff] at hz ⊢
  obtain ⟨h1, h2⟩ := hz
  have hre : (a • ((1 / 2 : ℝ) : ℂ) + b • z).re = a * (1 / 2) + b * z.re := by simp
  have him : (a • ((1 / 2 : ℝ) : ℂ) + b • z).im = b * z.im := by simp
  rw [hre, him]
  constructor
  · by_cases ha0 : a = 0
    · have : b = 1 := by linarith
      rw [ha0, this]; simpa using h1
    · have := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith [mul_nonneg hb h1.le]
  · rintro ⟨h3, h4⟩
    by_cases hb0 : b = 0
    · rw [hb0] at h4; have : a = 1 := by linarith
      rw [this] at h4; norm_num at h4
    · have hz : z.im = 0 := by
        rcases mul_eq_zero.1 h3 with h | h
        · exact absurd h hb0
        · exact h
      have : z.re < 1 := by by_contra h'; exact h2 ⟨hz, not_lt.1 h'⟩
      nlinarith

theorem isPreconnected_ovl : IsPreconnected ovl := by
  have hs : StarConvex ℝ ((1 / 2 : ℝ) : ℂ) ovl := fun z hz a b ha hb hab =>
    ovl_star_aux hz ha hb hab
  exact (hs.isPathConnected half_mem_ovl).isConnected.isPreconnected

/-- **`ζ_RH³ = (9/4)φ²`** on the overlap. -/
theorem zetaRH_cube_eq {z : ℂ} (hz : z ∈ ovl) : zetaRH z ^ 3 = 9 / 4 * phiC z ^ 2 := by
  have hf : AnalyticOnNhd ℂ (fun z => zetaRH z ^ 3) ovl :=
    ((differentiableOn_zetaRH.mono inter_subset_left).pow 3).analyticOnNhd isOpen_ovl
  have hg : AnalyticOnNhd ℂ (fun z => 9 / 4 * phiC z ^ 2) ovl :=
    (((differentiableOn_phiC.mono inter_subset_right).pow 2).const_mul _).analyticOnNhd isOpen_ovl
  refine hf.eqOn_of_preconnected_of_frequently_eq hg isPreconnected_ovl half_mem_ovl ?_ hz
  -- along real points `x ∈ (0, 1)`
  have ht : Tendsto (fun n : ℕ => (((1 / 2 : ℝ) + 1 / (n + 4 : ℝ) : ℝ) : ℂ)) atTop
      (𝓝[≠] ((1 / 2 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have : Tendsto (fun n : ℕ => (1 / 2 : ℝ) + 1 / (n + 4 : ℝ)) atTop (𝓝 (1 / 2 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (by
          exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
      rw [add_zero] at this
      exact (continuous_ofReal.tendsto _).comp this
    · simp only [mem_compl_iff, mem_singleton_iff, ofReal_inj]
      have : (0 : ℝ) < 1 / (n + 4 : ℝ) := by positivity
      linarith
  refine ht.frequently (Frequently.of_forall fun n => ?_)
  have h4 : 1 / (n + 4 : ℝ) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [n.cast_nonneg (α := ℝ)]
  have h5 : (0 : ℝ) < 1 / (n + 4 : ℝ) := by positivity
  set x : ℝ := 1 / 2 + 1 / (n + 4 : ℝ) with hxd
  have hx0 : 0 < x := by rw [hxd]; linarith
  have hx1 : x < 1 := by rw [hxd]; linarith
  rw [zetaRH_ofReal hx0, phiC_ofReal hx0 hx1, unifZeta_of_le hx1.le]
  have hp := unifPhiP_pos hx0 hx1
  rw [← ofReal_pow, show (((3 / 2 * unifPhiP x) ^ (2 / 3 : ℝ)) ^ 3 : ℝ) = (3 / 2 * unifPhiP x) ^ 2 by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num]
  push_cast; ring

/-! ### `ζ³/(1 − z)³` and its cube root -/

/-- `(ζ/(1 − z))³` on `ℜz > 0`: `(3/2)²(1 + z)³(G^{2/3})³`. -/
noncomputable def hR (z : ℂ) : ℂ := (zc : ℂ) ^ 3 * (1 + z) ^ 3 * (ucG (1 - z ^ 2) ^ (2 / 3 : ℂ)) ^ 3

/-- `(ζ/(1 − z))³ = (9/4)φ²/(1 − z)³` off `[1, ∞)`. -/
noncomputable def hL (z : ℂ) : ℂ := 9 / 4 * phiC z ^ 2 / (1 - z) ^ 3

/-- The glued `(ζ/(1 − z))³` on the cut plane. -/
noncomputable def hZ (z : ℂ) : ℂ := if 0 < z.re then hR z else hL z

theorem zetaRH_eq_hR (z : ℂ) : zetaRH z ^ 3 = (1 - z) ^ 3 * hR z := by
  simp only [zetaRH, hR]; ring

theorem one_not_mem_om0 : (1 : ℂ) ∉ om0 := fun h => by
  have := h.2; simp at this

theorem ne_one_of_mem_om0 {z : ℂ} (hz : z ∈ om0) : z ≠ 1 := fun h => one_not_mem_om0 (h ▸ hz)

theorem hR_eq_hL {z : ℂ} (hz : z ∈ ovl) : hR z = hL z := by
  have h1 : (1 - z) ≠ 0 := sub_ne_zero.2 (ne_one_of_mem_om0 hz.2).symm
  have h := zetaRH_cube_eq hz
  rw [zetaRH_eq_hR] at h
  rw [hL, eq_div_iff (pow_ne_zero 3 h1)]
  linear_combination h

theorem hZ_eq_hL {z : ℂ} (hz : z ∈ om0) : hZ z = hL z := by
  unfold hZ; split_ifs with h
  · exact hR_eq_hL ⟨h, hz⟩
  · rfl

theorem hZ_eq_hR {z : ℂ} (hz : 0 < z.re) : hZ z = hR z := by simp [hZ, hz]

theorem differentiableOn_hR : DifferentiableOn ℂ hR ucRhp := by
  intro z hz
  have hd := one_sub_sq_mem_gDom hz
  have h1 : DifferentiableAt ℂ (fun z : ℂ => 1 - z ^ 2) z := by fun_prop
  have hg : DifferentiableAt ℂ (fun z => ucG (1 - z ^ 2)) z :=
    DifferentiableAt.comp (g := ucG) z (differentiableOn_ucG.differentiableAt
      (isOpen_gDom.mem_nhds hd)) h1
  exact (((differentiableAt_const _).mul ((differentiableAt_id.const_add 1).pow 3)).mul
    ((hg.cpow_const (ucG_mem_slitPlane hd)).pow 3)).differentiableWithinAt

theorem differentiableOn_hL : DifferentiableOn ℂ hL om0 := fun z hz =>
  (((differentiableOn_phiC z hz).pow 2).const_mul _).div
    ((differentiableWithinAt_const _).sub differentiableWithinAt_id |>.pow 3)
    (pow_ne_zero 3 (sub_ne_zero.2 (ne_one_of_mem_om0 hz).symm))

theorem differentiableOn_hZ : DifferentiableOn ℂ hZ slitPlane := by
  intro z hz
  rcases lt_or_ge 0 z.re with h | h
  · have hev : hZ =ᶠ[𝓝 z] hR := by
      filter_upwards [isOpen_ucRhp.mem_nhds h] with w hw using hZ_eq_hR hw
    exact (((differentiableOn_hR z h).differentiableAt (isOpen_ucRhp.mem_nhds h)).congr_of_eventuallyEq
      hev).differentiableWithinAt
  · have him : z.im ≠ 0 := by
      rcases mem_slitPlane_iff.1 hz with h' | h'
      · linarith
      · exact h'
    have hz0 := mem_om0_of_re_nonpos h him
    have hev : hZ =ᶠ[𝓝 z] hL := by
      filter_upwards [isOpen_om0.mem_nhds hz0] with w hw using hZ_eq_hL hw
    exact (((differentiableOn_hL z hz0).differentiableAt (isOpen_om0.mem_nhds hz0)).congr_of_eventuallyEq
      hev).differentiableWithinAt

theorem zc_pos : 0 < zc := by unfold zc; positivity

theorem hZ_ne_zero {z : ℂ} (hz : z ∈ slitPlane) : hZ z ≠ 0 := by
  rcases lt_or_ge 0 z.re with h | h
  · rw [hZ_eq_hR h, hR]
    have hd := one_sub_sq_mem_gDom h
    have hG : ucG (1 - z ^ 2) ≠ 0 := slitPlane_ne_zero (ucG_mem_slitPlane hd)
    have h1 : (1 : ℂ) + z ≠ 0 := fun h' => by
      have := congrArg Complex.re h'; simp at this; linarith
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast zc_pos.ne')) (pow_ne_zero _ h1))
      (pow_ne_zero _ ?_)
    rw [Ne, cpow_eq_zero_iff]; tauto
  · have him : z.im ≠ 0 := by
      rcases mem_slitPlane_iff.1 hz with h' | h'
      · linarith
      · exact h'
    have hz0 := mem_om0_of_re_nonpos h him
    rw [hZ_eq_hL hz0, hL]
    have hφ : phiC z ≠ 0 := by
      intro h'
      rcases lt_or_gt_of_ne him with h2 | h2
      · have := phiC_im_pos h h2; rw [h'] at this; simp at this
      · have := phiC_im_neg h h2; rw [h'] at this; simp at this
    exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hφ))
      (pow_ne_zero 3 (sub_ne_zero.2 (ne_one_of_mem_om0 hz0).symm))

/-- A holomorphic logarithm of a zero-free holomorphic function on the slit plane. -/
theorem exists_log_slitPlane {Q : ℂ → ℂ} (hQd : DifferentiableOn ℂ Q slitPlane)
    (hQs : ∀ z ∈ slitPlane, Q z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L slitPlane ∧ ∀ z ∈ slitPlane, cexp (L z) = Q z := by
  have hlogd : DifferentiableOn ℂ (fun z => deriv Q z / Q z) slitPlane :=
    (hQd.deriv isOpen_slitPlane).div hQd hQs
  obtain ⟨H, hH1, hHd⟩ := exists_primitive_of_simplyConnected isOpen_slitPlane
    isConnected_slitPlane isSimplyConnectedDLMF_slitPlane hlogd one_mem_slitPlane
  have hd : ∀ w ∈ slitPlane, HasDerivAt (fun w => Q w * cexp (-H w)) 0 w := fun w hw => by
    have hQw := (hQd.differentiableAt (isOpen_slitPlane.mem_nhds hw)).hasDerivAt
    have h := hQw.mul (hHd w hw).neg.cexp
    refine h.congr_deriv ?_
    have := hQs w hw
    field_simp
    ring
  have hE : ∀ z ∈ slitPlane, Q z * cexp (-H z) = Q 1 := by
    intro z hz
    have := isOpen_slitPlane.is_const_of_deriv_eq_zero isConnected_slitPlane.isPreconnected
      (f := fun w => Q w * cexp (-H w))
      (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hd w hw).deriv) hz one_mem_slitPlane
    simpa [hH1] using this
  refine ⟨fun z => H z + log (Q 1), fun z hz => ?_, fun z hz => ?_⟩
  · exact ((hHd z hz).differentiableAt.add_const _).differentiableWithinAt
  · have h := hE z hz
    have h1 := hQs 1 one_mem_slitPlane
    have hQz : Q z = Q 1 * cexp (H z) := by
      rw [← h, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    simp only [Complex.exp_add, exp_log h1, hQz]
    ring

/-! ### `ζ` -/

theorem exists_log_hZ : ∃ L : ℂ → ℂ, DifferentiableOn ℂ L slitPlane ∧
    ∀ z ∈ slitPlane, cexp (L z) = hZ z :=
  exists_log_slitPlane differentiableOn_hZ fun _ hz => hZ_ne_zero hz

/-- `ln((ζ/(1 − z))³)`. -/
noncomputable def zL : ℂ → ℂ := Classical.choose exists_log_hZ

theorem differentiableOn_zL : DifferentiableOn ℂ zL slitPlane :=
  (Classical.choose_spec exists_log_hZ).1

theorem exp_zL {z : ℂ} (hz : z ∈ slitPlane) : cexp (zL z) = hZ z :=
  (Classical.choose_spec exists_log_hZ).2 z hz

/-- The normalisation making `ζ` real on `(0, ∞)`. -/
noncomputable def zκ : ℂ := zetaRH ((1 / 2 : ℝ) : ℂ) / ((1 - ((1 / 2 : ℝ) : ℂ)) * cexp (zL ((1 / 2 : ℝ) : ℂ) / 3))

/-- **`ζ(z)` on the cut plane `ℂ \ (−∞, 0]`** (§10.20(ii)). -/
noncomputable def zetaCut (z : ℂ) : ℂ := zκ * (1 - z) * cexp (zL z / 3)

theorem differentiableOn_zetaCut : DifferentiableOn ℂ zetaCut slitPlane := fun z hz =>
  ((differentiableWithinAt_const _).mul ((differentiableWithinAt_const _).sub
    differentiableWithinAt_id)).mul ((differentiableOn_zL z hz).div_const 3).cexp

/-- `k(z) = (3/2)^{2/3}(1 + z)G(1 − z²)^{2/3}`, `ζ_RH = (1 − z)k`. -/
noncomputable def kR (z : ℂ) : ℂ := (zc : ℂ) * (1 + z) * ucG (1 - z ^ 2) ^ (2 / 3 : ℂ)

theorem zetaRH_eq_kR (z : ℂ) : zetaRH z = (1 - z) * kR z := by
  simp only [zetaRH, kR]; ring

theorem kR_cube (z : ℂ) : kR z ^ 3 = hR z := by simp only [kR, hR]; ring

theorem kR_ne_zero {z : ℂ} (hz : 0 < z.re) : kR z ≠ 0 := by
  intro h
  have := congrArg (· ^ 3) h
  simp only [kR_cube] at this
  have hs : z ∈ slitPlane := by rw [mem_slitPlane_iff]; left; exact hz
  exact hZ_ne_zero hs (by rw [hZ_eq_hR hz]; simpa using this)

theorem differentiableOn_kR : DifferentiableOn ℂ kR ucRhp := by
  intro z hz
  have hd := one_sub_sq_mem_gDom hz
  have h1 : DifferentiableAt ℂ (fun z : ℂ => 1 - z ^ 2) z := by fun_prop
  have hg : DifferentiableAt ℂ (fun z => ucG (1 - z ^ 2)) z :=
    DifferentiableAt.comp (g := ucG) z (differentiableOn_ucG.differentiableAt
      (isOpen_gDom.mem_nhds hd)) h1
  exact (((differentiableAt_const _).mul (differentiableAt_id.const_add 1)).mul
    (hg.cpow_const (ucG_mem_slitPlane hd))).differentiableWithinAt

theorem convex_ucRhp : Convex ℝ ucRhp := convex_halfSpace_re_gt 0

theorem slit_of_ucRhp {w : ℂ} (hw : w ∈ ucRhp) : w ∈ slitPlane := by
  rw [mem_slitPlane_iff]; left; exact hw

theorem half_mem_ucRhp : ((1 / 2 : ℝ) : ℂ) ∈ ucRhp := by
  show 0 < (((1 / 2 : ℝ) : ℂ)).re; simp

/-- `ρ = e^{L/3}/k` is a constant cube root of unity on `ℜz > 0`. -/
theorem rho_const {z : ℂ} (hz : z ∈ ucRhp) :
    cexp (zL z / 3) / kR z = cexp (zL ((1 / 2 : ℝ) : ℂ) / 3) / kR ((1 / 2 : ℝ) : ℂ) := by
  set ρ : ℂ → ℂ := fun w => cexp (zL w / 3) / kR w
  have h3 : ∀ w ∈ ucRhp, ρ w ^ 3 = 1 := fun w hw => by
    have h1 := kR_ne_zero hw
    have h2 : cexp (zL w / 3) ^ 3 = kR w ^ 3 := by
      rw [← Complex.exp_natCast_mul, show ((3 : ℕ) : ℂ) * (zL w / 3) = zL w by push_cast; ring,
        exp_zL (slit_of_ucRhp hw), hZ_eq_hR hw, kR_cube]
    simp only [ρ, div_pow, h2]
    exact div_self (pow_ne_zero 3 h1)
  have hd : ∀ w ∈ ucRhp, HasDerivAt ρ (deriv ρ w) w := fun w hw =>
    ((((differentiableOn_zL w (slit_of_ucRhp hw)).differentiableAt
      (isOpen_slitPlane.mem_nhds (slit_of_ucRhp hw))).div_const 3).cexp.div
      ((differentiableOn_kR w hw).differentiableAt (isOpen_ucRhp.mem_nhds hw))
      (kR_ne_zero hw)).hasDerivAt
  have hd0 : ∀ w ∈ ucRhp, deriv ρ w = 0 := fun w hw => by
    have hc : (fun v => ρ v ^ 3) =ᶠ[𝓝 w] fun _ => (1 : ℂ) := by
      filter_upwards [isOpen_ucRhp.mem_nhds hw] with v hv using h3 v hv
    have e1 := (hd w hw).pow 3
    have e2 := (hasDerivAt_const w (1 : ℂ)).congr_of_eventuallyEq hc
    have := e1.unique e2
    have hρ : ρ w ≠ 0 := fun h0 => by have := h3 w hw; rw [h0] at this; simp at this
    simpa [hρ] using this
  exact isOpen_ucRhp.is_const_of_deriv_eq_zero convex_ucRhp.isPreconnected
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt) hd0 hz half_mem_ucRhp

/-- **`ζ = ζ_RH` on `ℜz > 0`.** -/
theorem zetaCut_eq_zetaRH {z : ℂ} (hz : 0 < z.re) : zetaCut z = zetaRH z := by
  have hρ := rho_const hz
  have hk := kR_ne_zero hz
  have hk2 : kR ((1 / 2 : ℝ) : ℂ) ≠ 0 := kR_ne_zero half_mem_ucRhp
  have he : cexp (zL ((1 / 2 : ℝ) : ℂ) / 3) ≠ 0 := Complex.exp_ne_zero _
  have hh : (1 : ℂ) - ((1 / 2 : ℝ) : ℂ) ≠ 0 := by norm_num
  rw [zetaCut, zκ, zetaRH_eq_kR, zetaRH_eq_kR]
  rw [div_eq_div_iff hk hk2] at hρ
  field_simp
  linear_combination (1 - z) * hρ

/-- **`ζ` on `(0, ∞)` is the real `ζ`.** -/
theorem zetaCut_ofReal {x : ℝ} (hx : 0 < x) : zetaCut x = unifZeta x := by
  rw [zetaCut_eq_zetaRH (by simpa using hx), zetaRH_ofReal hx]

theorem zκ_cube : zκ ^ 3 = 1 := by
  have h := zetaCut_eq_zetaRH (z := ((1 / 2 : ℝ) : ℂ)) (by simp)
  have h3 := congrArg (· ^ 3) h
  rw [zetaCut, zetaRH_eq_hR, mul_pow, mul_pow, ← Complex.exp_natCast_mul,
    show ((3 : ℕ) : ℂ) * (zL ((1 / 2 : ℝ) : ℂ) / 3) = zL ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    exp_zL (slit_of_ucRhp half_mem_ucRhp), hZ_eq_hR (by simp)] at h3
  have hh : ((1 : ℂ) - ((1 / 2 : ℝ) : ℂ)) ^ 3 ≠ 0 := by norm_num
  have hR0 : hR ((1 / 2 : ℝ) : ℂ) ≠ 0 := by
    rw [← kR_cube]; exact pow_ne_zero 3 (kR_ne_zero half_mem_ucRhp)
  have : zκ ^ 3 * (((1 : ℂ) - ((1 / 2 : ℝ) : ℂ)) ^ 3 * hR ((1 / 2 : ℝ) : ℂ)) =
      1 * (((1 : ℂ) - ((1 / 2 : ℝ) : ℂ)) ^ 3 * hR ((1 / 2 : ℝ) : ℂ)) := by
    linear_combination h3
  exact mul_right_cancel₀ (mul_ne_zero hh hR0) this

/-- **`ζ³ = (9/4)φ²`**, i.e. `((2/3)ζ^{3/2})² = φ²`, off `[1, ∞)`. -/
theorem zetaCut_cube {z : ℂ} (hz : z ∈ om0) : zetaCut z ^ 3 = 9 / 4 * phiC z ^ 2 := by
  have h1 : (1 : ℂ) - z ≠ 0 := sub_ne_zero.2 (ne_one_of_mem_om0 hz).symm
  rw [zetaCut, mul_pow, mul_pow, zκ_cube, ← Complex.exp_natCast_mul,
    show ((3 : ℕ) : ℂ) * (zL z / 3) = zL z by push_cast; ring, exp_zL hz.1, hZ_eq_hL hz, hL]
  field_simp

/-- `ζ³ = (1 − z)³(ζ/(1 − z))³` on the whole cut plane. -/
theorem zetaCut_cube' {z : ℂ} (hz : z ∈ slitPlane) : zetaCut z ^ 3 = (1 - z) ^ 3 * hZ z := by
  rw [zetaCut, mul_pow, mul_pow, zκ_cube, ← Complex.exp_natCast_mul,
    show ((3 : ℕ) : ℂ) * (zL z / 3) = zL z by push_cast; ring, exp_zL hz]
  ring

end Azurite.DLMF
