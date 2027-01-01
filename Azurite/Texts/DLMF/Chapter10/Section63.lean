/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section29
public import Azurite.Texts.DLMF.Chapter10.Section62

@[expose] public section

/-!
# DLMF §10.63: Kelvin functions, recurrence relations and derivatives

For real `ν` and `x > 0`. With `W_ν = f_ν + ig_ν`, all the relations of (i) are the real and imaginary parts of

`W_{ν−1} + W_{ν+1} = −(ν√2/x)(1 + i)W_ν`, `W_ν′ = ((1 − i)/√2)W_{ν+1} + (ν/x)W_ν`,

which hold for `W = ber + i bei` and `W = ker + i kei` (`kelvinJ_rec`, `kelvinK_rec`), and so for each of their constant
multiples; `−iW` gives the second and the fourth pair of 10.63.1. The cross-products of (ii) are `p = |W|²`,
`r + iq = W̄W′`, `s = |W′|²`; the relations hold for all four pairs.
-/

open Complex
open scoped Real

namespace Azurite.DLMF

/-! ### (i) `ber_ν`, `bei_ν`, `ker_ν`, `kei_ν` -/

/-- `e^{−πi/4} = (1 − i)/√2`, `e^{πi/4} = (1 + i)/√2`, with `u = 1/√2`. -/
theorem cexp_quarter_pi : cexp (π / 4 * I) = ((1 / √2 : ℝ) : ℂ) * (1 + I) ∧
    (((1 / √2 : ℝ) : ℂ)) ^ 2 = 1 / 2 ∧ ((√2 : ℝ) : ℂ) = 2 * ((1 / √2 : ℝ) : ℂ) := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2 : (0 : ℝ) < √2 := by positivity
  have e : (√2 / 2 : ℝ) = 1 / √2 := by rw [div_eq_div_iff (by norm_num) h2.ne', hs]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [show (π / 4 * I : ℂ) = ((π / 4 : ℝ) : ℂ) * I by push_cast; rfl, exp_mul_I, ← ofReal_cos, ← ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four, e]; ring
  · rw [← ofReal_pow, div_pow, sq √2, hs]; push_cast; norm_num
  · have h3 : √2 = 2 * (1 / √2) := by field_simp; linarith
    have h4 := congrArg (fun y : ℝ => (y : ℂ)) h3
    rwa [ofReal_mul, ofReal_ofNat] at h4

/-- The two complex relations for `ber + i bei`. -/
theorem kelvinJ_rec (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    kelvinJ (ν - 1) x + kelvinJ (ν + 1) x = -(ν * √2 / x : ℝ) * (1 + I) * kelvinJ ν x ∧
    HasDerivAt (kelvinJ ν) ((1 / √2 : ℝ) * (1 - I) * kelvinJ (ν + 1) x + (ν / x : ℝ) * kelvinJ ν x) x := by
  obtain ⟨hb, hu, hs⟩ := cexp_quarter_pi
  have hI (μ y : ℝ) (hy : 0 ≤ y) : kelvinJ μ y = cexp (μ * π * I / 2) * besselI μ (y * cexp (π / 4 * I)) := by
    rw [← (dlmf_10_61_1 μ hy).2.2.1, kelvinBer_add_bei]
  have hz := ray_mem_slitPlane hx
  have hz0 := slitPlane_ne_zero hz
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hb0 := Complex.exp_ne_zero (π / 4 * I)
  have a1 := (cexp_half_pred ν).1
  have a2 := (cexp_half_succ ν).1
  have hinv : (cexp (π / 4 * I))⁻¹ = ((1 / √2 : ℝ) : ℂ) * (1 - I) := by
    rw [inv_eq_iff_eq_inv, eq_comm, inv_eq_iff_eq_inv, eq_comm]
    refine inv_eq_of_mul_eq_one_left ?_
    rw [hb]; linear_combination (1 - I ^ 2) * hu - 1 / 2 * I_sq
  constructor
  · have r := besselI_rec ν hz0
    rw [hI _ _ hx.le, hI _ _ hx.le, hI _ _ hx.le]
    push_cast
    rw [a1, a2]
    have r' : besselI (ν - 1) (x * cexp (π / 4 * I)) - besselI (ν + 1) (x * cexp (π / 4 * I)) =
        2 * ν / x * (((1 / √2 : ℝ) : ℂ) * (1 - I)) * besselI ν (x * cexp (π / 4 * I)) := by
      rw [r, ← hinv]; field_simp
    rw [hs]
    linear_combination -I * cexp (ν * π * I / 2) * r' + 2 * ν / x * ((1 / √2 : ℝ) : ℂ) * cexp (ν * π * I / 2) *
      besselI ν (x * cexp (π / 4 * I)) * I_sq
  · have hl : HasDerivAt (fun s : ℝ => (s : ℂ) * cexp (π / 4 * I)) (cexp (π / 4 * I)) x := by
      simpa using (hasDerivAt_id x).ofReal_comp.mul_const (cexp (π / 4 * I))
    have h1 := (besselI_analytic ν _ hz).differentiableAt.hasDerivAt
    rw [besselI_deriv_add ν hz] at h1
    have h2 := (h1.comp x hl).const_mul (cexp (ν * π * I / 2))
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [hI _ _ hx.le, hI _ _ hx.le]
      push_cast
      rw [a2]
      have e : (ν : ℂ) / (x * cexp (π / 4 * I)) * cexp (π / 4 * I) = ν / x := by field_simp
      have e2 : cexp (π / 4 * I) = ((1 / √2 : ℝ) : ℂ) * (1 - I) * I := by
        rw [hb]; linear_combination ((1 / √2 : ℝ) : ℂ) * I_sq
      push_cast at e2
      linear_combination cexp (ν * π * I / 2) * besselI ν (x * cexp (π / 4 * I)) * e +
        cexp (ν * π * I / 2) * besselI (ν + 1) (x * cexp (π / 4 * I)) * e2
    · filter_upwards [lt_mem_nhds hx] with s hs using hI ν s hs.le

/-- The two complex relations for `ker + i kei`. -/
theorem kelvinK_rec (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    kelvinK (ν - 1) x + kelvinK (ν + 1) x = -(ν * √2 / x : ℝ) * (1 + I) * kelvinK ν x ∧
    HasDerivAt (kelvinK ν) ((1 / √2 : ℝ) * (1 - I) * kelvinK (ν + 1) x + (ν / x : ℝ) * kelvinK ν x) x := by
  obtain ⟨hb, hu, hs⟩ := cexp_quarter_pi
  have hz := ray_mem_slitPlane hx
  have hz0 := slitPlane_ne_zero hz
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hb0 := Complex.exp_ne_zero (π / 4 * I)
  have a1 := (cexp_half_pred ν).2
  have a2 := (cexp_half_succ ν).2
  have hinv : (cexp (π / 4 * I))⁻¹ = ((1 / √2 : ℝ) : ℂ) * (1 - I) := by
    refine inv_eq_of_mul_eq_one_left ?_
    rw [hb]; linear_combination (1 - I ^ 2) * hu - 1 / 2 * I_sq
  constructor
  · have r := besselK_rec ν hz0
    simp only [kelvinK]
    push_cast
    rw [a1, a2]
    have r' : besselK (ν - 1) (x * cexp (π / 4 * I)) - besselK (ν + 1) (x * cexp (π / 4 * I)) =
        -(2 * ν / x * (((1 / √2 : ℝ) : ℂ) * (1 - I)) * besselK ν (x * cexp (π / 4 * I))) := by
      rw [r, ← hinv]; field_simp
    rw [hs]
    linear_combination I * cexp (-(ν * π * I / 2)) * r' + 2 * ν / x * ((1 / √2 : ℝ) : ℂ) * cexp (-(ν * π * I / 2)) *
      besselK ν (x * cexp (π / 4 * I)) * I_sq
  · refine ((kelvinJet_K ν x hx).1).congr_deriv ?_
    rw [kelvinKD, besselK_deriv_add ν hz, kelvinK, kelvinK]
    push_cast
    rw [a2]
    have e : (ν : ℂ) / (x * cexp (π / 4 * I)) * cexp (π / 4 * I) = ν / x := by field_simp
    have e2 : cexp (π / 4 * I) = ((1 / √2 : ℝ) : ℂ) * (1 - I) * I := by
      rw [hb]; linear_combination ((1 / √2 : ℝ) : ℂ) * I_sq
    push_cast at e2
    linear_combination cexp (-(ν * π * I / 2)) * besselK ν (x * cexp (π / 4 * I)) * e -
      cexp (-(ν * π * I / 2)) * besselK (ν + 1) (x * cexp (π / 4 * I)) * e2

/-- The ordered pairs `f_ν, g_ν` of **DLMF 10.63.1**. -/
noncomputable def kelvinPairs : Set ((ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ)) :=
  {(kelvinBer, kelvinBei), (kelvinBei, fun ν x => -kelvinBer ν x),
    (kelvinKer, kelvinKei), (kelvinKei, fun ν x => -kelvinKer ν x)}

/-- What is used of a pair: the relations with `ν − 1 → ν + 1`, and the derivatives in terms of `ν + 1`. -/
theorem kelvinPairs_rel {p : (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ)} (hp : p ∈ kelvinPairs) (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    p.1 (ν - 1) x + p.1 (ν + 1) x = -(ν * √2 / x) * (p.1 ν x - p.2 ν x) ∧
    p.2 (ν - 1) x + p.2 (ν + 1) x = -(ν * √2 / x) * (p.1 ν x + p.2 ν x) ∧
    HasDerivAt (p.1 ν) (1 / √2 * (p.1 (ν + 1) x + p.2 (ν + 1) x) + ν / x * p.1 ν x) x ∧
    HasDerivAt (p.2 ν) (1 / √2 * (p.2 (ν + 1) x - p.1 (ν + 1) x) + ν / x * p.2 ν x) x := by
  have key (W : ℝ → ℝ → ℂ) (h : W (ν - 1) x + W (ν + 1) x = -(ν * √2 / x : ℝ) * (1 + I) * W ν x ∧
      HasDerivAt (W ν) ((1 / √2 : ℝ) * (1 - I) * W (ν + 1) x + (ν / x : ℝ) * W ν x) x) :
      (W (ν - 1) x).re + (W (ν + 1) x).re = -(ν * √2 / x) * ((W ν x).re - (W ν x).im) ∧
      (W (ν - 1) x).im + (W (ν + 1) x).im = -(ν * √2 / x) * ((W ν x).re + (W ν x).im) ∧
      HasDerivAt (fun t => (W ν t).re) (1 / √2 * ((W (ν + 1) x).re + (W (ν + 1) x).im) + ν / x * (W ν x).re) x ∧
      HasDerivAt (fun t => (W ν t).im) (1 / √2 * ((W (ν + 1) x).im - (W (ν + 1) x).re) + ν / x * (W ν x).im) x := by
    obtain ⟨h1, h2⟩ := h
    rw [← ofReal_neg, mul_assoc] at h1
    rw [mul_assoc] at h2
    have d1 : HasDerivAt (fun t => (W ν t).re) _ x := reCLM.hasFDerivAt.comp_hasDerivAt x h2
    have d2 : HasDerivAt (fun t => (W ν t).im) _ x := imCLM.hasFDerivAt.comp_hasDerivAt x h2
    refine ⟨?_, ?_, d1.congr_deriv ?_, d2.congr_deriv ?_⟩
    · rw [← add_re, h1, re_ofReal_mul]; simp only [mul_re, add_re, add_im, one_re, one_im, I_re, I_im]; ring
    · rw [← add_im, h1, im_ofReal_mul]; simp only [mul_im, add_re, add_im, one_re, one_im, I_re, I_im]; ring
    · rw [reCLM_apply, add_re, re_ofReal_mul, re_ofReal_mul]
      simp only [mul_re, sub_re, sub_im, one_re, one_im, I_re, I_im]; ring
    · rw [imCLM_apply, add_im, im_ofReal_mul, im_ofReal_mul]
      simp only [mul_im, sub_re, sub_im, one_re, one_im, I_re, I_im]; ring
  obtain ⟨a1, a2, a3, a4⟩ := key kelvinJ (kelvinJ_rec ν hx)
  obtain ⟨b1, b2, b3, b4⟩ := key kelvinK (kelvinK_rec ν hx)
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨a1, a2, a3, a4⟩
  · refine ⟨?_, ?_, a4.congr_deriv ?_, a3.neg.congr_deriv ?_⟩ <;> dsimp only [kelvinBer, kelvinBei]
    · linarith
    · linarith
    · ring
    · ring
  · exact ⟨b1, b2, b3, b4⟩
  · refine ⟨?_, ?_, b4.congr_deriv ?_, b3.neg.congr_deriv ?_⟩ <;> dsimp only [kelvinKer, kelvinKei]
    · linarith
    · linarith
    · ring
    · ring

theorem sqrt_two_eq : √2 = 2 * (1 / √2) ∧ (1 / √2) ^ 2 = 1 / 2 := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2 : (0 : ℝ) < √2 := by positivity
  exact ⟨by field_simp; linarith, by rw [div_pow, sq √2, hs]; norm_num⟩

/-- **DLMF 10.63.2**, `x > 0`. -/
theorem dlmf_10_63_2 {f g : ℝ → ℝ → ℝ} (h : (f, g) ∈ kelvinPairs) (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    f (ν - 1) x + f (ν + 1) x = -(ν * √2 / x) * (f ν x - g ν x) ∧
    f (ν + 1) x + g (ν + 1) x - f (ν - 1) x - g (ν - 1) x = 2 * √2 * deriv (f ν) x ∧
    deriv (f ν) x = -(1 / √2) * (f (ν - 1) x + g (ν - 1) x) - ν / x * f ν x ∧
    deriv (f ν) x = 1 / √2 * (f (ν + 1) x + g (ν + 1) x) + ν / x * f ν x := by
  obtain ⟨r1, r2, d1, -⟩ := kelvinPairs_rel h ν hx
  dsimp only at r1 r2 d1
  obtain ⟨hs, hu⟩ := sqrt_two_eq
  rw [d1.deriv]
  rw [hs] at r1 r2 ⊢
  rw [← hs]
  generalize 1 / √2 = u at *
  refine ⟨by rw [hs]; exact r1, ?_, ?_, rfl⟩
  · rw [hs]; linear_combination -r1 - r2 - 4 * (f (ν + 1) x + g (ν + 1) x) * hu
  · linear_combination u * (r1 + r2) - 4 * ν / x * f ν x * hu

/-- **DLMF 10.63.3**, `x ≥ 0`. -/
theorem dlmf_10_63_3 {x : ℝ} (hx : 0 ≤ x) :
    √2 * deriv (kelvinBer 0) x = kelvinBer 1 x + kelvinBei 1 x ∧
    √2 * deriv (kelvinBei 0) x = -kelvinBer 1 x + kelvinBei 1 x := by
  have h2 : √2 ≠ 0 := by positivity
  rcases hx.eq_or_lt with rfl | hx
  · have h0 : kelvinJ 1 0 = 0 := by simp [kelvinJ, besselJ_zero_arg]
    rw [dlmf_figure_10_62_1_zero.2.2.1.deriv, dlmf_figure_10_62_1_zero.2.2.2.deriv, kelvinBer, kelvinBei, h0]
    simp
  · obtain ⟨-, -, d1, d2⟩ := kelvinPairs_rel (p := (kelvinBer, kelvinBei)) (.inl rfl) 0 hx
    dsimp only at d1 d2
    rw [d1.deriv, d2.deriv, zero_add]
    constructor <;> field_simp <;> ring

/-- **DLMF 10.63.4**, `x > 0`. -/
theorem dlmf_10_63_4 {x : ℝ} (hx : 0 < x) :
    √2 * deriv (kelvinKer 0) x = kelvinKer 1 x + kelvinKei 1 x ∧
    √2 * deriv (kelvinKei 0) x = -kelvinKer 1 x + kelvinKei 1 x := by
  have h2 : √2 ≠ 0 := by positivity
  obtain ⟨-, -, d1, d2⟩ := kelvinPairs_rel (p := (kelvinKer, kelvinKei)) (.inr (.inr (.inl rfl))) 0 hx
  dsimp only at d1 d2
  rw [d1.deriv, d2.deriv, zero_add]
  constructor <;> field_simp <;> ring

/-! ### (ii) Cross-products -/

/-- `p_ν = f_ν² + g_ν²` (**DLMF 10.63.5**). -/
noncomputable def kelvinCrossP (f g : ℝ → ℝ → ℝ) (ν x : ℝ) : ℝ := f ν x ^ 2 + g ν x ^ 2

/-- `q_ν = f_νg_ν′ − f_ν′g_ν` (**DLMF 10.63.5**). -/
noncomputable def kelvinCrossQ (f g : ℝ → ℝ → ℝ) (ν x : ℝ) : ℝ := f ν x * deriv (g ν) x - deriv (f ν) x * g ν x

/-- `r_ν = f_νf_ν′ + g_νg_ν′` (**DLMF 10.63.5**). -/
noncomputable def kelvinCrossR (f g : ℝ → ℝ → ℝ) (ν x : ℝ) : ℝ := f ν x * deriv (f ν) x + g ν x * deriv (g ν) x

/-- `s_ν = f_ν′² + g_ν′²` (**DLMF 10.63.5**). -/
noncomputable def kelvinCrossS (f g : ℝ → ℝ → ℝ) (ν x : ℝ) : ℝ := deriv (f ν) x ^ 2 + deriv (g ν) x ^ 2

/-- **DLMF 10.63.6**, `x > 0`, for all the pairs 10.63.1 (DLMF: `ber, bei` and `ker, kei`). -/
theorem dlmf_10_63_6 {f g : ℝ → ℝ → ℝ} (h : (f, g) ∈ kelvinPairs) (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    kelvinCrossP f g (ν + 1) x = kelvinCrossP f g (ν - 1) x - 4 * ν / x * kelvinCrossR f g ν x ∧
    kelvinCrossQ f g (ν + 1) x = -(ν / x) * kelvinCrossP f g ν x + kelvinCrossR f g ν x ∧
    -(ν / x) * kelvinCrossP f g ν x + kelvinCrossR f g ν x =
      -kelvinCrossQ f g (ν - 1) x + 2 * kelvinCrossR f g ν x ∧
    kelvinCrossR f g (ν + 1) x = -((ν + 1) / x) * kelvinCrossP f g (ν + 1) x + kelvinCrossQ f g ν x ∧
    kelvinCrossS f g ν x = 1 / 2 * kelvinCrossP f g (ν + 1) x + 1 / 2 * kelvinCrossP f g (ν - 1) x -
      ν ^ 2 / x ^ 2 * kelvinCrossP f g ν x := by
  obtain ⟨r1, r2, d1, d2⟩ := kelvinPairs_rel h ν hx
  obtain ⟨p1, p2, e1, e2⟩ := kelvinPairs_rel h (ν + 1) hx
  obtain ⟨-, -, m1, m2⟩ := kelvinPairs_rel h (ν - 1) hx
  dsimp only at r1 r2 d1 d2 p1 p2 e1 e2 m1 m2
  rw [add_sub_cancel_right] at p1 p2
  rw [sub_add_cancel] at m1 m2
  obtain ⟨hs, hu⟩ := sqrt_two_eq
  simp only [kelvinCrossP, kelvinCrossQ, kelvinCrossR, kelvinCrossS]
  rw [d1.deriv, d2.deriv, e1.deriv, e2.deriv, m1.deriv, m2.deriv]
  rw [hs] at r1 r2 p1 p2
  have hx0 := hx.ne'
  -- eliminate `ν − 1` and `ν + 2`
  have F : f (ν - 1) x = -(ν * (2 * (1 / √2)) / x) * (f ν x - g ν x) - f (ν + 1) x := by linarith
  have G : g (ν - 1) x = -(ν * (2 * (1 / √2)) / x) * (f ν x + g ν x) - g (ν + 1) x := by linarith
  have F2 : f (ν + 1 + 1) x = -((ν + 1) * (2 * (1 / √2)) / x) * (f (ν + 1) x - g (ν + 1) x) - f ν x := by linarith
  have G2 : g (ν + 1 + 1) x = -((ν + 1) * (2 * (1 / √2)) / x) * (f (ν + 1) x + g (ν + 1) x) - g ν x := by linarith
  rw [F, G, F2, G2]
  generalize 1 / √2 = u at hu ⊢
  generalize f ν x = a
  generalize g ν x = b
  generalize f (ν + 1) x = c
  generalize g (ν + 1) x = d
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · field_simp; linear_combination (-(8 * ν ^ 2 * (a ^ 2 + b ^ 2))) * hu
  · field_simp; ring
  · field_simp; linear_combination (4 * x ^ 2 * ν * (a ^ 2 + b ^ 2)) * hu
  · field_simp; linear_combination (-(4 * (ν + 1) * (c ^ 2 + d ^ 2))) * hu
  · field_simp; linear_combination (4 * x ^ 2 * (c ^ 2 + d ^ 2) - 8 * ν ^ 2 * (a ^ 2 + b ^ 2)) * hu

/-- **DLMF 10.63.7** (for any functions). -/
theorem dlmf_10_63_7 (f g : ℝ → ℝ → ℝ) (ν x : ℝ) :
    kelvinCrossP f g ν x * kelvinCrossS f g ν x = kelvinCrossR f g ν x ^ 2 + kelvinCrossQ f g ν x ^ 2 := by
  simp only [kelvinCrossP, kelvinCrossQ, kelvinCrossR, kelvinCrossS]; ring

end Azurite.DLMF
