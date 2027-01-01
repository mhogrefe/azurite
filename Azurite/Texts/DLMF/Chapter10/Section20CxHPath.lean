/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxHAppr

@[expose] public section

/-!
# Paths to `i∞` along which `F` increases

`arcUp r₀ θ₀ t = ρ(t)e^{iΘ(t)}`: `Θ` moves from `θ₀` to `π/2` for `t ∈ [0, 1]`, then
`ρ(t) = r₀(1 + (t − 1)S(t − 1))` grows (`= r₀t` for `t ≥ 2`; `S` = `smoothTransition`).
Along any path in the cut plane, `d/dt(−ℜφ(z)) = ℜ(wz′/z)` (`φ′ = −w/z`); here
`z′/z = ρ′/ρ + iΘ′`, `ℜw ≥ 0`, and `ℑw = −ℜz ℑz/ℜw` has the sign of `−ℜz`, the same as that of
`−Θ′`, so `F = e^{−ℜφ}` is non-decreasing along `arcUp` (`kapF_arcUp_mono`).
-/

open Filter Topology Set Complex
open scoped Real

namespace Azurite.DLMF

/-- `Θ(t) = θ₀ + (π/2 − θ₀)S(t)`. -/
noncomputable def upTheta (θ₀ t : ℝ) : ℝ := θ₀ + (π / 2 - θ₀) * Real.smoothTransition t
/-- `ρ(t) = r₀(1 + (t − 1)S(t − 1))`. -/
noncomputable def upRho (r₀ t : ℝ) : ℝ := r₀ * (1 + (t - 1) * Real.smoothTransition (t - 1))
/-- The path. -/
noncomputable def arcUp (r₀ θ₀ t : ℝ) : ℂ := (upRho r₀ t : ℂ) * cexp (upTheta θ₀ t * I)

noncomputable def upThetaD (θ₀ t : ℝ) : ℝ := (π / 2 - θ₀) * deriv Real.smoothTransition t
noncomputable def upRhoD (r₀ t : ℝ) : ℝ :=
  r₀ * (Real.smoothTransition (t - 1) + (t - 1) * deriv Real.smoothTransition (t - 1))

theorem hasDerivAt_upTheta (θ₀ t : ℝ) : HasDerivAt (upTheta θ₀) (upThetaD θ₀ t) t := by
  unfold upTheta upThetaD
  simpa using ((hasDerivAt_st t).const_mul (π / 2 - θ₀)).const_add θ₀

theorem hasDerivAt_upRho (r₀ t : ℝ) : HasDerivAt (upRho r₀) (upRhoD r₀ t) t := by
  unfold upRho upRhoD
  have h1 : HasDerivAt (fun t : ℝ => t - 1) 1 t := (hasDerivAt_id t).sub_const 1
  have h2 := (hasDerivAt_st (t - 1)).comp t h1
  have := ((h1.mul h2).const_add 1).const_mul r₀
  exact this.congr_deriv (by simp)

theorem st_mem (t : ℝ) : 0 ≤ Real.smoothTransition t ∧ Real.smoothTransition t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩

theorem upRho_ge {r₀ : ℝ} (hr : 0 < r₀) (t : ℝ) : r₀ ≤ upRho r₀ t := by
  unfold upRho
  have h := st_mem (t - 1)
  rcases le_or_gt t 1 with ht | ht
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; simp
  · have : 0 ≤ (t - 1) * Real.smoothTransition (t - 1) := mul_nonneg (by linarith) h.1
    nlinarith

theorem upRho_pos {r₀ : ℝ} (hr : 0 < r₀) (t : ℝ) : 0 < upRho r₀ t := lt_of_lt_of_le hr (upRho_ge hr t)

theorem upRhoD_nonneg {r₀ : ℝ} (hr : 0 < r₀) (t : ℝ) : 0 ≤ upRhoD r₀ t := by
  unfold upRhoD
  have h := st_mem (t - 1)
  rcases le_or_gt t 1 with ht | ht
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    have : deriv Real.smoothTransition (t - 1) = 0 := by
      rcases (show t - 1 ≤ 0 by linarith).lt_or_eq with h' | h'
      · have hev : Real.smoothTransition =ᶠ[𝓝 (t - 1)] fun _ => 0 := by
          filter_upwards [eventually_lt_nhds h'] with x hx
          exact Real.smoothTransition.zero_of_nonpos hx.le
        rw [hev.deriv_eq, deriv_const]
      · -- at the junction the derivative of `smoothTransition` vanishes too
        rw [h']
        have hmin : IsLocalMin Real.smoothTransition 0 := by
          filter_upwards with x
          rw [Real.smoothTransition.zero_of_nonpos le_rfl]
          exact Real.smoothTransition.nonneg x
        exact hmin.deriv_eq_zero
    rw [this]; simp
  · exact mul_nonneg hr.le (add_nonneg h.1 (mul_nonneg (by linarith) (st_deriv_nonneg _)))

theorem upTheta_mem {θ₀ : ℝ} (t : ℝ) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ upTheta θ₀ t = θ₀ + (π / 2 - θ₀) * s :=
  ⟨_, (st_mem t).1, (st_mem t).2, rfl⟩

theorem upTheta_pos {θ₀ : ℝ} (h0 : 0 < θ₀) (hπ : θ₀ < π) (t : ℝ) :
    0 < upTheta θ₀ t ∧ upTheta θ₀ t < π := by
  obtain ⟨s, hs0, hs1, e⟩ := upTheta_mem (θ₀ := θ₀) t
  rw [e]
  constructor <;> nlinarith [Real.pi_pos]

theorem arcUp_im_pos {r₀ θ₀ : ℝ} (hr : 0 < r₀) (h0 : 0 < θ₀) (hπ : θ₀ < π) (t : ℝ) :
    0 < (arcUp r₀ θ₀ t).im := by
  obtain ⟨a, b⟩ := upTheta_pos h0 hπ t
  simp only [arcUp, Complex.mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im]
  exact mul_pos (upRho_pos hr t) (Real.sin_pos_of_pos_of_lt_pi a b)

theorem arcUp_zero (r₀ θ₀ : ℝ) : arcUp r₀ θ₀ 0 = r₀ * cexp (θ₀ * I) := by
  simp [arcUp, upRho, upTheta, Real.smoothTransition.zero,
    Real.smoothTransition.zero_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]

theorem arcUp_of_two_le {r₀ θ₀ t : ℝ} (ht : 2 ≤ t) : arcUp r₀ θ₀ t = (r₀ * t : ℝ) * I := by
  have h1 : Real.smoothTransition t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have h2 : Real.smoothTransition (t - 1) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  simp only [arcUp, upRho, upTheta, h1, h2]
  rw [show θ₀ + (π / 2 - θ₀) * 1 = π / 2 by ring, show (π / 2 : ℝ) = π / 2 from rfl]
  push_cast
  rw [show (π : ℂ) / 2 * I = (π / 2 : ℂ) * I from rfl, show cexp ((π / 2 : ℂ) * I) = I by
    rw [← Complex.cos_add_sin_I]; simp]
  ring

/-- `z′ = (ρ′ + iρΘ′)e^{iΘ}`. -/
theorem hasDerivAt_arcUp (r₀ θ₀ t : ℝ) :
    HasDerivAt (arcUp r₀ θ₀) (((upRhoD r₀ t : ℂ) + (upRho r₀ t : ℂ) * (upThetaD θ₀ t * I)) *
      cexp (upTheta θ₀ t * I)) t := by
  have h1 := (hasDerivAt_upRho r₀ t).ofReal_comp
  have h2 := (((hasDerivAt_upTheta θ₀ t).ofReal_comp).mul_const I).cexp
  have := h1.mul h2
  exact this.congr_deriv (by ring)

theorem continuous_arcUpD (r₀ θ₀ : ℝ) : Continuous fun t =>
    ((upRhoD r₀ t : ℂ) + (upRho r₀ t : ℂ) * (upThetaD θ₀ t * I)) * cexp (upTheta θ₀ t * I) := by
  have hs := Real.smoothTransition.continuous
  have hd := continuous_st_deriv
  unfold upRhoD upRho upThetaD upTheta
  fun_prop

/-! ### Monotonicity of `F` -/

theorem im_cw_eq {z : ℂ} (hz : 1 - z ^ 2 ∈ slitPlane) :
    (cw z).im = -(z.re * z.im) / (cw z).re := by
  have hre := cw_re_pos hz
  have h := congrArg Complex.im (cw_sq z)
  simp only [sq, Complex.mul_im, Complex.sub_im, Complex.one_im] at h
  field_simp
  linarith

/-- Along a `C¹` path in `om0`, `d/dt(−ℜφ) = ℜ(wz′/z)`. -/
theorem hasDerivAt_negRePhi_path {z : ℝ → ℂ} {z' : ℂ} {t : ℝ} (hz : HasDerivAt z z' t)
    (hm : z t ∈ om0) :
    HasDerivAt (fun s => -(phiC (z s)).re) ((cw (z t) * z' / z t).re) t := by
  have h1 := ((hasDerivAt_phiC hm).comp t hz).neg
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
  refine h2.congr_deriv ?_
  simp only [Complex.reCLM_apply]
  rw [show -(-cw (z t) / z t * z') = cw (z t) * z' / z t by ring]

theorem arcUp_mem_om0 {r₀ θ₀ : ℝ} (hr : 0 < r₀) (h0 : 0 < θ₀) (hπ : θ₀ < π) (t : ℝ) :
    arcUp r₀ θ₀ t ∈ om0 :=
  mem_om0_of_im_ne_zero (arcUp_im_pos hr h0 hπ t).ne'

/-- The rate of `−ℜφ` along `arcUp` is `≥ 0`. -/
theorem negRePhi_arcUp_rate_nonneg {r₀ θ₀ : ℝ} (hr : 0 < r₀) (h0 : 0 < θ₀) (hπ : θ₀ < π) (t : ℝ) :
    0 ≤ (cw (arcUp r₀ θ₀ t) * (((upRhoD r₀ t : ℂ) + (upRho r₀ t : ℂ) * (upThetaD θ₀ t * I)) *
      cexp (upTheta θ₀ t * I)) / arcUp r₀ θ₀ t).re := by
  set z := arcUp r₀ θ₀ t
  have hρ := upRho_pos hr t
  have hz : z = (upRho r₀ t : ℂ) * cexp (upTheta θ₀ t * I) := rfl
  have hE : cexp (upTheta θ₀ t * I) ≠ 0 := Complex.exp_ne_zero _
  have hq : ((upRhoD r₀ t : ℂ) + (upRho r₀ t : ℂ) * (upThetaD θ₀ t * I)) *
      cexp (upTheta θ₀ t * I) / z = (upRhoD r₀ t / upRho r₀ t : ℝ) + (upThetaD θ₀ t : ℂ) * I := by
    have hρc : (upRho r₀ t : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
    rw [hz]; push_cast; field_simp
  rw [mul_div_assoc, hq]
  have hm := (arcUp_mem_om0 hr h0 hπ t).2
  have hre := cw_re_pos hm
  have him := im_cw_eq hm
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, ofReal_re, ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero]
  -- `ℜw·ρ′/ρ − ℑw·Θ′`
  have h1 : 0 ≤ (cw z).re * (upRhoD r₀ t / upRho r₀ t) :=
    mul_nonneg hre.le (div_nonneg (upRhoD_nonneg hr t) hρ.le)
  have h2 : 0 ≤ -((cw z).im * upThetaD θ₀ t) := by
    rw [him]
    -- `ℜz·(π/2 − θ₀) ≥ 0`
    obtain ⟨s, hs0, hs1, e⟩ := upTheta_mem (θ₀ := θ₀) t
    have hzre : z.re = upRho r₀ t * Real.cos (upTheta θ₀ t) := by
      simp [hz, Complex.mul_re, Complex.exp_ofReal_mul_I_re]
    have hzim : 0 < z.im := arcUp_im_pos hr h0 hπ t
    have hcos : 0 ≤ Real.cos (upTheta θ₀ t) * (π / 2 - θ₀) := by
      rw [e, show θ₀ + (π / 2 - θ₀) * s = π / 2 - (π / 2 - θ₀) * (1 - s) by ring,
        Real.cos_pi_div_two_sub]
      have hx1 : -(π / 2) < π / 2 - θ₀ := by linarith
      have hx2 : π / 2 - θ₀ < π / 2 := by linarith
      set x := π / 2 - θ₀
      rcases le_or_gt 0 x with hx | hx
      · exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith)
          (by nlinarith [Real.pi_pos])) hx
      · have : Real.sin (x * (1 - s)) ≤ 0 :=
          Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith [Real.pi_pos])
        nlinarith
    have hst := st_deriv_nonneg t
    unfold upThetaD
    rw [neg_div, neg_mul, neg_neg, hzre]
    have : 0 ≤ upRho r₀ t * (Real.cos (upTheta θ₀ t) * (π / 2 - θ₀)) * z.im *
        deriv Real.smoothTransition t / (cw z).re := by positivity
    calc (0 : ℝ) ≤ _ := this
      _ = _ := by ring
  linarith

/-- **`F` is non-decreasing along `arcUp`.** -/
theorem kapF_arcUp_mono {r₀ θ₀ : ℝ} (hr : 0 < r₀) (h0 : 0 < θ₀) (hπ : θ₀ < π) :
    Monotone fun t => kapF (arcUp r₀ θ₀ t) := by
  have hd : ∀ t, HasDerivAt (fun s => -(phiC (arcUp r₀ θ₀ s)).re) _ t := fun t =>
    hasDerivAt_negRePhi_path (hasDerivAt_arcUp r₀ θ₀ t) (arcUp_mem_om0 hr h0 hπ t)
  have hmono : Monotone fun s => -(phiC (arcUp r₀ θ₀ s)).re :=
    monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) fun t => by
      rw [(hd t).deriv]; exact negRePhi_arcUp_rate_nonneg hr h0 hπ t
  intro a b hab
  have hne : ∀ t, arcUp r₀ θ₀ t ≠ 0 := fun t h => by
    have := arcUp_im_pos hr h0 hπ t; rw [h] at this; simp at this
  simp only [kapF_eq_exp (hne a), kapF_eq_exp (hne b)]
  exact Real.exp_le_exp.2 (hmono hab)

end Azurite.DLMF
