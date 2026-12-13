/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section13FresnelCount

@[expose] public section

/-!
# §7.13(iii): localization of the large zeros of the Fresnel integrals

Write `w = πz²/2`. A zero of `C` satisfies `e^{−iw}(1 + h) = iπz(1 − e^{iw}B)`, with
`1 + h = πz(f + ig)` and `B = if + g`. A zero of `S` satisfies the same equation with `c = 1` in
place of `i`, `1 + h = πz(f + ig)` and `B = f − ig`.

`fres_loc_generic` takes logarithms and solves the resulting equation for the remainder. For
`ρ = |z|`, `θ = ph z`, `α(ρ) = (2/π) ln(πρ)` and `q = 2/π² − 2i/π³`, the result is

`z² = (4k − δ) + iα(ρ) − (2/π)θ + q/z² + O(ρ⁻⁴)`,

with `δ = 1` for `C` and `δ = 0` for `S`.
-/

open Complex Filter Topology Set
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-- `α(ρ) = (2/π) ln(πρ)`. -/
noncomputable def fresAlpha (ρ : ℝ) : ℝ := 2 / π * Real.log (π * ρ)

theorem norm_log_one_add_le {v : ℂ} (hv : ‖v‖ ≤ 1 / 2) : ‖Complex.log (1 + v)‖ ≤ 2 * ‖v‖ := by
  have h := norm_log_one_add_sub_le_sq hv
  have : ‖Complex.log (1 + v)‖ ≤ ‖Complex.log (1 + v) - v‖ + ‖v‖ := by
    have := norm_add_le (Complex.log (1 + v) - v) v; simpa using this
  nlinarith [norm_nonneg v]

theorem norm_exp_half_sq_mul_I (z : ℂ) :
    ‖cexp ((π : ℂ) / 2 * z ^ 2 * I)‖ = Real.exp (-(π * (z.re * z.im))) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [mul_re, mul_im, div_re, div_im, ofReal_re, ofReal_im, I_re, I_im, sq]
  norm_num
  ring

/-- The zero equation of `C`: `2C − 1 = e^{−iw}(if − g) − e^{iw}(if + g)`. -/
theorem fresnelC_zero_eq {z : ℂ} (hz : fresnelC z = 0) :
    cexp (-((π : ℂ) / 2 * z ^ 2) * I) * (I * fresnelAuxF z - fresnelAuxG z) =
      -1 + cexp ((π : ℂ) / 2 * z ^ 2 * I) * (I * fresnelAuxF z + fresnelAuxG z) := by
  have h := dlmf_7_5_3 z
  rw [hz] at h
  have hs := Complex.two_sin (x := (π : ℂ) / 2 * z ^ 2)
  have hc := Complex.two_cos (x := (π : ℂ) / 2 * z ^ 2)
  linear_combination (-2) * h - fresnelAuxF z * hs + fresnelAuxG z * hc

/-- The zero equation of `S`: `2S − 1 = −e^{−iw}(f + ig) − e^{iw}(f − ig)`. -/
theorem fresnelS_zero_eq {z : ℂ} (hz : fresnelS z = 0) :
    cexp (-((π : ℂ) / 2 * z ^ 2) * I) * (fresnelAuxF z + I * fresnelAuxG z) =
      1 - cexp ((π : ℂ) / 2 * z ^ 2 * I) * (fresnelAuxF z - I * fresnelAuxG z) := by
  have h := dlmf_7_5_4 z
  rw [hz] at h
  have hs := Complex.two_sin (x := (π : ℂ) / 2 * z ^ 2)
  have hc := Complex.two_cos (x := (π : ℂ) / 2 * z ^ 2)
  linear_combination 2 * h - fresnelAuxF z * hc - fresnelAuxG z * hs

theorem one_add_ne_zero_of_norm {v : ℂ} (hv : ‖v‖ ≤ 1 / 2) : 1 + v ≠ 0 := fun e => by
  have : v = -1 := by linear_combination e
  rw [this, norm_neg, norm_one] at hv; norm_num at hv

/-- **Generic localization.** From the zero equation `e^{−iw}(1 + h) = c πz (1 − e^{iw}B)`,
`c = e^{iπδ/2}`, `B = c(1 + h′)/(πz)`, with `0 < ℑz < ℜz` and `h, h′, B` small: there is `k ∈ ℤ`
with `|z² − (4k − δ) − iα(ρ) + (2/π) ph z − q/z²| ≤ (4 + K₀)/ρ⁴`. -/
theorem fres_loc_generic {z h h' B : ℂ} {δ K₀ : ℝ} (hy : 0 < z.im) (hxy : z.im < z.re)
    (hρ : 8 ≤ ‖z‖) (hh : ‖h‖ ≤ 1 / ‖z‖ ^ 2) (hh' : ‖h'‖ ≤ 1 / ‖z‖ ^ 2)
    (hhq : ‖h - I / (π * z ^ 2)‖ ≤ K₀ / ‖z‖ ^ 4) (hB : ‖B‖ ≤ 1 / ‖z‖)
    (hBq : B = cexp (((π * δ / 2 : ℝ) : ℂ) * I) * (1 + h') / (π * z))
    (hzero : cexp (-((π : ℂ) / 2 * z ^ 2) * I) * (1 + h) =
      cexp (((π * δ / 2 : ℝ) : ℂ) * I) * π * z * (1 - cexp ((π : ℂ) / 2 * z ^ 2 * I) * B)) :
    ∃ k : ℤ, ‖z ^ 2 - ((4 * k - δ : ℝ) : ℂ) - (fresAlpha ‖z‖ : ℂ) * I + ((2 / π * arg z : ℝ) : ℂ) -
      (((2 / π ^ 2 : ℝ) : ℂ) - ((2 / π ^ 3 : ℝ) : ℂ) * I) / z ^ 2‖ ≤ (4 + K₀) / ‖z‖ ^ 4 := by
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  set ρ := ‖z‖ with hρdef
  have hρ0 : 0 < ρ := by linarith
  set c := cexp (((π * δ / 2 : ℝ) : ℂ) * I) with hc
  have hc0 : c ≠ 0 := Complex.exp_ne_zero _
  set ep := cexp ((π : ℂ) / 2 * z ^ 2 * I) with hep_def
  set em := cexp (-((π : ℂ) / 2 * z ^ 2) * I) with hem_def
  have hepem : ep * em = 1 := by
    rw [hep_def, hem_def, ← Complex.exp_add, show (π : ℂ) / 2 * z ^ 2 * I +
      -((π : ℂ) / 2 * z ^ 2) * I = 0 by ring, Complex.exp_zero]
  have hep : ‖ep‖ ≤ 1 := by
    rw [hep_def, norm_exp_half_sq_mul_I]
    exact Real.exp_le_one_iff.2 (by have := mul_pos (by linarith : 0 < z.re) hy; nlinarith)
  have hr1 : 1 / ρ ≤ 1 / 8 := by rw [div_le_div_iff₀ hρ0 (by norm_num)]; linarith
  have hr2 : 1 / ρ ^ 2 ≤ 1 / 64 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hr4 : (1 / ρ ^ 2) ^ 2 = 1 / ρ ^ 4 := by ring
  set u := ep * B with hu_def
  have hu : ‖u‖ ≤ 1 / ρ := by
    rw [hu_def, norm_mul]
    calc ‖ep‖ * ‖B‖ ≤ 1 * (1 / ρ) := by gcongr
      _ = 1 / ρ := one_mul _
  have hu2 : ‖-u‖ ≤ 1 / 2 := by rw [norm_neg]; linarith
  have hh2 : ‖h‖ ≤ 1 / 2 := by linarith
  have h1u := one_add_ne_zero_of_norm hu2
  have h1h := one_add_ne_zero_of_norm hh2
  set E := Complex.log (1 + -u) - Complex.log (1 + h) with hE_def
  have hexpE : cexp E = (1 + -u) / (1 + h) := by
    rw [hE_def, Complex.exp_sub, Complex.exp_log h1u, Complex.exp_log h1h]
  set L₀ : ℂ := (Real.log (π * ρ) : ℂ) + ((arg z + π * δ / 2 : ℝ) : ℂ) * I with hL₀_def
  have hL₀ : cexp L₀ = c * π * z := by
    have hz' := norm_mul_exp_arg_mul_I z
    rw [hL₀_def, Complex.exp_add, ← ofReal_exp, Real.exp_log (by positivity),
      show ((arg z + π * δ / 2 : ℝ) : ℂ) * I = (arg z : ℂ) * I + ((π * δ / 2 : ℝ) : ℂ) * I by
        push_cast; ring, Complex.exp_add, hc]
    conv_rhs => rw [← hz']
    push_cast; ring
  have key : em = cexp (L₀ + E) := by
    rw [Complex.exp_add, hL₀, hexpE, ← mul_div_assoc, eq_div_iff h1h, hzero, hu_def]
    ring
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 key
  have hexpE0 : cexp E ≠ 0 := Complex.exp_ne_zero _
  have hu_eq : u = (1 + h') * cexp (-E) / (π ^ 2 * z ^ 2) := by
    have h2 : ep * (c * π * z * cexp E) = 1 := by rw [← hL₀, ← Complex.exp_add, ← key, hepem]
    have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
    calc u = ep * (c * (1 + h') / (π * z)) := by rw [hu_def, hBq]
      _ = (1 + h') * (ep * (c * π * z * cexp E)) * cexp (-E) / (π ^ 2 * z ^ 2) := by
          rw [Complex.exp_neg]; field_simp
      _ = (1 + h') * cexp (-E) / (π ^ 2 * z ^ 2) := by rw [h2, mul_one]
  -- crude bound on `E`
  have hlog1 := norm_log_one_add_le hu2
  have hlog2 := norm_log_one_add_le hh2
  rw [norm_neg] at hlog1
  have hEn : ‖E‖ ≤ ‖Complex.log (1 + -u)‖ + ‖Complex.log (1 + h)‖ := norm_sub_le _ _
  have hE1 : ‖E‖ ≤ 3 / 8 := by linarith
  have hexpm1 : ‖cexp (-E) - 1‖ ≤ 2 * ‖E‖ := by
    have := Complex.norm_exp_sub_one_le (x := -E) (by rw [norm_neg]; linarith)
    rwa [norm_neg] at this
  have hexpm : ‖cexp (-E)‖ ≤ 7 / 4 := by
    have := norm_sub_norm_le (cexp (-E)) 1; rw [norm_one] at this; linarith
  have hh'n : ‖1 + h'‖ ≤ 65 / 64 := by
    refine (norm_add_le _ _).trans ?_; rw [norm_one]; linarith
  have hπ2 : (9 : ℝ) ≤ π ^ 2 := by nlinarith
  have hnz2 : ‖(π : ℂ) ^ 2 * z ^ 2‖ = π ^ 2 * ρ ^ 2 := by
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hπ]
  have hu' : ‖u‖ ≤ 1 / ρ ^ 2 := by
    rw [hu_eq, norm_div, norm_mul, hnz2, div_le_div_iff₀ (by positivity) (by positivity)]
    have : ‖1 + h'‖ * ‖cexp (-E)‖ ≤ 65 / 64 * (7 / 4) := by gcongr
    nlinarith [pow_pos hρ0 2]
  have hE2 : ‖E‖ ≤ 4 / ρ ^ 2 := by
    have e : 4 / ρ ^ 2 = 2 * (1 / ρ ^ 2) + 2 * (1 / ρ ^ 2) := by ring
    linarith
  -- second-order bounds
  have hEuh : ‖E + u + h‖ ≤ 2 / ρ ^ 4 := by
    have e : E + u + h = (Complex.log (1 + -u) - -u) - (Complex.log (1 + h) - h) := by
      rw [hE_def]; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have a1 := norm_log_one_add_sub_le_sq hu2
    have a2 := norm_log_one_add_sub_le_sq hh2
    rw [norm_neg] at a1
    have b1 : ‖u‖ ^ 2 ≤ (1 / ρ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu' 2
    have b2 : ‖h‖ ^ 2 ≤ (1 / ρ ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hh 2
    rw [hr4] at b1 b2
    have : 2 / ρ ^ 4 = 1 / ρ ^ 4 + 1 / ρ ^ 4 := by ring
    linarith
  have hu1 : ‖u - 1 / (π ^ 2 * z ^ 2)‖ ≤ 2 / ρ ^ 4 := by
    have e : u - 1 / (π ^ 2 * z ^ 2) =
        ((1 + h') * (cexp (-E) - 1) + h') / (π ^ 2 * z ^ 2) := by rw [hu_eq]; ring
    have hnum : ‖(1 + h') * (cexp (-E) - 1) + h'‖ ≤ 10 / ρ ^ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have : ‖1 + h'‖ * ‖cexp (-E) - 1‖ ≤ 65 / 64 * (2 * (4 / ρ ^ 2)) := by
        gcongr; linarith
      have : 65 / 64 * (2 * (4 / ρ ^ 2)) + 1 / ρ ^ 2 ≤ 10 / ρ ^ 2 := by
        have e1 : 65 / 64 * (2 * (4 / ρ ^ 2)) + 1 / ρ ^ 2 = (65 / 8 + 1) / ρ ^ 2 := by ring
        rw [e1]
        gcongr
        norm_num
      linarith
    rw [e, norm_div, hnz2, div_le_div_iff₀ (by positivity) (by positivity)]
    have : ‖(1 + h') * (cexp (-E) - 1) + h'‖ * ρ ^ 2 ≤ 10 := by
      rw [le_div_iff₀ (by positivity)] at hnum; exact hnum
    have h4 : ρ ^ 4 = ρ ^ 2 * ρ ^ 2 := by ring
    rw [h4]
    nlinarith [pow_pos hρ0 2]
  have htot : ‖E + 1 / (π ^ 2 * z ^ 2) + I / (π * z ^ 2)‖ ≤ (4 + K₀) / ρ ^ 4 := by
    have e : E + 1 / (π ^ 2 * z ^ 2) + I / (π * z ^ 2) =
        (E + u + h) - (u - 1 / (π ^ 2 * z ^ 2)) - (h - I / (π * z ^ 2)) := by ring
    rw [e]
    have a1 := norm_sub_le (E + u + h - (u - 1 / (π ^ 2 * z ^ 2))) (h - I / (π * z ^ 2))
    have a2 := norm_sub_le (E + u + h) (u - 1 / (π ^ 2 * z ^ 2))
    have : (4 + K₀) / ρ ^ 4 = 2 / ρ ^ 4 + 2 / ρ ^ 4 + K₀ / ρ ^ 4 := by ring
    linarith
  -- the final identity
  refine ⟨-n, ?_⟩
  have hs : z ^ 2 - ((4 * ((-n : ℤ) : ℝ) - δ : ℝ) : ℂ) - (fresAlpha ρ : ℂ) * I +
      ((2 / π * arg z : ℝ) : ℂ) - (((2 / π ^ 2 : ℝ) : ℂ) - ((2 / π ^ 3 : ℝ) : ℂ) * I) / z ^ 2 =
      (2 * I / π) * (E + 1 / (π ^ 2 * z ^ 2) + I / (π * z ^ 2)) := by
    have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
    rw [hL₀_def] at hn
    unfold fresAlpha
    push_cast at hn ⊢
    field_simp
    linear_combination (2 * I * π ^ 2 * z ^ 2) * hn +
      (π ^ 3 * z ^ 4 + 4 * n * π ^ 3 * z ^ 2 + δ * π ^ 3 * z ^ 2 + 2 * π ^ 2 * arg z * z ^ 2 -
        2 * π) * I_sq
  rw [hs, norm_mul]
  have hn2 : ‖(2 : ℂ) * I / π‖ = 2 / π := by
    rw [norm_div, norm_mul, norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hπ]; norm_num
  rw [hn2]
  have h2π : 2 / π ≤ 1 := by rw [div_le_one hπ]; linarith
  calc 2 / π * ‖E + 1 / (π ^ 2 * z ^ 2) + I / (π * z ^ 2)‖ ≤ 1 * ((4 + K₀) / ρ ^ 4) := by
        gcongr
      _ = (4 + K₀) / ρ ^ 4 := one_mul _

theorem cexp_pi_half_mul_I : cexp (((π * 1 / 2 : ℝ) : ℂ) * I) = I := by
  rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, show π * 1 / 2 = π / 2 by ring,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

theorem cexp_zero_half_mul_I : cexp (((π * 0 / 2 : ℝ) : ℂ) * I) = 1 := by simp

/-- The small quantities of the zero equations, for `0 < ℑz < ℜz` and `|z| ≥ R`. -/
theorem fres_small : ∃ R K : ℝ, 8 ≤ R ∧ 0 ≤ K ∧ ∀ z : ℂ, 0 < z.im → z.im < z.re → R ≤ ‖z‖ →
    ‖π * z * fresnelAuxF z + I * π * z * fresnelAuxG z - 1‖ ≤ 1 / ‖z‖ ^ 2 ∧
    ‖π * z * fresnelAuxF z - I * π * z * fresnelAuxG z - 1‖ ≤ 1 / ‖z‖ ^ 2 ∧
    ‖(π * z * fresnelAuxF z + I * π * z * fresnelAuxG z - 1) - I / (π * z ^ 2)‖ ≤
      K / ‖z‖ ^ 4 ∧
    ‖fresnelAuxF z‖ + ‖fresnelAuxG z‖ ≤ 1 / ‖z‖ := by
  obtain ⟨K₁, hK₁, hb⟩ := norm_eps_le
  refine ⟨max 8 (16 * K₁), 2 * K₁, le_max_left _ _, by positivity, fun z hy hxy hR => ?_⟩
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  set ρ := ‖z‖ with hρdef
  have hρ8 : 8 ≤ ρ := (le_max_left _ _).trans hR
  have hρK : 16 * K₁ ≤ ρ := (le_max_right _ _).trans hR
  have hρ0 : 0 < ρ := by linarith
  have hz0 : z ≠ 0 := norm_pos_iff.1 hρ0
  have harg : |arg z| ≤ π / 4 := abs_arg_le_pi_div_four_of (by rw [abs_of_pos hy]; exact hxy.le)
  obtain ⟨hεf, hεg⟩ := hb z hz0 harg
  rw [← hρdef] at hεf hεg
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
  -- `K₁/ρ² ≤ 1/16`
  have hK2 : K₁ / ρ ^ 2 ≤ 1 / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hK4 : K₁ / ρ ^ 4 ≤ 1 / 16 * (1 / ρ ^ 2) := by
    have : K₁ / ρ ^ 4 = K₁ / ρ ^ 2 * (1 / ρ ^ 2) := by field_simp
    rw [this]; gcongr
  have hεf' : ‖epsF z‖ ≤ 1 / 16 := by
    refine hεf.trans (hK4.trans ?_)
    have : 1 / ρ ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    nlinarith
  have hεg' : ‖epsG z‖ ≤ 1 / 16 := by
    refine hεg.trans (hK4.trans ?_)
    have : 1 / ρ ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    nlinarith
  have hF : π * z * fresnelAuxF z = 1 + epsF z := by
    rw [fresnelAuxF_eq_eps hz0]; field_simp
  have hG : I * π * z * fresnelAuxG z = I * (1 + epsG z) / (π * z ^ 2) := by
    rw [fresnelAuxG_eq_eps hz0]; field_simp
  have hnz2 : ‖(π : ℂ) * z ^ 2‖ = π * ρ ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hπ]
  have hGn : ‖I * (1 + epsG z) / (π * z ^ 2)‖ ≤ 17 / 48 * (1 / ρ ^ 2) := by
    rw [norm_div, norm_mul, norm_I, one_mul, hnz2]
    have : ‖1 + epsG z‖ ≤ 17 / 16 := by
      refine (norm_add_le _ _).trans ?_; rw [norm_one]; linarith
    rw [div_le_iff₀ (by positivity)]
    have : 17 / 48 * (1 / ρ ^ 2) * (π * ρ ^ 2) = 17 / 48 * π := by field_simp
    rw [this]; nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hF, hG, show 1 + epsF z + I * (1 + epsG z) / (π * z ^ 2) - 1 =
      epsF z + I * (1 + epsG z) / (π * z ^ 2) by ring]
    refine (norm_add_le _ _).trans ?_
    have := hεf.trans hK4
    have : 0 ≤ 1 / ρ ^ 2 := by positivity
    linarith
  · rw [hF, hG, show 1 + epsF z - I * (1 + epsG z) / (π * z ^ 2) - 1 =
        epsF z - I * (1 + epsG z) / (π * z ^ 2) by ring]
    refine (norm_sub_le _ _).trans ?_
    have := hεf.trans hK4
    have : 0 ≤ 1 / ρ ^ 2 := by positivity
    linarith
  · rw [hF, hG, show 1 + epsF z + I * (1 + epsG z) / (π * z ^ 2) - 1 - I / (π * z ^ 2) =
      epsF z + I * epsG z / (π * z ^ 2) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_mul, norm_I, one_mul, hnz2]
    have h1 : ‖epsG z‖ / (π * ρ ^ 2) ≤ K₁ / ρ ^ 4 := by
      rw [div_le_iff₀ (by positivity)]
      have : K₁ / ρ ^ 4 * (π * ρ ^ 2) = K₁ / ρ ^ 2 * π := by field_simp
      rw [this]
      have : ‖epsG z‖ ≤ K₁ / ρ ^ 2 * 1 := by
        refine hεg.trans ?_
        have : K₁ / ρ ^ 4 = K₁ / ρ ^ 2 * (1 / ρ ^ 2) := by field_simp
        rw [this]
        have : 1 / ρ ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
        gcongr
      nlinarith [div_nonneg hK₁ (by positivity : (0 : ℝ) ≤ ρ ^ 2)]
    have : 2 * K₁ / ρ ^ 4 = K₁ / ρ ^ 4 + K₁ / ρ ^ 4 := by ring
    linarith
  · rw [fresnelAuxF_eq_eps hz0, fresnelAuxG_eq_eps hz0, norm_div, norm_div, norm_mul, norm_mul,
      norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hπ]
    have h1 : ‖1 + epsF z‖ ≤ 17 / 16 := by
      refine (norm_add_le _ _).trans ?_; rw [norm_one]; linarith
    have h2 : ‖1 + epsG z‖ ≤ 17 / 16 := by
      refine (norm_add_le _ _).trans ?_; rw [norm_one]; linarith
    have hd1 : 3 * ρ ≤ π * ρ := by nlinarith
    have hd2 : 9 * ρ ≤ π ^ 2 * ρ ^ 3 := by
      have : ρ ≤ ρ ^ 3 := by nlinarith
      have : 9 ≤ π ^ 2 := by nlinarith
      nlinarith
    have t1 : ‖1 + epsF z‖ / (π * ρ) ≤ 17 / 16 / (3 * ρ) :=
      div_le_div₀ (by norm_num) h1 (by positivity) hd1
    have t2 : ‖1 + epsG z‖ / (π ^ 2 * ρ ^ 3) ≤ 17 / 16 / (9 * ρ) :=
      div_le_div₀ (by norm_num) h2 (by positivity) hd2
    calc ‖1 + epsF z‖ / (π * ρ) + ‖1 + epsG z‖ / (π ^ 2 * ρ ^ 3) ≤
        17 / 16 / (3 * ρ) + 17 / 16 / (9 * ρ) := add_le_add t1 t2
      _ ≤ 1 / ρ := by
          rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
            hρ0]
          nlinarith

/-- **Localization for `C`.** -/
theorem fresnelC_loc : ∃ R K : ℝ, 8 ≤ R ∧ 0 ≤ K ∧ ∀ z : ℂ, 0 < z.im → z.im < z.re →
    R ≤ ‖z‖ → fresnelC z = 0 → ∃ k : ℤ,
      ‖z ^ 2 - ((4 * k - 1 : ℝ) : ℂ) - (fresAlpha ‖z‖ : ℂ) * I + ((2 / π * arg z : ℝ) : ℂ) -
        (((2 / π ^ 2 : ℝ) : ℂ) - ((2 / π ^ 3 : ℝ) : ℂ) * I) / z ^ 2‖ ≤ K / ‖z‖ ^ 4 := by
  obtain ⟨R, K, hR, hK, hs⟩ := fres_small
  refine ⟨R, 4 + K, hR, by positivity, fun z hy hxy hRz hz => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hs z hy hxy hRz
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have hZ := fresnelC_zero_eq hz
  refine fres_loc_generic (δ := 1) (B := I * fresnelAuxF z + fresnelAuxG z) hy hxy (hR.trans hRz)
    h1 h2 h3 ((norm_add_le _ _).trans (by rw [norm_mul, norm_I, one_mul]; exact h4)) ?_ ?_
  · rw [cexp_pi_half_mul_I, eq_div_iff (mul_ne_zero hπ0 hz0)]
    linear_combination (π * z * fresnelAuxG z) * I_sq
  · rw [cexp_pi_half_mul_I]
    linear_combination (-I * π * z) * hZ + (π * z * cexp (-((π : ℂ) / 2 * z ^ 2) * I) *
      fresnelAuxF z) * I_sq

/-- **Localization for `S`.** -/
theorem fresnelS_loc : ∃ R K : ℝ, 8 ≤ R ∧ 0 ≤ K ∧ ∀ z : ℂ, 0 < z.im → z.im < z.re →
    R ≤ ‖z‖ → fresnelS z = 0 → ∃ k : ℤ,
      ‖z ^ 2 - ((4 * k - 0 : ℝ) : ℂ) - (fresAlpha ‖z‖ : ℂ) * I + ((2 / π * arg z : ℝ) : ℂ) -
        (((2 / π ^ 2 : ℝ) : ℂ) - ((2 / π ^ 3 : ℝ) : ℂ) * I) / z ^ 2‖ ≤ K / ‖z‖ ^ 4 := by
  obtain ⟨R, K, hR, hK, hs⟩ := fres_small
  refine ⟨R, 4 + K, hR, by positivity, fun z hy hxy hRz hz => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hs z hy hxy hRz
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have hZ := fresnelS_zero_eq hz
  refine fres_loc_generic (δ := 0) (B := fresnelAuxF z - I * fresnelAuxG z) hy hxy (hR.trans hRz)
    h1 h2 h3 ((norm_sub_le _ _).trans (by rw [norm_mul, norm_I, one_mul]; exact h4)) ?_ ?_
  · rw [cexp_zero_half_mul_I, eq_div_iff (mul_ne_zero hπ0 hz0)]; ring
  · rw [cexp_zero_half_mul_I]
    linear_combination (π * z) * hZ

end Azurite.DLMF
