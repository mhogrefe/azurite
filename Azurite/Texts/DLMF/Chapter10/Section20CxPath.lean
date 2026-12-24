/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxData
public import Azurite.Texts.DLMF.Chapter10.Section20CxVolterra

@[expose] public section

/-!
# Paths for the error bounds of §10.20(ii)

`log F(z) = log|z| + (1 − log 2) + O(|z|²)` with `|O(|z|²)| ≤ 2|z|²` for every `z ≠ 0`
(`log_kapF_approx`: `(1 − w)(1 + w) = z²`, `|1 + w| ≥ 1`), so on a circle `|z| = r` the Kapteyn
modulus varies by at most the factor `e^{4r²}` (`log_kapF_circle`).
-/

open Filter Topology Set Complex
open scoped Real

namespace Azurite.DLMF

theorem one_le_norm_one_add_cw (z : ℂ) : 1 ≤ ‖1 + cw z‖ := by
  have h := Complex.re_le_norm (1 + cw z)
  have : 0 ≤ (cw z).re := zero_le_re_cpow_half _
  simp only [add_re, one_re] at h
  linarith

theorem norm_cw_sub_one_le (z : ℂ) : ‖cw z - 1‖ ≤ ‖z‖ ^ 2 := by
  have hs := cw_sq z
  have h1 := one_le_norm_one_add_cw z
  have e : (cw z - 1) * (1 + cw z) = -z ^ 2 := by linear_combination hs
  have : ‖cw z - 1‖ * ‖1 + cw z‖ = ‖z‖ ^ 2 := by
    rw [← norm_mul, e, norm_neg, norm_pow]
  nlinarith [norm_nonneg (cw z - 1)]

/-- `|log a − log b| ≤ |a − b|` for `a, b ≥ 1`. -/
theorem abs_log_sub_log_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]; exact this hb ha (le_of_not_ge hab)
  rw [abs_of_nonneg (by linarith [Real.log_le_log (by linarith) hab]), abs_of_nonneg (by linarith),
    ← Real.log_div (by linarith) (by linarith)]
  have := Real.log_le_sub_one_of_pos (x := a / b) (by positivity)
  have h : a / b - 1 ≤ a - b := by
    rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- **`log F(z) = log|z| + 1 − log 2 + O(|z|²)`**, with explicit `2|z|²`. -/
theorem log_kapF_approx {z : ℂ} (hz : z ≠ 0) :
    |Real.log (kapF z) - (Real.log ‖z‖ + (1 - Real.log 2))| ≤ 2 * ‖z‖ ^ 2 := by
  have h1 := one_le_norm_one_add_cw z
  have hw := norm_cw_sub_one_le z
  have hre : |(cw z).re - 1| ≤ ‖z‖ ^ 2 := by
    have := Complex.abs_re_le_norm (cw z - 1); simp only [sub_re, one_re] at this; linarith
  have hlog : |Real.log ‖1 + cw z‖ - Real.log 2| ≤ ‖z‖ ^ 2 := by
    refine (abs_log_sub_log_le h1 (by norm_num)).trans ?_
    have := abs_norm_sub_norm_le (1 + cw z) 2
    rw [show (1 + cw z) - 2 = cw z - 1 by ring, show ‖(2 : ℂ)‖ = 2 by simp] at this
    linarith
  rw [kapF_eq, Real.log_div (by positivity) (by linarith), Real.log_mul (norm_ne_zero_iff.2 hz)
    (Real.exp_pos _).ne', Real.log_exp]
  have := abs_sub_le ((cw z).re - Real.log ‖1 + cw z‖) ((cw z).re - Real.log 2) (1 - Real.log 2)
  rw [abs_le] at hre hlog ⊢
  constructor <;> nlinarith [hre.1, hre.2, hlog.1, hlog.2]

/-- **On a circle the Kapteyn modulus varies by at most `e^{4r²}`.** -/
theorem log_kapF_circle {z z' : ℂ} (hz : z ≠ 0) (h : ‖z'‖ = ‖z‖) :
    Real.log (kapF z') ≤ Real.log (kapF z) + 4 * ‖z‖ ^ 2 := by
  have hz' : z' ≠ 0 := norm_ne_zero_iff.1 (h ▸ norm_ne_zero_iff.2 hz)
  have a := log_kapF_approx hz
  have b := log_kapF_approx hz'
  rw [h] at b
  rw [abs_le] at a b
  linarith [a.1, b.2]

/-! ### The radial-then-arc path -/

/-- Radius: from `r₀` (`t ≤ 0`) to `r₁` (`t ≥ 1`). -/
noncomputable def pathRho (r₀ r₁ t : ℝ) : ℝ := r₀ + (r₁ - r₀) * Real.smoothTransition t

/-- Angle: `θ₀` (`t ≤ 1`) to `0` (`t ≥ 2`). -/
noncomputable def pathTheta (θ₀ t : ℝ) : ℝ := θ₀ * (1 - Real.smoothTransition (t - 1))

/-- The path `z(t) = ρ(t)e^{iΘ(t)}`: radially from `r₀e^{iθ₀}` to `r₁e^{iθ₀}`, then along the circle
`|z| = r₁` to `r₁`. -/
noncomputable def radArc (r₀ r₁ θ₀ t : ℝ) : ℂ := (pathRho r₀ r₁ t : ℂ) * cexp (pathTheta θ₀ t * I)

theorem pathRho_mem {r₀ r₁ : ℝ} (h : r₁ ≤ r₀) (t : ℝ) :
    r₁ ≤ pathRho r₀ r₁ t ∧ pathRho r₀ r₁ t ≤ r₀ := by
  have h0 := Real.smoothTransition.nonneg t
  have h1 := Real.smoothTransition.le_one t
  unfold pathRho; constructor <;> nlinarith

theorem pathRho_anti {r₀ r₁ : ℝ} (h : r₁ ≤ r₀) {s σ : ℝ} (hsσ : s ≤ σ) :
    pathRho r₀ r₁ σ ≤ pathRho r₀ r₁ s := by
  have := Real.smoothTransition.monotone hsσ
  unfold pathRho; nlinarith

theorem pathRho_of_one_le {r₀ r₁ t : ℝ} (ht : 1 ≤ t) : pathRho r₀ r₁ t = r₁ := by
  simp [pathRho, Real.smoothTransition.one_of_one_le ht]

theorem pathTheta_of_le_one {θ₀ t : ℝ} (ht : t ≤ 1) : pathTheta θ₀ t = θ₀ := by
  simp [pathTheta, Real.smoothTransition.zero_of_nonpos (by linarith : t - 1 ≤ 0)]

theorem pathTheta_mem {θ₀ : ℝ} (hθ : 0 ≤ θ₀) (t : ℝ) :
    0 ≤ pathTheta θ₀ t ∧ pathTheta θ₀ t ≤ θ₀ := by
  have h0 := Real.smoothTransition.nonneg (t - 1)
  have h1 := Real.smoothTransition.le_one (t - 1)
  unfold pathTheta; constructor <;> nlinarith

theorem norm_radArc {r₀ r₁ θ₀ : ℝ} (h0 : 0 < r₁) (h : r₁ ≤ r₀) (t : ℝ) :
    ‖radArc r₀ r₁ θ₀ t‖ = pathRho r₀ r₁ t := by
  rw [radArc, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [(pathRho_mem h t).1])]

theorem radArc_zero (r₀ r₁ θ₀ : ℝ) : radArc r₀ r₁ θ₀ 0 = r₀ * cexp (θ₀ * I) := by
  simp [radArc, pathRho, pathTheta, Real.smoothTransition.zero,
    Real.smoothTransition.zero_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]

theorem radArc_of_two_le {r₀ r₁ θ₀ t : ℝ} (ht : 2 ≤ t) : radArc r₀ r₁ θ₀ t = r₁ := by
  simp [radArc, pathRho_of_one_le (by linarith : (1 : ℝ) ≤ t), pathTheta,
    Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ t - 1)]

theorem radArc_im_nonneg {r₀ r₁ θ₀ : ℝ} (h0 : 0 < r₁) (h : r₁ ≤ r₀) (hθ : 0 ≤ θ₀) (hθπ : θ₀ < π)
    (t : ℝ) : 0 ≤ (radArc r₀ r₁ θ₀ t).im := by
  obtain ⟨a, b⟩ := pathTheta_mem hθ t
  have hρ := (pathRho_mem h t).1
  rw [radArc, Complex.mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im]
  exact mul_nonneg (by linarith) (Real.sin_nonneg_of_nonneg_of_le_pi a (by linarith))

theorem radArc_mem_slitPlane {r₀ r₁ θ₀ : ℝ} (h0 : 0 < r₁) (h : r₁ ≤ r₀) (hθ : 0 ≤ θ₀)
    (hθπ : θ₀ < π) (t : ℝ) : radArc r₀ r₁ θ₀ t ∈ slitPlane := by
  obtain ⟨a, b⟩ := pathTheta_mem hθ t
  have hρ := (pathRho_mem h t).1
  rw [mem_slitPlane_iff]
  rcases a.eq_or_lt with ha | ha
  · left
    rw [radArc, ← ha]; simp; linarith
  · right
    rw [radArc, Complex.mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im]
    exact (mul_pos (by linarith) (Real.sin_pos_of_pos_of_lt_pi ha (by linarith))).ne'

/-- **Along the path, `F` increases by at most `e^{4r₁²}`.** -/
theorem log_kapF_radArc {r₀ r₁ θ₀ : ℝ} (h0 : 0 < r₁) (h : r₁ ≤ r₀) {s σ : ℝ} (hsσ : s ≤ σ) :
    Real.log (kapF (radArc r₀ r₁ θ₀ σ)) ≤ Real.log (kapF (radArc r₀ r₁ θ₀ s)) + 4 * r₁ ^ 2 := by
  set ρs := pathRho r₀ r₁ s
  set ρσ := pathRho r₀ r₁ σ
  have hρs := (pathRho_mem h s).1
  have hρσ := (pathRho_mem h σ).1
  have hle : ρσ ≤ ρs := pathRho_anti h hsσ
  -- `w = ρσ e^{iΘ(s)}`: same angle as `z(s)`, radius of `z(σ)`
  set w : ℂ := (ρσ : ℂ) * cexp (pathTheta θ₀ s * I)
  have hw0 : w ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 (by linarith)) (Complex.exp_ne_zero _)
  have hFw : kapF w ≤ kapF (radArc r₀ r₁ θ₀ s) := by
    have := kapF_le_smul (z := w) (t := ρs / ρσ) (by rw [le_div_iff₀ (by linarith)]; linarith)
    convert this using 2
    simp only [w, radArc]
    rw [← mul_assoc, ← ofReal_mul, div_mul_cancel₀ _ (by linarith)]
  have hlog1 : Real.log (kapF w) ≤ Real.log (kapF (radArc r₀ r₁ θ₀ s)) :=
    Real.log_le_log (kapF_pos hw0) hFw
  have hr : 0 ≤ 4 * r₁ ^ 2 := by positivity
  by_cases hΘ : pathTheta θ₀ σ = pathTheta θ₀ s
  · have : radArc r₀ r₁ θ₀ σ = w := by simp only [radArc, w, hΘ, ρσ]
    rw [this]; linarith
  · -- the angle moved, so `σ > 1` and `ρσ = r₁`
    have hσ1 : 1 ≤ σ := by
      by_contra hc; push Not at hc
      exact hΘ (by rw [pathTheta_of_le_one hc.le, pathTheta_of_le_one (by linarith)])
    have hρ1 : ρσ = r₁ := pathRho_of_one_le hσ1
    have hnorm : ‖radArc r₀ r₁ θ₀ σ‖ = ‖w‖ := by
      rw [norm_radArc h0 h, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    have := log_kapF_circle hw0 hnorm
    have hwn : ‖w‖ = r₁ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg
        (by linarith), hρ1]
    rw [hwn] at this
    linarith

end Azurite.DLMF
