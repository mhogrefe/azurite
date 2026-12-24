/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxHEnv

@[expose] public section

/-!
# `E_H` near `i∞` (fixed `ν`)

In the strip `|ℜw| ≤ 1`, `ℑw = y ≥ 2`: `e^y/2 ≤ F(w) ≤ e^{y+1}` (`kapF_strip`). With
`|H^{(1)}_ν(Z)| ≤ C|Z|^{−1/2}e^{−ℑZ}` (10.17.5, `hankelH1_far`) and `|r|⁴|ζ| = |1 − w²|`
(`norm_rC_pow_four`), `|Ŷ_H(w)| ≤ C envPH(w)` (`besselYHc_far`); with `apprWH_sector_bound`,
`|E_H| ≤ C envPH` there, and by Cauchy's estimate on unit circles `|DE_H(iy)| ≤ C|ζ|^{1/2}envPH(iy)`
(`errEH_far`).
-/

open Filter Topology Set Complex Metric
open scoped Real

namespace Azurite.DLMF

/-- **`F` in the strip `|ℜw| ≤ 1`.** -/
theorem kapF_strip {w : ℂ} (hx : |w.re| ≤ 1) (hy : 2 ≤ w.im) :
    Real.exp w.im / 2 ≤ kapF w ∧ kapF w ≤ Real.exp (w.im + 1) := by
  set x := w.re
  set y := w.im
  have hw0 : w ≠ 0 := by rintro rfl; simp [y] at hy; linarith
  set v := 1 - w ^ 2
  set a := (cw w).re
  have ha0 : 0 ≤ a := zero_le_re_cpow_half _
  have h2a := two_re_sq_of_sq_eq (cw_sq w)
  have hvre : v.re = 1 - x ^ 2 + y ^ 2 := by simp [v, x, y, sq]; ring
  have hnw : ‖w‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hv1 : ‖v‖ ≤ 1 + ‖w‖ ^ 2 := by
    refine (norm_sub_le _ _).trans ?_; rw [norm_one, norm_pow]
  have hvre' : v.re ≤ ‖v‖ := Complex.re_le_norm v
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [abs_nonneg x, sq_abs x]
  have hay : y ≤ a := by
    have : y ^ 2 ≤ a ^ 2 := by nlinarith
    nlinarith
  have hay1 : a ≤ y + 1 := by
    have : a ^ 2 ≤ (y + 1) ^ 2 := by nlinarith
    nlinarith
  have hwy : ‖w‖ ≤ y + 1 := by
    have := Complex.norm_le_abs_re_add_abs_im w
    rw [abs_of_pos (by linarith : (0 : ℝ) < y)] at this; linarith
  have hyw : y ≤ ‖w‖ := by
    have := Complex.abs_im_le_norm w; rwa [abs_of_pos (by linarith : (0 : ℝ) < y)] at this
  have h1w : 1 + y ≤ ‖1 + cw w‖ := by
    have := Complex.re_le_norm (1 + cw w)
    simp only [add_re, one_re] at this; linarith
  have hcw : ‖cw w‖ ≤ 1 + ‖w‖ := by
    have h := norm_cw_sq w
    nlinarith [norm_nonneg (cw w), norm_nonneg w]
  have h1w' : ‖1 + cw w‖ ≤ 2 + ‖w‖ :=
    (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have hpos : 0 < ‖1 + cw w‖ := by linarith
  rw [kapF_eq]
  constructor
  · rw [le_div_iff₀ hpos]
    have he := Real.exp_le_exp.2 hay
    have : Real.exp y / 2 * ‖1 + cw w‖ ≤ Real.exp y / 2 * (2 + ‖w‖) := by gcongr
    have hey := Real.exp_pos y
    nlinarith
  · rw [div_le_iff₀ hpos]
    have he := Real.exp_le_exp.2 hay1
    have hey := Real.exp_pos (y + 1)
    calc ‖w‖ * Real.exp a ≤ (1 + y) * Real.exp (y + 1) := by
          gcongr; linarith
      _ ≤ Real.exp (y + 1) * ‖1 + cw w‖ := by nlinarith

/-- **10.17.5 with no terms**: `|H^{(1)}_ν(Z)| ≤ C|Z|^{−1/2}e^{−ℑZ}` for `ℑZ ≥ 0`, `|Z|` large. -/
theorem hankelH1_far (ν : ℝ) : ∃ C R : ℝ, 0 ≤ C ∧ ∀ Z : ℂ, 0 ≤ Z.im → R ≤ ‖Z‖ →
    ‖hankelH1 ν Z‖ ≤ C * ‖Z‖ ^ (-(1 / 2 : ℝ)) * Real.exp (-Z.im) := by
  obtain ⟨C, R, h⟩ := dlmf_10_17_5 (ν : ℂ) (δ := π / 2) (by positivity) le_rfl 0
  refine ⟨Real.sqrt (2 / π) * |C|, max (Real.exp R) 1, by positivity, fun Z hZ hR => ?_⟩
  have hZ1 : 1 ≤ ‖Z‖ := (le_max_right _ _).trans hR
  have hZ0 : Z ≠ 0 := norm_pos_iff.1 (by linarith)
  have hargl : 0 ≤ arg Z := Complex.arg_nonneg_iff.2 hZ
  have hargu : arg Z ≤ π := Complex.arg_le_pi Z
  have hre : R ≤ (log Z).re := by
    rw [Complex.log_re]
    have := (le_max_left _ _).trans hR
    rw [← Real.log_exp R]; exact Real.log_le_log (Real.exp_pos _) this
  obtain ⟨ρ, hρ, e⟩ := h (log Z) (by rw [Complex.log_im]; linarith [Real.pi_pos])
    (by rw [Complex.log_im]; linarith [Real.pi_pos]) hre
  rw [hankelH1L_log _ hZ0] at e
  rw [e, Complex.exp_log hZ0]
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero, zero_mul] at hρ ⊢
  rw [neg_zero, Real.exp_zero, mul_one] at hρ
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Complex.norm_exp, Complex.norm_exp]
  have h1 : (-(log Z / 2)).re = -(Real.log ‖Z‖ / 2) := by
    simp [Complex.log_re]
  have h2 : (I * hankelOmega ν Z).re = -Z.im := by
    simp [hankelOmega, Complex.mul_re]
  rw [h1, h2]
  have h3 : Real.exp (-(Real.log ‖Z‖ / 2)) = ‖Z‖ ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_def_of_pos (by linarith)]; congr 1; ring
  rw [h3]
  have hρ' : ‖ρ‖ ≤ |C| := hρ.trans (le_abs_self C)
  have : 0 ≤ ‖Z‖ ^ (-(1 / 2 : ℝ)) * Real.exp (-Z.im) := by positivity
  calc Real.sqrt (2 / π) * ‖Z‖ ^ (-(1 / 2 : ℝ)) * Real.exp (-Z.im) * ‖ρ‖
      ≤ Real.sqrt (2 / π) * ‖Z‖ ^ (-(1 / 2 : ℝ)) * Real.exp (-Z.im) * |C| := by gcongr
    _ = _ := by ring

/-- **`|r|⁴|ζ| = |1 − w²|`.** -/
theorem norm_rC_pow_four {w : ℂ} (hw : w ∈ slitPlane) :
    ‖rC w‖ ^ 4 * ‖zetaCut w‖ = ‖1 - w ^ 2‖ := by
  have h1 := rC_sq hw
  have h2 := qCut_sq hw
  have : rC w ^ 4 * zetaCut w = 1 - w ^ 2 := by
    rw [← h2]; linear_combination (rC w ^ 2 * qCut w + 1) * (1 - w ^ 2) * h1
  rw [← norm_pow, ← norm_mul, this]

theorem im_pos_mem_slitPlane {w : ℂ} (h : 0 < w.im) : w ∈ slitPlane :=
  mem_slitPlane_iff.2 (Or.inr h.ne')

/-- `|ζ| ≥ 1` and `|ζ|^{3/2} ∈ [3|w|/4, 3|w|]` for `ℑw > 0`, `|w| ≥ 10⁴`. -/
theorem zeta_far_size {w : ℂ} (h : 0 < w.im) (hw : 10000 ≤ ‖w‖) :
    1 ≤ ‖zetaCut w‖ ∧ 3 / 4 * ‖w‖ ≤ ‖zetaCut w‖ ^ (3 / 2 : ℝ) ∧
      ‖zetaCut w‖ ^ (3 / 2 : ℝ) ≤ 3 * ‖w‖ := by
  have hu : UpPt w := Or.inl h
  obtain ⟨h1, h2⟩ := norm_phiC_far hw
  have e := norm_zetaCut_rpow hu
  refine ⟨one_le_norm_zetaCut hu (by linarith), by rw [e]; linarith, by rw [e]; linarith⟩

/-- **`|Ŷ_H| ≤ C envPH`** in the strip near `i∞`. -/
theorem besselYHc_far {ν : ℝ} (hν : 1 ≤ ν) : ∃ C₁ Y : ℝ, 0 ≤ C₁ ∧ 10000 ≤ Y ∧ ∀ w : ℂ,
    |w.re| ≤ 1 → Y ≤ w.im → ‖besselYHc ν w‖ ≤ C₁ * envPH ν w := by
  obtain ⟨CH, RH, hCH, hH⟩ := hankelH1_far ν
  have hνp : 0 < ν := by linarith
  set c₀ : ℝ := ν ^ (2 / 3 : ℝ)
  have hc₀1 : 1 ≤ c₀ := Real.one_le_rpow hν (by norm_num)
  set K : ℝ := CH * (2 / ν ^ 2) ^ (1 / 4 : ℝ) * (2 * c₀) ^ (1 / 4 : ℝ) * Real.exp ν
  refine ⟨K, max 10000 (RH / ν), by positivity, le_max_left _ _, fun w hx hy => ?_⟩
  have hy1 : 10000 ≤ w.im := (le_max_left _ _).trans hy
  have hyR : RH / ν ≤ w.im := (le_max_right _ _).trans hy
  have him : 0 < w.im := by linarith
  have hyw : w.im ≤ ‖w‖ := (le_abs_self _).trans (Complex.abs_im_le_norm w)
  have hw4 : 10000 ≤ ‖w‖ := by linarith
  have hs := im_pos_mem_slitPlane him
  obtain ⟨hζ1, -, -⟩ := zeta_far_size him hw4
  set s := ‖zetaCut w‖
  have hs0 : 0 < s := by linarith
  -- the Hankel factor
  have hZ : ‖hankelH1 ν ((ν : ℂ) * w)‖ ≤
      CH * (ν * ‖w‖) ^ (-(1 / 2 : ℝ)) * Real.exp (-(ν * w.im)) := by
    have h1 : ‖(ν : ℂ) * w‖ = ν * ‖w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hνp.le]
    have h2 : ((ν : ℂ) * w).im = ν * w.im := by simp
    have := hH ((ν : ℂ) * w) (by rw [h2]; positivity) (by
      rw [h1]; rw [div_le_iff₀ hνp] at hyR; nlinarith)
    rwa [h1, h2] at this
  -- `|r|(ν|w|)^{−1/2} ≤ (2/ν²)^{1/4}s^{−1/4}`
  have hr4 := norm_rC_pow_four hs
  have hvw : ‖1 - w ^ 2‖ ≤ 2 * ‖w‖ ^ 2 := by
    refine (norm_sub_le _ _).trans ?_; rw [norm_one, norm_pow]; nlinarith
  set A := ‖rC w‖ * (ν * ‖w‖) ^ (-(1 / 2 : ℝ))
  set B := (2 / ν ^ 2) ^ (1 / 4 : ℝ) * s ^ (-(1 / 4 : ℝ))
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hAB : A ≤ B := by
    have hw0 : 0 < ‖w‖ := by linarith
    have e1 : ((ν * ‖w‖) ^ (-(1 / 2 : ℝ))) ^ 4 = ((ν * ‖w‖) ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_neg_one,
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have a1 : ((2 / ν ^ 2) ^ (1 / 4 : ℝ)) ^ 4 = 2 / ν ^ 2 := by
      rw [show ((2 / ν ^ 2) ^ (1 / 4 : ℝ)) ^ 4 = ((2 / ν ^ 2) ^ (1 / 4 : ℝ)) ^ ((4 : ℕ) : ℝ) from
        (Real.rpow_natCast _ 4).symm, ← Real.rpow_mul (by positivity)]
      norm_num
    have a2 : (s ^ (-(1 / 4) : ℝ)) ^ 4 = s⁻¹ := by
      rw [show (s ^ (-(1 / 4) : ℝ)) ^ 4 = (s ^ (-(1 / 4) : ℝ)) ^ ((4 : ℕ) : ℝ) from
        (Real.rpow_natCast _ 4).symm, ← Real.rpow_mul hs0.le]
      norm_num [Real.rpow_neg_one]
    have e2 : B ^ 4 = 2 / ν ^ 2 * s⁻¹ := by rw [mul_pow, a1, a2]
    have h4 : A ^ 4 ≤ B ^ 4 := by
      rw [mul_pow, e1, e2]
      have : ‖rC w‖ ^ 4 = ‖1 - w ^ 2‖ / s := by field_simp; linarith
      rw [this, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      field_simp
      nlinarith
    exact (pow_le_pow_iff_left₀ hA0 hB0 (by norm_num)).1 h4
  -- the envelope from below
  have hF := (kapF_strip hx (by linarith)).2
  have hk0 : 0 < kapF w := kapF_pos (by rintro rfl; simp at him)
  have hcs : 1 ≤ c₀ * s := one_le_mul_of_one_le_of_one_le hc₀1 hζ1
  have hcn : ‖cN ν * zetaCut w‖ = c₀ * s := by
    simp only [cN, norm_mul, Complex.norm_real, s]; rw [Real.norm_of_nonneg (by positivity)]
  have hE1 : (2 * c₀ * s) ^ (-(1 / 4 : ℝ)) ≤ (1 + ‖cN ν * zetaCut w‖) ^ (-(1 / 4 : ℝ)) := by
    rw [hcn]; exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have hE2 : Real.exp (-(ν * (w.im + 1))) ≤ (kapF w ^ ν)⁻¹ := by
    rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (by positivity), mul_comm, Real.exp_mul]
    exact Real.rpow_le_rpow hk0.le hF hνp.le
  have hP : (2 * c₀ * s) ^ (-(1 / 4 : ℝ)) * Real.exp (-(ν * (w.im + 1))) ≤ envPH ν w := by
    unfold envPH; gcongr
  have esplit : (2 * c₀ * s) ^ (-(1 / 4 : ℝ)) = (2 * c₀) ^ (-(1 / 4 : ℝ)) * s ^ (-(1 / 4 : ℝ)) :=
    Real.mul_rpow (by positivity) hs0.le
  have hcc : (2 * c₀) ^ (1 / 4 : ℝ) * (2 * c₀) ^ (-(1 / 4 : ℝ)) = 1 := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  rw [besselYHc, besselHsc, norm_mul]
  calc ‖rC w‖ * ‖hankelH1 ν ((ν : ℂ) * w)‖
      ≤ ‖rC w‖ * (CH * (ν * ‖w‖) ^ (-(1 / 2 : ℝ)) * Real.exp (-(ν * w.im))) := by gcongr
    _ = CH * A * Real.exp (-(ν * w.im)) := by simp only [A]; ring
    _ ≤ CH * B * Real.exp (-(ν * w.im)) := by gcongr
    _ = K * ((2 * c₀ * s) ^ (-(1 / 4 : ℝ)) * Real.exp (-(ν * (w.im + 1)))) := by
        rw [esplit]
        simp only [K, B]
        rw [show Real.exp (-(ν * w.im)) = Real.exp ν * Real.exp (-(ν * (w.im + 1))) by
          rw [← Real.exp_add]; ring_nf]
        linear_combination (CH * (2 / ν ^ 2) ^ (1 / 4 : ℝ) * s ^ (-(1 / 4 : ℝ)) * Real.exp ν *
          Real.exp (-(ν * (w.im + 1)))) * hcc.symm
    _ ≤ K * envPH ν w := by gcongr

theorem arg_le_of_strip {w : ℂ} (hx : |w.re| ≤ 1) (hy : 2 ≤ w.im) : arg w ≤ π - π / 4 := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hy; linarith
  have hyw : w.im ≤ ‖w‖ := (le_abs_self _).trans (Complex.abs_im_le_norm w)
  have hw2 : 2 ≤ ‖w‖ := by linarith
  have hc : -(1 / 2) ≤ Real.cos (arg w) := by
    rw [Complex.cos_arg hw0, le_div_iff₀ (by linarith)]
    have := neg_abs_le w.re
    nlinarith
  by_contra hlt
  push Not at hlt
  have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (Complex.arg_le_pi w) hlt
  rw [Real.cos_pi_sub, Real.cos_pi_div_four] at h1
  have : (1 : ℝ) < √2 := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- **`envPH` across unit circles around `iy`.** -/
theorem envPH_circle {ν : ℝ} (hν : 1 ≤ ν) {y : ℝ} (hy : 10001 ≤ y) {w : ℂ}
    (hw : ‖w - (y : ℂ) * I‖ ≤ 1) :
    envPH ν w ≤ (4 : ℝ) ^ (1 / 4 : ℝ) * (2 * Real.exp 2) ^ ν * envPH ν ((y : ℂ) * I) := by
  have hνp : 0 < ν := by linarith
  set z := (y : ℂ) * I
  have hzre : z.re = 0 := by simp [z]
  have hzim : z.im = y := by simp [z]
  have hdre : |w.re| ≤ 1 := by
    have := Complex.abs_re_le_norm (w - z); simp [hzre] at this; linarith
  have hdim : |w.im - y| ≤ 1 := by
    have := Complex.abs_im_le_norm (w - z); simp [hzim] at this; linarith
  have hwim1 : y - 1 ≤ w.im := by linarith [neg_abs_le (w.im - y)]
  have hwim : 0 < w.im := by linarith
  have hzn : ‖z‖ = y := by simp [z, abs_of_pos (by linarith : (0 : ℝ) < y)]
  have hwn : y - 1 ≤ ‖w‖ := hwim1.trans ((le_abs_self _).trans (Complex.abs_im_le_norm w))
  obtain ⟨hζw1, hζw, -⟩ := zeta_far_size hwim (by linarith)
  obtain ⟨hζz1, -, hζz⟩ := zeta_far_size (by rw [hzim]; linarith) (by rw [hzn]; linarith)
  set sw := ‖zetaCut w‖
  set sz := ‖zetaCut z‖
  -- `s_z ≤ 4 s_w`
  have hsz : sz ≤ 4 * sw := by
    have h8 : sz ^ (3 / 2 : ℝ) ≤ (4 * sw) ^ (3 / 2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by linarith),
        show (4 : ℝ) ^ (3 / 2 : ℝ) = 8 by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num]
      rw [hzn] at hζz; nlinarith
    exact (Real.rpow_le_rpow_iff (by linarith) (by linarith) (by norm_num)).1 h8
  set c₀ : ℝ := ν ^ (2 / 3 : ℝ)
  have hc₀ : 0 < c₀ := by positivity
  have hcn : ∀ v : ℂ, ‖cN ν * zetaCut v‖ = c₀ * ‖zetaCut v‖ := fun v => by
    simp only [cN, norm_mul, Complex.norm_real]; rw [Real.norm_of_nonneg hc₀.le]
  have hA : (1 + ‖cN ν * zetaCut w‖) ^ (-(1 / 4 : ℝ)) ≤
      (4 : ℝ) ^ (1 / 4 : ℝ) * (1 + ‖cN ν * zetaCut z‖) ^ (-(1 / 4 : ℝ)) := by
    rw [hcn, hcn]
    have h1 : (1 + c₀ * sz) / 4 ≤ 1 + c₀ * sw := by nlinarith
    calc (1 + c₀ * sw) ^ (-(1 / 4 : ℝ)) ≤ ((1 + c₀ * sz) / 4) ^ (-(1 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
      _ = _ := by
          rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
            div_inv_eq_mul, mul_comm]
  -- the exponential factors
  have hkw := (kapF_strip hdre (by linarith)).1
  have hkz := (kapF_strip (by rw [hzre]; simp) (by rw [hzim]; linarith)).2
  rw [hzim] at hkz
  have hkw0 : 0 < kapF w := lt_of_lt_of_le (by positivity) hkw
  have hkz0 : 0 < kapF z := kapF_pos (by intro h; rw [h] at hzim; simp at hzim; linarith)
  have hB : (kapF w ^ ν)⁻¹ ≤ (2 * Real.exp 2) ^ ν * (kapF z ^ ν)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_eq_div,
      div_le_iff₀ (by positivity), ← Real.mul_rpow (by positivity) hkw0.le]
    refine Real.rpow_le_rpow hkz0.le ?_ hνp.le
    have : Real.exp (y + 1) ≤ 2 * Real.exp 2 * (Real.exp w.im / 2) := by
      rw [show 2 * Real.exp 2 * (Real.exp w.im / 2) = Real.exp (2 + w.im) by
        rw [Real.exp_add]; ring]
      exact Real.exp_le_exp.2 (by linarith)
    calc kapF z ≤ Real.exp (y + 1) := hkz
      _ ≤ 2 * Real.exp 2 * (Real.exp w.im / 2) := this
      _ ≤ 2 * Real.exp 2 * kapF w := by gcongr
  unfold envPH
  calc (1 + ‖cN ν * zetaCut w‖) ^ (-(1 / 4 : ℝ)) * (kapF w ^ ν)⁻¹
      ≤ ((4 : ℝ) ^ (1 / 4 : ℝ) * (1 + ‖cN ν * zetaCut z‖) ^ (-(1 / 4 : ℝ))) *
        ((2 * Real.exp 2) ^ ν * (kapF z ^ ν)⁻¹) := by gcongr
    _ = _ := by ring

/-- **`E_H` and `DE_H` near `i∞`.** -/
theorem errEH_far {ν : ℝ} (hν : 1 ≤ ν) {n : ℕ} (hn : 1 ≤ n) {Λ : ℂ} (hΛ : Λ ≠ 0) :
    ∃ C Y : ℝ, 0 ≤ C ∧ 10002 ≤ Y ∧ ∀ y : ℝ, Y ≤ y →
      ‖errEH ν n Λ ((y : ℂ) * I)‖ ≤ C * envPH ν ((y : ℂ) * I) ∧
      ‖errE1H ν n Λ ((y : ℂ) * I)‖ ≤
        C * Real.sqrt ‖zetaCut ((y : ℂ) * I)‖ * envPH ν ((y : ℂ) * I) := by
  have hνp : 0 < ν := by linarith
  obtain ⟨C₁, Y₁, hC₁, hY₁, hYH⟩ := besselYHc_far hν
  obtain ⟨K, hK, hW⟩ := apprWH_sector_bound n (δ := π / 4) (by positivity)
  set CE := C₁ / ‖Λ‖ + K
  have hCE : 0 ≤ CE := by positivity
  set C₂ := (4 : ℝ) ^ (1 / 4 : ℝ) * (2 * Real.exp 2) ^ ν
  have hC₂ : 1 ≤ C₂ := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (by norm_num) (by norm_num))
    (Real.one_le_rpow (by linarith [Real.add_one_le_exp (2 : ℝ)]) hνp.le)
  have hstrip : ∀ w : ℂ, |w.re| ≤ 1 → Y₁ ≤ w.im → ‖errEH ν n Λ w‖ ≤ CE * envPH ν w := by
    intro w hx hy
    have him : 0 < w.im := by linarith
    have h1 := hYH w hx hy
    have h2 := hW ν hν w (Or.inl him) (arg_le_of_strip hx (by linarith))
    unfold errEH
    calc ‖besselYHc ν w / Λ - apprWH ν n w‖ ≤ ‖besselYHc ν w‖ / ‖Λ‖ + ‖apprWH ν n w‖ := by
          rw [← norm_div]; exact norm_sub_le _ _
      _ ≤ C₁ * envPH ν w / ‖Λ‖ + K * envPH ν w := by gcongr
      _ = CE * envPH ν w := by simp only [CE]; ring
  refine ⟨CE * C₂, max (Y₁ + 1) 10002, by positivity, le_max_right _ _, fun y hy => ?_⟩
  have hy1 : Y₁ + 1 ≤ y := (le_max_left _ _).trans hy
  have hy2 : 10002 ≤ y := (le_max_right _ _).trans hy
  set z := (y : ℂ) * I
  have hzre : z.re = 0 := by simp [z]
  have hzim : z.im = y := by simp [z]
  have hP0 := envPH_nonneg ν z
  have hEz := hstrip z (by rw [hzre]; simp) (by rw [hzim]; linarith)
  refine ⟨hEz.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCE hC₂) hP0), ?_⟩
  -- Cauchy's estimate
  have hball : closedBall z 1 ⊆ slitPlane := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have := Complex.abs_im_le_norm (w - z)
    simp only [sub_im, hzim] at this
    exact im_pos_mem_slitPlane (by linarith [neg_abs_le (w.im - y)])
  have hdc : DiffContOnCl ℂ (errEH ν n Λ) (ball z 1) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball z one_ne_zero]
    exact (differentiableOn_errEH hνp hn Λ).mono hball
  have hsph : ∀ w ∈ sphere z 1, ‖errEH ν n Λ w‖ ≤ CE * C₂ * envPH ν z := by
    intro w hw
    rw [mem_sphere, dist_eq_norm] at hw
    have hre : |w.re| ≤ 1 := by
      have := Complex.abs_re_le_norm (w - z); simp [hzre] at this; linarith
    have him : Y₁ ≤ w.im := by
      have := Complex.abs_im_le_norm (w - z)
      simp only [sub_im, hzim] at this; linarith [neg_abs_le (w.im - y)]
    have hc := envPH_circle hν (y := y) (by linarith) (w := w) (by rw [hw])
    calc ‖errEH ν n Λ w‖ ≤ CE * envPH ν w := hstrip w hre him
      _ ≤ CE * (C₂ * envPH ν z) := by gcongr
      _ = _ := by ring
  have hd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hdc hsph
  rw [div_one] at hd
  -- `DE = −zq E′`
  have hs : z ∈ slitPlane := im_pos_mem_slitPlane (by rw [hzim]; linarith)
  have hder := (hasDerivAt_errEH hνp hn Λ hs).deriv
  have hzq := deriv_zetaCut_eq hs
  have he1 : errE1H ν n Λ z = -(z * qCut z) * deriv (errEH ν n Λ) z := by
    rw [hder]; linear_combination (errE1H ν n Λ z) * hzq
  have hq2 := qCut_sq hs
  have hzqn : ‖z * qCut z‖ ≤ Real.sqrt ‖zetaCut z‖ := by
    rw [Real.le_sqrt (norm_nonneg _) (norm_nonneg _)]
    have hn1 : ‖qCut z‖ ^ 2 * ‖1 - z ^ 2‖ = ‖zetaCut z‖ := by
      rw [← hq2, norm_mul, norm_pow]
    have hzn : ‖z‖ = y := by simp [z, abs_of_pos (by linarith : (0 : ℝ) < y)]
    have hv : ‖z‖ ^ 2 ≤ ‖1 - z ^ 2‖ := by
      have : 1 - z ^ 2 = ((1 + y ^ 2 : ℝ) : ℂ) := by
        simp only [z]; push_cast; ring_nf; rw [I_sq]; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity), hzn]; linarith
    rw [norm_mul, mul_pow]
    calc ‖z‖ ^ 2 * ‖qCut z‖ ^ 2 ≤ ‖1 - z ^ 2‖ * ‖qCut z‖ ^ 2 := by gcongr
      _ = _ := by rw [← hn1]; ring
  rw [he1, norm_mul, norm_neg]
  calc ‖z * qCut z‖ * ‖deriv (errEH ν n Λ) z‖ ≤ Real.sqrt ‖zetaCut z‖ * (CE * C₂ * envPH ν z) := by
        gcongr
    _ = _ := by ring

end Azurite.DLMF
