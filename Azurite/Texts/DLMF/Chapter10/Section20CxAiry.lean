/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section7Rot
public import Azurite.Texts.DLMF.Chapter9.Section7StieltjesNegD

@[expose] public section

/-!
# Weighted bounds for complex Airy functions (Olver 1997b, Ch. 11 §8)

With `ξ(u) = (2/3)u^{3/2}` (principal):
`|Ai(u)| ≤ Ce^{−ℜξ(u)}(1 + |u|)^{−1/4}` and `|Ai′(u)| ≤ Ce^{−ℜξ(u)}(1 + |u|)^{1/4}` for all `u`;
`|Ai(ue^{2πi/3})| ≤ Ce^{ℜξ(u)}(1 + |u|)^{−1/4}` (and the derivative) for `−π < ph u ≤ 0`.
From 9.7.5–9.7.6 in rotated sectors (`airyAi_rot_eq`, `airyAiD_rot_eq` with `n = 0`, `δ = π/3`),
the connection formula 9.2.12 where `|ph u| > 2π/3`, and compactness near `0`.
-/

open Filter Topology Set Complex
open scoped Real

namespace Azurite.DLMF

theorem re_airyZeta_eq {u : ℂ} (hu : u ≠ 0) :
    (airyZeta u).re = 2 / 3 * (‖u‖ ^ (3 / 2 : ℝ) * Real.cos (3 / 2 * arg u)) := by
  rw [airyZeta, cpow_def_of_ne_zero hu, show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.exp_re]
  congr 1
  have h1 : (log u * (3 / 2)).re = Real.log ‖u‖ * (3 / 2) := by simp [log_re]
  have h2 : (log u * (3 / 2)).im = arg u * (3 / 2) := by simp [log_im]
  rw [h1, h2, Real.rpow_def_of_pos (norm_pos_iff.2 hu)]
  ring_nf

/-- `ℜξ(u) ≤ 0` for `π/3 ≤ |ph u|`. -/
theorem re_airyZeta_nonpos {u : ℂ} (hu : u ≠ 0) (h : π / 3 ≤ |arg u|) : (airyZeta u).re ≤ 0 := by
  rw [re_airyZeta_eq hu]
  have hπ := Complex.abs_arg_le_pi u
  have : Real.cos (3 / 2 * arg u) ≤ 0 := by
    rw [← Real.cos_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  have := Real.rpow_nonneg (norm_nonneg u) (3 / 2)
  nlinarith

theorem cx_norm_cpow_quarter (u : ℂ) : ‖u ^ (1 / 4 : ℂ)‖ = ‖u‖ ^ (1 / 4 : ℝ) := by
  rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real]

theorem norm_cexp_cmul_I (θ : ℝ) (c : ℝ) : ‖cexp (c * θ * I)‖ = 1 := by
  rw [show (c : ℂ) * θ * I = ((c * θ : ℝ) : ℂ) * I by push_cast; ring]
  exact norm_cexp_real_mul_I _

/-- `‖Ai(ue^{iθ})‖ ≤ (2π)^{−1/2}|u|^{−1/4}e^{−ℜ(ξ(u)e^{3iθ/2})}` for `|ph u + θ| ≤ 2π/3`. -/
theorem norm_airyAi_rot_le {u : ℂ} (hu : u ≠ 0) {θ : ℝ} (hθ : |arg u + θ| ≤ 2 * π / 3) :
    ‖airyAi (u * cexp (θ * I))‖ ≤ Real.sqrt 2 / (2 * Real.sqrt π) * ‖u‖ ^ (-(1 / 4 : ℝ)) *
      Real.exp (-(airyZeta u * cexp (3 / 2 * θ * I)).re) := by
  obtain ⟨r, hr, he⟩ := airyAi_rot_eq hu (θ := θ) (δ := π / 3) (by positivity)
    (by linarith [Real.pi_pos]) (by linarith) 0
  have hs : Real.sin (π / 3 / 2) = 1 / 2 := by rw [show π / 3 / 2 = π / 6 by ring]; simp
  have hb : ‖r‖ ≤ Real.sqrt 2 := by
    refine hr.trans (le_of_eq ?_)
    simp only [airyU, pow_zero, mul_zero, one_mul, hs]
    rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.sqrt_inv, one_div, inv_inv]
  simp only [Finset.range_zero, Finset.sum_empty, zero_add] at he
  set w := airyZeta u * cexp (3 / 2 * θ * I)
  have hn : ‖airyAi (u * cexp (θ * I))‖ * (2 * Real.sqrt π * ‖u‖ ^ (1 / 4 : ℝ) * Real.exp w.re) =
      ‖r‖ := by
    rw [← he]
    simp only [norm_mul]
    rw [cx_norm_cpow_quarter,
      show (1 / 4 * (θ : ℂ) * I) = ((1 / 4 : ℝ) : ℂ) * θ * I by push_cast; ring, norm_cexp_cmul_I,
      Complex.norm_exp]
    simp only [norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    ring
  have hD : 0 < 2 * Real.sqrt π * ‖u‖ ^ (1 / 4 : ℝ) * Real.exp w.re := by
    have := norm_pos_iff.2 hu
    have := Real.sqrt_pos.2 Real.pi_pos
    positivity
  rw [Real.rpow_neg (norm_nonneg _), Real.exp_neg]
  rw [show Real.sqrt 2 / (2 * Real.sqrt π) * (‖u‖ ^ (1 / 4 : ℝ))⁻¹ * (Real.exp w.re)⁻¹ =
    Real.sqrt 2 / (2 * Real.sqrt π * ‖u‖ ^ (1 / 4 : ℝ) * Real.exp w.re) by field_simp]
  rw [le_div_iff₀ hD, hn]
  exact hb

/-- The constant in the `n = 0` case of 9.7.6 with `δ = π/3`. -/
noncomputable def cxAiryDc : ℝ := (airyU 1 + 1 / 6) / ((1 / 2) ^ 3 * Real.sqrt (1 / 2))

theorem cxAiryDc_nonneg : 0 ≤ cxAiryDc := by
  unfold cxAiryDc
  have : 0 ≤ airyU 1 := by simp [airyU]; norm_num
  positivity

/-- `‖Ai′(ue^{iθ})‖ ≤ (1 + c/|ξ(u)|)/(2√π) |u|^{1/4}e^{−ℜ(ξ(u)e^{3iθ/2})}` for `|ph u + θ| ≤ 2π/3`. -/
theorem norm_airyAiD_rot_le {u : ℂ} (hu : u ≠ 0) {θ : ℝ} (hθ : |arg u + θ| ≤ 2 * π / 3) :
    ‖airyAiD (u * cexp (θ * I))‖ ≤ (1 + cxAiryDc / ‖airyZeta u‖) / (2 * Real.sqrt π) *
      ‖u‖ ^ (1 / 4 : ℝ) * Real.exp (-(airyZeta u * cexp (3 / 2 * θ * I)).re) := by
  obtain ⟨r, hr, he⟩ := airyAiD_rot_eq hu (θ := θ) (δ := π / 3) (by positivity)
    (by linarith [Real.pi_pos]) (by linarith) 0
  have hs : Real.sin (π / 3 / 2) = 1 / 2 := by rw [show π / 3 / 2 = π / 6 by ring]; simp
  have hb : ‖r‖ ≤ cxAiryDc / ‖airyZeta u‖ := by
    refine hr.trans (le_of_eq ?_)
    simp only [cxAiryDc, hs, zero_add, pow_one, mul_zero, Nat.cast_zero, airyU]
    norm_num
    ring
  simp only [zero_add, Finset.sum_range_one, pow_zero, airyV_zero, Complex.ofReal_one, div_one,
    mul_one] at he
  set w := airyZeta u * cexp (3 / 2 * θ * I)
  have hq : ‖u ^ (1 / 4 : ℂ) * cexp (1 / 4 * θ * I)‖ = ‖u‖ ^ (1 / 4 : ℝ) := by
    rw [norm_mul, cx_norm_cpow_quarter,
      show (1 / 4 * (θ : ℂ) * I) = ((1 / 4 : ℝ) : ℂ) * θ * I by push_cast; ring, norm_cexp_cmul_I,
      mul_one]
  have hu4 : 0 < ‖u‖ ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (norm_pos_iff.2 hu) _
  have hn : ‖airyAiD (u * cexp (θ * I))‖ * (2 * Real.sqrt π * Real.exp w.re / ‖u‖ ^ (1 / 4 : ℝ)) =
      ‖1 + r‖ := by
    rw [← he, norm_mul, norm_neg, norm_div, hq, norm_mul, norm_mul, Complex.norm_exp,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    norm_num
    ring
  have hD : 0 < 2 * Real.sqrt π * Real.exp w.re / ‖u‖ ^ (1 / 4 : ℝ) := by
    have := Real.sqrt_pos.2 Real.pi_pos
    positivity
  have h1r : ‖1 + r‖ ≤ 1 + cxAiryDc / ‖airyZeta u‖ := (norm_add_le _ _).trans (by simp [hb])
  rw [Real.exp_neg]
  rw [show (1 + cxAiryDc / ‖airyZeta u‖) / (2 * Real.sqrt π) * ‖u‖ ^ (1 / 4 : ℝ) *
      (Real.exp w.re)⁻¹ =
    (1 + cxAiryDc / ‖airyZeta u‖) / (2 * Real.sqrt π * Real.exp w.re / ‖u‖ ^ (1 / 4 : ℝ)) by
      field_simp]
  rw [le_div_iff₀ hD, hn]
  exact h1r

theorem norm_airyZeta_eq (u : ℂ) : ‖airyZeta u‖ = 2 / 3 * ‖u‖ ^ (3 / 2 : ℝ) := by
  rw [airyZeta, norm_mul, show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real]
  norm_num

theorem re_airyZeta_le_of_norm_le_one {u : ℂ} (hu : ‖u‖ ≤ 1) : (airyZeta u).re ≤ 2 / 3 := by
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_airyZeta_eq]
  have := Real.rpow_le_one (norm_nonneg u) hu (by norm_num : (0 : ℝ) ≤ 3 / 2)
  linarith

theorem neg_re_airyZeta_le_of_norm_le_one {u : ℂ} (hu : ‖u‖ ≤ 1) : -(airyZeta u).re ≤ 2 / 3 := by
  have := (neg_le_abs (airyZeta u).re).trans (Complex.abs_re_le_norm (airyZeta u))
  rw [norm_airyZeta_eq] at this
  have := Real.rpow_le_one (norm_nonneg u) hu (by norm_num : (0 : ℝ) ≤ 3 / 2)
  linarith

/-- `|u|^{−1/4} ≤ 2^{1/4}(1 + |u|)^{−1/4}` for `|u| ≥ 1`. -/
theorem rpow_neg_quarter_le {x : ℝ} (hx : 1 ≤ x) :
    x ^ (-(1 / 4 : ℝ)) ≤ 2 ^ (1 / 4 : ℝ) * (1 + x) ^ (-(1 / 4 : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have h1 : (1 + x) ^ (1 / 4 : ℝ) ≤ 2 ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) hx0.le]
    exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have hA : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hB : 0 < (1 + x) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  rw [Real.rpow_neg hx0.le, Real.rpow_neg (by linarith)]
  calc (x ^ (1 / 4 : ℝ))⁻¹ = (1 + x) ^ (1 / 4 : ℝ) * ((x ^ (1 / 4 : ℝ))⁻¹ *
        ((1 + x) ^ (1 / 4 : ℝ))⁻¹) := by field_simp
    _ ≤ 2 ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) * ((x ^ (1 / 4 : ℝ))⁻¹ *
        ((1 + x) ^ (1 / 4 : ℝ))⁻¹) := by gcongr
    _ = 2 ^ (1 / 4 : ℝ) * ((1 + x) ^ (1 / 4 : ℝ))⁻¹ := by field_simp

theorem cexp_neg_two_pi_third : cexp (((-(2 * π / 3) : ℝ) : ℂ) * I) = cexp (-(2 * π * I / 3)) := by
  congr 1; push_cast; ring

theorem cexp_neg_four_pi_third : cexp (((-(4 * π / 3) : ℝ) : ℂ) * I) = cexp (2 * π * I / 3) := by
  rw [show (((-(4 * π / 3) : ℝ) : ℂ) * I) = 2 * π * I / 3 - 2 * π * I by push_cast; ring,
    Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]

theorem cexp_four_pi_third : cexp (((4 * π / 3 : ℝ) : ℂ) * I) = cexp (-(2 * π * I / 3)) := by
  rw [show (((4 * π / 3 : ℝ) : ℂ) * I) = -(2 * π * I / 3) + 2 * π * I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem cexp_two_pi_third : cexp (((2 * π / 3 : ℝ) : ℂ) * I) = cexp (2 * π * I / 3) := by
  congr 1; push_cast; ring

theorem cexp_three_halves (θ : ℝ) (k : ℤ) (h : 3 / 2 * θ = k * π) :
    cexp (3 / 2 * (θ : ℂ) * I) = (-1) ^ k := by
  rw [show 3 / 2 * (θ : ℂ) * I = k * (π * I) by
    rw [show 3 / 2 * (θ : ℂ) = ((3 / 2 * θ : ℝ) : ℂ) by push_cast; ring, h]; push_cast; ring,
    Complex.exp_intCast_mul, Complex.exp_pi_mul_I]

/-! ### Core sector bounds -/

/-- `K₀ = √2/(2√π)`. -/
noncomputable def cxAiryK : ℝ := Real.sqrt 2 / (2 * Real.sqrt π)

theorem cxAiryK_pos : 0 < cxAiryK := by
  unfold cxAiryK; have := Real.sqrt_pos.2 Real.pi_pos; positivity

theorem cx_norm_cexp_two_pi_third : ‖cexp (2 * π * I / 3)‖ = 1 := by
  rw [← cexp_two_pi_third]; exact norm_cexp_real_mul_I _

theorem cx_norm_cexp_neg_two_pi_third : ‖cexp (-(2 * π * I / 3))‖ = 1 := by
  rw [← cexp_neg_two_pi_third]; exact norm_cexp_real_mul_I _

theorem neg_one_zpow_neg_one : ((-1 : ℂ) ^ (-1 : ℤ)) = -1 := by norm_num
theorem neg_one_zpow_two : ((-1 : ℂ) ^ (2 : ℤ)) = 1 := by norm_num
theorem neg_one_zpow_neg_two : ((-1 : ℂ) ^ (-2 : ℤ)) = 1 := by norm_num
theorem neg_one_zpow_one : ((-1 : ℂ) ^ (1 : ℤ)) = -1 := by norm_num

/-- Rotated bounds with the weights `e^{∓ℜξ(u)}`: the four rotations `θ = ∓2π/3, ∓4π/3`. -/
theorem norm_airyAi_rot_c {u : ℂ} (hu : u ≠ 0) (h : 0 ≤ arg u) :
    ‖airyAi (u * cexp (-(2 * π * I / 3)))‖ ≤ cxAiryK * ‖u‖ ^ (-(1 / 4 : ℝ)) *
      Real.exp (airyZeta u).re := by
  have hπ := Complex.arg_le_pi u
  have := norm_airyAi_rot_le hu (θ := -(2 * π / 3)) (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [cexp_neg_two_pi_third, cexp_three_halves _ (-1) (by push_cast; ring), neg_one_zpow_neg_one,
    mul_neg_one, neg_re, neg_neg] at this
  exact this

theorem norm_airyAi_rot_d {u : ℂ} (hu : u ≠ 0) (h : arg u ≤ 0) :
    ‖airyAi (u * cexp (2 * π * I / 3))‖ ≤ cxAiryK * ‖u‖ ^ (-(1 / 4 : ℝ)) *
      Real.exp (airyZeta u).re := by
  have hπ := Complex.neg_pi_lt_arg u
  have := norm_airyAi_rot_le hu (θ := 2 * π / 3) (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [cexp_two_pi_third, cexp_three_halves _ 1 (by push_cast; ring), neg_one_zpow_one,
    mul_neg_one, neg_re, neg_neg] at this
  exact this

theorem norm_airyAiD_rot_c {u : ℂ} (hu : u ≠ 0) (h : 0 ≤ arg u) :
    ‖airyAiD (u * cexp (-(2 * π * I / 3)))‖ ≤ (1 + cxAiryDc / ‖airyZeta u‖) / (2 * Real.sqrt π) *
      ‖u‖ ^ (1 / 4 : ℝ) * Real.exp (airyZeta u).re := by
  have hπ := Complex.arg_le_pi u
  have := norm_airyAiD_rot_le hu (θ := -(2 * π / 3)) (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [cexp_neg_two_pi_third, cexp_three_halves _ (-1) (by push_cast; ring), neg_one_zpow_neg_one,
    mul_neg_one, neg_re, neg_neg] at this
  exact this

theorem norm_airyAiD_rot_d {u : ℂ} (hu : u ≠ 0) (h : arg u ≤ 0) :
    ‖airyAiD (u * cexp (2 * π * I / 3))‖ ≤ (1 + cxAiryDc / ‖airyZeta u‖) / (2 * Real.sqrt π) *
      ‖u‖ ^ (1 / 4 : ℝ) * Real.exp (airyZeta u).re := by
  have hπ := Complex.neg_pi_lt_arg u
  have := norm_airyAiD_rot_le hu (θ := 2 * π / 3) (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [cexp_two_pi_third, cexp_three_halves _ 1 (by push_cast; ring), neg_one_zpow_one,
    mul_neg_one, neg_re, neg_neg] at this
  exact this

/-- `‖Ai(u)‖ ≤ 2K₀|u|^{−1/4}e^{−ℜξ(u)}` for every `u ≠ 0`. -/
theorem norm_airyAi_le_core {u : ℂ} (hu : u ≠ 0) :
    ‖airyAi u‖ ≤ 2 * cxAiryK * ‖u‖ ^ (-(1 / 4 : ℝ)) * Real.exp (-(airyZeta u).re) := by
  have hπ := Complex.arg_le_pi u
  have hπ' := Complex.neg_pi_lt_arg u
  have hK : 0 ≤ cxAiryK * ‖u‖ ^ (-(1 / 4 : ℝ)) * Real.exp (-(airyZeta u).re) := by
    have := cxAiryK_pos; positivity
  by_cases h : |arg u| ≤ 2 * π / 3
  · have := norm_airyAi_rot_le hu (θ := 0) (by simpa using h)
    simp only [ofReal_zero, zero_mul, Complex.exp_zero, mul_one, mul_zero] at this
    rw [show cxAiryK = Real.sqrt 2 / (2 * Real.sqrt π) from rfl]
    have hK' : 0 ≤ Real.sqrt 2 / (2 * Real.sqrt π) * ‖u‖ ^ (-(1 / 4 : ℝ)) *
        Real.exp (-(airyZeta u).re) := hK
    linarith
  push Not at h
  have hre := re_airyZeta_nonpos hu (by linarith)
  have hconn := dlmf_9_2_12 u
  have hAi : airyAi u = -(cexp (-(2 * π * I / 3)) * airyAi (u * cexp (-(2 * π * I / 3)))) -
      cexp (2 * π * I / 3) * airyAi (u * cexp (2 * π * I / 3)) := by
    linear_combination hconn
  have hsplit : ‖airyAi u‖ ≤ ‖airyAi (u * cexp (-(2 * π * I / 3)))‖ +
      ‖airyAi (u * cexp (2 * π * I / 3))‖ := by
    rw [hAi]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_mul, norm_mul, cx_norm_cexp_two_pi_third, cx_norm_cexp_neg_two_pi_third,
      one_mul, one_mul]
  have hew : Real.exp (airyZeta u).re ≤ Real.exp (-(airyZeta u).re) :=
    Real.exp_le_exp.2 (by linarith)
  have hK0 := cxAiryK_pos
  have hu4 : 0 ≤ ‖u‖ ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
  rcases lt_abs.1 h with h | h
  · -- `arg u > 2π/3`
    have h1 := norm_airyAi_rot_c hu (by linarith)
    have h2 := norm_airyAi_rot_le hu (θ := -(4 * π / 3)) (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [cexp_neg_four_pi_third, cexp_three_halves _ (-2) (by push_cast; ring),
      neg_one_zpow_neg_two, mul_one] at h2
    have := mul_le_mul_of_nonneg_left hew (mul_nonneg hK0.le hu4)
    nlinarith [show cxAiryK = Real.sqrt 2 / (2 * Real.sqrt π) from rfl]
  · -- `arg u < −2π/3`
    have h1 := norm_airyAi_rot_le hu (θ := 4 * π / 3) (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [cexp_four_pi_third, cexp_three_halves _ 2 (by push_cast; ring), neg_one_zpow_two,
      mul_one] at h1
    have h2 := norm_airyAi_rot_d hu (by linarith)
    have := mul_le_mul_of_nonneg_left hew (mul_nonneg hK0.le hu4)
    nlinarith [show cxAiryK = Real.sqrt 2 / (2 * Real.sqrt π) from rfl]

/-- `‖Ai′(u)‖ ≤ 2(1 + c/|ξ|)/(2√π)|u|^{1/4}e^{−ℜξ(u)}` for every `u ≠ 0`. -/
theorem norm_airyAiD_le_core {u : ℂ} (hu : u ≠ 0) :
    ‖airyAiD u‖ ≤ 2 * ((1 + cxAiryDc / ‖airyZeta u‖) / (2 * Real.sqrt π) * ‖u‖ ^ (1 / 4 : ℝ)) *
      Real.exp (-(airyZeta u).re) := by
  have hπ := Complex.arg_le_pi u
  have hπ' := Complex.neg_pi_lt_arg u
  set A := (1 + cxAiryDc / ‖airyZeta u‖) / (2 * Real.sqrt π) * ‖u‖ ^ (1 / 4 : ℝ)
  have hA : 0 ≤ A := by
    have := cxAiryDc_nonneg; have := Real.sqrt_pos.2 Real.pi_pos
    positivity
  have hE := Real.exp_pos (-(airyZeta u).re)
  by_cases h : |arg u| ≤ 2 * π / 3
  · have := norm_airyAiD_rot_le hu (θ := 0) (by simpa using h)
    simp only [ofReal_zero, zero_mul, Complex.exp_zero, mul_one, mul_zero] at this
    nlinarith [mul_nonneg hA hE.le]
  push Not at h
  have hre := re_airyZeta_nonpos hu (by linarith)
  have hconn := dlmf_9_2_12_deriv u
  have hAi : airyAiD u = -(cexp (-(2 * π * I / 3)) ^ 2 * airyAiD (u * cexp (-(2 * π * I / 3)))) -
      cexp (2 * π * I / 3) ^ 2 * airyAiD (u * cexp (2 * π * I / 3)) := by
    linear_combination hconn
  have hsplit : ‖airyAiD u‖ ≤ ‖airyAiD (u * cexp (-(2 * π * I / 3)))‖ +
      ‖airyAiD (u * cexp (2 * π * I / 3))‖ := by
    rw [hAi]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_mul, norm_mul, norm_pow, norm_pow, cx_norm_cexp_two_pi_third,
      cx_norm_cexp_neg_two_pi_third, one_pow, one_mul, one_mul]
  have hew : Real.exp (airyZeta u).re ≤ Real.exp (-(airyZeta u).re) :=
    Real.exp_le_exp.2 (by linarith)
  rcases lt_abs.1 h with h | h
  · have h1 := norm_airyAiD_rot_c hu (by linarith)
    have h2 := norm_airyAiD_rot_le hu (θ := -(4 * π / 3)) (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [cexp_neg_four_pi_third, cexp_three_halves _ (-2) (by push_cast; ring),
      neg_one_zpow_neg_two, mul_one] at h2
    nlinarith [mul_le_mul_of_nonneg_left hew hA]
  · have h1 := norm_airyAiD_rot_le hu (θ := 4 * π / 3) (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [cexp_four_pi_third, cexp_three_halves _ 2 (by push_cast; ring), neg_one_zpow_two,
      mul_one] at h1
    have h2 := norm_airyAiD_rot_d hu (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hew hA]

/-! ### Global weighted bounds -/

theorem exists_bound_airy_ball : ∃ M, 0 ≤ M ∧ ∀ u : ℂ, ‖u‖ ≤ 1 →
    ‖airyAi u‖ ≤ M ∧ ‖airyAiD u‖ ≤ M := by
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    differentiable_airyAi.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (continuous_iff_continuousAt.2 fun z => (hasDerivAt_airyAiD z).continuousAt).continuousOn
  refine ⟨max (max M₁ M₂) 0, le_max_right _ _, fun u hu => ?_⟩
  have hu' : u ∈ Metric.closedBall (0 : ℂ) 1 := by simpa using hu
  exact ⟨(hM₁ u hu').trans ((le_max_left _ _).trans (le_max_left _ _)),
    (hM₂ u hu').trans ((le_max_right _ _).trans (le_max_left _ _))⟩

theorem one_add_rpow_neg_quarter_ge {u : ℂ} (hu : ‖u‖ ≤ 1) :
    2 ^ (-(1 / 4 : ℝ)) ≤ (1 + ‖u‖) ^ (-(1 / 4 : ℝ)) :=
  Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)

theorem one_le_one_add_rpow_quarter (u : ℂ) : 1 ≤ (1 + ‖u‖) ^ (1 / 4 : ℝ) :=
  Real.one_le_rpow (by linarith [norm_nonneg u]) (by norm_num)

theorem norm_airyZeta_ge {u : ℂ} (hu : 1 ≤ ‖u‖) : 2 / 3 ≤ ‖airyZeta u‖ := by
  rw [norm_airyZeta_eq]
  have := Real.one_le_rpow hu (by norm_num : (0 : ℝ) ≤ 3 / 2)
  linarith

theorem deriv_factor_le {u : ℂ} (hu : 1 ≤ ‖u‖) :
    (1 + cxAiryDc / ‖airyZeta u‖) / (2 * Real.sqrt π) ≤ (1 + 3 / 2 * cxAiryDc) / (2 * Real.sqrt π) := by
  have h := norm_airyZeta_ge hu
  have hD := cxAiryDc_nonneg
  have hs := Real.sqrt_pos.2 Real.pi_pos
  gcongr
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- A weight `w ≥ 2^{−1/4}e^{−2/3}` lets the ball bound `M` be absorbed. -/
theorem small_absorb {M w : ℝ} (hM : 0 ≤ M) (hw : 2 ^ (-(1 / 4 : ℝ)) * Real.exp (-(2 / 3)) ≤ w) :
    M ≤ M * 2 ^ (1 / 4 : ℝ) * Real.exp (2 / 3) * w := by
  have h2 : (2 : ℝ) ^ (1 / 4 : ℝ) * 2 ^ (-(1 / 4 : ℝ)) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  have he : Real.exp (2 / 3) * Real.exp (-(2 / 3)) = 1 := by rw [← Real.exp_add]; norm_num
  calc M = M * 2 ^ (1 / 4 : ℝ) * Real.exp (2 / 3) * (2 ^ (-(1 / 4 : ℝ)) * Real.exp (-(2 / 3))) := by
        rw [show M * 2 ^ (1 / 4 : ℝ) * Real.exp (2 / 3) * (2 ^ (-(1 / 4 : ℝ)) * Real.exp (-(2 / 3))) =
          M * ((2 : ℝ) ^ (1 / 4 : ℝ) * 2 ^ (-(1 / 4 : ℝ))) * (Real.exp (2 / 3) * Real.exp (-(2 / 3)))
          by ring, h2, he]; ring
    _ ≤ _ := by gcongr

/-- **`|Ai(u)| ≤ C(1 + |u|)^{−1/4}e^{−ℜξ(u)}`** for all `u`. -/
theorem airyAi_weighted : ∃ C, 0 < C ∧ ∀ u : ℂ,
    ‖airyAi u‖ ≤ C * (1 + ‖u‖) ^ (-(1 / 4 : ℝ)) * Real.exp (-(airyZeta u).re) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_airy_ball
  have hK := cxAiryK_pos
  refine ⟨M * 2 ^ (1 / 4 : ℝ) * Real.exp (2 / 3) + 2 * cxAiryK * 2 ^ (1 / 4 : ℝ) + 1,
    by positivity, fun u => ?_⟩
  have hw0 : 0 ≤ (1 + ‖u‖) ^ (-(1 / 4 : ℝ)) * Real.exp (-(airyZeta u).re) := by positivity
  rcases le_or_gt ‖u‖ 1 with h | h
  · have hw : 2 ^ (-(1 / 4 : ℝ)) * Real.exp (-(2 / 3)) ≤
        (1 + ‖u‖) ^ (-(1 / 4 : ℝ)) * Real.exp (-(airyZeta u).re) :=
      mul_le_mul (one_add_rpow_neg_quarter_ge h) (Real.exp_le_exp.2 (by
        linarith [re_airyZeta_le_of_norm_le_one h])) (Real.exp_pos _).le (by positivity)
    have := small_absorb hM0 hw
    nlinarith [(hM u h).1, mul_nonneg (show 0 ≤ 2 * cxAiryK * 2 ^ (1 / 4 : ℝ) + 1 by positivity) hw0]
  · have hu : u ≠ 0 := norm_pos_iff.1 (by linarith)
    have hc := norm_airyAi_le_core hu
    have hq := rpow_neg_quarter_le h.le
    have hE := Real.exp_pos (-(airyZeta u).re)
    have : ‖airyAi u‖ ≤ 2 * cxAiryK * 2 ^ (1 / 4 : ℝ) * ((1 + ‖u‖) ^ (-(1 / 4 : ℝ)) *
        Real.exp (-(airyZeta u).re)) := by
      refine hc.trans ?_
      have := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2 * cxAiryK)
      nlinarith [mul_le_mul_of_nonneg_right this hE.le]
    nlinarith [mul_nonneg (show 0 ≤ M * 2 ^ (1 / 4 : ℝ) * Real.exp (2 / 3) + 1 by positivity) hw0]

/-- **`|Ai′(u)| ≤ C(1 + |u|)^{1/4}e^{−ℜξ(u)}`** for all `u`. -/
theorem airyAiD_weighted : ∃ C, 0 < C ∧ ∀ u : ℂ,
    ‖airyAiD u‖ ≤ C * (1 + ‖u‖) ^ (1 / 4 : ℝ) * Real.exp (-(airyZeta u).re) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_airy_ball
  have hD := cxAiryDc_nonneg
  have hs := Real.sqrt_pos.2 Real.pi_pos
  set B := (1 + 3 / 2 * cxAiryDc) / (2 * Real.sqrt π)
  have hB : 0 ≤ B := by positivity
  refine ⟨M * 2 ^ (1 / 4 : ℝ) * Real.exp (2 / 3) + 2 * B + 1, by positivity, fun u => ?_⟩
  have hw0 : 0 ≤ (1 + ‖u‖) ^ (1 / 4 : ℝ) * Real.exp (-(airyZeta u).re) := by positivity
  rcases le_or_gt ‖u‖ 1 with h | h
  · have hw : 2 ^ (-(1 / 4 : ℝ)) * Real.exp (-(2 / 3)) ≤
        (1 + ‖u‖) ^ (1 / 4 : ℝ) * Real.exp (-(airyZeta u).re) := by
      refine mul_le_mul ?_ (Real.exp_le_exp.2 (by linarith [re_airyZeta_le_of_norm_le_one h]))
        (Real.exp_pos _).le (by positivity)
      exact (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)).trans
        (one_le_one_add_rpow_quarter u)
    have := small_absorb hM0 hw
    nlinarith [(hM u h).2, mul_nonneg (show 0 ≤ 2 * B + 1 by positivity) hw0]
  · have hu : u ≠ 0 := norm_pos_iff.1 (by linarith)
    have hc := norm_airyAiD_le_core hu
    have hf := deriv_factor_le h.le
    have hq : ‖u‖ ^ (1 / 4 : ℝ) ≤ (1 + ‖u‖) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg _) (by linarith) (by norm_num)
    have hE := Real.exp_pos (-(airyZeta u).re)
    have hf0 : 0 ≤ (1 + cxAiryDc / ‖airyZeta u‖) / (2 * Real.sqrt π) := by positivity
    have : ‖airyAiD u‖ ≤ 2 * B * ((1 + ‖u‖) ^ (1 / 4 : ℝ) * Real.exp (-(airyZeta u).re)) := by
      refine hc.trans ?_
      have h1 := mul_le_mul hf hq (Real.rpow_nonneg (norm_nonneg _) _) hB
      nlinarith [mul_le_mul_of_nonneg_right h1 hE.le]
    nlinarith [mul_nonneg (show 0 ≤ M * 2 ^ (1 / 4 : ℝ) * Real.exp (2 / 3) + 1 by positivity) hw0]

/-- **The partner solutions**: with `d = e^{2πi/3}`, `c = e^{−2πi/3}`, for `ph u ≤ 0`
`|Ai(ud)| ≤ C(1 + |u|)^{−1/4}e^{ℜξ(u)}`, `|Ai′(ud)| ≤ C(1 + |u|)^{1/4}e^{ℜξ(u)}`, and the same for
`Ai(uc)` when `ph u ≥ 0`. -/
theorem airy_partner_weighted : ∃ C, 0 < C ∧ ∀ u : ℂ,
    (arg u ≤ 0 → ‖airyAi (u * cexp (2 * π * I / 3))‖ ≤
        C * (1 + ‖u‖) ^ (-(1 / 4 : ℝ)) * Real.exp (airyZeta u).re ∧
      ‖airyAiD (u * cexp (2 * π * I / 3))‖ ≤ C * (1 + ‖u‖) ^ (1 / 4 : ℝ) * Real.exp (airyZeta u).re) ∧
    (0 ≤ arg u → ‖airyAi (u * cexp (-(2 * π * I / 3)))‖ ≤
        C * (1 + ‖u‖) ^ (-(1 / 4 : ℝ)) * Real.exp (airyZeta u).re ∧
      ‖airyAiD (u * cexp (-(2 * π * I / 3)))‖ ≤
        C * (1 + ‖u‖) ^ (1 / 4 : ℝ) * Real.exp (airyZeta u).re) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_airy_ball
  have hK := cxAiryK_pos
  have hD := cxAiryDc_nonneg
  have hs := Real.sqrt_pos.2 Real.pi_pos
  set B := (1 + 3 / 2 * cxAiryDc) / (2 * Real.sqrt π)
  have hB : 0 ≤ B := by positivity
  set C := M * 2 ^ (1 / 4 : ℝ) * Real.exp (2 / 3) + 2 ^ (1 / 4 : ℝ) * cxAiryK + B + 1
  refine ⟨C, by positivity, fun u => ?_⟩
  have hwm : 0 ≤ (1 + ‖u‖) ^ (-(1 / 4 : ℝ)) * Real.exp (airyZeta u).re := by positivity
  have hwp : 0 ≤ (1 + ‖u‖) ^ (1 / 4 : ℝ) * Real.exp (airyZeta u).re := by positivity
  -- generic finishing step for a rotation `ρ` with `‖ρ‖ = 1`
  have fin : ∀ ρ : ℂ, ‖ρ‖ = 1 →
      (u ≠ 0 → ‖airyAi (u * ρ)‖ ≤ cxAiryK * ‖u‖ ^ (-(1 / 4 : ℝ)) * Real.exp (airyZeta u).re) →
      (u ≠ 0 → ‖airyAiD (u * ρ)‖ ≤ (1 + cxAiryDc / ‖airyZeta u‖) / (2 * Real.sqrt π) *
        ‖u‖ ^ (1 / 4 : ℝ) * Real.exp (airyZeta u).re) →
      ‖airyAi (u * ρ)‖ ≤ C * (1 + ‖u‖) ^ (-(1 / 4 : ℝ)) * Real.exp (airyZeta u).re ∧
        ‖airyAiD (u * ρ)‖ ≤ C * (1 + ‖u‖) ^ (1 / 4 : ℝ) * Real.exp (airyZeta u).re := by
    intro ρ hρ h1 h2
    rcases le_or_gt ‖u‖ 1 with h | h
    · have hn : ‖u * ρ‖ ≤ 1 := by rw [norm_mul, hρ, mul_one]; exact h
      have he : Real.exp (-(2 / 3)) ≤ Real.exp (airyZeta u).re :=
        Real.exp_le_exp.2 (by linarith [neg_re_airyZeta_le_of_norm_le_one h])
      have hwm' : 2 ^ (-(1 / 4 : ℝ)) * Real.exp (-(2 / 3)) ≤
          (1 + ‖u‖) ^ (-(1 / 4 : ℝ)) * Real.exp (airyZeta u).re :=
        mul_le_mul (one_add_rpow_neg_quarter_ge h) he (Real.exp_pos _).le (by positivity)
      have hwp' : 2 ^ (-(1 / 4 : ℝ)) * Real.exp (-(2 / 3)) ≤
          (1 + ‖u‖) ^ (1 / 4 : ℝ) * Real.exp (airyZeta u).re :=
        mul_le_mul ((Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)).trans
          (one_le_one_add_rpow_quarter u)) he (Real.exp_pos _).le (by positivity)
      have a1 := small_absorb hM0 hwm'
      have a2 := small_absorb hM0 hwp'
      constructor
      · nlinarith [(hM _ hn).1, mul_nonneg (show 0 ≤ 2 ^ (1 / 4 : ℝ) * cxAiryK + B + 1 by positivity) hwm]
      · nlinarith [(hM _ hn).2, mul_nonneg (show 0 ≤ 2 ^ (1 / 4 : ℝ) * cxAiryK + B + 1 by positivity) hwp]
    · have hu : u ≠ 0 := norm_pos_iff.1 (by linarith)
      have hE := Real.exp_pos (airyZeta u).re
      constructor
      · have hq := rpow_neg_quarter_le h.le
        have : ‖airyAi (u * ρ)‖ ≤ 2 ^ (1 / 4 : ℝ) * cxAiryK *
            ((1 + ‖u‖) ^ (-(1 / 4 : ℝ)) * Real.exp (airyZeta u).re) := by
          refine (h1 hu).trans ?_
          have := mul_le_mul_of_nonneg_left hq hK.le
          nlinarith [mul_le_mul_of_nonneg_right this hE.le]
        nlinarith [mul_nonneg (show 0 ≤ M * 2 ^ (1 / 4 : ℝ) * Real.exp (2 / 3) + B + 1 by positivity) hwm]
      · have hf := deriv_factor_le h.le
        have hq : ‖u‖ ^ (1 / 4 : ℝ) ≤ (1 + ‖u‖) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (norm_nonneg _) (by linarith) (by norm_num)
        have : ‖airyAiD (u * ρ)‖ ≤ B * ((1 + ‖u‖) ^ (1 / 4 : ℝ) * Real.exp (airyZeta u).re) := by
          refine (h2 hu).trans ?_
          have h1' := mul_le_mul hf hq (Real.rpow_nonneg (norm_nonneg _) _) hB
          nlinarith [mul_le_mul_of_nonneg_right h1' hE.le]
        nlinarith [mul_nonneg (show 0 ≤ M * 2 ^ (1 / 4 : ℝ) * Real.exp (2 / 3) +
          2 ^ (1 / 4 : ℝ) * cxAiryK + 1 by positivity) hwp]
  exact ⟨fun h => fin _ cx_norm_cexp_two_pi_third (fun hu => norm_airyAi_rot_d hu h)
      (fun hu => norm_airyAiD_rot_d hu h),
    fun h => fin _ cx_norm_cexp_neg_two_pi_third (fun hu => norm_airyAi_rot_c hu h)
      (fun hu => norm_airyAiD_rot_c hu h)⟩

end Azurite.DLMF
