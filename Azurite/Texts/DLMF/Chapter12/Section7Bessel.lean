/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section7
public import Azurite.Texts.DLMF.Chapter10.Section16
public import Azurite.Texts.DLMF.Chapter10.Section27

@[expose] public section

/-!
# DLMF §12.7(iii): Modified Bessel functions

The right-hand sides of 12.7.8–12.7.11 are multivalued. With `z = eʷ` and `¼z² = e^{2w − 2 ln 2}` the formulas hold for every `w ∈ ℂ`
(`besselKL` is `K_ν` on the logarithmic surface): `dlmf_12_7_10_L`, `dlmf_12_7_8_to_11_L`. With principal values they hold for `−½π < ph z ≤ ½π`, `z ≠ 0`.

12.7.10 follows from the series: `u₁(0, z)`, `u₂(0, z)` are multiples of `z^{½}I_{∓¼}(¼z²)` (10.39.5). The others follow from 12.8.3, 12.8.1 and
`K_ν′ = −K_{ν+1} + (ν/z)K_ν`.

Also here: `V(0, z) = ½z^{½}(I_{¼}(¼z²) + I_{−¼}(¼z²))` (one of the "corresponding results for `V`"), and 10.39.3, 10.39.4, deferred in §10.39.
-/

open Complex Set
open scoped Real

namespace Azurite.DLMF

/-- `K_ν′ = −K_{ν+1} + (ν/z)K_ν` on the surface. -/
theorem besselKL_deriv (ν w : ℂ) : deriv (besselKL ν) w = ν * besselKL ν w - cexp w * besselKL (ν + 1) w := by
  have e : besselKL ν = fun w => π * I / 2 * cexp (ν * π * I / 2) * hankelH1L ν (w + π / 2 * I) := funext (besselKL_eq_hankel ν)
  have h1 : cexp ((ν + 1) * π * I / 2) = I * cexp (ν * π * I / 2) := by
    rw [show (ν + 1) * π * I / 2 = ν * π * I / 2 + π / 2 * I by ring, Complex.exp_add, exp_pi_div_two_mul_I]; ring
  rw [besselKL_eq_hankel (ν + 1), h1, e, deriv_const_mul_field, deriv_comp_add_const, hankelH1L_deriv, exp_add_half_pi_I]
  ring

/-- `e^{2w − 2 ln 2} = ¼(eʷ)²`. -/
theorem exp_two_mul_sub (w : ℂ) : cexp (2 * w - 2 * Real.log 2) = 1 / 4 * cexp w ^ 2 := by
  have h : cexp (Real.log 2) = 2 := by rw [← ofReal_exp, Real.exp_log two_pos]; simp
  rw [Complex.exp_sub, two_mul, two_mul, Complex.exp_add, Complex.exp_add, h]; ring

/-- `u₁(0, z)`, `u₂(0, z)` in terms of `I_{∓¼}(¼z²)` without the powers. -/
theorem pcu_zero_eq_besselE (z : ℂ) : pcu1 0 z = Gamma (3 / 4) * besselE (-(1 / 4)) (I * (1 / 4 * z ^ 2)) ∧
    pcu2 0 z = z * (Gamma (1 / 4) / 4) * besselE (1 / 4) (I * (1 / 4 * z ^ 2)) := by
  have hn {x : ℝ} (hx : 0 < x) (n : ℕ) : (x : ℂ) ≠ -n := fun h => by
    have := congrArg re h; simp at this; have h2 : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
  have e1 : -I * -(I * (1 / 4 * z ^ 2)) = -(1 / 4 * z ^ 2) := by linear_combination (1 / 4 * z ^ 2) * I_sq
  have e2 : 2 * I * -(I * (1 / 4 * z ^ 2)) = 1 / 2 * z ^ 2 := by linear_combination (-(1 / 2) * z ^ 2) * I_sq
  have h1 := gamma_mul_besselE_eq (ν := -(1 / 4)) (fun n => by have := hn (x := 1 / 2) (by norm_num) n; push_cast at this; norm_num at this ⊢; exact this) (-(I * (1 / 4 * z ^ 2)))
  have h2 := gamma_mul_besselE_eq (ν := 1 / 4) (fun n => by have := hn (x := 3 / 2) (by norm_num) n; push_cast at this; norm_num at this ⊢; exact this) (-(I * (1 / 4 * z ^ 2)))
  rw [besselE_neg, e1, e2] at h1 h2
  constructor
  · rw [pcu1, show (3 / 4 : ℂ) = -(1 / 4) + 1 by norm_num, h1]; congr 2 <;> norm_num
  · have hG : Gamma (1 / 4 + 1 : ℂ) = 1 / 4 * Gamma (1 / 4) := Complex.Gamma_add_one _ (by norm_num)
    rw [pcu2, show Gamma (1 / 4 : ℂ) / 4 = Gamma (1 / 4 + 1) by rw [hG]; ring, mul_assoc, h2]; congr 3 <;> norm_num

/-- The constants: `r = 2^{¼}`, and `I_{±¼}(¼z²)` at `z = eʷ`. -/
theorem pcf_quarter_data (w : ℂ) : ∃ r y : ℂ, r ^ 4 = 2 ∧ r ≠ 0 ∧ y ≠ 0 ∧ y = cexp (w / 2) ∧ y ^ 2 = cexp w ∧ (2 : ℂ) ^ (1 / 4 : ℂ) = r ∧
    ((√2 : ℝ) : ℂ) = r ^ 2 ∧ besselIL (-(1 / 4)) (2 * w - 2 * Real.log 2) = r ^ 3 / y * besselE (-(1 / 4)) (I * (1 / 4 * cexp w ^ 2)) ∧
    besselIL (1 / 4) (2 * w - 2 * Real.log 2) = y / r ^ 3 * besselE (1 / 4) (I * (1 / 4 * cexp w ^ 2)) := by
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hr : ((2 : ℂ) ^ (1 / 4 : ℂ)) ^ 4 = 2 := by rw [← cpow_nat_mul]; norm_num
  have hr0 : (2 : ℂ) ^ (1 / 4 : ℂ) ≠ 0 := fun h => h2 ((cpow_eq_zero_iff _ _).1 h).1
  have hr3 : ((2 : ℂ) ^ (1 / 4 : ℂ)) ^ 3 = cexp (3 / 4 * Real.log 2) := by
    rw [← cpow_nat_mul, cpow_def_of_ne_zero h2, ← ofReal_ofNat, ← ofReal_log two_pos.le]; congr 1; push_cast; ring
  refine ⟨(2 : ℂ) ^ (1 / 4 : ℂ), cexp (w / 2), hr, hr0, Complex.exp_ne_zero _, rfl, by rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring, rfl, ?_, ?_, ?_⟩
  · have : ((√2 : ℝ) : ℂ) = (2 : ℂ) ^ (1 / 2 : ℂ) := by simpa using (two_cpow_half_int 1).symm
    rw [this, ← cpow_nat_mul]; congr 1; norm_num
  · rw [besselIL, exp_two_mul_sub, hr3, ← Complex.exp_sub]; congr 2; ring
  · rw [besselIL, exp_two_mul_sub, hr3, ← Complex.exp_sub]; congr 2; ring

theorem quarter_ne_int (n : ℤ) : (1 / 4 : ℂ) ≠ n := fun h => by
  have h1 : (1 : ℂ) = ((4 * n : ℤ) : ℂ) := by push_cast; linear_combination 4 * h
  have h2 : (1 : ℤ) = 4 * n := by exact_mod_cast h1
  omega

/-- **DLMF 12.7.10** on the surface: `U(0, z) = (z/(2π))^{½}K_{¼}(¼z²)` for every value of `ph z`. -/
theorem dlmf_12_7_10_L (w : ℂ) : pcfU 0 (cexp w) = cexp (w / 2) / √(2 * π) * besselKL (1 / 4) (2 * w - 2 * Real.log 2) := by
  obtain ⟨r, y, hr, hr0, hy0, hy, hyz, h2, hs, i1, i2⟩ := pcf_quarter_data w
  obtain ⟨u1, u2⟩ := pcu_zero_eq_besselE (cexp w)
  have hp0 : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have hpp : ((√π : ℝ) : ℂ) ^ 2 = π := by rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have hsin : Complex.sin (1 / 4 * π) = r ^ 2 / 2 := by
    rw [← hs, show (1 / 4 * π : ℂ) = ((π / 4 : ℝ) : ℂ) by push_cast; ring, ← ofReal_sin, Real.sin_pi_div_four]; push_cast; rfl
  have h2m : (2 : ℂ) ^ (-(1 / 4) : ℂ) = r⁻¹ := by rw [cpow_neg, h2]
  have g1 : Gamma (3 / 4 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have g2 : Gamma (1 / 4 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  rw [pcfU, pcfU0, pcfU1, u1, u2, besselKL_of_not_int quarter_ne_int, i1, i2, hsin, ← hy, Real.sqrt_mul two_pos.le, ofReal_mul, hs, ← hpp, ← hyz,
    zero_div, zero_add, add_zero, zero_sub, add_zero, h2, h2m]
  generalize besselE (-(1 / 4)) _ = A
  generalize besselE (1 / 4) _ = B
  generalize Gamma (3 / 4 : ℂ) = G at g1
  generalize Gamma (1 / 4 : ℂ) = H at g2
  generalize ((√π : ℝ) : ℂ) = p at hp0
  field_simp
  linear_combination (-(y ^ 2 * B * (r ^ 4 + 2))) * hr

/-- 12.7.8, 12.7.9, 12.7.11 on the surface. -/
theorem dlmf_12_7_8_to_11_L (w : ℂ) :
    pcfU (-2) (cexp w) = cexp (5 / 2 * w) / (4 * √(2 * π)) * (2 * besselKL (1 / 4) (2 * w - 2 * Real.log 2) +
      3 * besselKL (3 / 4) (2 * w - 2 * Real.log 2) - besselKL (5 / 4) (2 * w - 2 * Real.log 2)) ∧
    pcfU (-1) (cexp w) = cexp (3 / 2 * w) / (2 * √(2 * π)) * (besselKL (1 / 4) (2 * w - 2 * Real.log 2) + besselKL (3 / 4) (2 * w - 2 * Real.log 2)) ∧
    pcfU 1 (cexp w) = cexp (3 / 2 * w) / √(2 * π) * (besselKL (3 / 4) (2 * w - 2 * Real.log 2) - besselKL (1 / 4) (2 * w - 2 * Real.log 2)) := by
  have hz0 := Complex.exp_ne_zero w
  have e3 : cexp (3 / 2 * w) = cexp (w / 2) * cexp w := by rw [← Complex.exp_add]; congr 1; ring
  have e5 : cexp (5 / 2 * w) = cexp (w / 2) * cexp w * cexp w := by rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  have d1 := besselKL_deriv (-(1 / 4)) (2 * w - 2 * Real.log 2)
  have d2 := besselKL_deriv (1 / 4) (2 * w - 2 * Real.log 2)
  rw [show besselKL (-(1 / 4)) = besselKL (1 / 4) from funext fun w => dlmf_10_27_3_L _ w, show (-(1 / 4) + 1 : ℂ) = 3 / 4 by norm_num, exp_two_mul_sub] at d1
  rw [show (1 / 4 + 1 : ℂ) = 5 / 4 by norm_num, exp_two_mul_sub] at d2
  have h0 := dlmf_12_7_10_L w
  -- the derivative of 12.7.10
  have hU : pcfUD 0 (cexp w) = -(cexp (3 / 2 * w) / (2 * √(2 * π)) * besselKL (3 / 4) (2 * w - 2 * Real.log 2)) := by
    have k1 := (isPCFOn_pcfU 0 (cexp w) (mem_univ _)).1.comp w (Complex.hasDerivAt_exp w)
    have hl : HasDerivAt (fun w : ℂ => 2 * w - 2 * Real.log 2) 2 w := by simpa using ((hasDerivAt_id w).const_mul 2).sub_const (2 * (Real.log 2 : ℂ))
    have hh : HasDerivAt (fun w : ℂ => cexp (w / 2) / √(2 * π)) (cexp (w / 2) * (1 / 2) / √(2 * π)) w := (((hasDerivAt_id w).div_const 2).cexp).div_const _
    have k2 := hh.mul ((differentiable_besselKL (1 / 4) (2 * w - 2 * Real.log 2)).hasDerivAt.comp w hl)
    have k3 := k1.unique (k2.congr_of_eventuallyEq (Filter.Eventually.of_forall dlmf_12_7_10_L))
    rw [d1] at k3
    apply mul_right_cancel₀ hz0
    simp only [Function.comp_apply] at k3
    rw [k3, e3]
    ring
  have hm1 : pcfU (-1) (cexp w) = cexp (3 / 2 * w) / (2 * √(2 * π)) * (besselKL (1 / 4) (2 * w - 2 * Real.log 2) + besselKL (3 / 4) (2 * w - 2 * Real.log 2)) := by
    have := pcfU_lower 0 (cexp w)
    rw [zero_sub] at this
    rw [this, h0, hU, e3]; ring
  have h1 := pcfU_three_term 0 (cexp w)
  have h2 := pcfU_three_term (-1) (cexp w)
  rw [zero_sub, zero_add, zero_add] at h1
  rw [show (-1 - 1 : ℂ) = -2 by norm_num, show (-1 + 1 : ℂ) = 0 by norm_num] at h2
  refine ⟨?_, hm1, ?_⟩
  · have hK : besselKL (1 / 4) (2 * w - 2 * Real.log 2) = 1 / 2 * cexp w ^ 2 * (besselKL (5 / 4) (2 * w - 2 * Real.log 2) - besselKL (3 / 4) (2 * w - 2 * Real.log 2)) := by
      linear_combination 2 * d1 - 2 * d2
    rw [hm1, h0, e3] at h2
    rw [e5]
    linear_combination -h2 - (cexp (w / 2) / (2 * √(2 * π))) * hK
  · rw [hm1, h0, e3] at h1
    rw [e3]
    linear_combination 2 * h1

/-- **`V(0, z) = ½z^{½}(I_{¼}(¼z²) + I_{−¼}(¼z²))`** on the surface. -/
theorem pcfV_zero_L (w : ℂ) : pcfV 0 (cexp w) = 1 / 2 * cexp (w / 2) * (besselIL (1 / 4) (2 * w - 2 * Real.log 2) + besselIL (-(1 / 4)) (2 * w - 2 * Real.log 2)) := by
  obtain ⟨r, y, hr, hr0, hy0, hy, hyz, h2, hs, i1, i2⟩ := pcf_quarter_data w
  obtain ⟨u1, u2⟩ := pcu_zero_eq_besselE (cexp w)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hsin : Complex.sin (π * (1 / 4)) = r ^ 2 / 2 := by
    rw [← hs, show (π * (1 / 4) : ℂ) = ((π / 4 : ℝ) : ℂ) by push_cast; ring, ← ofReal_sin, Real.sin_pi_div_four]; push_cast; rfl
  have hr3 : (2 : ℂ) ^ (3 / 4 : ℂ) = r ^ 3 := by rw [← h2, ← cpow_nat_mul]; congr 1; norm_num
  have g1 : Gamma (3 / 4 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have g2 : Gamma (1 / 4 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hG := Complex.Gamma_mul_Gamma_one_sub (1 / 4)
  rw [show (1 - 1 / 4 : ℂ) = 3 / 4 by norm_num, hsin, eq_div_iff (by positivity)] at hG
  rw [pcfV, pcfV0, pcfV1, u1, u2, i1, i2, ← hy, ← hyz, zero_div, zero_add, zero_add, sub_zero, sub_zero, add_zero, add_zero, h2, hr3, ← hG]
  generalize besselE (-(1 / 4)) _ = A
  generalize besselE (1 / 4) _ = B
  generalize Gamma (3 / 4 : ℂ) = G at g1
  generalize Gamma (1 / 4 : ℂ) = H at g2
  field_simp
  linear_combination (y ^ 2 * B * (r ^ 4 + 2)) * hr

/-! ### Principal values -/

/-- `ln(¼z²) = 2 ln z − 2 ln 2` for `−½π < ph z ≤ ½π`. -/
theorem log_quarter_sq {z : ℂ} (hz : z ≠ 0) (h1 : -(π / 2) < arg z) (h2 : arg z ≤ π / 2) : log (1 / 4 * z ^ 2) = 2 * log z - 2 * Real.log 2 := by
  have e : 1 / 4 * z ^ 2 = cexp (2 * log z - 2 * Real.log 2) := by rw [exp_two_mul_sub, Complex.exp_log hz]
  have hi : (2 * log z - 2 * Real.log 2).im = 2 * arg z := by simp [log_im]
  rw [e, Complex.log_exp] <;> rw [hi] <;> linarith

theorem quarter_sq_ne_zero {z : ℂ} (hz : z ≠ 0) : 1 / 4 * z ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hz)

/-- **DLMF 12.7.8**: `U(−2, z) = (z^{5/2}/(4√(2π)))(2K_{¼}(¼z²) + 3K_{¾}(¼z²) − K_{5/4}(¼z²))`, `−½π < ph z ≤ ½π`. -/
theorem dlmf_12_7_8 {z : ℂ} (hz : z ≠ 0) (h1 : -(π / 2) < arg z) (h2 : arg z ≤ π / 2) : pcfU (-2) z =
    z ^ (5 / 2 : ℂ) / (4 * √(2 * π)) * (2 * besselK (1 / 4) (1 / 4 * z ^ 2) + 3 * besselK (3 / 4) (1 / 4 * z ^ 2) - besselK (5 / 4) (1 / 4 * z ^ 2)) := by
  have h := (dlmf_12_7_8_to_11_L (log z)).1
  have hq := quarter_sq_ne_zero hz
  rwa [← log_quarter_sq hz h1 h2, besselKL_log _ hq, besselKL_log _ hq, besselKL_log _ hq, Complex.exp_log hz, mul_comm (5 / 2), ← cpow_def_of_ne_zero hz] at h

/-- **DLMF 12.7.9**: `U(−1, z) = (z^{3/2}/(2√(2π)))(K_{¼}(¼z²) + K_{¾}(¼z²))`, `−½π < ph z ≤ ½π`. -/
theorem dlmf_12_7_9 {z : ℂ} (hz : z ≠ 0) (h1 : -(π / 2) < arg z) (h2 : arg z ≤ π / 2) : pcfU (-1) z =
    z ^ (3 / 2 : ℂ) / (2 * √(2 * π)) * (besselK (1 / 4) (1 / 4 * z ^ 2) + besselK (3 / 4) (1 / 4 * z ^ 2)) := by
  have h := (dlmf_12_7_8_to_11_L (log z)).2.1
  have hq := quarter_sq_ne_zero hz
  rwa [← log_quarter_sq hz h1 h2, besselKL_log _ hq, besselKL_log _ hq, Complex.exp_log hz, mul_comm (3 / 2), ← cpow_def_of_ne_zero hz] at h

theorem pcf_div_two_pi_cpow_half {z : ℂ} : (z / (2 * π)) ^ (1 / 2 : ℂ) = z ^ (1 / 2 : ℂ) / √(2 * π) := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  rw [show z / (2 * π) = (((2 * π)⁻¹ : ℝ) : ℂ) * z by push_cast; rw [div_eq_mul_inv, mul_comm], ofReal_mul_cpow (by positivity), show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_inv, ofReal_inv]
  rw [mul_comm, ← div_eq_mul_inv]

/-- **DLMF 12.7.10**: `U(0, z) = √(z/(2π))K_{¼}(¼z²)`, `−½π < ph z ≤ ½π`. -/
theorem dlmf_12_7_10 {z : ℂ} (hz : z ≠ 0) (h1 : -(π / 2) < arg z) (h2 : arg z ≤ π / 2) : pcfU 0 z =
    (z / (2 * π)) ^ (1 / 2 : ℂ) * besselK (1 / 4) (1 / 4 * z ^ 2) := by
  have h := dlmf_12_7_10_L (log z)
  rwa [← log_quarter_sq hz h1 h2, besselKL_log _ (quarter_sq_ne_zero hz), Complex.exp_log hz, div_eq_mul_one_div (log z), ← cpow_def_of_ne_zero hz, ← pcf_div_two_pi_cpow_half] at h

/-- **DLMF 12.7.11**: `U(1, z) = (z^{3/2}/√(2π))(K_{¾}(¼z²) − K_{¼}(¼z²))`, `−½π < ph z ≤ ½π`. -/
theorem dlmf_12_7_11 {z : ℂ} (hz : z ≠ 0) (h1 : -(π / 2) < arg z) (h2 : arg z ≤ π / 2) : pcfU 1 z =
    z ^ (3 / 2 : ℂ) / √(2 * π) * (besselK (3 / 4) (1 / 4 * z ^ 2) - besselK (1 / 4) (1 / 4 * z ^ 2)) := by
  have h := (dlmf_12_7_8_to_11_L (log z)).2.2
  have hq := quarter_sq_ne_zero hz
  rwa [← log_quarter_sq hz h1 h2, besselKL_log _ hq, besselKL_log _ hq, Complex.exp_log hz, mul_comm (3 / 2), ← cpow_def_of_ne_zero hz] at h

/-- `V(0, z) = ½z^{½}(I_{¼}(¼z²) + I_{−¼}(¼z²))`, `−½π < ph z ≤ ½π`. -/
theorem pcfV_zero {z : ℂ} (hz : z ≠ 0) (h1 : -(π / 2) < arg z) (h2 : arg z ≤ π / 2) : pcfV 0 z =
    1 / 2 * z ^ (1 / 2 : ℂ) * (besselI (1 / 4) (1 / 4 * z ^ 2) + besselI (-(1 / 4)) (1 / 4 * z ^ 2)) := by
  have h := pcfV_zero_L (log z)
  have hq := quarter_sq_ne_zero hz
  rwa [← log_quarter_sq hz h1 h2, besselIL_log _ hq, besselIL_log _ hq, Complex.exp_log hz, div_eq_mul_one_div (log z), ← cpow_def_of_ne_zero hz] at h

/-! ### 10.39.3, 10.39.4 -/

/-- **DLMF 10.39.3**: `K_{¼}(z) = π^{½}z^{−¼}U(0, 2z^{½})`, `z ≠ 0`, principal values.
**DLMF 10.39.4**: `K_{¾}(z) = ½π^{½}z^{−¾}(½U(1, 2z^{½}) + U(−1, 2z^{½}))`. -/
theorem dlmf_10_39_3_4 {z : ℂ} (hz : z ≠ 0) : besselK (1 / 4) z = √π * z ^ (-(1 / 4) : ℂ) * pcfU 0 (2 * z ^ (1 / 2 : ℂ)) ∧
    besselK (3 / 4) z = 1 / 2 * √π * z ^ (-(3 / 4) : ℂ) * (1 / 2 * pcfU 1 (2 * z ^ (1 / 2 : ℂ)) + pcfU (-1) (2 * z ^ (1 / 2 : ℂ))) := by
  have hp0 : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have hs0 := sqrt_two_ne_zero_c
  have hl : cexp (Real.log 2) = 2 := by rw [← ofReal_exp, Real.exp_log two_pos]; simp
  have hl2 : cexp (Real.log 2 / 2) = (√2 : ℝ) := by
    rw [show (Real.log 2 / 2 : ℂ) = ((Real.log 2 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_exp, ← Real.log_sqrt two_pos.le, Real.exp_log (by positivity)]
  have hw : cexp (log z / 2 + Real.log 2) = 2 * z ^ (1 / 2 : ℂ) := by
    rw [Complex.exp_add, hl, cpow_def_of_ne_zero hz, div_eq_mul_one_div]; ring
  have hζ : 2 * (log z / 2 + Real.log 2) - 2 * Real.log 2 = log z := by ring
  have h0 := dlmf_12_7_10_L (log z / 2 + Real.log 2)
  obtain ⟨-, h1, h2⟩ := dlmf_12_7_8_to_11_L (log z / 2 + Real.log 2)
  have q1 : z ^ (-(1 / 4) : ℂ) * cexp (log z / 4) = 1 := by rw [cpow_def_of_ne_zero hz, ← Complex.exp_add, show log z * -(1 / 4) + log z / 4 = 0 by ring, Complex.exp_zero]
  have q3 : z ^ (-(3 / 4) : ℂ) * cexp (3 / 4 * log z) = 1 := by rw [cpow_def_of_ne_zero hz, ← Complex.exp_add, show log z * -(3 / 4) + 3 / 4 * log z = 0 by ring, Complex.exp_zero]
  have a1 : cexp ((log z / 2 + Real.log 2) / 2) = cexp (log z / 4) * (√2 : ℝ) := by rw [← hl2, ← Complex.exp_add]; congr 1; ring
  have a3 : cexp (3 / 2 * (log z / 2 + Real.log 2)) = cexp (3 / 4 * log z) * (2 * (√2 : ℝ)) := by
    rw [← hl2]; nth_rw 3 [← hl]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  rw [hζ, besselKL_log _ hz, hw, a1, Real.sqrt_mul two_pos.le, ofReal_mul] at h0
  rw [hζ, besselKL_log _ hz, besselKL_log _ hz, hw, a3, Real.sqrt_mul two_pos.le, ofReal_mul] at h1 h2
  constructor
  · rw [h0]
    generalize ((√2 : ℝ) : ℂ) = s at *
    field_simp
    linear_combination (-besselK (1 / 4) z) * q1
  · rw [h1, h2]
    generalize cexp (3 / 4 * log z) = E at *
    generalize ((√2 : ℝ) : ℂ) = s at *
    field_simp
    linear_combination (-(2 * besselK (3 / 4) z)) * q3

end Azurite.DLMF
