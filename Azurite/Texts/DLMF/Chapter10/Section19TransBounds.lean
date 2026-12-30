/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-!
# Bounds for the saddle-point contour of the transition region

With `φ = ph ν`, the integrand of 10.9.18 at `x = ν + aν^{1/3}` has modulus
`exp(|ν| ℜE₀ + ℜ(aν^{1/3} sinh t))`, `E₀ = e^{iφ}(sinh t − t)`. The contour runs along the negative
real axis, the steepest ray `arg t = π/3 − φ/3` out of the saddle `t = 0`, and then along lines
parallel to the axes; on each piece `ℜE₀` is bounded above by an explicit negative quantity:

* on the ray `t = ue^{iψ}`, `ψ = π/3 − φ/3`, `0 ≤ u ≤ π`: `ℜE₀ ≤ −u³/20` (`re_E0_ray_le`), from
  `ℜ(e^{iφ}t³/6) = −u³/6` and `|sinh t − t − t³/6| ≤ sinh|t| − |t| − |t|³/6` (`norm_sinh_tail_le`);
* on `t = v + iy`: `ℜE₀ = cos φ (sinh v cos y − v) − sin φ (cosh v sin y − y)` (`re_E0_rect`).
-/

open Complex Real

namespace Azurite.DLMF

/-- `E₀ = ℜ(e^{iφ}(sinh t − t))`. -/
noncomputable def transE0 (φ : ℝ) (t : ℂ) : ℝ := (cexp (φ * I) * (Complex.sinh t - t)).re

/-! ### The tail of the sinh series -/

theorem sinh_tail_hasSum (z : ℂ) :
    HasSum (fun n : ℕ => z ^ (2 * (n + 2) + 1) / ((2 * (n + 2) + 1).factorial : ℂ))
      (Complex.sinh z - z - z ^ 3 / 6) := by
  have h := (hasSum_nat_add_iff' 2).2 (Complex.hasSum_sinh z)
  convert h using 1
  simp [Finset.sum_range_succ, Nat.factorial]
  ring

theorem real_sinh_tail_hasSum (r : ℝ) :
    HasSum (fun n : ℕ => r ^ (2 * (n + 2) + 1) / ((2 * (n + 2) + 1).factorial : ℝ))
      (Real.sinh r - r - r ^ 3 / 6) := by
  have h := (hasSum_nat_add_iff' 2).2 (Real.hasSum_sinh r)
  convert h using 1
  simp [Finset.sum_range_succ, Nat.factorial]
  ring

/-- `|sinh z − z − z³/6| ≤ sinh|z| − |z| − |z|³/6`. -/
theorem norm_sinh_tail_le (z : ℂ) :
    ‖Complex.sinh z - z - z ^ 3 / 6‖ ≤ Real.sinh ‖z‖ - ‖z‖ - ‖z‖ ^ 3 / 6 :=
  (sinh_tail_hasSum z).norm_le_of_bounded (real_sinh_tail_hasSum ‖z‖) fun n => by
    rw [norm_div, norm_pow, Complex.norm_natCast]

/-- For `0 ≤ u ≤ L`: `sinh u − u − u³/6 ≤ u³ (sinh L − L − L³/6)/L³`. -/
theorem real_sinh_tail_le {u L : ℝ} (hu : 0 ≤ u) (huL : u ≤ L) (hL : 0 < L) :
    Real.sinh u - u - u ^ 3 / 6 ≤ u ^ 3 * ((Real.sinh L - L - L ^ 3 / 6) / L ^ 3) := by
  have h1 := real_sinh_tail_hasSum u
  have h2 := (real_sinh_tail_hasSum L).mul_left (u ^ 3 / L ^ 3)
  rw [show u ^ 3 * ((Real.sinh L - L - L ^ 3 / 6) / L ^ 3) =
    u ^ 3 / L ^ 3 * (Real.sinh L - L - L ^ 3 / 6) by ring]
  refine hasSum_le (fun n => ?_) h1 h2
  have hpow : u ^ (2 * (n + 2) + 1) ≤ u ^ 3 / L ^ 3 * L ^ (2 * (n + 2) + 1) := by
    rw [show u ^ (2 * (n + 2) + 1) = u ^ 3 * u ^ (2 * n + 2) by ring,
      show L ^ (2 * (n + 2) + 1) = L ^ 3 * L ^ (2 * n + 2) by ring]
    have : u ^ (2 * n + 2) ≤ L ^ (2 * n + 2) := pow_le_pow_left₀ hu huL _
    have hL3 : 0 < L ^ 3 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hL3]
    calc u ^ 3 * u ^ (2 * n + 2) * L ^ 3 ≤ u ^ 3 * L ^ (2 * n + 2) * L ^ 3 := by gcongr
      _ = u ^ 3 * (L ^ 3 * L ^ (2 * n + 2)) := by ring
  have hf : (0 : ℝ) < ((2 * (n + 2) + 1).factorial : ℝ) := by positivity
  calc u ^ (2 * (n + 2) + 1) / ((2 * (n + 2) + 1).factorial : ℝ)
      ≤ u ^ 3 / L ^ 3 * L ^ (2 * (n + 2) + 1) / ((2 * (n + 2) + 1).factorial : ℝ) := by gcongr
    _ = u ^ 3 / L ^ 3 * (L ^ (2 * (n + 2) + 1) / ((2 * (n + 2) + 1).factorial : ℝ)) := by ring

/-- `sinh π < 11.75`. -/
theorem sinh_pi_lt : Real.sinh π < 11.75 := by
  have he : Real.exp π < 23.5 := by
    have h1 : Real.exp π ≤ Real.exp 3.1416 := Real.exp_le_exp.2 pi_lt_d4.le
    have h2 : Real.exp 3.1416 = Real.exp 1 ^ 3 * Real.exp 0.1416 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]; norm_num
    have h3 : Real.exp 0.1416 ≤ 1 / (1 - 0.1416) := by
      have := Real.exp_bound_div_one_sub_of_interval' (x := 0.1416) (by norm_num) (by norm_num)
      exact this.le
    have h4 := Real.exp_one_lt_d9
    have h5 : Real.exp 1 ^ 3 < 2.7182818286 ^ 3 := by
      gcongr
    rw [h2] at h1
    have : Real.exp 1 ^ 3 * Real.exp 0.1416 < 2.7182818286 ^ 3 * (1 / (1 - 0.1416)) := by
      calc Real.exp 1 ^ 3 * Real.exp 0.1416 < 2.7182818286 ^ 3 * Real.exp 0.1416 := by
            gcongr
        _ ≤ 2.7182818286 ^ 3 * (1 / (1 - 0.1416)) := by gcongr
    have hn : (2.7182818286 : ℝ) ^ 3 * (1 / (1 - 0.1416)) < 23.5 := by norm_num
    linarith
  rw [Real.sinh_eq]
  have := Real.exp_pos (-π)
  linarith

/-! ### `ℜE₀` on the steepest ray -/

theorem re_cexp_mul_ray_cube (φ u : ℝ) :
    (cexp (φ * I) * ((u : ℂ) * cexp ((π / 3 - φ / 3 : ℝ) * I)) ^ 3 / 6).re = -(u ^ 3 / 6) := by
  have : cexp (φ * I) * ((u : ℂ) * cexp ((π / 3 - φ / 3 : ℝ) * I)) ^ 3 / 6 =
      ((-(u ^ 3 / 6) : ℝ) : ℂ) := by
    rw [mul_pow, ← Complex.exp_natCast_mul, show cexp (φ * I) * ((u : ℂ) ^ 3 *
      cexp (((3 : ℕ) : ℂ) * ((π / 3 - φ / 3 : ℝ) * I))) / 6 =
      (u : ℂ) ^ 3 / 6 * cexp (φ * I + ((3 : ℕ) : ℂ) * ((π / 3 - φ / 3 : ℝ) * I)) by
        rw [Complex.exp_add]; ring]
    rw [show φ * I + ((3 : ℕ) : ℂ) * ((π / 3 - φ / 3 : ℝ) * I) = (π : ℂ) * I by push_cast; ring,
      Complex.exp_pi_mul_I]
    push_cast; ring
  rw [this, ofReal_re]

/-- **On the steepest ray** `t = ue^{iψ}`, `ψ = π/3 − φ/3`, `0 ≤ u ≤ π`: `ℜE₀ ≤ −u³/20`. -/
theorem re_E0_ray_le (φ : ℝ) {u : ℝ} (hu : 0 ≤ u) (huπ : u ≤ π) :
    transE0 φ ((u : ℂ) * cexp ((π / 3 - φ / 3 : ℝ) * I)) ≤ -(u ^ 3 / 20) := by
  set t : ℂ := (u : ℂ) * cexp ((π / 3 - φ / 3 : ℝ) * I)
  have ht : ‖t‖ = u := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg hu, mul_one]
  have hsplit : cexp (φ * I) * (Complex.sinh t - t) =
      cexp (φ * I) * t ^ 3 / 6 + cexp (φ * I) * (Complex.sinh t - t - t ^ 3 / 6) := by ring
  have h1 : (cexp (φ * I) * (Complex.sinh t - t - t ^ 3 / 6)).re ≤ Real.sinh u - u - u ^ 3 / 6 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have := norm_sinh_tail_le t
    rwa [ht] at this
  have h2 := real_sinh_tail_le hu huπ Real.pi_pos
  have h3 : (Real.sinh π - π - π ^ 3 / 6) / π ^ 3 ≤ 1 / 6 - 1 / 20 := by
    have hp := Real.pi_gt_d2
    have hs := sinh_pi_lt
    rw [div_le_iff₀ (by positivity)]
    have : (30.95 : ℝ) ≤ π ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3.14) hp.le 3
      norm_num at this; linarith
    nlinarith
  have h4 : u ^ 3 * ((Real.sinh π - π - π ^ 3 / 6) / π ^ 3) ≤ u ^ 3 * (1 / 6 - 1 / 20) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 := re_cexp_mul_ray_cube φ u
  unfold transE0
  rw [hsplit, add_re]
  linarith

/-! ### `ℜE₀` on lines parallel to the axes -/

/-- `ℜ(e^{iφ}(sinh(v + iy) − v − iy)) = cos φ (sinh v cos y − v) − sin φ (cosh v sin y − y)`. -/
theorem re_E0_rect (φ v y : ℝ) :
    transE0 φ ((v : ℂ) + y * I) =
      Real.cos φ * (Real.sinh v * Real.cos y - v) - Real.sin φ * (Real.cosh v * Real.sin y - y) := by
  have hs : Complex.sinh ((v : ℂ) + y * I) =
      ((Real.sinh v * Real.cos y : ℝ) : ℂ) + ((Real.cosh v * Real.sin y : ℝ) : ℂ) * I := by
    rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, ← ofReal_sinh, ← ofReal_cosh,
      ← ofReal_cos, ← ofReal_sin]
    push_cast; ring
  have he : cexp (φ * I) = ((Real.cos φ : ℝ) : ℂ) + ((Real.sin φ : ℝ) : ℂ) * I := by
    rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  unfold transE0
  rw [hs, he]
  simp only [mul_re, add_re, sub_re, ofReal_re, ofReal_im, mul_im, add_im, sub_im, I_re, I_im]
  ring

/-- On the negative real axis: `ℜE₀(−u) = −cos φ (sinh u − u)`. -/
theorem re_E0_neg (φ u : ℝ) : transE0 φ (-(u : ℂ)) = -(Real.cos φ * (Real.sinh u - u)) := by
  have := re_E0_rect φ (-u) 0
  simp only [ofReal_neg, ofReal_zero, zero_mul, add_zero, Real.sinh_neg, Real.cos_zero,
    Real.sin_zero, mul_zero, mul_one] at this
  rw [this]; ring

/-- On `ℑt = π`: `ℜE₀ = −cos φ (sinh v + v) + π sin φ`. -/
theorem re_E0_pi (φ v : ℝ) :
    transE0 φ ((v : ℂ) + π * I) = -(Real.cos φ * (Real.sinh v + v)) + π * Real.sin φ := by
  rw [re_E0_rect, Real.cos_pi, Real.sin_pi]; ring

/-- On `ℑt = π/2`: `ℜE₀ = −v cos φ − sin φ (cosh v − π/2)`. -/
theorem re_E0_half_pi (φ v : ℝ) :
    transE0 φ ((v : ℂ) + (π / 2 : ℝ) * I) = -(v * Real.cos φ) - Real.sin φ * (Real.cosh v - π / 2) := by
  rw [re_E0_rect, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring

theorem cosh_one_lt_sqrt_three : Real.cosh 1 < √3 - 0.18 := by
  have he := Real.exp_one_lt_d9
  have he' := Real.exp_one_gt_d9
  have hinv : Real.exp (-1) < 0.3679 := by
    rw [Real.exp_neg]
    rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have h3 : (1.732 : ℝ) < √3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [Real.cosh_eq]
  linarith

/-- **The vertical piece for `φ ≤ 0`**: for `0 ≤ v ≤ 1`, `√3 ≤ y ≤ π`, `−π/2 ≤ φ ≤ 0`:
`ℜE₀ ≤ −(v cos φ + 0.18 |sin φ|)`. -/
theorem re_E0_vert_neg {φ v y : ℝ} (hφ0 : φ ≤ 0) (hφ1 : -(π / 2) ≤ φ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hy0 : √3 ≤ y) (hyπ : y ≤ π) :
    transE0 φ ((v : ℂ) + y * I) ≤ -(v * Real.cos φ + 0.18 * -Real.sin φ) := by
  rw [re_E0_rect]
  have hc : 0 ≤ Real.cos φ := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hφ1 (by linarith [Real.pi_pos])
  have hs : Real.sin φ ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hφ0 (by linarith [Real.pi_pos])
  have hcy : Real.cos y ≤ 0 := by
    refine Real.cos_nonpos_of_pi_div_two_le_of_le ?_ (by linarith)
    have : π / 2 < 1.5708 := by linarith [Real.pi_lt_d4]
    have h3 : (1.732 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have h1 : Real.sinh v * Real.cos y ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.sinh_nonneg_iff.2 hv0) hcy
  have hch : Real.cosh v ≤ Real.cosh 1 := by
    rw [Real.cosh_le_cosh, abs_of_nonneg hv0, abs_of_pos one_pos]; exact hv1
  have hsy : Real.sin y ≤ 1 := Real.sin_le_one y
  have hsy0 : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi (by
    have h3 : (1.732 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith) hyπ
  have h2 : Real.cosh v * Real.sin y - y ≤ -0.18 := by
    have := cosh_one_lt_sqrt_three
    have : Real.cosh v * Real.sin y ≤ Real.cosh 1 := by
      calc Real.cosh v * Real.sin y ≤ Real.cosh v * 1 := by
            gcongr
        _ ≤ Real.cosh 1 := by rw [mul_one]; exact hch
    linarith
  have e1 : Real.cos φ * (Real.sinh v * Real.cos y - v) ≤ -(v * Real.cos φ) := by nlinarith
  have e2 : -(Real.sin φ * (Real.cosh v * Real.sin y - y)) ≤ -(0.18 * -Real.sin φ) := by nlinarith
  linarith

theorem cos_five_pi_div_twelve_gt : 1 / 4 < Real.cos (5 * π / 12) := by
  rw [show 5 * π / 12 = π / 2 - π / 12 by ring, Real.cos_pi_div_two_sub]
  have h1 : 0 < π / 12 := by positivity
  have h2 : π / 12 ≤ 1 := by linarith [Real.pi_lt_d2]
  have h := Real.sin_gt_sub_cube h1
  have h3 : (π / 12) ^ 3 / 6 ≤ (3.15 / 12) ^ 3 / 6 := by
    gcongr; linarith [Real.pi_lt_d2]
  have : (3.14 : ℝ) / 12 ≤ π / 12 := by linarith [Real.pi_gt_d2]
  norm_num at h3 ⊢
  linarith

theorem sqrt_two_div_two_gt : (0.7 : ℝ) < √2 / 2 := by
  have : (1.4 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- On the `φ ≤ 0` path the ray ends at `v = 2 cos ψ ≥ 1/2` when `φ ≥ −π/4`. -/
theorem two_cos_psi_ge {φ : ℝ} (h1 : -(π / 4) ≤ φ) (h0 : φ ≤ 0) :
    1 / 2 ≤ 2 * Real.cos (π / 3 - φ / 3) := by
  have h := cos_five_pi_div_twelve_gt
  have : Real.cos (5 * π / 12) ≤ Real.cos (π / 3 - φ / 3) := by
    refine Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by linarith)
  linarith

/-- `v cos φ + 0.18(−sin φ) ≥ 1/8` on the `φ ≤ 0` path (`v = 2 cos ψ` or larger). -/
theorem vert_neg_margin {φ v : ℝ} (h1 : -(π / 2) ≤ φ) (h0 : φ ≤ 0)
    (hv : 2 * Real.cos (π / 3 - φ / 3) ≤ v) : 1 / 8 ≤ v * Real.cos φ + 0.18 * -Real.sin φ := by
  have hc : 0 ≤ Real.cos φ := Real.cos_nonneg_of_neg_pi_div_two_le_of_le h1 (by linarith [Real.pi_pos])
  have hs : Real.sin φ ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le h0 (by linarith [Real.pi_pos])
  have hψ : 0 ≤ Real.cos (π / 3 - φ / 3) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hv0 : 0 ≤ v := by linarith
  have h2 := sqrt_two_div_two_gt
  rcases le_or_gt (-(π / 4)) φ with h | h
  · have hv' : 1 / 2 ≤ v := (two_cos_psi_ge h h0).trans hv
    have hcφ : √2 / 2 ≤ Real.cos φ := by
      rw [← Real.cos_pi_div_four, ← Real.cos_neg φ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
        (by linarith)
    nlinarith
  · have hsφ : √2 / 2 ≤ -Real.sin φ := by
      rw [← Real.sin_pi_div_four, ← Real.sin_neg φ]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
        (by linarith)
    nlinarith [mul_nonneg hv0 hc]

/-- **The horizontal piece `ℑt = π/2` for `φ ≥ 0`**: `ℜE₀ ≤ −1/4` when `v ≥ 0.9`, and `v ≥ π/2`
in case `φ ≥ π/4`. -/
theorem re_E0_half_pi_le {φ v : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ π / 2) (hv : 0.9 ≤ v)
    (hv' : π / 4 ≤ φ → π / 2 ≤ v) : transE0 φ ((v : ℂ) + (π / 2 : ℝ) * I) ≤ -(1 / 4) := by
  rw [re_E0_half_pi]
  have hc : 0 ≤ Real.cos φ := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h1
  have hs : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hch := Real.cosh_le_cosh.mpr (show |(0 : ℝ)| ≤ |v| by simp)
  have hcosh : 1 + v ^ 2 / 2 ≤ Real.cosh v := by
    have h := sum_le_hasSum (Finset.range 2) (fun i _ => by positivity) (Real.hasSum_cosh v)
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have h2 := sqrt_two_div_two_gt
  have hπ := Real.pi_lt_d4
  have hπ' := Real.pi_gt_d4
  rcases le_or_gt φ (π / 4) with h | h
  · have hcφ : √2 / 2 ≤ Real.cos φ := by
      rw [← Real.cos_pi_div_four]
      exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h
    have hs1 : Real.sin φ ≤ 1 := Real.sin_le_one φ
    have : π / 2 - Real.cosh v ≤ 0.17 := by nlinarith
    nlinarith
  · have hv2 := hv' h.le
    have hsφ : √2 / 2 ≤ Real.sin φ := by
      rw [← Real.sin_pi_div_four]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) h1 h.le
    have : 0.6 ≤ Real.cosh v - π / 2 := by nlinarith
    have hv0' : 0 ≤ v := by linarith
    nlinarith [mul_nonneg hv0' hc]

theorem cos_ge_sin_delta {φ δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ π / 2) (h1 : -(π / 2 - δ) ≤ φ) (h2 : φ ≤ π / 2 - δ) :
    Real.sin δ ≤ Real.cos φ := by
  rw [← Real.cos_pi_div_two_sub, ← Real.cos_abs φ]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ?_
  rw [abs_le]; constructor <;> linarith

/-- **The vertical piece at `ℜt = U` for `φ ≥ 0`**: `ℜE₀ ≤ −1` once `U ≥ 2` and
`sinh U sin δ ≥ π + 1`. -/
theorem re_E0_vert_U {φ U y δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) (h0 : 0 ≤ φ)
    (h1 : φ ≤ π / 2 - δ) (hU : 2 ≤ U) (hUs : π + 1 ≤ Real.sinh U * Real.sin δ)
    (hy0 : π / 2 ≤ y) (hy1 : y ≤ π) : transE0 φ ((U : ℂ) + y * I) ≤ -1 := by
  rw [re_E0_rect]
  have hc : Real.sin δ ≤ Real.cos φ := cos_ge_sin_delta hδ0.le hδ (by linarith) h1
  have hsδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  have hsδ1 : Real.sin δ ≤ 1 := Real.sin_le_one δ
  have hs : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hcy : Real.cos y ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hy0 (by linarith)
  have hsy : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hy1
  have hAB : 1 ≤ Real.sin y - Real.cos y := by
    have := Real.sin_sq_add_cos_sq y
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hsy hcy]
  have hsh : 0 ≤ Real.sinh U := Real.sinh_nonneg_iff.2 (by linarith)
  have hch : Real.sinh U ≤ Real.cosh U := (Real.sinh_lt_cosh U).le
  have hshπ : π + 1 ≤ Real.sinh U := by nlinarith
  have hU' : Real.cos φ * (Real.sinh U * Real.cos y - U) - Real.sin φ * (Real.cosh U * Real.sin y - y) ≤
      -(Real.sinh U * (Real.cos φ * -Real.cos y + Real.sin φ * Real.sin y)) - U * Real.cos φ +
        π * Real.sin φ := by
    have : Real.sin φ * (Real.sinh U * Real.sin y) ≤ Real.sin φ * (Real.cosh U * Real.sin y) := by
      gcongr
    nlinarith
  refine hU'.trans ?_
  have h2 := sqrt_two_div_two_gt
  rcases le_or_gt φ (π / 4) with h | h
  · have hsc : Real.sin φ ≤ Real.cos φ := by
      rw [← Real.cos_pi_div_two_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
        (by linarith)
    have hcφ : √2 / 2 ≤ Real.cos φ := by
      rw [← Real.cos_pi_div_four]
      exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h
    have hk : Real.sin φ ≤ Real.cos φ * -Real.cos y + Real.sin φ * Real.sin y := by
      nlinarith [mul_nonneg (sub_nonneg.2 hsc) (neg_nonneg.2 hcy)]
    nlinarith [mul_le_mul_of_nonneg_left hk hsh]
  · have hsc : Real.cos φ ≤ Real.sin φ := by
      rw [← Real.cos_pi_div_two_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith)
        (by linarith)
    have hk : Real.cos φ ≤ Real.cos φ * -Real.cos y + Real.sin φ * Real.sin y := by
      nlinarith [mul_nonneg (sub_nonneg.2 hsc) hsy]
    have hcφ0 : 0 ≤ Real.cos φ := by linarith
    have hs1 : Real.sin φ ≤ 1 := Real.sin_le_one φ
    nlinarith [mul_le_mul_of_nonneg_left hk hsh, mul_le_mul_of_nonneg_left hc hsh]

/-- **The tail `ℑt = π` for `φ ≥ 0`**: `ℜE₀ ≤ −1 − (sin δ/2) sinh v` for `v ≥ U`. -/
theorem re_E0_tail_pos {φ U v δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ π / 2) (h0 : 0 ≤ φ)
    (h1 : φ ≤ π / 2 - δ) (hU0 : 0 ≤ U) (hUs : 2 * (π + 1) ≤ Real.sinh U * Real.sin δ) (hv : U ≤ v) :
    transE0 φ ((v : ℂ) + π * I) ≤ -1 - Real.sin δ / 2 * Real.sinh v := by
  rw [re_E0_pi]
  have hc : Real.sin δ ≤ Real.cos φ := cos_ge_sin_delta hδ0.le hδ (by linarith) h1
  have hsδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith [Real.pi_pos])
  have hs1 : Real.sin φ ≤ 1 := Real.sin_le_one φ
  have hshv : Real.sinh U ≤ Real.sinh v := Real.sinh_le_sinh.2 hv
  have hsh0 : 0 ≤ Real.sinh v := Real.sinh_nonneg_iff.2 (by linarith)
  have hv0 : 0 ≤ v := by linarith
  have e1 : Real.sin δ * (Real.sinh v + v) ≤ Real.cos φ * (Real.sinh v + v) := by gcongr
  have e2 : Real.sinh U * Real.sin δ ≤ Real.sinh v * Real.sin δ := by gcongr
  nlinarith [Real.pi_pos]

/-- **The tail `ℑt = π` for `φ ≤ 0`**: `ℜE₀ ≤ −1/8 − (sin δ/2) sinh v` for `v ≥ 2 cos ψ`. -/
theorem re_E0_tail_neg {φ v δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ π / 2) (h1 : -(π / 2 - δ) ≤ φ) (h0 : φ ≤ 0)
    (hv : 2 * Real.cos (π / 3 - φ / 3) ≤ v) :
    transE0 φ ((v : ℂ) + π * I) ≤ -(1 / 8) - Real.sin δ / 2 * Real.sinh v := by
  rw [re_E0_pi]
  have hc : Real.sin δ ≤ Real.cos φ := cos_ge_sin_delta hδ0 hδ h1 (by linarith)
  have hm := vert_neg_margin (by linarith) h0 hv
  have hψ : 0 ≤ Real.cos (π / 3 - φ / 3) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hv0 : 0 ≤ v := by linarith
  have hsh0 : 0 ≤ Real.sinh v := Real.sinh_nonneg_iff.2 hv0
  have hsδ : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ0 (by linarith [Real.pi_pos])
  have hs : Real.sin φ ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le h0 (by linarith [Real.pi_pos])
  have e1 : Real.sin δ * Real.sinh v ≤ Real.cos φ * Real.sinh v := by gcongr
  nlinarith [Real.pi_gt_three]

end Azurite.DLMF
