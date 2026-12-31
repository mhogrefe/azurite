/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section61
public import Azurite.Texts.DLMF.Chapter10.Section9Schlafli

@[expose] public section

/-!
# DLMF §10.64: Integral representations of the Kelvin functions

* **10.64.1**, **10.64.2**: `ber_n(x√2)`, `bei_n(x√2)` as integrals over `[0, π]`; for every integer `n` and real `x`.
* `kelvin_schlafli`: the corresponding representations for real order and `x > 0`, which DLMF mentions without stating
  them (Schläfli's integral 10.9.6 at `z = x(1 − i)`).
-/

open Complex MeasureTheory Set
open scoped Real

namespace Azurite.DLMF

/-- `cos(x(1 − i) sin t − νt)` in real and imaginary parts. -/
theorem cos_kelvin_arg (ν x t : ℝ) : cos ((x - x * I) * Real.sin t - ν * t) =
    ((Real.cos (x * Real.sin t - ν * t) * Real.cosh (x * Real.sin t) : ℝ) : ℂ) +
      I * ((Real.sin (x * Real.sin t - ν * t) * Real.sinh (x * Real.sin t) : ℝ) : ℂ) := by
  rw [show ((x : ℂ) - x * I) * Real.sin t - ν * t =
      ((x * Real.sin t - ν * t : ℝ) : ℂ) - ((x * Real.sin t : ℝ) : ℂ) * I by push_cast; ring,
    Complex.cos_sub, Complex.cos_mul_I, Complex.sin_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_cosh, ← ofReal_sinh]
  rw [ofReal_mul (Real.cos _), ofReal_mul (Real.sin (x * Real.sin t - ν * t))]
  ring

/-- The integral over `[0, π]` in real and imaginary parts. -/
theorem integral_cos_kelvin (ν x : ℝ) : ∫ t in (0 : ℝ)..π, cos ((x - x * I) * Real.sin t - ν * t) =
    ((∫ t in (0 : ℝ)..π, Real.cos (x * Real.sin t - ν * t) * Real.cosh (x * Real.sin t) : ℝ) : ℂ) +
      I * ((∫ t in (0 : ℝ)..π, Real.sin (x * Real.sin t - ν * t) * Real.sinh (x * Real.sin t) : ℝ) : ℂ) := by
  have c1 : Continuous fun t => Real.cos (x * Real.sin t - ν * t) * Real.cosh (x * Real.sin t) :=
    (by fun_prop : Continuous fun t => Real.cos (x * Real.sin t - ν * t)).mul
      (Real.continuous_cosh.comp (by fun_prop))
  have c2 : Continuous fun t => Real.sin (x * Real.sin t - ν * t) * Real.sinh (x * Real.sin t) :=
    (by fun_prop : Continuous fun t => Real.sin (x * Real.sin t - ν * t)).mul
      (Real.continuous_sinh.comp (by fun_prop))
  simp only [cos_kelvin_arg]
  have i1 : IntervalIntegrable (fun t : ℝ => ((Real.cos (x * Real.sin t - ν * t) * Real.cosh (x * Real.sin t) : ℝ) : ℂ))
      volume 0 π := (continuous_ofReal.comp c1).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t : ℝ => I * ((Real.sin (x * Real.sin t - ν * t) * Real.sinh (x * Real.sin t) : ℝ) : ℂ))
      volume 0 π := (continuous_const.mul (continuous_ofReal.comp c2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]

/-- `x√2 e^{3πi/4} = −x(1 − i)`. -/
theorem kelvin_arg_three_quarter (x : ℝ) : ((x * √2 : ℝ) : ℂ) * cexp (3 * π / 4 * I) = -(x - x * I) := by
  rw [show (3 * π / 4 * I : ℂ) = π / 4 * I + π / 2 * I by ring, Complex.exp_add, Complex.exp_pi_div_two_mul_I, ← mul_assoc,
    kelvin_ray_sqrt_two]
  linear_combination (x : ℂ) * I_sq

theorem kelvinJ_int_integral (n : ℤ) (x : ℝ) : kelvinJ n (x * √2) = (((-1) ^ n / π : ℝ) : ℂ) *
    (((∫ t in (0 : ℝ)..π, Real.cos (x * Real.sin t - n * t) * Real.cosh (x * Real.sin t) : ℝ) : ℂ) +
      I * ((∫ t in (0 : ℝ)..π, Real.sin (x * Real.sin t - n * t) * Real.sinh (x * Real.sin t) : ℝ) : ℂ)) := by
  have h := integral_cos_kelvin n x
  rw [ofReal_intCast] at h
  rw [← h, kelvinJ, kelvin_arg_three_quarter, ofReal_intCast, besselJ_int_neg, (dlmf_10_9_2 n _).1]
  push_cast; ring

/-- **DLMF 10.64.1**, for every integer `n` and real `x`. -/
theorem dlmf_10_64_1 (n : ℤ) (x : ℝ) : kelvinBer n (x * √2) =
    (-1) ^ n / π * ∫ t in (0 : ℝ)..π, Real.cos (x * Real.sin t - n * t) * Real.cosh (x * Real.sin t) := by
  rw [kelvinBer, kelvinJ_int_integral, re_ofReal_mul]; simp

/-- **DLMF 10.64.2**, for every integer `n` and real `x`. -/
theorem dlmf_10_64_2 (n : ℤ) (x : ℝ) : kelvinBei n (x * √2) =
    (-1) ^ n / π * ∫ t in (0 : ℝ)..π, Real.sin (x * Real.sin t - n * t) * Real.sinh (x * Real.sin t) := by
  rw [kelvinBei, kelvinJ_int_integral, im_ofReal_mul]; simp

/-! ### Real order -/

/-- `∫₀^∞ e^{−x(1−i) sinh t − νt}dt` in real and imaginary parts, `x > 0`. -/
theorem integral_exp_kelvin (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), cexp (-((x - x * I) * Real.sinh t) - ν * t) =
      ((∫ t in Ioi (0 : ℝ), Real.exp (-(x * Real.sinh t) - ν * t) * Real.cos (x * Real.sinh t) : ℝ) : ℂ) +
        I * ((∫ t in Ioi (0 : ℝ), Real.exp (-(x * Real.sinh t) - ν * t) * Real.sin (x * Real.sinh t) : ℝ) : ℂ) := by
  have hz : 0 < ((x : ℂ) - x * I).re := by simpa using hx
  have hi := integrableOn_schlafliT hz ν
  have e (t : ℝ) : cexp (-((x - x * I) * Real.sinh t) - ν * t) =
      ((Real.exp (-(x * Real.sinh t) - ν * t) : ℝ) : ℂ) * cexp ((x * Real.sinh t : ℝ) * I) := by
    rw [ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have h1 : (∫ t in Ioi (0 : ℝ), Real.exp (-(x * Real.sinh t) - ν * t) * Real.cos (x * Real.sinh t)) =
      ∫ t in Ioi (0 : ℝ), (cexp (-((x - x * I) * Real.sinh t) - ν * t)).re :=
    integral_congr_ae (Filter.Eventually.of_forall fun t => by
      dsimp only; rw [e, re_ofReal_mul, exp_ofReal_mul_I_re])
  have h2 : (∫ t in Ioi (0 : ℝ), Real.exp (-(x * Real.sinh t) - ν * t) * Real.sin (x * Real.sinh t)) =
      ∫ t in Ioi (0 : ℝ), (cexp (-((x - x * I) * Real.sinh t) - ν * t)).im :=
    integral_congr_ae (Filter.Eventually.of_forall fun t => by
      dsimp only; rw [e, im_ofReal_mul, exp_ofReal_mul_I_im])
  rw [h1, h2]
  have h := integral_re_add_im (𝕜 := ℂ) hi
  rw [← h, mul_comm I]
  rfl

/-- `ber_ν(x√2)` and `bei_ν(x√2)` for real `ν` and `x > 0` (the representations mentioned in §10.64): with
`A = ∫₀^π cos(x sin t − νt)cosh(x sin t)dt − sin(νπ)∫₀^∞ e^{−x sinh t − νt}cos(x sinh t)dt` and
`B = ∫₀^π sin(x sin t − νt)sinh(x sin t)dt − sin(νπ)∫₀^∞ e^{−x sinh t − νt}sin(x sinh t)dt`,
`πber_ν(x√2) = A cos(νπ) − B sin(νπ)`, `πbei_ν(x√2) = A sin(νπ) + B cos(νπ)`. -/
theorem kelvin_schlafli (ν : ℝ) {x : ℝ} (hx : 0 < x) {A B : ℝ}
    (hA : A = (∫ t in (0 : ℝ)..π, Real.cos (x * Real.sin t - ν * t) * Real.cosh (x * Real.sin t)) -
      Real.sin (ν * π) * ∫ t in Ioi (0 : ℝ), Real.exp (-(x * Real.sinh t) - ν * t) * Real.cos (x * Real.sinh t))
    (hB : B = (∫ t in (0 : ℝ)..π, Real.sin (x * Real.sin t - ν * t) * Real.sinh (x * Real.sin t)) -
      Real.sin (ν * π) * ∫ t in Ioi (0 : ℝ), Real.exp (-(x * Real.sinh t) - ν * t) * Real.sin (x * Real.sinh t)) :
    kelvinBer ν (x * √2) = (A * Real.cos (ν * π) - B * Real.sin (ν * π)) / π ∧
    kelvinBei ν (x * √2) = (A * Real.sin (ν * π) + B * Real.cos (ν * π)) / π := by
  have hy : 0 < x * √2 := mul_pos hx (Real.sqrt_pos.2 (by norm_num))
  have h1 := (dlmf_10_61_1 ν hy.le).2.1
  have e0 : ((x * √2 : ℝ) : ℂ) * cexp (-π / 4 * I) = x - x * I := by
    have h3 := kelvin_arg_three_quarter x
    rw [show (3 * π / 4 * I : ℂ) = -π / 4 * I + π * I by ring, Complex.exp_add, Complex.exp_pi_mul_I] at h3
    linear_combination -h3
  rw [kelvinBer_add_bei, e0, dlmf_10_9_6 ν (by simpa using hx), integral_cos_kelvin, integral_exp_kelvin ν hx,
    cexp_real_mul_pi_I] at h1
  have h2 : kelvinJ ν (x * √2) = ((1 / π : ℝ) : ℂ) *
      (((Real.cos (ν * π) : ℝ) + (Real.sin (ν * π) : ℝ) * I) * ((A : ℂ) + I * B)) := by
    rw [h1, hA, hB, show sin ((ν : ℂ) * π) = ((Real.sin (ν * π) : ℝ) : ℂ) by push_cast; rfl]
    simp only [ofReal_sub, ofReal_mul (Real.sin (ν * π)), ofReal_div, ofReal_one]
    ring
  constructor
  · rw [kelvinBer, h2, re_ofReal_mul]
    simp only [mul_re, add_re, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring
  · rw [kelvinBei, h2, im_ofReal_mul]
    simp only [mul_re, add_re, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; ring

end Azurite.DLMF
