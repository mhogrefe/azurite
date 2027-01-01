/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section14
public import Azurite.Texts.DLMF.Chapter10.Section21ProdJ
public import Azurite.Texts.DLMF.Chapter10.Section23Gegenbauer

@[expose] public section

/-!
# DLMF §12.14(vii): `W(0, ±x)` and Bessel functions of order `±¼`, `±¾`

* 12.14.13, 12.14.14 (`dlmf_12_14_13`, `dlmf_12_14_14`).
* 10.16.3, 10.16.4 (deferred from Chapter 10), for real `z > 0`, since `W(0, x)` is used for real `x` (`dlmf_10_16_3`, `dlmf_10_16_4`).
-/

open Complex Set
open scoped Real

namespace Azurite.DLMF

/-- `w₁(0, z)`, `w₂(0, z)`. -/
theorem pcw_zero_eq_besselE (z : ℂ) : pcw1 0 z = Gamma (3 / 4) * besselE (-(1 / 4)) (1 / 4 * z ^ 2) ∧ pcw2 0 z = z * (Gamma (1 / 4) / 4) * besselE (1 / 4) (1 / 4 * z ^ 2) := by
  obtain ⟨h0, h2, -⟩ := pcwω_facts
  obtain ⟨h3, h4⟩ := pcu_zero_eq_besselE (pcwω * z)
  have e : I * (1 / 4 * (pcwω * z) ^ 2) = 1 / 4 * z ^ 2 := by rw [mul_pow, h2]; linear_combination (-(1 / 4) * z ^ 2) * I_sq
  rw [e] at h3 h4
  rw [pcw1, pcw2, mul_zero, h3, h4]
  refine ⟨rfl, ?_⟩
  field_simp

theorem pcwD_zero_eq_besselE (z : ℂ) : pcw1D 0 z = -(z ^ 3 / 16) * (Gamma (3 / 4) * besselE (3 / 4) (1 / 4 * z ^ 2)) ∧ pcw2D 0 z = Gamma (1 / 4) * besselE (-(3 / 4)) (1 / 4 * z ^ 2) := by
  obtain ⟨h1, h2⟩ := isPCW_pcw 0
  have hq : HasDerivAt (fun z : ℂ => 1 / 4 * z ^ 2) (z / 2) z := ((hasDerivAt_pow 2 z).const_mul (1 / 4)).congr_deriv (by push_cast; ring)
  have d1 := (hasDerivAt_besselE (-(1 / 4)) (1 / 4 * z ^ 2)).comp z hq
  have d2 := (hasDerivAt_besselE (1 / 4) (1 / 4 * z ^ 2)).comp z hq
  rw [show ((-(1 / 4) + 1 : ℝ) : ℂ) = 3 / 4 by push_cast; norm_num] at d1
  rw [show ((1 / 4 + 1 : ℝ) : ℂ) = 5 / 4 by push_cast; norm_num] at d2
  push_cast at d1 d2
  constructor
  · have e : pcw1 0 = fun z => Gamma (3 / 4) * besselE (-(1 / 4)) (1 / 4 * z ^ 2) := funext fun z => (pcw_zero_eq_besselE z).1
    have k := h1 z
    rw [e] at k
    exact k.1.unique ((d1.const_mul _).congr_deriv (by ring))
  · have e : pcw2 0 = fun z => z * (Gamma (1 / 4) / 4) * besselE (1 / 4) (1 / 4 * z ^ 2) := funext fun z => (pcw_zero_eq_besselE z).2
    have k := h2 z
    rw [e] at k
    have hr := besselE_rec (-(3 / 4)) (1 / 4 * z ^ 2)
    rw [show (-(3 / 4) + 2 : ℂ) = 5 / 4 by norm_num, show (-(3 / 4) + 1 : ℂ) = 1 / 4 by norm_num] at hr
    refine k.1.unique ((((hasDerivAt_id z).mul_const (Gamma (1 / 4) / 4)).mul d2).congr_deriv ?_)
    simp only [id, Function.comp_apply]
    linear_combination (-Gamma (1 / 4)) * hr

/-- The values at `a = 0`. -/
theorem pcfW_zero_zero : pcfW0 0 * (Real.Gamma (3 / 4)) = 2 ^ (-(3 / 4) : ℝ) * 2 ^ (1 / 4 : ℝ) * √π ∧ pcfW1 0 * (Real.Gamma (1 / 4)) = -(2 ^ (-(1 / 4) : ℝ) * 2 ^ (1 / 4 : ℝ) * √π) := by
  have p1 := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 4 by norm_num)
  have p3 := Real.Gamma_pos_of_pos (show (0 : ℝ) < 3 / 4 by norm_num)
  have hm : Real.Gamma (1 / 4) * Real.Gamma (3 / 4) = √2 * π := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 4)
    rw [show π * (1 / 4) = π / 4 by ring, Real.sin_pi_div_four, show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num] at h
    rw [h, div_div_eq_mul_div, div_eq_iff (by positivity), mul_right_comm, Real.mul_self_sqrt two_pos.le]; ring
  have c1 : ‖Gamma (1 / 4 + 1 / 2 * I * ((0 : ℝ) : ℂ))‖ = Real.Gamma (1 / 4) := by
    rw [show (1 / 4 + 1 / 2 * I * ((0 : ℝ) : ℂ) : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg p1.le]
  have c3 : ‖Gamma (3 / 4 + 1 / 2 * I * ((0 : ℝ) : ℂ))‖ = Real.Gamma (3 / 4) := by
    rw [show (3 / 4 + 1 / 2 * I * ((0 : ℝ) : ℂ) : ℂ) = ((3 / 4 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg p3.le]
  have hs : (√2 * π) ^ (1 / 2 : ℝ) = 2 ^ (1 / 4 : ℝ) * √π := by
    rw [Real.mul_rpow (Real.sqrt_nonneg _) Real.pi_pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul two_pos.le]; norm_num
  have key {A B : ℝ} (hA : 0 < A) (hB : 0 < B) : (A / B) ^ (1 / 2 : ℝ) * B = (A * B) ^ (1 / 2 : ℝ) := by
    nth_rw 2 [← Real.rpow_one B]
    rw [Real.div_rpow hA.le hB.le, Real.mul_rpow hA.le hB.le, div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_sub hB]; norm_num
  constructor
  · rw [pcfW0, norm_div, c1, c3, mul_assoc, key p1 p3, hm, hs]; ring
  · rw [pcfW1, norm_div, c1, c3, mul_assoc, key p3 p1, mul_comm (Real.Gamma (3 / 4)), hm, hs]; ring

theorem two_rpow_quarters : ∃ q : ℝ, 0 < q ∧ q ^ 4 = 2 ∧ (2 : ℝ) ^ (1 / 4 : ℝ) = q ∧ (2 : ℝ) ^ (-(1 / 4) : ℝ) = 1 / q ∧ (2 : ℝ) ^ (-(3 / 4) : ℝ) = 1 / q ^ 3 ∧ (2 : ℝ) ^ (-(5 / 4) : ℝ) = 1 / q ^ 5 ∧ (2 : ℝ) ^ (-(9 / 4) : ℝ) = 1 / q ^ 9 := by
  have hp (n : ℕ) : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ n = 2 ^ ((n : ℝ) / 4) := by rw [← Real.rpow_mul_natCast two_pos.le]; congr 1; ring
  have hn (n : ℕ) (x : ℝ) (hx : x = -((n : ℝ) / 4)) : (2 : ℝ) ^ x = 1 / ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ n := by rw [hp, hx, Real.rpow_neg two_pos.le, one_div]
  refine ⟨2 ^ (1 / 4 : ℝ), by positivity, by rw [hp]; norm_num, rfl, ?_, hn 3 _ (by norm_num), hn 5 _ (by norm_num), hn 9 _ (by norm_num)⟩
  rw [hn 1 _ (by norm_num), pow_one]

/-- `J_ν(¼x²)`, `x > 0`, in powers of `s = √x`, `q = 2^{¼}`: `(⅛x²)^{j/4} = (√x/q³)ʲ`. -/
theorem besselJ_quarter {x : ℝ} (hx : 0 < x) (j : ℤ) : besselJ ((j : ℂ) / 4) (1 / 4 * (x : ℂ) ^ 2) = (((√x / (2 : ℝ) ^ (3 / 4 : ℝ)) ^ j : ℝ) : ℂ) * besselE ((j : ℂ) / 4) (1 / 4 * (x : ℂ) ^ 2) := by
  rw [besselJ_eq_mul_besselE, show (1 / 2 * (1 / 4 * (x : ℂ) ^ 2)) = ((1 / 8 * x ^ 2 : ℝ) : ℂ) by push_cast; ring, show (j : ℂ) / 4 = ((j / 4 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow (by positivity)]
  congr 2
  have e : 1 / 8 * x ^ 2 = (√x / (2 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) := by
    rw [div_pow, ← Real.rpow_mul_natCast two_pos.le, show √x ^ 4 = (√x ^ 2) ^ 2 by ring, Real.sq_sqrt hx.le]; norm_num; ring
  rw [e, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_intCast]; congr 1; push_cast; ring

/-- **DLMF 12.14.13**, `x > 0`. -/
theorem dlmf_12_14_13 {x : ℝ} (hx : 0 < x) : (pcfWr 0 x : ℂ) = (2 ^ (-(5 / 4) : ℝ) * √(π * x) : ℝ) * (besselJ (-(1 / 4)) (1 / 4 * (x : ℂ) ^ 2) - besselJ (1 / 4) (1 / 4 * (x : ℂ) ^ 2)) ∧
    (pcfWr 0 (-x) : ℂ) = (2 ^ (-(5 / 4) : ℝ) * √(π * x) : ℝ) * (besselJ (-(1 / 4)) (1 / 4 * (x : ℂ) ^ 2) + besselJ (1 / 4) (1 / 4 * (x : ℂ) ^ 2)) := by
  obtain ⟨q, hq, hq4, q1, q2, q3, q5, -⟩ := two_rpow_quarters
  obtain ⟨w0, w1⟩ := pcfW_zero_zero
  have q3' : (2 : ℝ) ^ (3 / 4 : ℝ) = q ^ 3 := by have := Real.rpow_neg two_pos.le (3 / 4); rw [q3, one_div] at this; exact (inv_injective this).symm
  have j1 := besselJ_quarter hx (-1)
  have j2 := besselJ_quarter hx 1
  rw [q3', show (((-1 : ℤ) : ℂ) / 4) = -(1 / 4) by push_cast; ring, zpow_neg_one] at j1
  rw [q3', show (((1 : ℤ) : ℂ) / 4) = 1 / 4 by push_cast; ring, zpow_one] at j2
  obtain ⟨e1, e2⟩ := pcw_zero_eq_besselE x
  obtain ⟨⟨r1, -⟩, r2, -⟩ := pcw_parity 0 (x : ℂ)
  have w0c := congrArg Complex.ofReal w0
  have w1c := congrArg Complex.ofReal w1
  have hs := Real.sq_sqrt hx.le
  have hs0 := Real.sqrt_pos.2 hx
  have hxc : (x : ℂ) = ((√x : ℝ) : ℂ) ^ 2 := by rw [← ofReal_pow, hs]
  rw [q3, q1] at w0c
  rw [q2, q1] at w1c
  have hqc : (q : ℂ) ≠ 0 := ofReal_ne_zero.2 hq.ne'
  have hsc : ((√x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs0.ne'
  have hq4c : (q : ℂ) ^ 4 = 2 := by exact_mod_cast hq4
  rw [← (pcfW_ofReal 0 x).1, ← (pcfW_ofReal 0 (-x)).1, pcfWz, pcfWz, ofReal_neg, ofReal_zero, r1, r2, e1, e2, j1, j2, Real.sqrt_mul Real.pi_pos.le, q5]
  simp only [ofReal_mul, ofReal_neg, ofReal_div, ofReal_pow, ofReal_inv, ofReal_one, ← Complex.Gamma_ofReal, ofReal_ofNat] at w0c w1c ⊢
  generalize besselE (-(1 / 4)) (1 / 4 * (x : ℂ) ^ 2) = E1
  generalize besselE (1 / 4) (1 / 4 * (x : ℂ) ^ 2) = E2
  rw [hxc]
  generalize ((√x : ℝ) : ℂ) = s at *
  generalize ((√π : ℝ) : ℂ) = p at *
  have a1 : (pcfW0 0 : ℂ) * Gamma (3 / 4) = p / q ^ 2 := by rw [w0c]; field_simp
  have a2 : (pcfW1 0 : ℂ) * Gamma (1 / 4) = -p := by rw [w1c]; field_simp
  have b1 : 1 / (q : ℂ) ^ 5 * (p * s) * ((s / q ^ 3)⁻¹ * E1) = p / q ^ 2 * E1 := by field_simp
  have b2 : 1 / (q : ℂ) ^ 5 * (p * s) * (s / q ^ 3 * E2) = s ^ 2 * p / 4 * E2 := by
    rw [show (4 : ℂ) = q ^ 8 by rw [show (q : ℂ) ^ 8 = (q ^ 4) ^ 2 by ring, hq4c]; norm_num]; field_simp
  constructor
  · rw [mul_sub, b1, b2]; linear_combination E1 * a1 + s ^ 2 / 4 * E2 * a2
  · rw [mul_add, b1, b2]; linear_combination E1 * a1 - s ^ 2 / 4 * E2 * a2

/-- **DLMF 12.14.14**, `x > 0`. -/
theorem dlmf_12_14_14 {x : ℝ} (hx : 0 < x) : ((deriv (pcfWr 0) x : ℝ) : ℂ) = (-2 ^ (-(9 / 4) : ℝ) * x * √(π * x) : ℝ) * (besselJ (3 / 4) (1 / 4 * (x : ℂ) ^ 2) + besselJ (-(3 / 4)) (1 / 4 * (x : ℂ) ^ 2)) ∧
    ((deriv (fun x => pcfWr 0 (-x)) x : ℝ) : ℂ) = (-2 ^ (-(9 / 4) : ℝ) * x * √(π * x) : ℝ) * (besselJ (3 / 4) (1 / 4 * (x : ℂ) ^ 2) - besselJ (-(3 / 4)) (1 / 4 * (x : ℂ) ^ 2)) := by
  obtain ⟨q, hq, hq4, q1, q2, q3, -, q9⟩ := two_rpow_quarters
  obtain ⟨w0, w1⟩ := pcfW_zero_zero
  have q3' : (2 : ℝ) ^ (3 / 4 : ℝ) = q ^ 3 := by have := Real.rpow_neg two_pos.le (3 / 4); rw [q3, one_div] at this; exact (inv_injective this).symm
  have j1 := besselJ_quarter hx (-3)
  have j2 := besselJ_quarter hx 3
  rw [q3', show (((-3 : ℤ) : ℂ) / 4) = -(3 / 4) by push_cast; ring, show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast] at j1
  rw [q3', show (((3 : ℤ) : ℂ) / 4) = 3 / 4 by push_cast; ring, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast] at j2
  obtain ⟨e1, e2⟩ := pcwD_zero_eq_besselE x
  obtain ⟨⟨-, r1⟩, -, r2⟩ := pcw_parity 0 (x : ℂ)
  have w0c := congrArg Complex.ofReal w0
  have w1c := congrArg Complex.ofReal w1
  have hs := Real.sq_sqrt hx.le
  have hs0 := Real.sqrt_pos.2 hx
  have hxc : (x : ℂ) = ((√x : ℝ) : ℂ) ^ 2 := by rw [← ofReal_pow, hs]
  rw [q3, q1] at w0c
  rw [q2, q1] at w1c
  have hqc : (q : ℂ) ≠ 0 := ofReal_ne_zero.2 hq.ne'
  have hsc : ((√x : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs0.ne'
  have hq4c : (q : ℂ) ^ 4 = 2 := by exact_mod_cast hq4
  have hd : deriv (fun x => pcfWr 0 (-x)) x = -pcfWDr 0 (-x) := ((hasDerivAt_pcfWr 0 (-x)).1.comp x (hasDerivAt_neg x)).congr_deriv (by ring) |>.deriv
  rw [hd, (hasDerivAt_pcfWr 0 x).1.deriv, ofReal_neg, ← (pcfW_ofReal 0 x).2, ← (pcfW_ofReal 0 (-x)).2, pcfWD, pcfWD, ofReal_neg, ofReal_zero, r1, r2, e1, e2, j1, j2, Real.sqrt_mul Real.pi_pos.le, q9]
  simp only [ofReal_mul, ofReal_neg, ofReal_div, ofReal_pow, ofReal_inv, ofReal_one, ← Complex.Gamma_ofReal, ofReal_ofNat] at w0c w1c ⊢
  generalize besselE (-(3 / 4)) (1 / 4 * (x : ℂ) ^ 2) = E1
  generalize besselE (3 / 4) (1 / 4 * (x : ℂ) ^ 2) = E2
  rw [hxc]
  generalize ((√x : ℝ) : ℂ) = s at *
  generalize ((√π : ℝ) : ℂ) = p at *
  have a1 : (pcfW0 0 : ℂ) * Gamma (3 / 4) = p / q ^ 2 := by rw [w0c]; field_simp
  have a2 : (pcfW1 0 : ℂ) * Gamma (1 / 4) = -p := by rw [w1c]; field_simp
  have b1 : -(1 / (q : ℂ) ^ 9) * s ^ 2 * (p * s) * (((s / q ^ 3) ^ 3)⁻¹ * E1) = -p * E1 := by field_simp
  have b2 : -(1 / (q : ℂ) ^ 9) * s ^ 2 * (p * s) * ((s / q ^ 3) ^ 3 * E2) = -(s ^ 6 / 16) * (p / q ^ 2) * E2 := by
    rw [show (16 : ℂ) = q ^ 16 by rw [show (q : ℂ) ^ 16 = (q ^ 4) ^ 4 by ring, hq4c]; norm_num]; field_simp
  constructor
  · rw [mul_add, b1, b2]; linear_combination (-(s ^ 6 / 16) * E2) * a1 + E1 * a2
  · rw [mul_sub, b1, b2]; linear_combination (-(s ^ 6 / 16) * E2) * a1 - E1 * a2

theorem quarter_arg {z : ℝ} (hz : 0 < z) : 0 < 2 * z ^ (1 / 2 : ℝ) ∧ (1 / 4 * ((2 * z ^ (1 / 2 : ℝ) : ℝ) : ℂ) ^ 2) = z ∧ √(π * (2 * z ^ (1 / 2 : ℝ))) = √π * (2 ^ (1 / 4 : ℝ)) ^ 2 * z ^ (1 / 4 : ℝ) := by
  have h1 : (z ^ (1 / 2 : ℝ)) ^ 2 = z := by rw [← Real.rpow_mul_natCast hz.le]; norm_num
  refine ⟨by positivity, ?_, ?_⟩
  · have : 1 / 4 * (2 * z ^ (1 / 2 : ℝ)) ^ 2 = z := by rw [mul_pow, h1]; ring
    have := congrArg Complex.ofReal this
    push_cast at this ⊢; exact this
  · rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_mul two_pos.le, ← Real.rpow_mul_natCast two_pos.le, Real.sqrt_eq_rpow (z ^ (1 / 2 : ℝ)), ← Real.rpow_mul hz.le, Real.sqrt_eq_rpow 2, mul_assoc]
    norm_num

/-- **DLMF 10.16.3**, `z > 0`. -/
theorem dlmf_10_16_3 {z : ℝ} (hz : 0 < z) : besselJ (1 / 4) z = (-2 ^ (-(1 / 4) : ℝ) * π ^ (-(1 / 2) : ℝ) * z ^ (-(1 / 4) : ℝ) * (pcfWr 0 (2 * z ^ (1 / 2 : ℝ)) - pcfWr 0 (-(2 * z ^ (1 / 2 : ℝ)))) : ℝ) ∧
    besselJ (-(1 / 4)) z = (2 ^ (-(1 / 4) : ℝ) * π ^ (-(1 / 2) : ℝ) * z ^ (-(1 / 4) : ℝ) * (pcfWr 0 (2 * z ^ (1 / 2 : ℝ)) + pcfWr 0 (-(2 * z ^ (1 / 2 : ℝ)))) : ℝ) := by
  obtain ⟨h0, h1, h2⟩ := quarter_arg hz
  obtain ⟨e1, e2⟩ := dlmf_12_14_13 h0
  obtain ⟨q, hq, hq4, q1, q2, -, q5, -⟩ := two_rpow_quarters
  have hz0 : (0 : ℝ) < z ^ (1 / 4 : ℝ) := by positivity
  have hp0 := Real.sqrt_pos.2 Real.pi_pos
  have hq4c : (q : ℂ) ^ 4 = 2 := by exact_mod_cast hq4
  rw [h1, h2, q5, q1] at e1 e2
  rw [Real.rpow_neg hz.le, Real.rpow_neg Real.pi_pos.le, ← Real.sqrt_eq_rpow, q2]
  generalize z ^ (1 / 4 : ℝ) = Y at *
  simp only [ofReal_mul, ofReal_neg, ofReal_div, ofReal_pow, ofReal_inv, ofReal_one, ofReal_add, ofReal_sub, e1, e2]
  have a1 : (q : ℂ) ≠ 0 := ofReal_ne_zero.2 hq.ne'
  have a2 : (Y : ℂ) ≠ 0 := ofReal_ne_zero.2 hz0.ne'
  have a3 : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hp0.ne'
  generalize besselJ (1 / 4) (z : ℂ) = J1
  generalize besselJ (-(1 / 4)) (z : ℂ) = J2
  constructor <;> field_simp <;> rw [hq4c] <;> ring

/-- **DLMF 10.16.4**, `z > 0`. -/
theorem dlmf_10_16_4 {z : ℝ} (hz : 0 < z) : besselJ (3 / 4) z = (-2 ^ (-(1 / 4) : ℝ) * π ^ (-(1 / 2) : ℝ) * z ^ (-(3 / 4) : ℝ) * (deriv (pcfWr 0) (2 * z ^ (1 / 2 : ℝ)) - deriv (pcfWr 0) (-(2 * z ^ (1 / 2 : ℝ)))) : ℝ) ∧
    besselJ (-(3 / 4)) z = (-2 ^ (-(1 / 4) : ℝ) * π ^ (-(1 / 2) : ℝ) * z ^ (-(3 / 4) : ℝ) * (deriv (pcfWr 0) (2 * z ^ (1 / 2 : ℝ)) + deriv (pcfWr 0) (-(2 * z ^ (1 / 2 : ℝ)))) : ℝ) := by
  obtain ⟨h0, h1, h2⟩ := quarter_arg hz
  obtain ⟨e1, e2⟩ := dlmf_12_14_14 h0
  obtain ⟨q, hq, hq4, q1, q2, -, -, q9⟩ := two_rpow_quarters
  have hz0 : (0 : ℝ) < z ^ (1 / 4 : ℝ) := by positivity
  have hp0 := Real.sqrt_pos.2 Real.pi_pos
  have hq4c : (q : ℂ) ^ 4 = 2 := by exact_mod_cast hq4
  have z2 : z ^ (1 / 2 : ℝ) = (z ^ (1 / 4 : ℝ)) ^ 2 := by rw [← Real.rpow_mul_natCast hz.le]; norm_num
  have z3 : z ^ (3 / 4 : ℝ) = (z ^ (1 / 4 : ℝ)) ^ 3 := by rw [← Real.rpow_mul_natCast hz.le]; norm_num
  have hd : deriv (fun x => pcfWr 0 (-x)) (2 * z ^ (1 / 2 : ℝ)) = -deriv (pcfWr 0) (-(2 * z ^ (1 / 2 : ℝ))) := deriv_comp_neg _ _
  rw [hd, ofReal_neg, neg_eq_iff_eq_neg] at e2
  rw [h1, h2, q9, q1] at e1 e2
  rw [Real.rpow_neg hz.le, Real.rpow_neg Real.pi_pos.le, ← Real.sqrt_eq_rpow, q2, z3]
  simp only [ofReal_mul, ofReal_neg, ofReal_div, ofReal_pow, ofReal_inv, ofReal_one, ofReal_add, ofReal_sub, e1, e2]
  rw [z2]
  generalize z ^ (1 / 4 : ℝ) = Y at *
  have a1 : (q : ℂ) ≠ 0 := ofReal_ne_zero.2 hq.ne'
  have a2 : (Y : ℂ) ≠ 0 := ofReal_ne_zero.2 hz0.ne'
  have a3 : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hp0.ne'
  have a4 : (q : ℂ) ^ 8 = 4 := by rw [show (q : ℂ) ^ 8 = (q ^ 4) ^ 2 by ring, hq4c]; norm_num
  generalize besselJ (3 / 4) (z : ℂ) = J1
  generalize besselJ (-(3 / 4)) (z : ℂ) = J2
  simp only [ofReal_pow, ofReal_ofNat]
  constructor <;> field_simp <;> rw [a4] <;> ring

end Azurite.DLMF
