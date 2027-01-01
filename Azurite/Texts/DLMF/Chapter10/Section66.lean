/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section26
public import Azurite.Texts.DLMF.Chapter10.Section44
public import Azurite.Texts.DLMF.Chapter10.Section63
public import Azurite.Texts.DLMF.Chapter10.Section64

@[expose] public section

/-!
# DLMF §10.66: Expansions of the Kelvin functions in series of Bessel functions

* **10.66.1**, real `ν`, `x ≥ 0`: the multiplication theorems 10.23.1 (`J`, `λ = e^{3πi/4}`) and 10.44.1 (`I`, `λ = e^{πi/4}`).
* **10.66.2**, every integer `n` and real `x`: the addition theorem 10.23.2 at `−x + ix`, `J_n(−x + ix) = ∑ (−1)ⁿ i^k J_{n+k}(x)I_k(x)`;
  the even `k` give `ber_n`, the odd ones `bei_n`.
-/

open Complex Set
open scoped Real Nat

namespace Azurite.DLMF

/-! ### 10.66.1 -/

/-- `e^{iθ}^s = e^{isθ}`, `−π < θ ≤ π`. -/
theorem cexp_real_mul_I_cpow {θ : ℝ} (h1 : -π < θ) (h2 : θ ≤ π) (s : ℂ) : cexp (θ * I) ^ s = cexp (s * (θ * I)) := by
  rw [cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp (by simpa using h1) (by simpa using h2), mul_comm]

/-- `(√2)^k (½)^k = 1/2^{k/2}`. -/
theorem sqrt_two_pow_mul_half (k : ℕ) : ((√2 : ℝ) : ℂ) ^ k * (1 / 2) ^ k = (((2 : ℝ) ^ ((k : ℝ) / 2) : ℝ) : ℂ)⁻¹ := by
  have h0 : (0 : ℝ) < √2 := by positivity
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h : ((2 : ℝ) ^ ((k : ℝ) / 2)) = √2 ^ k := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  rw [h, ← mul_pow, ofReal_pow, ← inv_pow]
  congr 1
  rw [← ofReal_inv, ← ofReal_one, ← ofReal_ofNat, ← ofReal_div, ← ofReal_mul]
  congr 1
  field_simp
  linarith

/-- **DLMF 10.66.1**, `x ≥ 0`, real `ν`. -/
theorem dlmf_10_66_1 (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun k : ℕ => cexp ((3 * ν + k) * π * I / 4) * x ^ k * besselJ (ν + k) x / (((2 : ℝ) ^ ((k : ℝ) / 2) : ℝ) * k !))
      ((kelvinBer ν x : ℂ) + I * kelvinBei ν x) ∧
    HasSum (fun k : ℕ => cexp ((3 * ν + 3 * k) * π * I / 4) * x ^ k * besselI (ν + k) x /
      (((2 : ℝ) ^ ((k : ℝ) / 2) : ℝ) * k !)) ((kelvinBer ν x : ℂ) + I * kelvinBei ν x) := by
  have hp := Real.pi_pos
  have h2 : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have b1 : cexp (π / 4 * I) = ((√2 : ℝ) : ℂ) / 2 * (1 + I) := by
    obtain ⟨a, -, c⟩ := cexp_quarter_pi
    rw [a, c]; ring
  have c1 : cexp (3 * π / 4 * I) = ((√2 : ℝ) : ℂ) / 2 * (-1 + I) := by
    rw [show (3 * π / 4 * I : ℂ) = π / 4 * I + π / 2 * I by ring, Complex.exp_add, b1, Complex.exp_pi_div_two_mul_I]
    linear_combination ((√2 : ℝ) : ℂ) / 2 * I_sq
  rcases hx.eq_or_lt with rfl | hx
  · -- only the term `k = 0` is not `0`
    obtain ⟨hJ, -, -, -⟩ := dlmf_10_61_1 ν le_rfl
    have hv : besselJ ν ((0 : ℝ) * cexp (3 * π / 4 * I)) = cexp ((3 * ν + (0 : ℕ)) * π * I / 4) * besselJ (ν + (0 : ℕ)) (0 : ℝ) ∧
        besselJ ν ((0 : ℝ) * cexp (3 * π / 4 * I)) = cexp ((3 * ν + 3 * (0 : ℕ)) * π * I / 4) * besselI (ν + (0 : ℕ)) (0 : ℝ) := by
      rcases eq_or_ne ν 0 with rfl | hν
      · simp [besselJ_eq_mul_besselE, besselI_eq_mul_besselE]
      · have h : (ν : ℂ) ≠ 0 := ofReal_ne_zero.2 hν
        simp [besselJ_eq_mul_besselE, besselI_eq_mul_besselE, zero_cpow h]
    rw [hJ]
    constructor
    · rw [hv.1]
      refine (hasSum_ite_eq (0 : ℕ) _).congr_fun fun k => ?_
      rcases k with _ | k
      · simp
      · simp
    · rw [hv.2]
      refine (hasSum_ite_eq (0 : ℕ) _).congr_fun fun k => ?_
      rcases k with _ | k
      · simp
      · simp
  · have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
    have hax : arg (x : ℂ) = 0 := arg_ofReal_of_nonneg hx.le
    have harg (θ : ℝ) (h1 : -π < θ) (h2 : θ ≤ π) : arg (x : ℂ) + arg (cexp (θ * I)) ∈ Ioc (-π) π := by
      rw [hax, zero_add, arg_exp_mul_I, toIocMod_eq_self (hp := Real.two_pi_pos) |>.2 ⟨h1, by linarith⟩]
      exact ⟨h1, h2⟩
    constructor
    · have h := dlmf_10_23_1_J ν hx0 (Complex.exp_ne_zero ((3 * π / 4 : ℝ) * I)) (harg _ (by linarith) (by linarith))
      have e : cexp ((3 * π / 4 : ℝ) * I) = cexp (3 * π / 4 * I) := by congr 1; push_cast; ring
      rw [cexp_real_mul_I_cpow (by linarith) (by linarith), e, mul_comm (cexp (3 * π / 4 * I)) (x : ℂ),
        ← (dlmf_10_61_1 ν hx.le).1] at h
      refine h.congr_fun fun k => ?_
      have e1 : cexp (3 * π / 4 * I) ^ 2 - 1 = -(((√2 : ℝ) : ℂ) * cexp (π / 4 * I)) := by
        rw [c1, b1]; linear_combination ((-1 + I) ^ 2 / 4 + (1 + I) / 2) * h2 + 1 / 2 * I_sq
      have e2 : cexp ((3 * ν + k) * π * I / 4) = cexp (ν * ((3 * π / 4 : ℝ) * I)) * cexp (π / 4 * I) ^ k := by
        rw [← Complex.exp_natCast_mul, ← Complex.exp_add]; congr 1; push_cast; ring
      have e3 := sqrt_two_pow_mul_half k
      have e4 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
      rw [e1, e2, neg_pow (((√2 : ℝ) : ℂ) * _), mul_pow, mul_pow, div_eq_mul_inv, mul_inv, ← e3]
      field_simp
      linear_combination (-(besselJ (ν + k) x)) * e4
    · have h := (dlmf_10_44_1_I ν hx0 (Complex.exp_ne_zero ((π / 4 : ℝ) * I)) (harg _ (by linarith) (by linarith))).mul_left
        (cexp (ν * π * I / 2))
      have e : cexp ((π / 4 : ℝ) * I) = cexp (π / 4 * I) := by congr 1; push_cast; ring
      rw [cexp_real_mul_I_cpow (by linarith) (by linarith), e, mul_comm (cexp (π / 4 * I)) (x : ℂ),
        ← (dlmf_10_61_1 ν hx.le).2.2.1] at h
      refine h.congr_fun fun k => ?_
      have e1 : cexp (π / 4 * I) ^ 2 - 1 = ((√2 : ℝ) : ℂ) * cexp (3 * π / 4 * I) := by
        rw [c1, b1]; linear_combination ((1 + I) ^ 2 / 4 - (-1 + I) / 2) * h2 + 1 / 2 * I_sq
      have e2 : cexp ((3 * ν + 3 * k) * π * I / 4) =
          cexp (ν * π * I / 2) * cexp (ν * ((π / 4 : ℝ) * I)) * cexp (3 * π / 4 * I) ^ k := by
        rw [← Complex.exp_natCast_mul, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      have e3 := sqrt_two_pow_mul_half k
      rw [e1, e2, mul_pow, mul_pow, div_eq_mul_inv, mul_inv, ← e3]
      field_simp

/-! ### 10.66.2 -/

/-- `J_n(x)` and `I_n(x)` are real for integer `n` and every real `x`. -/
theorem besselJ_besselI_int_ofReal (n : ℤ) (x : ℝ) :
    besselJ n x = ((besselJ n x).re : ℂ) ∧ besselI n x = ((besselI n x).re : ℂ) := by
  have hc : starRingEnd ℂ (n : ℂ) = n := by rw [← ofReal_intCast, conj_ofReal]
  have hz : starRingEnd ℂ ((1 / 2 * (x : ℂ)) ^ n) = (1 / 2 * (x : ℂ)) ^ n := by
    rw [show (1 / 2 * (x : ℂ)) = ((1 / 2 * x : ℝ) : ℂ) by push_cast; ring, ← ofReal_zpow, conj_ofReal]
  constructor
  · refine (conj_eq_iff_re.1 ?_).symm
    rw [besselJ_eq_mul_besselE, cpow_intCast, map_mul, hz, besselE_conj, hc, conj_ofReal]
  · refine (conj_eq_iff_re.1 ?_).symm
    rw [besselI_eq_mul_besselE, cpow_intCast, map_mul, hz, besselE_conj, hc, map_mul, conj_ofReal, conj_I, neg_mul,
      besselE_neg]

/-- `J_k(−iz) = (−i)^k I_k(z)`, integer `k`. -/
theorem besselJ_int_neg_I_mul (k : ℤ) (z : ℂ) : besselJ k (-(I * z)) = (-I) ^ k * besselI k z := by
  rw [besselJ_eq_mul_besselE, besselI_eq_mul_besselE, besselE_neg, cpow_intCast, cpow_intCast,
    show 1 / 2 * -(I * z) = -I * (1 / 2 * z) by ring, mul_zpow, mul_assoc]

/-- `ber_n(x√2) + i bei_n(x√2) = ∑_{k∈ℤ} (−1)ⁿ i^k J_{n+k}(x)I_k(x)`. -/
theorem hasSum_kelvinJ_int (n : ℤ) (x : ℝ) : HasSum (fun k : ℤ =>
    (((-1) ^ n * (besselJ ((n + k : ℤ) : ℂ) x).re * (besselI (k : ℂ) x).re : ℝ) : ℂ) * I ^ k) (kelvinJ n (x * √2)) := by
  have h := dlmf_10_23_2_J_sub n (-(x : ℂ)) (-(I * x))
  rw [kelvinJ, kelvin_arg_three_quarter, ofReal_intCast, show -((x : ℂ) - x * I) = -x - -(I * x) by ring]
  refine h.congr_fun fun k => ?_
  rw [besselJ_int_neg_I_mul, ← Int.cast_add, besselJ_int_neg, (besselJ_besselI_int_ofReal (n + k) x).1, (besselJ_besselI_int_ofReal k x).2]
  simp only [ofReal_re]
  have e : (-1 : ℂ) ^ (n + k) * (-I) ^ k = (-1) ^ n * I ^ k := by
    rw [zpow_add₀ (by norm_num), mul_assoc, ← mul_zpow]; norm_num
  push_cast
  linear_combination -((besselJ ((n : ℂ) + k) x).re : ℂ) * (besselI k x).re * e

/-- **DLMF 10.66.2**, every integer `n` and real `x`. -/
theorem dlmf_10_66_2 (n : ℤ) (x : ℝ) :
    HasSum (fun k : ℤ => (-1) ^ (n + k) * besselJr (n + 2 * k) x * besselIr (2 * k) x) (kelvinBer n (x * √2)) ∧
    HasSum (fun k : ℤ => (-1) ^ (n + k) * besselJr (n + 2 * k + 1) x * besselIr (2 * k + 1) x) (kelvinBei n (x * √2)) := by
  have h := hasSum_kelvinJ_int n x
  have i0 (m : ℤ) : I ^ (2 * m) = (((-1) ^ m : ℝ) : ℂ) := by rw [zpow_mul, zpow_ofNat, I_sq]; push_cast; rfl
  have i1 (m : ℤ) : I ^ (2 * m + 1) = (((-1) ^ m : ℝ) : ℂ) * I := by rw [zpow_add_one₀ I_ne_zero, i0]
  have hr := Complex.hasSum_re h
  have hm := Complex.hasSum_im h
  have g0 : Function.Injective fun m : ℤ => 2 * m := fun a b h => by dsimp only at h; omega
  have g1 : Function.Injective fun m : ℤ => 2 * m + 1 := fun a b h => by dsimp only at h; omega
  have ha : ((-1 : ℝ)) ≠ 0 := by norm_num
  constructor
  · rw [← g0.hasSum_iff] at hr
    · refine hr.congr_fun fun m => ?_
      rw [Function.comp_apply, i0, re_ofReal_mul, ofReal_re, besselJr, besselIr, zpow_add₀ ha]
      push_cast; ring
    · intro k hk
      obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
      · exact absurd ⟨m, rfl⟩ hk
      · rw [i1, re_ofReal_mul, re_ofReal_mul, I_re, mul_zero, mul_zero]
  · rw [← g1.hasSum_iff] at hm
    · refine hm.congr_fun fun m => ?_
      rw [Function.comp_apply, i1, im_ofReal_mul, im_ofReal_mul, I_im, besselJr, besselIr, zpow_add₀ ha]
      push_cast; ring_nf
    · intro k hk
      obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
      · rw [i0, im_ofReal_mul, ofReal_im, mul_zero]
      · exact absurd ⟨m, rfl⟩ hk

end Azurite.DLMF
