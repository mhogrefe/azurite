/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section12
public import Azurite.Texts.DLMF.Chapter10.Section27

@[expose] public section

/-!
# DLMF §10.35: Generating function and associated series for `I_m(z)`

From §10.12 at `iz`, by `J_m(iz) = i^m I_m(z)` (10.27.6 for integer order, all `z`): 10.35.1 is 10.12.1 at `(iz, −it)`,
10.35.2 pairs `±m` at `t = e^{iθ}`, and 10.35.3 is the sum of its even and odd parts `cosh(z sin θ)`, `sinh(z sin θ)`
(`dlmf_10_35_3_parts`), which are 10.12.2 at `iz`. The series with the term `I₀(z)` split off are stated as `HasSum` with
`I₀(z)` moved to the other side, as in §10.12.
-/

open Complex Filter Topology
open scoped Real

namespace Azurite.DLMF

/-- `J_m(iz) = i^m I_m(z)`, `m ∈ ℤ`, all `z`. -/
theorem besselJ_int_I_mul (m : ℤ) (z : ℂ) : besselJ m (I * z) = I ^ m * besselI m z := by
  rw [besselI_int_eq, mul_inv_cancel_left₀ (zpow_ne_zero _ I_ne_zero)]

theorem besselJ_even_I_mul (k : ℕ) (z : ℂ) :
    besselJ (2 * (k + 1)) (I * z) = (-1) ^ (k + 1) * besselI (2 * (k + 1)) z := by
  have h := besselJ_int_I_mul ((2 * (k + 1) : ℕ) : ℤ) z
  rw [zpow_natCast, pow_mul, I_sq] at h
  push_cast at h; exact h

theorem besselJ_odd_I_mul (k : ℕ) (z : ℂ) :
    besselJ (2 * k + 1) (I * z) = (-1) ^ k * I * besselI (2 * k + 1) z := by
  have h := besselJ_int_I_mul ((2 * k + 1 : ℕ) : ℤ) z
  rw [zpow_natCast, pow_succ, pow_mul, I_sq] at h
  push_cast at h; exact h

theorem besselJ_zero_I_mul (z : ℂ) : besselJ 0 (I * z) = besselI 0 z := by
  simpa using besselJ_int_I_mul 0 z

/-- **DLMF 10.35.1**: `e^{½z(t + t⁻¹)} = ∑_{m ∈ ℤ} t^m I_m(z)`, `z ∈ ℂ`, `t ∈ ℂ ∖ {0}`. -/
theorem dlmf_10_35_1 (z : ℂ) {t : ℂ} (ht : t ≠ 0) :
    HasSum (fun m : ℤ => t ^ m * besselI m z) (cexp (1 / 2 * z * (t + t⁻¹))) := by
  have h := dlmf_10_12_1 (I * z) (mul_ne_zero (neg_ne_zero.2 I_ne_zero) ht)
  have e : 1 / 2 * (I * z) * (-I * t - (-I * t)⁻¹) = 1 / 2 * z * (t + t⁻¹) := by
    rw [mul_inv, inv_neg, inv_I, neg_neg]
    linear_combination (-(1 / 2 * z * (t + t⁻¹))) * I_sq
  rw [e] at h
  refine h.congr_fun fun m => ?_
  rw [besselJ_int_I_mul, ← mul_assoc, ← mul_zpow, show -I * t * I = t by linear_combination (-t) * I_sq]

/-- 10.35.1 with `m` and `−m` paired: `∑ₙ (tⁿ + t⁻ⁿ) I_n(z) = e^{½z(t + t⁻¹)} + I₀(z)`. -/
theorem hasSum_pairI (z : ℂ) {t : ℂ} (ht : t ≠ 0) :
    HasSum (fun n : ℕ => (t ^ n + (t ^ n)⁻¹) * besselI n z) (cexp (1 / 2 * z * (t + t⁻¹)) + besselI 0 z) := by
  have h := (dlmf_10_35_1 z ht).nat_add_neg
  convert h using 1
  · funext n
    have hn := dlmf_10_27_1 n z
    push_cast at hn ⊢
    rw [hn, zpow_neg, zpow_natCast]; ring
  · simp

/-- **DLMF 10.35.2** (Jacobi–Anger, `z, θ ∈ ℂ`): `e^{z cos θ} = I₀(z) + 2∑_{k≥1} I_k(z) cos(kθ)`. -/
theorem dlmf_10_35_2 (z θ : ℂ) :
    HasSum (fun k : ℕ => 2 * besselI (k + 1) z * cos ((k + 1) * θ)) (cexp (z * cos θ) - besselI 0 z) := by
  have h := hasSum_pairI z (Complex.exp_ne_zero (θ * I))
  have e : 1 / 2 * z * (cexp (θ * I) + (cexp (θ * I))⁻¹) = z * cos θ := by
    rw [← Complex.exp_neg, Complex.cos, ← neg_mul]; ring
  rw [e] at h
  have h1 := (hasSum_nat_add_iff' 1).2 h
  simp only [Finset.sum_range_one, pow_zero, inv_one, Nat.cast_zero] at h1
  rw [show cexp (z * cos θ) + besselI 0 z - (1 + 1) * besselI 0 z = cexp (z * cos θ) - besselI 0 z by ring] at h1
  refine h1.congr_fun fun k => ?_
  have e2 : cexp (θ * I) ^ (k + 1) + (cexp (θ * I) ^ (k + 1))⁻¹ = 2 * cos ((k + 1) * θ) := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_neg, Complex.cos]; push_cast
    rw [show ((k : ℂ) + 1) * (θ * I) = (k + 1) * θ * I by ring, ← neg_mul]; ring
  rw [e2]; push_cast; ring

/-- The even and odd parts of 10.35.3: `cosh(z sin θ) = I₀(z) + 2∑_{k≥1} (−1)^k I_{2k}(z) cos(2kθ)`,
`sinh(z sin θ) = 2∑_{k≥0} (−1)^k I_{2k+1}(z) sin((2k+1)θ)`. -/
theorem dlmf_10_35_3_parts (z θ : ℂ) :
    HasSum (fun k : ℕ => 2 * (-1) ^ (k + 1) * besselI (2 * (k + 1)) z * cos (2 * (k + 1) * θ))
      (cosh (z * sin θ) - besselI 0 z) ∧
    HasSum (fun k : ℕ => 2 * (-1) ^ k * besselI (2 * k + 1) z * sin ((2 * k + 1) * θ)) (sinh (z * sin θ)) := by
  obtain ⟨h1, h2⟩ := dlmf_10_12_2 (I * z) θ
  rw [show I * z * sin θ = z * sin θ * I by ring, Complex.cos_mul_I, besselJ_zero_I_mul] at h1
  rw [show I * z * sin θ = z * sin θ * I by ring, Complex.sin_mul_I] at h2
  constructor
  · refine h1.congr_fun fun k => ?_
    rw [besselJ_even_I_mul]; ring
  · have h3 := h2.mul_right (-I)
    rw [show sinh (z * sin θ) * I * -I = sinh (z * sin θ) by linear_combination (-sinh (z * sin θ)) * I_sq] at h3
    refine h3.congr_fun fun k => ?_
    rw [besselJ_odd_I_mul]
    linear_combination (2 * (-1) ^ k * besselI (2 * k + 1) z * sin ((2 * k + 1) * θ)) * I_sq

/-- **DLMF 10.35.3** (Jacobi–Anger, `z, θ ∈ ℂ`):
`e^{z sin θ} = I₀(z) + 2∑_{k≥0} (−1)^k I_{2k+1}(z) sin((2k+1)θ) + 2∑_{k≥1} (−1)^k I_{2k}(z) cos(2kθ)`. Both series converge
absolutely (`dlmf_10_35_3_parts`; `HasSum` in `ℂ`). -/
theorem dlmf_10_35_3 (z θ : ℂ) :
    cexp (z * sin θ) = besselI 0 z + 2 * ∑' k : ℕ, (-1) ^ k * besselI (2 * k + 1) z * sin ((2 * k + 1) * θ) +
      2 * ∑' k : ℕ, (-1) ^ (k + 1) * besselI (2 * (k + 1)) z * cos (2 * (k + 1) * θ) := by
  obtain ⟨h1, h2⟩ := dlmf_10_35_3_parts z θ
  rw [← tsum_mul_left, ← tsum_mul_left]
  simp only [← mul_assoc]
  rw [h1.tsum_eq, h2.tsum_eq, ← Complex.cosh_add_sinh]; ring

/-- **DLMF 10.35.4**: `1 = I₀(z) − 2I₂(z) + 2I₄(z) − 2I₆(z) + ⋯`. -/
theorem dlmf_10_35_4 (z : ℂ) :
    HasSum (fun k : ℕ => 2 * (-1) ^ (k + 1) * besselI (2 * (k + 1)) z) (1 - besselI 0 z) := by
  simpa using (dlmf_10_35_3_parts z 0).1

/-- **DLMF 10.35.5**: `e^{±z} = I₀(z) ± 2I₁(z) + 2I₂(z) ± 2I₃(z) + ⋯`. -/
theorem dlmf_10_35_5 (z : ℂ) :
    HasSum (fun k : ℕ => 2 * besselI (k + 1) z) (cexp z - besselI 0 z) ∧
    HasSum (fun k : ℕ => (-1) ^ (k + 1) * (2 * besselI (k + 1) z)) (cexp (-z) - besselI 0 z) := by
  constructor
  · simpa using dlmf_10_35_2 z 0
  · have h := dlmf_10_35_2 z π
    rw [Complex.cos_pi, mul_neg_one] at h
    refine h.congr_fun fun k => ?_
    have := cos_nat_mul_pi_complex (k + 1)
    push_cast at this
    rw [this]; ring

/-- **DLMF 10.35.6**: `cosh z = I₀(z) + 2I₂(z) + 2I₄(z) + ⋯`, `sinh z = 2I₁(z) + 2I₃(z) + 2I₅(z) + ⋯`. -/
theorem dlmf_10_35_6 (z : ℂ) :
    HasSum (fun k : ℕ => 2 * besselI (2 * (k + 1)) z) (cosh z - besselI 0 z) ∧
    HasSum (fun k : ℕ => 2 * besselI (2 * k + 1) z) (sinh z) := by
  have hsq : ∀ n : ℕ, (-1 : ℂ) ^ n * (-1) ^ n = 1 := fun n => by rw [← mul_pow]; norm_num
  obtain ⟨h1, h2⟩ := dlmf_10_12_5 (I * z)
  rw [mul_comm I z, Complex.cos_mul_I, mul_comm z I, besselJ_zero_I_mul] at h1
  rw [mul_comm I z, Complex.sin_mul_I, mul_comm z I] at h2
  constructor
  · refine h1.congr_fun fun k => ?_
    rw [besselJ_even_I_mul]
    linear_combination (-(2 * besselI (2 * (k + 1)) z)) * hsq (k + 1)
  · have h3 := h2.mul_right (-I)
    rw [show sinh z * I * -I = sinh z by linear_combination (-sinh z) * I_sq] at h3
    refine h3.congr_fun fun k => ?_
    rw [besselJ_odd_I_mul]
    linear_combination (2 * (-1) ^ k * (-1) ^ k * besselI (2 * k + 1) z) * I_sq - (2 * besselI (2 * k + 1) z) * hsq k

end Azurite.DLMF
