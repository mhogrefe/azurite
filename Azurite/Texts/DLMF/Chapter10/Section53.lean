/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section52

@[expose] public section

/-!
# DLMF §10.53: Power series of the spherical Bessel functions

**10.53.1–10.53.4** (`dlmf_10_53_1`–`dlmf_10_53_4`), each with the convergence of the infinite series, for every `z`. (At `z = 0`, which
DLMF excludes for `𝗒_n` and `𝗂⁽²⁾_n`, both sides of 10.53.2 and 10.53.4 are `0` here, as `0⁻¹ = 0`.)

* `sphW n = zⁿ∑…` (`sphW_series_nat`) and `sphW (−n − 1) = z^{−n−1}(∑_{k ≤ n} … + ∑_{k > n} …)` (`sphW_series_neg`), from the series of
  `E_{m+½}` and `Γ(n + ½) = (2n − 1)!!√π/2ⁿ`; the terms with `k ≤ n` in the second one by the reflection formula.
* The sums over `k ≥ n + 1` are written with `k = n + 1 + j`, so that `(2k − 2n − 1)!! = (2j + 1)!!`.
* `(−1)!! = 1` is `(2 * 0 - 1)‼ = 0‼ = 1` in `ℕ`.
* For `𝗁⁽¹⁾_n`, `𝗁⁽²⁾_n` and `𝗄_n` DLMF only refers to the combinations 10.47.10 and 10.47.11 (`dlmf_10_47_10`, `dlmf_10_47_11`).
-/

open Complex Filter Topology
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The terms -/

theorem sqrt_pi_ne_zero_complex : ((√π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'

theorem quarter_sq_pow (z : ℂ) (k : ℕ) : (1 / 4 * z ^ 2) ^ k = (1 / 2) ^ k * (1 / 2 * z ^ 2) ^ k := by
  rw [← mul_pow]; congr 1; ring

theorem sphW_term_nat (n k : ℕ) (z : ℂ) :
    ((√π : ℝ) : ℂ) / 2 * (1 / 2) ^ n * (besselC (n + 1 / 2) k * (1 / 4 * z ^ 2) ^ k) =
      (-(1 / 2 * z ^ 2)) ^ k / ((k ! : ℂ) * ((2 * n + 2 * k + 1)‼ : ℂ)) := by
  have hs := sqrt_pi_ne_zero_complex
  have hd := doubleFactorial_cast_ne_zero (2 * n + 2 * k + 1)
  have hk : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have h := cGamma_nat_add_half (n + k + 1)
  rw [show 2 * (n + k + 1) - 1 = 2 * n + 2 * k + 1 by omega,
    show (((n + k + 1 : ℕ) : ℂ) + 1 / 2) = n + 1 / 2 + k + 1 by push_cast; ring] at h
  rw [besselC, h, quarter_sq_pow, neg_pow (1 / 2 * z ^ 2), pow_succ, pow_add, one_div_pow, one_div_pow]
  field_simp

theorem sphW_term_low (m k : ℕ) (z : ℂ) :
    ((√π : ℝ) : ℂ) * 2 ^ (k + m) * (besselC (-((k + m : ℕ) : ℂ) - 1 / 2) k * (1 / 4 * z ^ 2) ^ k) =
      (-1) ^ (k + m) * (((2 * m - 1)‼ : ℂ) * (1 / 2 * z ^ 2) ^ k / (k ! : ℂ)) := by
  have hs := sqrt_pi_ne_zero_complex
  have hs2 : ((√π : ℝ) : ℂ) * ((√π : ℝ) : ℂ) = π := by exact_mod_cast Real.mul_self_sqrt Real.pi_pos.le
  have hk : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  rw [besselC, show -((k + m : ℕ) : ℂ) - 1 / 2 + k + 1 = 1 / 2 - m by push_cast; ring, div_eq_mul_inv, mul_inv,
    inv_Gamma_half_sub, cGamma_nat_add_half, ← hs2, quarter_sq_pow, pow_add, pow_add, one_div_pow]
  field_simp

theorem sphW_term_high (n j : ℕ) (z : ℂ) :
    ((√π : ℝ) : ℂ) * 2 ^ n * (besselC (-(n : ℂ) - 1 / 2) (j + (n + 1)) * (1 / 4 * z ^ 2) ^ (j + (n + 1))) =
      (-(1 / 2 * z ^ 2)) ^ (n + 1 + j) / (((n + 1 + j)! : ℂ) * ((2 * j + 1)‼ : ℂ)) := by
  have hs := sqrt_pi_ne_zero_complex
  have hd := doubleFactorial_cast_ne_zero (2 * j + 1)
  rw [add_comm j (n + 1)]
  have hk : ((n + 1 + j)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h := cGamma_nat_add_half (j + 1)
  rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega,
    show (((j + 1 : ℕ) : ℂ) + 1 / 2) = -(n : ℂ) - 1 / 2 + (n + 1 + j : ℕ) + 1 by push_cast; ring] at h
  rw [besselC, h, quarter_sq_pow, neg_pow (1 / 2 * z ^ 2)]
  generalize (1 / 2 * z ^ 2) ^ (n + 1 + j) = X
  generalize ((n + 1 + j)! : ℂ) = K at hk ⊢
  generalize (-1 : ℂ) ^ (n + 1 + j) = E
  rw [one_div_pow, show n + 1 + j = n + (j + 1) by ring, pow_add]
  field_simp
  ring

/-! ### The series of the building block -/

theorem sphW_series_nat (n : ℕ) (z : ℂ) :
    Summable (fun k : ℕ => (-(1 / 2 * z ^ 2)) ^ k / ((k ! : ℂ) * ((2 * n + 2 * k + 1)‼ : ℂ))) ∧
    sphW n z = z ^ n * ∑' k : ℕ, (-(1 / 2 * z ^ 2)) ^ k / ((k ! : ℂ) * ((2 * n + 2 * k + 1)‼ : ℂ)) := by
  have hs := ((besselC_entire (n + 1 / 2)).summable (1 / 4 * z ^ 2)).hasSum.mul_left (((√π : ℝ) : ℂ) / 2 * (1 / 2) ^ n)
  simp only [sphW_term_nat] at hs
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq, sphW_eq_mul, zpow_natCast, zpow_natCast, Int.cast_natCast, besselE]

theorem sphW_series_neg (n : ℕ) (z : ℂ) :
    Summable (fun j : ℕ => (-(1 / 2 * z ^ 2)) ^ (n + 1 + j) / (((n + 1 + j)! : ℂ) * ((2 * j + 1)‼ : ℂ))) ∧
    sphW (-n - 1) z = (z ^ (n + 1))⁻¹ *
      ((-1) ^ n * ∑ k ∈ Finset.range (n + 1), ((2 * (n - k) - 1)‼ : ℂ) * (1 / 2 * z ^ 2) ^ k / (k ! : ℂ) +
        ∑' j : ℕ, (-(1 / 2 * z ^ 2)) ^ (n + 1 + j) / (((n + 1 + j)! : ℂ) * ((2 * j + 1)‼ : ℂ))) := by
  have hs := ((besselC_entire (-n - 1 / 2)).summable (1 / 4 * z ^ 2)).mul_left (((√π : ℝ) : ℂ) * 2 ^ n)
  have h2 := (summable_nat_add_iff (n + 1)).2 hs
  simp only [sphW_term_high] at h2
  refine ⟨h2, ?_⟩
  have h := hs.sum_add_tsum_nat_add (n + 1)
  simp only [sphW_term_high] at h
  rw [tsum_mul_left] at h
  have e : ∑ k ∈ Finset.range (n + 1), ((√π : ℝ) : ℂ) * 2 ^ n * (besselC (-n - 1 / 2) k * (1 / 4 * z ^ 2) ^ k) =
      (-1) ^ n * ∑ k ∈ Finset.range (n + 1), ((2 * (n - k) - 1)‼ : ℂ) * (1 / 2 * z ^ 2) ^ k / (k ! : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    rw [sphW_term_low, Nat.add_sub_cancel_left]
  rw [← e, h, sphW_eq_mul, besselE, show ((-(n : ℤ) - 1 : ℤ) : ℂ) + 1 / 2 = -n - 1 / 2 by push_cast; ring,
    show -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, one_div_pow,
    one_div, inv_inv, pow_succ (2 : ℂ)]
  ring

/-! ### The formulas -/

/-- **DLMF 10.53.1**. -/
theorem dlmf_10_53_1 (n : ℕ) (z : ℂ) :
    Summable (fun k : ℕ => (-(1 / 2 * z ^ 2)) ^ k / ((k ! : ℂ) * ((2 * n + 2 * k + 1)‼ : ℂ))) ∧
    sphJ n z = z ^ n * ∑' k : ℕ, (-(1 / 2 * z ^ 2)) ^ k / ((k ! : ℂ) * ((2 * n + 2 * k + 1)‼ : ℂ)) := by
  rw [sphJ_eq]; exact sphW_series_nat n z

/-- **DLMF 10.53.2**, the second sum with `k = n + 1 + j`. -/
theorem dlmf_10_53_2 (n : ℕ) (z : ℂ) :
    Summable (fun j : ℕ => (-(1 / 2 * z ^ 2)) ^ (n + 1 + j) / (((n + 1 + j)! : ℂ) * ((2 * j + 1)‼ : ℂ))) ∧
    sphY n z = -(1 / z ^ (n + 1)) *
        ∑ k ∈ Finset.range (n + 1), ((2 * (n - k) - 1)‼ : ℂ) * (1 / 2 * z ^ 2) ^ k / (k ! : ℂ) +
      (-1) ^ (n + 1) / z ^ (n + 1) *
        ∑' j : ℕ, (-(1 / 2 * z ^ 2)) ^ (n + 1 + j) / (((n + 1 + j)! : ℂ) * ((2 * j + 1)‼ : ℂ)) := by
  obtain ⟨h1, h2⟩ := sphW_series_neg n z
  refine ⟨h1, ?_⟩
  rw [sphY_eq, h2, pow_succ (-1 : ℂ)]
  linear_combination (-((z ^ (n + 1))⁻¹ *
    ∑ k ∈ Finset.range (n + 1), ((2 * (n - k) - 1)‼ : ℂ) * (1 / 2 * z ^ 2) ^ k / (k ! : ℂ))) * neg_one_pow_sq n

theorem neg_half_mul_I_sq (z : ℂ) : -(1 / 2 * (I * z) ^ 2) = 1 / 2 * z ^ 2 := by
  linear_combination (-(1 / 2) * z ^ 2) * I_sq

/-- **DLMF 10.53.3**. -/
theorem dlmf_10_53_3 (n : ℕ) (z : ℂ) :
    Summable (fun k : ℕ => (1 / 2 * z ^ 2) ^ k / ((k ! : ℂ) * ((2 * n + 2 * k + 1)‼ : ℂ))) ∧
    sphI1 n z = z ^ n * ∑' k : ℕ, (1 / 2 * z ^ 2) ^ k / ((k ! : ℂ) * ((2 * n + 2 * k + 1)‼ : ℂ)) := by
  have h := dlmf_10_53_1 n (I * z)
  simp only [neg_half_mul_I_sq] at h
  refine ⟨h.1, ?_⟩
  rw [sphI1_eq_sphJ, h.2, mul_pow, ← mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ I_ne_zero)]

/-- **DLMF 10.53.4**, the second sum with `k = n + 1 + j`. -/
theorem dlmf_10_53_4 (n : ℕ) (z : ℂ) :
    Summable (fun j : ℕ => (1 / 2 * z ^ 2) ^ (n + 1 + j) / (((n + 1 + j)! : ℂ) * ((2 * j + 1)‼ : ℂ))) ∧
    sphI2 n z = (-1) ^ n / z ^ (n + 1) *
        ∑ k ∈ Finset.range (n + 1), ((2 * (n - k) - 1)‼ : ℂ) * (-(1 / 2 * z ^ 2)) ^ k / (k ! : ℂ) +
      1 / z ^ (n + 1) * ∑' j : ℕ, (1 / 2 * z ^ 2) ^ (n + 1 + j) / (((n + 1 + j)! : ℂ) * ((2 * j + 1)‼ : ℂ)) := by
  have h := sphW_series_neg n (I * z)
  have e : 1 / 2 * (I * z) ^ 2 = -(1 / 2 * z ^ 2) := by linear_combination (1 / 2 * z ^ 2) * I_sq
  simp only [e, neg_neg] at h
  refine ⟨h.1, ?_⟩
  rw [sphI2_eq, h.2, mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel_left₀ (pow_ne_zero _ I_ne_zero)]
  ring

end Azurite.DLMF
