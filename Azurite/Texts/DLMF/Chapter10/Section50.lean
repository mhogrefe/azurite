/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section49

@[expose] public section

/-!
# DLMF §10.50: Wronskians and cross-products of the spherical Bessel functions

Everything is stated for all `z ≠ 0`, on the cut too, and `n = 0, 1, 2, …`.

* **10.50.3** (`dlmf_10_50_3`): the first cross-product does not depend on `n`, by the recurrence relation, and is `z^{−2}` for `n = 0` by
  the explicit formulas.
* **10.50.1** (`dlmf_10_50_1`) and **10.50.2** (`dlmf_10_50_2`): with `f_n′ = (n/z)f_n ± f_{n+1}` the Wronskians are the cross-products.
  (DLMF: the Wronskians first, with the constants from limiting forms.)
* **10.50.4** (`dlmf_10_50_4`), from 10.49.2–10.49.5. As in §10.49, the second sum is over `k < ⌊(n + 1)/2⌋`, that is `k ≤ ⌊(n − 1)/2⌋`,
  empty for `n = 0`.
* The corresponding results for `𝗂⁽¹⁾_n` and `𝗂⁽²⁾_n`, which DLMF mentions but does not print, by 10.47.12: `dlmf_10_50_3_modified`,
  `dlmf_10_50_4_modified_even`, `dlmf_10_50_4_modified_odd`.
-/

open Complex
open scoped Real

namespace Azurite.DLMF

/-- **DLMF 10.50.3**. -/
theorem dlmf_10_50_3 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphJ (n + 1) z * sphY n z - sphJ n z * sphY (n + 1) z = (z ^ 2)⁻¹ ∧
    sphJ (n + 2) z * sphY n z - sphJ n z * sphY (n + 2) z = (2 * n + 3) * (z ^ 3)⁻¹ := by
  have h1 : sphJ (n + 1) z * sphY n z - sphJ n z * sphY (n + 1) z = (z ^ 2)⁻¹ := by
    induction n with
    | zero =>
      rw [zero_add, (dlmf_10_49_3 hz).2.1, (dlmf_10_49_5 hz).2.1, sphJ_zero_eq hz, sphY_zero_eq hz]
      field_simp
      linear_combination z * Complex.sin_sq_add_cos_sq z
    | succ n ih =>
      rw [← ih]
      refine mul_left_cancel₀ hz ?_
      linear_combination sphJ (n + 1) z * sphY_rec n hz - sphY (n + 1) z * sphJ_rec n z
  refine ⟨h1, mul_left_cancel₀ hz ?_⟩
  have h2 : z * ((2 * n + 3) * (z ^ 3)⁻¹) = (2 * n + 3) * (z ^ 2)⁻¹ := by field_simp
  rw [h2, ← h1]
  linear_combination sphJ n z * sphY_rec n hz - sphY n z * sphJ_rec n z

/-- **DLMF 10.50.1**. -/
theorem dlmf_10_50_1 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    wronskian (sphJ n) (sphY n) z = (z ^ 2)⁻¹ ∧
    wronskian (sphH1 n) (sphH2 n) z = -2 * I * (z ^ 2)⁻¹ := by
  have hj := hasDerivAt_sphJ_rayleigh n hz
  have hy := hasDerivAt_sphY_rayleigh n hz
  have hc := (dlmf_10_50_3 n hz).1
  have he : ∀ᶠ w in nhds z, w ≠ 0 := isOpen_ne.mem_nhds hz
  have d1 := (hj.fun_add (hy.const_mul I)).congr_of_eventuallyEq (he.mono fun w hw => (dlmf_10_47_10 n hw).1)
  have d2 := (hj.fun_sub (hy.const_mul I)).congr_of_eventuallyEq (he.mono fun w hw => (dlmf_10_47_10 n hw).2)
  constructor
  · rw [wronskian, hj.deriv, hy.deriv, ← hc]; ring
  · rw [wronskian, d1.deriv, d2.deriv, (dlmf_10_47_10 n hz).1, (dlmf_10_47_10 n hz).2, ← hc]; ring

/-- The results corresponding to **DLMF 10.50.3** for `𝗂⁽¹⁾_n` and `𝗂⁽²⁾_n` (not printed there). -/
theorem dlmf_10_50_3_modified (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphI1 (n + 1) z * sphI2 n z - sphI1 n z * sphI2 (n + 1) z = (-1) ^ n * (z ^ 2)⁻¹ ∧
    sphI1 (n + 2) z * sphI2 n z - sphI1 n z * sphI2 (n + 2) z = (-1) ^ (n + 1) * (2 * n + 3) * (z ^ 3)⁻¹ := by
  have h := dlmf_10_50_3 n (mul_ne_zero I_ne_zero hz)
  have hI : (I : ℂ) ^ n ≠ 0 := pow_ne_zero _ I_ne_zero
  have hs : (I : ℂ) ^ n * I ^ n = (-1) ^ n := by rw [← mul_pow, I_mul_I]
  have hs' : ((I : ℂ) ^ n)⁻¹ * (I ^ n)⁻¹ = (-1) ^ n := by rw [← mul_inv, hs, ← inv_pow]; norm_num
  have e1 : ∀ m : ℕ, sphI1 m z = (I ^ m)⁻¹ * sphJ m (I * z) := fun m => sphI1_eq_sphJ m z
  have e2 : ∀ m : ℕ, sphI2 m z = (I ^ m)⁻¹ * -I * sphY m (I * z) := fun m => by
    rw [(dlmf_10_47_12 m z).2, zpow_sub₀ I_ne_zero, zpow_neg, zpow_natCast, zpow_one, div_eq_mul_inv, inv_I]
  have hI2 : ((I : ℂ) ^ 2)⁻¹ = -1 := by rw [I_sq]; norm_num
  have hI3 : ((I : ℂ) ^ 3)⁻¹ = I := by rw [I_pow_three, inv_neg, inv_I, neg_neg]
  rw [mul_pow, mul_pow, mul_inv, mul_inv, hI2, hI3] at h
  simp only [e1, e2, pow_add, pow_one, mul_inv, inv_I, hI2]
  constructor
  · linear_combination ((I ^ n)⁻¹ * (I ^ n)⁻¹ * I ^ 2) * h.1 - (z ^ 2)⁻¹ * hs' * I ^ 2 - (-1) ^ n * (z ^ 2)⁻¹ * I_sq
  · linear_combination ((I ^ n)⁻¹ * (I ^ n)⁻¹ * I) * h.2 + (2 * n + 3) * (z ^ 3)⁻¹ * hs' * I ^ 2 +
      (-1) ^ n * (2 * n + 3) * (z ^ 3)⁻¹ * I_sq

/-- **DLMF 10.50.2**. -/
theorem dlmf_10_50_2 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    wronskian (sphI1 n) (sphI2 n) z = (-1) ^ (n + 1) * (z ^ 2)⁻¹ ∧
    wronskian (sphI1 n) (sphK n) z = wronskian (sphI2 n) (sphK n) z ∧
    wronskian (sphI2 n) (sphK n) z = -(1 / 2) * π * (z ^ 2)⁻¹ := by
  have h1 := hasDerivAt_sphI1_rayleigh n hz
  have h2 := hasDerivAt_sphI2_rayleigh n hz
  have hc := (dlmf_10_50_3_modified n hz).1
  have he : ∀ᶠ w in nhds z, w ≠ 0 := isOpen_ne.mem_nhds hz
  have hk := ((h1.fun_sub h2).const_mul ((-1) ^ (n + 1) * (1 / 2) * (π : ℂ))).congr_of_eventuallyEq
    (he.mono fun w hw => dlmf_10_47_11 n hw)
  have hs := neg_one_pow_sq n
  have w12 : wronskian (sphI1 n) (sphI2 n) z = (-1) ^ (n + 1) * (z ^ 2)⁻¹ := by
    rw [wronskian, h1.deriv, h2.deriv, pow_succ]; linear_combination -hc
  have w1 : wronskian (sphI1 n) (sphK n) z = -((-1) ^ (n + 1) * (1 / 2) * π) * wronskian (sphI1 n) (sphI2 n) z := by
    rw [wronskian, wronskian, hk.deriv, h1.deriv, h2.deriv, dlmf_10_47_11 n hz]; ring
  have w2 : wronskian (sphI2 n) (sphK n) z = -((-1) ^ (n + 1) * (1 / 2) * π) * wronskian (sphI1 n) (sphI2 n) z := by
    rw [wronskian, wronskian, hk.deriv, h1.deriv, h2.deriv, dlmf_10_47_11 n hz]; ring
  refine ⟨w12, w1.trans w2.symm, ?_⟩
  rw [w2, w12, pow_succ]
  linear_combination (-(1 / 2) * π * (z ^ 2)⁻¹) * hs

/-- **DLMF 10.50.4**. The second sum is over `k ≤ ⌊(n − 1)/2⌋`, empty for `n = 0`. -/
theorem dlmf_10_50_4 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphJ 0 z * sphJ n z + sphY 0 z * sphY n z =
      Complex.cos (1 / 2 * n * π) *
          ∑ k ∈ Finset.range (n / 2 + 1), (-1) ^ k * (hankelA (n + 1 / 2) (2 * k) / z ^ (2 * k + 2)) +
        Complex.sin (1 / 2 * n * π) *
          ∑ k ∈ Finset.range ((n + 1) / 2), (-1) ^ k * (hankelA (n + 1 / 2) (2 * k + 1) / z ^ (2 * k + 3)) := by
  have h := dlmf_10_49_2_4 n hz
  have eU : ∑ k ∈ Finset.range (n / 2 + 1), (-1) ^ k * (hankelA (n + 1 / 2) (2 * k) / z ^ (2 * k + 2)) =
      (∑ k ∈ Finset.range (n / 2 + 1), (-1) ^ k * (hankelA (n + 1 / 2) (2 * k) / z ^ (2 * k + 1))) / z := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ z (2 * k + 1), mul_div_assoc, div_div]
  have eV : ∑ k ∈ Finset.range ((n + 1) / 2), (-1) ^ k * (hankelA (n + 1 / 2) (2 * k + 1) / z ^ (2 * k + 3)) =
      (∑ k ∈ Finset.range ((n + 1) / 2), (-1) ^ k * (hankelA (n + 1 / 2) (2 * k + 1) / z ^ (2 * k + 2))) / z := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ z (2 * k + 2), mul_div_assoc, div_div]
  have hc : Complex.cos (1 / 2 * n * π) = Complex.cos (z - (z - 1 / 2 * n * π)) := by congr 1; ring
  have hs : Complex.sin (1 / 2 * n * π) = Complex.sin (z - (z - 1 / 2 * n * π)) := by congr 1; ring
  rw [eU, eV, hc, hs, Complex.cos_sub z (z - 1 / 2 * n * π), Complex.sin_sub z (z - 1 / 2 * n * π), h.1, h.2, sphJ_zero_eq hz, sphY_zero_eq hz]
  ring

/-- `𝗂⁽¹⁾_0𝗂⁽¹⁾_n − 𝗂⁽²⁾_0𝗂⁽²⁾_n` through the left side of 10.50.4 at `iz`. -/
theorem sphI_mul_sub_eq (n : ℕ) (z : ℂ) : sphI1 0 z * sphI1 n z - sphI2 0 z * sphI2 n z =
    (I ^ n)⁻¹ * (sphJ 0 (I * z) * sphJ n (I * z) + sphY 0 (I * z) * sphY n (I * z)) := by
  have e2 : ∀ m : ℕ, sphI2 m z = (I ^ m)⁻¹ * -I * sphY m (I * z) := fun m => by
    rw [(dlmf_10_47_12 m z).2, zpow_sub₀ I_ne_zero, zpow_neg, zpow_natCast, zpow_one, div_eq_mul_inv, inv_I]
  rw [e2, e2, sphI1_eq_sphJ, sphI1_eq_sphJ, pow_zero, inv_one]
  linear_combination (-((I ^ n)⁻¹ * sphY 0 (I * z) * sphY n (I * z))) * I_sq

/-- The result corresponding to **DLMF 10.50.4** for `𝗂⁽¹⁾_n` and `𝗂⁽²⁾_n`, even order (not printed there). -/
theorem dlmf_10_50_4_modified_even (m : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphI1 0 z * sphI1 (2 * m) z - sphI2 0 z * sphI2 (2 * m) z =
      -∑ k ∈ Finset.range (m + 1), hankelA (2 * m + 1 / 2) (2 * k) / z ^ (2 * k + 2) := by
  have hc : Complex.cos (1 / 2 * (2 * m : ℕ) * π) = (-1) ^ m := by
    rw [← cos_nat_mul_pi_complex]; congr 1; push_cast; ring
  have hs : Complex.sin (1 / 2 * (2 * m : ℕ) * π) = 0 := by
    rw [← Complex.sin_nat_mul_pi m]; congr 1; push_cast; ring
  have hp : ((I : ℂ) ^ (2 * m))⁻¹ * (-1) ^ m = 1 := by
    rw [pow_mul, I_sq]; exact inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))
  rw [sphI_mul_sub_eq, dlmf_10_50_4 _ (mul_ne_zero I_ne_zero hz), hc, hs, zero_mul, add_zero, ← mul_assoc, hp, one_mul,
    show 2 * m / 2 = m by omega, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h2 : (I * z) ^ (2 * k + 2) = -((-1) ^ k * z ^ (2 * k + 2)) := by
    rw [mul_pow, pow_add I, pow_mul, I_sq]; ring
  rw [h2]
  push_cast
  rcases neg_one_pow_eq_or ℂ k with h | h <;> rw [h] <;> field_simp

/-- The result corresponding to **DLMF 10.50.4** for `𝗂⁽¹⁾_n` and `𝗂⁽²⁾_n`, odd order (not printed there). -/
theorem dlmf_10_50_4_modified_odd (m : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphI1 0 z * sphI1 (2 * m + 1) z - sphI2 0 z * sphI2 (2 * m + 1) z =
      ∑ k ∈ Finset.range (m + 1), hankelA (2 * m + 3 / 2) (2 * k + 1) / z ^ (2 * k + 3) := by
  have ha : 1 / 2 * ((2 * m + 1 : ℕ) : ℂ) * π = m * π + π / 2 := by push_cast; ring
  have hc : Complex.cos (1 / 2 * (2 * m + 1 : ℕ) * π) = 0 := by
    rw [ha, Complex.cos_add_pi_div_two, Complex.sin_nat_mul_pi, neg_zero]
  have hs : Complex.sin (1 / 2 * (2 * m + 1 : ℕ) * π) = (-1) ^ m := by
    rw [ha, Complex.sin_add_pi_div_two, cos_nat_mul_pi_complex]
  have hp : ((I : ℂ) ^ (2 * m + 1))⁻¹ * (-1) ^ m = -I := by
    rw [pow_succ, pow_mul, I_sq, mul_inv, inv_I, mul_right_comm, inv_mul_cancel₀ (pow_ne_zero _ (by norm_num)), one_mul]
  rw [sphI_mul_sub_eq, dlmf_10_50_4 _ (mul_ne_zero I_ne_zero hz), hc, hs, zero_mul, zero_add, ← mul_assoc, hp,
    show (2 * m + 1 + 1) / 2 = m + 1 by omega, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h2 : (I * z) ^ (2 * k + 3) = -((-1) ^ k * I * z ^ (2 * k + 3)) := by
    rw [mul_pow, pow_add I, pow_mul, I_sq, I_pow_three]; ring
  rw [h2, show (((2 * m + 1 : ℕ) : ℂ) + 1 / 2) = 2 * m + 3 / 2 by push_cast; ring]
  have hI := I_ne_zero
  rcases neg_one_pow_eq_or ℂ k with h | h <;> rw [h] <;> field_simp

end Azurite.DLMF
