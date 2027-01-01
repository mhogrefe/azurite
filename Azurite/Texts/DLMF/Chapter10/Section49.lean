/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section48
public import Azurite.Texts.DLMF.Chapter10.Section18Coeff
public import Azurite.Texts.DLMF.Chapter3.Section5ComplexGauss

@[expose] public section

/-!
# DLMF §10.49: Explicit formulas for the spherical Bessel functions

Everything is stated for all `z ≠ 0`. Put `T_n(x) = ∑_{k ≤ n} a_k(n + ½)xᵏ` (`sphT`; `a_k(ν)` is `hankelA`, 10.17.1).

* **10.49.1** (`dlmf_10_49_1`), and `a_{k+1}(ν + 1) = a_{k+1}(ν − 1) + 2νa_k(ν)` (`hankelA_order_rec`), so
  `T_{n+2}(x) = T_n(x) + (2n + 3)xT_{n+1}(x)` (`sphT_rec`).
* (i), (ii): with the recurrence relation of `𝗁⁽¹⁾_n` this gives **10.49.6**, `𝗁⁽¹⁾_n(z) = i^{−n−1}e^{iz}T_n(i/z)/z`. The others follow by
  the connection and reflection formulas of §10.47 (DLMF: the asymptotic expansions of §10.17 terminate).
* In **10.49.2** and **10.49.4** the second sum is empty for `n = 0` (`⌊(n − 1)/2⌋ = −1`); here it is over `k < ⌊(n + 1)/2⌋`.
* Bessel polynomials: `besselPoly`.
* (iii) Rayleigh's formulas **10.49.14–16** from `(z^{−n}f_n)′ = ∓z^{−n}f_{n+1}` (`rayleigh_of`).
* (iv) **10.49.18**, **10.49.20**: `T_n(x)T_n(−x) = ∑_k (−1)ᵏs_k(n + ½)x^{2k}` (`sphT_mul_neg`), from the product of the expansions behind
  10.18.17 (`hankelConv_closed`).
-/

open Complex Filter Topology
open scoped Real Nat

namespace Azurite.DLMF

/-! ### 10.49.1 -/

/-- `a_k(n + ½) = 0` for `k > n`. -/
theorem hankelA_half_eq_zero {n k : ℕ} (h : n < k) : hankelA (n + 1 / 2) k = 0 := by
  rw [hankelA, Finset.prod_eq_zero (Finset.mem_range.2 h) (by ring), zero_div]

/-- **DLMF 10.49.1**. -/
theorem dlmf_10_49_1 (n k : ℕ) : hankelA (n + 1 / 2) k =
    if k ≤ n then (((n + k) ! : ℕ) : ℂ) / (2 ^ k * ((k ! : ℕ) : ℂ) * (((n - k) ! : ℕ) : ℂ)) else 0 := by
  split_ifs with h
  · induction k with
    | zero =>
      have : ((n ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
      simp [hankelA_zero, this]
    | succ k ih =>
      obtain ⟨m, rfl⟩ : ∃ m, n = k + 1 + m := ⟨n - (k + 1), by omega⟩
      rw [hankelA_succ, ih (by omega), show k + 1 + m - k = m + 1 by omega, show k + 1 + m - (k + 1) = m by omega,
        show k + 1 + m + (k + 1) = k + 1 + m + k + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ]
      have h1 : ((k ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
      have h2 : ((m ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
      have h3 : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
      have h4 : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
      push_cast
      field_simp
      ring
  · exact hankelA_half_eq_zero (not_le.1 h)

/-- `a_{k+1}(ν + 1) = a_{k+1}(ν − 1) + 2νa_k(ν)`. -/
theorem hankelA_order_rec (ν : ℂ) (k : ℕ) :
    hankelA (ν + 1) (k + 1) = hankelA (ν - 1) (k + 1) + 2 * ν * hankelA ν k := by
  rw [dlmf_10_17_1, dlmf_10_17_1, dlmf_10_17_1]
  have e1 : (ascPochhammer ℂ (k + 1)).eval (1 / 2 - (ν + 1)) * (ascPochhammer ℂ (k + 1)).eval (1 / 2 + (ν + 1)) =
      -((ascPochhammer ℂ k).eval (1 / 2 - ν) * ((ascPochhammer ℂ k).eval (1 / 2 + ν) * (1 / 2 + ν + k) *
        (1 / 2 + ν + (k + 1 : ℕ)))) := by
    rw [← ascPochhammer_succ_eval, ← ascPochhammer_succ_eval, ascPochhammer_succ_eval_left (1 / 2 + ν) (k + 1),
      ascPochhammer_succ_eval_left (1 / 2 - (ν + 1)) k, show 1 / 2 - (ν + 1) + 1 = 1 / 2 - ν by ring,
      show 1 / 2 + (ν + 1) = 1 / 2 + ν + 1 by ring]
    ring
  have e2 : (ascPochhammer ℂ (k + 1)).eval (1 / 2 - (ν - 1)) * (ascPochhammer ℂ (k + 1)).eval (1 / 2 + (ν - 1)) =
      -((ascPochhammer ℂ k).eval (1 / 2 + ν) * ((ascPochhammer ℂ k).eval (1 / 2 - ν) * (1 / 2 - ν + k) *
        (1 / 2 - ν + (k + 1 : ℕ)))) := by
    rw [← ascPochhammer_succ_eval, ← ascPochhammer_succ_eval, ascPochhammer_succ_eval_left (1 / 2 - ν) (k + 1),
      ascPochhammer_succ_eval_left (1 / 2 + (ν - 1)) k, show 1 / 2 + (ν - 1) + 1 = 1 / 2 + ν by ring,
      show 1 / 2 - (ν - 1) = 1 / 2 - ν + 1 by ring]
    ring
  have h1 : ((k ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have h3 : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
  have h4 : ((-2 : ℂ)) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [e1, e2, Nat.factorial_succ, pow_succ]
  push_cast
  generalize (ascPochhammer ℂ k).eval (1 / 2 + ν) = A
  generalize (ascPochhammer ℂ k).eval (1 / 2 - ν) = B
  generalize ((-2 : ℂ)) ^ k = c at h4 ⊢
  generalize ((k ! : ℕ) : ℂ) = f at h1 ⊢
  field_simp
  ring

/-! ### The finite sums -/

/-- `T_n(x) = ∑_{k ≤ n} a_k(n + ½)xᵏ`. -/
noncomputable def sphT (n : ℕ) (x : ℂ) : ℂ := ∑ k ∈ Finset.range (n + 1), hankelA (n + 1 / 2) k * x ^ k

/-- The sum may be extended past `n`. -/
theorem sphT_eq_of_le {n N : ℕ} (h : n + 1 ≤ N) (x : ℂ) :
    ∑ k ∈ Finset.range N, hankelA (n + 1 / 2) k * x ^ k = sphT n x := by
  rw [sphT]
  refine (Finset.sum_subset (Finset.range_mono h) fun k _ hk => ?_).symm
  rw [hankelA_half_eq_zero (by simpa using hk), zero_mul]

theorem sphT_zero (x : ℂ) : sphT 0 x = 1 := by simp [sphT, hankelA_zero]

theorem sphT_one (x : ℂ) : sphT 1 x = 1 + x := by
  simp only [sphT, Finset.sum_range_succ, Finset.sum_range_zero, hankelA_zero, hankelA_succ]
  push_cast; ring

/-- `T_{n+2}(x) = T_n(x) + (2n + 3)xT_{n+1}(x)`. -/
theorem sphT_rec (n : ℕ) (x : ℂ) : sphT (n + 2) x = sphT n x + (2 * n + 3) * x * sphT (n + 1) x := by
  rw [← sphT_eq_of_le (show n + 1 ≤ n + 3 by omega) x, sphT, sphT, Finset.sum_range_succ' _ (n + 2),
    Finset.sum_range_succ' _ (n + 2), Finset.mul_sum, hankelA_zero, hankelA_zero, add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := hankelA_order_rec ((n + 1 : ℕ) + 1 / 2) k
  rw [show ((n + 1 : ℕ) : ℂ) + 1 / 2 + 1 = (n + 2 : ℕ) + 1 / 2 by push_cast; ring,
    show ((n + 1 : ℕ) : ℂ) + 1 / 2 - 1 = n + 1 / 2 by push_cast; ring] at h
  rw [h]; push_cast; ring

theorem sphT_two (x : ℂ) : sphT 2 x = 1 + 3 * x + 3 * x ^ 2 := by
  rw [sphT_rec, sphT_zero, zero_add, sphT_one]; push_cast; ring

/-! ### (i) Unmodified functions -/

theorem sphJ_zero_eq {z : ℂ} (hz : z ≠ 0) : sphJ 0 z = Complex.sin z / z := by
  rw [eq_div_iff hz, mul_comm]; exact mul_sphJ_zero z

theorem sphY_zero_eq {z : ℂ} (hz : z ≠ 0) : sphY 0 z = -(Complex.cos z / z) := by
  rw [← neg_div, eq_div_iff hz, mul_comm]; exact mul_sphY_zero z hz

theorem sphH1_rec (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (2 * n + 3) * sphH1 (n + 1) z = z * (sphH1 n z + sphH1 (n + 2) z) := by
  rw [(dlmf_10_47_10 _ hz).1, (dlmf_10_47_10 _ hz).1, (dlmf_10_47_10 _ hz).1]
  linear_combination sphJ_rec n z + I * sphY_rec n hz

theorem cexp_I_mul_eq (z : ℂ) : cexp (I * z) = Complex.cos z + Complex.sin z * I := by
  rw [mul_comm, Complex.exp_mul_I]

/-- `𝗁⁽¹⁾_n(z) = i^{−n−1}e^{iz}T_n(i/z)/z`. -/
theorem sphH1_eq_sphT (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphH1 n z = (I ^ (n + 1))⁻¹ * cexp (I * z) / z * sphT n (I / z) := by
  have hI : ∀ m : ℕ, (I : ℂ) ^ m ≠ 0 := fun m => pow_ne_zero _ I_ne_zero
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [(dlmf_10_47_10 0 hz).1, sphJ_zero_eq hz, sphY_zero_eq hz, sphT_zero, cexp_I_mul_eq, zero_add, pow_one, inv_I]
    linear_combination (Complex.sin z / z) * I_sq
  | one =>
    have h1 := mul_sphJ_one z
    have h2 := mul_sphY_one hz
    rw [sphJ_zero_eq hz] at h1
    rw [sphY_zero_eq hz] at h2
    refine mul_left_cancel₀ hz ?_
    rw [(dlmf_10_47_10 1 hz).1, sphT_one, cexp_I_mul_eq, show 1 + 1 = 2 from rfl, I_sq, mul_add, h1,
      show z * (I * sphY 1 z) = I * (z * sphY 1 z) by ring, h2]
    field_simp
    linear_combination (Complex.sin z) * I_sq
  | more n h0 h1 =>
    have hr := sphH1_rec n hz
    have h2 : sphH1 (n + 2) z = (2 * n + 3) / z * sphH1 (n + 1) z - sphH1 n z := by
      field_simp; linear_combination -hr
    rw [h2, h0, h1, sphT_rec, show n + 2 + 1 = n + 1 + 2 by ring, pow_add I (n + 1) 2, pow_succ I (n + 1), I_sq]
    have := hI (n + 1)
    field_simp
    linear_combination ((2 * n + 3) * sphT (n + 1) (I / z)) * I_sq

/-- **DLMF 10.49.6**. -/
theorem dlmf_10_49_6 (n : ℕ) {z : ℂ} (hz : z ≠ 0) : sphH1 n z = cexp (I * z) *
    ∑ k ∈ Finset.range (n + 1), I ^ ((k : ℤ) - n - 1) * (hankelA (n + 1 / 2) k / z ^ (k + 1)) := by
  rw [sphH1_eq_sphT n hz, sphT, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (k : ℤ) - n - 1 = k - ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_sub₀ I_ne_zero, zpow_natCast, zpow_natCast,
    div_pow]
  field_simp
  ring

/-- `𝗁⁽²⁾_n(z) = (−i)^{−n−1}e^{−iz}T_n(−i/z)/z`. -/
theorem sphH2_eq_sphT (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphH2 n z = ((-I) ^ (n + 1))⁻¹ * cexp (-(I * z)) / z * sphT n (-I / z) := by
  have h := (dlmf_10_47_15 n (neg_ne_zero.2 hz)).1
  rw [neg_neg] at h
  have h1 := (dlmf_10_47_15 n hz).1
  have h2 : sphH2 n z = (-1) ^ n * sphH1 n (-z) := by
    rw [h1]; linear_combination (-sphH2 n z) * neg_one_pow_sq n
  have hI : (I : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ I_ne_zero
  have hm : ((-1 : ℂ)) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3 : ((-1 : ℂ)) ^ (n + 1) * (-1) ^ n = -1 := by rw [pow_succ]; linear_combination -neg_one_pow_sq n
  rw [h2, sphH1_eq_sphT n (neg_ne_zero.2 hz), div_neg, ← neg_div, mul_neg, neg_pow I]
  field_simp
  linear_combination (-sphT n (-(I / z))) * h3

/-- **DLMF 10.49.7**. -/
theorem dlmf_10_49_7 (n : ℕ) {z : ℂ} (hz : z ≠ 0) : sphH2 n z = cexp (-(I * z)) *
    ∑ k ∈ Finset.range (n + 1), (-I) ^ ((k : ℤ) - n - 1) * (hankelA (n + 1 / 2) k / z ^ (k + 1)) := by
  have hI : (-I : ℂ) ≠ 0 := neg_ne_zero.2 I_ne_zero
  rw [sphH2_eq_sphT n hz, sphT, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (k : ℤ) - n - 1 = k - ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_sub₀ hI, zpow_natCast, zpow_natCast,
    div_pow]
  field_simp
  ring

/-- Even and odd terms of a finite sum. -/
theorem sum_range_parity (f : ℕ → ℂ) (N : ℕ) : ∑ k ∈ Finset.range N, f k =
    ∑ k ∈ Finset.range ((N + 1) / 2), f (2 * k) + ∑ k ∈ Finset.range (N / 2), f (2 * k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
    · rw [show (2 * m + 1) / 2 = m by omega, show 2 * m / 2 = m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
        Finset.sum_range_succ]
      ring
    · rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1) / 2 = m by omega,
        show (2 * m + 1 + 1 + 1) / 2 = m + 1 by omega, Finset.sum_range_succ (fun k => f (2 * k + 1))]
      ring

/-- `T_n(±i/z)/z = U ± iV` with the sums `U`, `V` of 10.49.2. -/
theorem sphT_split (n : ℕ) (z ε : ℂ) (hε : ε ^ 2 = 1) : sphT n (ε * I / z) / z =
    ∑ k ∈ Finset.range (n / 2 + 1), (-1) ^ k * (hankelA (n + 1 / 2) (2 * k) / z ^ (2 * k + 1)) +
      ε * I * ∑ k ∈ Finset.range ((n + 1) / 2), (-1) ^ k * (hankelA (n + 1 / 2) (2 * k + 1) / z ^ (2 * k + 2)) := by
  have h2 : (ε * I) ^ 2 = -1 := by rw [mul_pow, hε, I_sq, one_mul]
  rw [sphT, sum_range_parity, show (n + 1 + 1) / 2 = n / 2 + 1 by omega, add_div, Finset.sum_div, Finset.sum_div,
    Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_pow, pow_mul, h2, pow_succ z]; field_simp
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_pow, pow_succ (ε * I), pow_mul, h2, show 2 * k + 2 = 2 * k + 1 + 1 by ring, pow_succ z (2 * k + 1)]; field_simp

theorem cexp_sub_half_pi (n : ℕ) (z : ℂ) : cexp ((z - 1 / 2 * n * π) * I) = (I ^ n)⁻¹ * cexp (I * z) := by
  rw [show (z - 1 / 2 * n * π) * I = -((n : ℂ) * (π / 2 * I)) + I * z by ring, Complex.exp_add, Complex.exp_neg,
    Complex.exp_natCast_mul, Complex.exp_pi_div_two_mul_I]

/-- **DLMF 10.49.2** and **10.49.4**. The second sums are over `k ≤ ⌊(n − 1)/2⌋`, empty for `n = 0`. -/
theorem dlmf_10_49_2_4 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphJ n z = Complex.sin (z - 1 / 2 * n * π) *
        ∑ k ∈ Finset.range (n / 2 + 1), (-1) ^ k * (hankelA (n + 1 / 2) (2 * k) / z ^ (2 * k + 1)) +
      Complex.cos (z - 1 / 2 * n * π) *
        ∑ k ∈ Finset.range ((n + 1) / 2), (-1) ^ k * (hankelA (n + 1 / 2) (2 * k + 1) / z ^ (2 * k + 2)) ∧
    sphY n z = -Complex.cos (z - 1 / 2 * n * π) *
        ∑ k ∈ Finset.range (n / 2 + 1), (-1) ^ k * (hankelA (n + 1 / 2) (2 * k) / z ^ (2 * k + 1)) +
      Complex.sin (z - 1 / 2 * n * π) *
        ∑ k ∈ Finset.range ((n + 1) / 2), (-1) ^ k * (hankelA (n + 1 / 2) (2 * k + 1) / z ^ (2 * k + 2)) := by
  have p1 := sphT_split n z 1 (by norm_num)
  have p2 := sphT_split n z (-1) (by norm_num)
  set U := ∑ k ∈ Finset.range (n / 2 + 1), (-1) ^ k * (hankelA (n + 1 / 2) (2 * k) / z ^ (2 * k + 1))
  set V := ∑ k ∈ Finset.range ((n + 1) / 2), (-1) ^ k * (hankelA (n + 1 / 2) (2 * k + 1) / z ^ (2 * k + 2))
  set θ := z - 1 / 2 * n * π
  have hI : (I : ℂ) ^ n ≠ 0 := pow_ne_zero _ I_ne_zero
  have e1 : (I ^ n)⁻¹ * cexp (I * z) = Complex.cos θ + Complex.sin θ * I := by
    rw [← cexp_sub_half_pi, Complex.exp_mul_I]
  have e2 : ((-I) ^ n)⁻¹ * cexp (-(I * z)) = Complex.cos θ - Complex.sin θ * I := by
    have h1 : ((-I : ℂ) ^ n)⁻¹ = I ^ n := by rw [← inv_pow, inv_neg, inv_I, neg_neg]
    have h2 : (I ^ n * cexp (-(I * z))) * ((I ^ n)⁻¹ * cexp (I * z)) = 1 := by
      rw [show (I ^ n * cexp (-(I * z))) * ((I ^ n)⁻¹ * cexp (I * z)) = (I ^ n * (I ^ n)⁻¹) *
        (cexp (-(I * z)) * cexp (I * z)) by ring, mul_inv_cancel₀ hI, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
        one_mul]
    have h3 := Complex.sin_sq_add_cos_sq θ
    have h4 : (Complex.cos θ - Complex.sin θ * I) * ((I ^ n)⁻¹ * cexp (I * z)) = 1 := by
      rw [e1]; linear_combination h3 - Complex.sin θ ^ 2 * I_sq
    have h5 : (I ^ n)⁻¹ * cexp (I * z) ≠ 0 := mul_ne_zero (inv_ne_zero hI) (Complex.exp_ne_zero _)
    rw [h1]; exact mul_right_cancel₀ h5 (h2.trans h4.symm)
  have a1 : sphH1 n z = -I * (Complex.cos θ + Complex.sin θ * I) * (U + I * V) := by
    rw [sphH1_eq_sphT n hz, ← e1, pow_succ, mul_inv, inv_I]
    rw [one_mul] at p1
    rw [← p1]; ring
  have a2 : sphH2 n z = I * (Complex.cos θ - Complex.sin θ * I) * (U - I * V) := by
    rw [sphH2_eq_sphT n hz, ← e2, pow_succ, mul_inv, inv_neg, inv_I, neg_neg]
    rw [neg_one_mul, neg_mul, ← sub_eq_add_neg] at p2
    rw [← p2]; ring
  have b := dlmf_10_47_10 n hz
  constructor
  · have : sphJ n z = (sphH1 n z + sphH2 n z) / 2 := by rw [b.1, b.2]; ring
    rw [this, a1, a2]
    linear_combination (-(Complex.sin θ * U + Complex.cos θ * V)) * I_sq
  · have : sphY n z = -I * (sphH1 n z - sphH2 n z) / 2 := by
      rw [b.1, b.2]; linear_combination (sphY n z) * I_sq
    rw [this, a1, a2]
    linear_combination (Complex.cos θ * U - Complex.sin θ * V * (1 - I ^ 2)) * I_sq

/-- **DLMF 10.49.3**. -/
theorem dlmf_10_49_3 {z : ℂ} (hz : z ≠ 0) : sphJ 0 z = Complex.sin z / z ∧
    sphJ 1 z = Complex.sin z / z ^ 2 - Complex.cos z / z ∧
    sphJ 2 z = (-(1 / z) + 3 / z ^ 3) * Complex.sin z - 3 / z ^ 2 * Complex.cos z := by
  have h0 := sphJ_zero_eq hz
  have h1 : sphJ 1 z = Complex.sin z / z ^ 2 - Complex.cos z / z := by
    refine mul_left_cancel₀ hz ?_
    rw [mul_sphJ_one, h0]; field_simp
  refine ⟨h0, h1, ?_⟩
  have h := sphJ_rec 0 z
  rw [zero_add, zero_add, h0, h1] at h
  refine mul_left_cancel₀ hz ?_
  push_cast at h
  field_simp at h ⊢
  linear_combination -h

/-- **DLMF 10.49.5**. -/
theorem dlmf_10_49_5 {z : ℂ} (hz : z ≠ 0) : sphY 0 z = -(Complex.cos z / z) ∧
    sphY 1 z = -(Complex.cos z / z ^ 2) - Complex.sin z / z ∧
    sphY 2 z = (1 / z - 3 / z ^ 3) * Complex.cos z - 3 / z ^ 2 * Complex.sin z := by
  have h0 := sphY_zero_eq hz
  have h1 : sphY 1 z = -(Complex.cos z / z ^ 2) - Complex.sin z / z := by
    refine mul_left_cancel₀ hz ?_
    rw [mul_sphY_one hz, h0]; field_simp
  refine ⟨h0, h1, ?_⟩
  have h := sphY_rec 0 hz
  rw [zero_add, zero_add, h0, h1] at h
  refine mul_left_cancel₀ hz ?_
  push_cast at h
  field_simp at h ⊢
  linear_combination -h

/-! ### (ii) Modified functions -/

/-- `𝗄_n(z) = ½πe^{−z}T_n(1/z)/z`. -/
theorem sphK_eq_sphT (n : ℕ) {z : ℂ} (hz : z ≠ 0) : sphK n z = π / 2 * cexp (-z) / z * sphT n (1 / z) := by
  have hiz : I * z ≠ 0 := mul_ne_zero I_ne_zero hz
  have hI : (I : ℂ) ^ n ≠ 0 := pow_ne_zero _ I_ne_zero
  rw [(dlmf_10_47_13 n hz).1, sphH1_eq_sphT n hiz, show I * (I * z) = -z by linear_combination z * I_sq,
    show I / (I * z) = 1 / z by field_simp, pow_succ]
  field_simp
  linear_combination (-sphT n (1 / z)) * I_sq

/-- `∑_{k ≤ n} a_k(n + ½)/z^{k+1} = T_n(1/z)/z`, and with signs. -/
theorem sphT_inv (n : ℕ) (z : ℂ) :
    ∑ k ∈ Finset.range (n + 1), hankelA (n + 1 / 2) k / z ^ (k + 1) = sphT n (1 / z) / z ∧
    ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (hankelA (n + 1 / 2) k / z ^ (k + 1)) = sphT n (-(1 / z)) / z := by
  rw [sphT, sphT, Finset.sum_div, Finset.sum_div]
  constructor <;> refine Finset.sum_congr rfl fun k _ => ?_
  · rw [div_pow, one_pow, pow_succ]; field_simp
  · rw [neg_pow (1 / z), div_pow, one_pow, pow_succ]; field_simp

/-- **DLMF 10.49.12**. -/
theorem dlmf_10_49_12 (n : ℕ) {z : ℂ} (hz : z ≠ 0) : sphK n z = 1 / 2 * π * cexp (-z) *
    ∑ k ∈ Finset.range (n + 1), hankelA (n + 1 / 2) k / z ^ (k + 1) := by
  rw [(sphT_inv n z).1, sphK_eq_sphT n hz]; ring

/-- `𝗄_n(−z) = −½πe^zT_n(−1/z)/z`. -/
theorem sphK_neg_eq_sphT (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphK n (-z) = -(π / 2 * cexp z / z * sphT n (-(1 / z))) := by
  rw [sphK_eq_sphT n (neg_ne_zero.2 hz), neg_neg, one_div_neg_eq_neg_one_div, div_neg]; ring

/-- **DLMF 10.49.8**. -/
theorem dlmf_10_49_8 (n : ℕ) {z : ℂ} (hz : z ≠ 0) : sphI1 n z =
    1 / 2 * cexp z * ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (hankelA (n + 1 / 2) k / z ^ (k + 1)) +
      (-1) ^ (n + 1) * (1 / 2) * cexp (-z) * ∑ k ∈ Finset.range (n + 1), hankelA (n + 1 / 2) k / z ^ (k + 1) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [(sphT_inv n z).1, (sphT_inv n z).2, sphI1_eq_sphK n hz, sphK_neg_eq_sphT n hz, sphK_eq_sphT n hz, pow_succ]
  field_simp
  ring

/-- **DLMF 10.49.10**. -/
theorem dlmf_10_49_10 (n : ℕ) {z : ℂ} (hz : z ≠ 0) : sphI2 n z =
    1 / 2 * cexp z * ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (hankelA (n + 1 / 2) k / z ^ (k + 1)) +
      (-1) ^ n * (1 / 2) * cexp (-z) * ∑ k ∈ Finset.range (n + 1), hankelA (n + 1 / 2) k / z ^ (k + 1) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [sphI2_eq_add n hz, dlmf_10_49_8 n hz, dlmf_10_49_12 n hz, pow_succ]
  field_simp
  ring

/-- **DLMF 10.49.9**. -/
theorem dlmf_10_49_9 {z : ℂ} (hz : z ≠ 0) : sphI1 0 z = Complex.sinh z / z ∧
    sphI1 1 z = -(Complex.sinh z / z ^ 2) + Complex.cosh z / z ∧
    sphI1 2 z = (1 / z + 3 / z ^ 3) * Complex.sinh z - 3 / z ^ 2 * Complex.cosh z := by
  have h0 : sphI1 0 z = Complex.sinh z / z := by rw [eq_div_iff hz, mul_comm]; exact mul_sphI1_zero z
  have h1 : sphI1 1 z = -(Complex.sinh z / z ^ 2) + Complex.cosh z / z := by
    refine mul_left_cancel₀ hz ?_
    rw [mul_sphI1_one, h0]; field_simp; ring
  refine ⟨h0, h1, ?_⟩
  have h := sphI1_rec 0 z
  rw [zero_add, zero_add, h0, h1] at h
  refine mul_left_cancel₀ hz ?_
  push_cast at h
  field_simp at h ⊢
  linear_combination h

/-- **DLMF 10.49.13**. -/
theorem dlmf_10_49_13 {z : ℂ} (hz : z ≠ 0) : sphK 0 z = 1 / 2 * π * (cexp (-z) / z) ∧
    sphK 1 z = 1 / 2 * π * cexp (-z) * (1 / z + 1 / z ^ 2) ∧
    sphK 2 z = 1 / 2 * π * cexp (-z) * (1 / z + 3 / z ^ 2 + 3 / z ^ 3) := by
  rw [sphK_eq_sphT 0 hz, sphK_eq_sphT 1 hz, sphK_eq_sphT 2 hz, sphT_zero, sphT_one, sphT_two]
  refine ⟨by ring, by field_simp, by field_simp⟩

/-- **DLMF 10.49.11**. -/
theorem dlmf_10_49_11 {z : ℂ} (hz : z ≠ 0) : sphI2 0 z = Complex.cosh z / z ∧
    sphI2 1 z = -(Complex.cosh z / z ^ 2) + Complex.sinh z / z ∧
    sphI2 2 z = (1 / z + 3 / z ^ 3) * Complex.cosh z - 3 / z ^ 2 * Complex.sinh z := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hi := dlmf_10_49_9 hz
  have hk := dlmf_10_49_13 hz
  rw [sphI2_eq_add 0 hz, sphI2_eq_add 1 hz, sphI2_eq_add 2 hz, hi.1, hi.2.1, hi.2.2, hk.1, hk.2.1, hk.2.2,
    ← Complex.cosh_sub_sinh]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-! ### Bessel polynomials -/

/-- **DLMF §10.49(ii)**: the Bessel polynomial `∑_{k=0}^n a_k(n + ½)z^{n−k}` of degree `n`. -/
noncomputable def besselPoly (n : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (hankelA (n + 1 / 2) k) * Polynomial.X ^ (n - k)

theorem besselPoly_eval (n : ℕ) (z : ℂ) :
    (besselPoly n).eval z = ∑ k ∈ Finset.range (n + 1), hankelA (n + 1 / 2) k * z ^ (n - k) := by
  simp [besselPoly, Polynomial.eval_finsetSum]

/-- The Bessel polynomial is monic of degree `n`. -/
theorem besselPoly_monic (n : ℕ) : (besselPoly n).Monic ∧ (besselPoly n).natDegree = n := by
  have e : besselPoly n = Polynomial.X ^ n + ∑ k ∈ Finset.range n,
      Polynomial.C (hankelA (n + 1 / 2) (k + 1)) * Polynomial.X ^ (n - (k + 1)) := by
    rw [besselPoly, Finset.sum_range_succ', hankelA_zero, Polynomial.C_1, one_mul, Nat.sub_zero, add_comm]
  have hd : (∑ k ∈ Finset.range n, Polynomial.C (hankelA (n + 1 / 2) (k + 1)) * Polynomial.X ^ (n - (k + 1)) :
      Polynomial ℂ).degree < n := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun k hk => ?_)
    refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
    have := Finset.mem_range.1 hk
    exact Nat.cast_lt.2 (by omega : n - (k + 1) < n)
  rw [e]
  refine ⟨Polynomial.monic_X_pow_add hd, Polynomial.natDegree_eq_of_degree_eq_some ?_⟩
  rw [Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]), Polynomial.degree_X_pow]

/-- `𝗄_n(z) = ½πe^{−z}z^{−n−1}∑a_k(n + ½)z^{n−k}`. -/
theorem sphK_eq_besselPoly (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphK n z = 1 / 2 * π * cexp (-z) * ((besselPoly n).eval z / z ^ (n + 1)) := by
  rw [dlmf_10_49_12 n hz, besselPoly_eval, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := by have := Finset.mem_range.1 hk; omega
  rw [div_eq_div_iff (pow_ne_zero _ hz) (pow_ne_zero _ hz), mul_assoc, ← pow_add]
  congr 2; omega

/-- The sums are the generalized Bessel polynomials 18.34.1 with `a = 2`: `T_n(x) = y_n(x; 2)`, so
`∑a_k(n + ½)z^{n−k} = zⁿy_n(1/z; 2)`. -/
theorem sphT_eq_besselYGen (n : ℕ) (x : ℂ) : sphT n x = besselYGen n 2 x := by
  rw [sphT, besselYGen]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := by have := Finset.mem_range.1 hk; omega
  have hp : (∏ i ∈ Finset.range k, ((n : ℝ) + 2 - 1 + i)) * (n ! : ℕ) = ((n + k) ! : ℕ) := by
    clear hk hk'
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ← add_assoc, Nat.factorial_succ]
      push_cast
      linear_combination ((n : ℝ) + 2 - 1 + k) * ih
  have hc : ((n.choose k : ℕ) : ℝ) * (k ! : ℕ) * ((n - k) ! : ℕ) = (n ! : ℕ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
  have f1 : ((k ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have f2 : (((n - k) ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (n - k).factorial_ne_zero
  have f3 : ((n ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have key : (∏ i ∈ Finset.range k, (-(n : ℝ) + i)) * (∏ i ∈ Finset.range k, ((n : ℝ) + 2 - 1 + i)) / (k ! : ℕ) =
      (-1) ^ k * (((n + k) ! : ℕ) / ((k ! : ℕ) * ((n - k) ! : ℕ))) := by
    rw [prod_neg_add_eq, ← hp, ← hc]
    have f4 : ((n.choose k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hk').ne'
    field_simp
  rw [key, dlmf_10_49_1, ite_eq_left hk', neg_div, neg_pow (x / 2), div_pow]
  push_cast
  rw [show ∀ A B : ℂ, (-1) ^ k * A * ((-1) ^ k * B) = ((-1) ^ k * (-1) ^ k) * (A * B) from fun A B => by ring,
    neg_one_pow_sq, one_mul]
  field_simp

/-! ### (iii) Rayleigh's formulas -/

/-- If `f_n′ = (n/z)f_n + εf_{n+1}`, `ε² = 1`, then `f_n = zⁿ((ε/z)d/dz)ⁿf_0`. -/
theorem rayleigh_of {f : ℕ → ℂ → ℂ} {ε : ℂ} (hε : ε * ε = 1) {g : ℂ → ℂ} (h0 : ∀ z ≠ 0, g z = f 0 z)
    (hd : ∀ (n : ℕ) (z : ℂ), z ≠ 0 → HasDerivAt (f n) (n / z * f n z + ε * f (n + 1) z) z) (n : ℕ) {z : ℂ}
    (hz : z ≠ 0) : f n z = z ^ n * (fun (F : ℂ → ℂ) (w : ℂ) => ε * (1 / w) * deriv F w)^[n] g z := by
  suffices h : ∀ z ≠ 0, (fun (F : ℂ → ℂ) (w : ℂ) => ε * (1 / w) * deriv F w)^[n] g z = (z ^ n)⁻¹ * f n z by
    rw [h z hz, mul_inv_cancel_left₀ (pow_ne_zero _ hz)]
  clear hz z
  induction n with
  | zero => intro z hz; simp [h0 z hz]
  | succ n ih =>
    intro z hz
    rw [Function.iterate_succ_apply']
    have he : (fun (F : ℂ → ℂ) (w : ℂ) => ε * (1 / w) * deriv F w)^[n] g =ᶠ[𝓝 z] fun w => (w ^ n)⁻¹ * f n w :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) ih
    have hp : HasDerivAt (fun w : ℂ => (w ^ n)⁻¹) (-(n / z) * (z ^ n)⁻¹) z := by
      refine ((hasDerivAt_pow n z).fun_inv (pow_ne_zero _ hz)).congr_deriv ?_
      rcases n with _ | n
      · simp
      · rw [Nat.add_sub_cancel]; field_simp; ring
    have h1 : HasDerivAt (fun w : ℂ => (w ^ n)⁻¹ * f n w) _ z := hp.mul (hd n z hz)
    rw [he.deriv_eq, h1.deriv, pow_succ]
    field_simp
    linear_combination (z * f (n + 1) z) * hε

theorem hasDerivAt_sphJ_rayleigh (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (sphJ n) (n / z * sphJ n z + -1 * sphJ (n + 1) z) z := by
  obtain ⟨d, h1, h2, -⟩ := exists_hasDerivAt_sphJ n z
  refine h1.congr_deriv (mul_left_cancel₀ hz ?_)
  rw [h2]; field_simp; ring

theorem hasDerivAt_sphY_rayleigh (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (sphY n) (n / z * sphY n z + -1 * sphY (n + 1) z) z := by
  have h := (hasDerivAt_sphW (-n - 1) hz).const_mul ((-1 : ℂ) ^ (n + 1))
  rw [show sphY n = fun z => (-1) ^ (n + 1) * sphW (-n - 1) z from funext (sphY_eq n)]
  refine h.congr_deriv (mul_left_cancel₀ hz ?_)
  have hr := sphW_rec (-n - 1) hz
  rw [sphW1_eq _ hz, sphY_eq, show -((n + 1 : ℕ) : ℤ) - 1 = -(n : ℤ) - 1 - 1 by push_cast; ring, pow_succ _ (n + 1)]
  push_cast at hr ⊢
  field_simp
  linear_combination (-1 : ℂ) * hr

theorem hasDerivAt_sphI1_rayleigh (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (sphI1 n) (n / z * sphI1 n z + 1 * sphI1 (n + 1) z) z := by
  have hiz : I * z ≠ 0 := mul_ne_zero I_ne_zero hz
  have hI : (I : ℂ) ^ n ≠ 0 := pow_ne_zero _ I_ne_zero
  have h := ((hasDerivAt_sphJ_rayleigh n hiz).comp z ((hasDerivAt_id z).const_mul I)).const_mul (I ^ n)⁻¹
  rw [show sphI1 n = fun w => (I ^ n)⁻¹ * (sphJ n ∘ fun w => I * w) w from funext fun w => sphI1_eq_sphJ n w]
  refine h.congr_deriv ?_
  rw [sphI1_eq_sphJ (n + 1), pow_succ, mul_inv, inv_I]
  simp only [Function.comp]
  field_simp

theorem hasDerivAt_sphK_rayleigh (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (sphK n) (n / z * sphK n z + -1 * sphK (n + 1) z) z := by
  have hiz : I * z ≠ 0 := mul_ne_zero I_ne_zero hz
  have hh : ∀ w : ℂ, w ≠ 0 → HasDerivAt (sphH1 n) (n / w * sphH1 n w + -1 * sphH1 (n + 1) w) w := fun w hw => by
    have h1 := (hasDerivAt_sphJ_rayleigh n hw).add ((hasDerivAt_sphY_rayleigh n hw).const_mul I)
    refine (h1.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ne.mem_nhds hw) fun v hv =>
      (dlmf_10_47_10 n hv).1)).congr_deriv ?_
    rw [(dlmf_10_47_10 n hw).1, (dlmf_10_47_10 (n + 1) hw).1]; ring
  have h := ((hh _ hiz).comp z ((hasDerivAt_id z).const_mul I)).const_mul (-(1 / 2) * π * I ^ n)
  refine (h.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun v hv =>
    (dlmf_10_47_13 n hv).1)).congr_deriv ?_
  rw [(dlmf_10_47_13 n hz).1, (dlmf_10_47_13 (n + 1) hz).1, pow_succ]
  field_simp
  ring

theorem hasDerivAt_sphI2_rayleigh (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (sphI2 n) (n / z * sphI2 n z + 1 * sphI2 (n + 1) z) z := by
  have h := (hasDerivAt_sphI1_rayleigh n hz).add ((hasDerivAt_sphK_rayleigh n hz).const_mul ((-1) ^ n * (2 / (π : ℂ))))
  refine (h.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ne.mem_nhds hz) fun v hv =>
    sphI2_eq_add n hv)).congr_deriv ?_
  rw [sphI2_eq_add n hz, sphI2_eq_add (n + 1) hz, pow_succ]; ring

/-- **DLMF 10.49.14** (Rayleigh). -/
theorem dlmf_10_49_14 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphJ n z = z ^ n * (fun (F : ℂ → ℂ) (w : ℂ) => -1 * (1 / w) * deriv F w)^[n] (fun w => Complex.sin w / w) z ∧
    sphY n z = -z ^ n * (fun (F : ℂ → ℂ) (w : ℂ) => -1 * (1 / w) * deriv F w)^[n] (fun w => Complex.cos w / w) z := by
  refine ⟨rayleigh_of (by norm_num) (fun w hw => (sphJ_zero_eq hw).symm) (fun n w hw => hasDerivAt_sphJ_rayleigh n hw) n hz, ?_⟩
  have h := rayleigh_of (f := fun n w => -sphY n w) (ε := -1) (g := fun w => Complex.cos w / w) (by norm_num)
    (fun w hw => by rw [sphY_zero_eq hw, neg_neg])
    (fun n w hw => (hasDerivAt_sphY_rayleigh n hw).fun_neg.congr_deriv (by ring)) n hz
  rw [neg_mul, ← h, neg_neg]

/-- **DLMF 10.49.15** (Rayleigh). -/
theorem dlmf_10_49_15 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphI1 n z = z ^ n * zdOp^[n] (fun w => Complex.sinh w / w) z ∧
    sphI2 n z = z ^ n * zdOp^[n] (fun w => Complex.cosh w / w) z := by
  have e : (fun (F : ℂ → ℂ) (w : ℂ) => 1 * (1 / w) * deriv F w) = zdOp := by
    funext F w; rw [zdOp, one_mul]
  rw [← e]
  exact ⟨rayleigh_of (by norm_num) (fun w hw => (dlmf_10_49_9 hw).1.symm) (fun n w hw => hasDerivAt_sphI1_rayleigh n hw) n hz,
    rayleigh_of (by norm_num) (fun w hw => (dlmf_10_49_11 hw).1.symm) (fun n w hw => hasDerivAt_sphI2_rayleigh n hw) n hz⟩

/-- **DLMF 10.49.16** (Rayleigh). -/
theorem dlmf_10_49_16 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphK n z = (-1) ^ n * (1 / 2) * π * z ^ n * zdOp^[n] (fun w => cexp (-w) / w) z := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have e : (fun (F : ℂ → ℂ) (w : ℂ) => 1 * (1 / w) * deriv F w) = zdOp := by
    funext F w; rw [zdOp, one_mul]
  have h := rayleigh_of (f := fun n w => (-1) ^ n * (2 / π) * sphK n w) (ε := 1) (g := fun w => cexp (-w) / w) (by norm_num)
    (fun w hw => by rw [(dlmf_10_49_13 hw).1]; field_simp)
    (fun n w hw => ((hasDerivAt_sphK_rayleigh n hw).const_mul _).congr_deriv (by rw [pow_succ]; ring)) n hz
  rw [e] at h
  rw [show (-1) ^ n * (1 / 2) * π * z ^ n * zdOp^[n] (fun w => cexp (-w) / w) z =
    (-1) ^ n * (1 / 2) * π * (z ^ n * zdOp^[n] (fun w => cexp (-w) / w) z) by ring, ← h]
  field_simp
  linear_combination (-sphK n z) * neg_one_pow_sq n

/-! ### (iv) Sums or differences of squares -/

/-- **DLMF 10.49.17** (definition, `k ≤ n`): `s_k(n + ½) = (2k)!(n + k)!/(2^{2k}(k!)²(n − k)!)`. -/
noncomputable def sphS (n k : ℕ) : ℂ :=
  ((2 * k) ! : ℕ) * ((n + k) ! : ℕ) / (2 ^ (2 * k) * ((k ! : ℕ) : ℂ) ^ 2 * ((n - k) ! : ℕ))

theorem sphS_eq {n k : ℕ} (h : k ≤ n) : besselM2Coeff (n + 1 / 2) k / 4 ^ k = sphS n k := by
  induction k with
  | zero =>
    have : ((n ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    simp [besselM2Coeff, sphS, this]
  | succ k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = k + 1 + m := ⟨n - (k + 1), by omega⟩
    have ih' := ih (by omega)
    rw [besselM2Coeff_succ, pow_succ (4 : ℂ), mul_div_mul_comm, ih', sphS, sphS, show k + 1 + m - k = m + 1 by omega,
      show k + 1 + m - (k + 1) = m by omega, show k + 1 + m + (k + 1) = k + 1 + m + k + 1 by ring,
      show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.factorial_succ (k + 1 + m + k), Nat.factorial_succ m,
      Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k), Nat.factorial_succ k]
    have h1 : ((k ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
    have h2 : ((m ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
    have h3 : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
    have h4 : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
    have h5 : (2 * k + 2 : ℂ) ≠ 0 := by rw [show (2 * k + 2 : ℂ) = 2 * (k + 1) by ring]; exact mul_ne_zero two_ne_zero h3
    push_cast
    generalize ((k ! : ℕ) : ℂ) = f at h1 ⊢
    generalize ((m ! : ℕ) : ℂ) = g at h2 ⊢
    generalize (((k + 1 + m + k) ! : ℕ) : ℂ) = p
    generalize (((2 * k) ! : ℕ) : ℂ) = q
    field_simp
    ring

/-- Product of two finite sums as a Cauchy product. -/
theorem sum_mul_sum_convC {α β : ℕ → ℂ} {n : ℕ} (hα : ∀ k, n < k → α k = 0) (hβ : ∀ k, n < k → β k = 0) (y : ℂ) :
    (∑ k ∈ Finset.range (n + 1), α k * y ^ k) * ∑ k ∈ Finset.range (n + 1), β k * y ^ k =
      ∑ p ∈ Finset.range (2 * n + 1), convC α β p * y ^ p := by
  set P : (ℕ → ℂ) → Polynomial ℂ := fun γ => ∑ k ∈ Finset.range (n + 1), Polynomial.C (γ k) * Polynomial.X ^ k with hP
  have hc : ∀ γ : ℕ → ℂ, (∀ k, n < k → γ k = 0) → ∀ k, (P γ).coeff k = γ k := fun γ hγ k => by
    simp only [hP, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact (hγ k (by simpa using h)).symm
  have he : ∀ γ : ℕ → ℂ, (P γ).eval y = ∑ k ∈ Finset.range (n + 1), γ k * y ^ k := fun γ => by
    simp [hP, Polynomial.eval_finsetSum]
  have hdeg : ∀ γ : ℕ → ℂ, (P γ).natDegree ≤ n := fun γ =>
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := Finset.mem_range.1 hk; omega)
  have hd : (P α * P β).natDegree < 2 * n + 1 := by
    have := Polynomial.natDegree_mul_le (p := P α) (q := P β)
    have := hdeg α
    have := hdeg β
    omega
  rw [← he, ← he, ← Polynomial.eval_mul, Polynomial.eval_eq_sum_range' hd]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Polynomial.coeff_mul, convC]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by rw [hc α hα, hc β hβ]

/-- `T_n(iy)T_n(−iy) = ∑_{k ≤ n} s_k(n + ½)y^{2k}`. -/
theorem sphT_mul_I (n : ℕ) (y : ℂ) :
    sphT n (I * y) * sphT n (-I * y) = ∑ k ∈ Finset.range (n + 1), sphS n k * y ^ (2 * k) := by
  have h := sum_mul_sum_convC (α := fun k => I ^ k * hankelA (n + 1 / 2) k) (β := fun k => (-I) ^ k * hankelA (n + 1 / 2) k)
    (n := n) (fun k hk => by rw [hankelA_half_eq_zero hk, mul_zero]) (fun k hk => by rw [hankelA_half_eq_zero hk, mul_zero]) y
  have e : ∀ c : ℂ, sphT n (c * y) = ∑ k ∈ Finset.range (n + 1), c ^ k * hankelA (n + 1 / 2) k * y ^ k := fun c => by
    rw [sphT]; exact Finset.sum_congr rfl fun k _ => by rw [mul_pow]; ring
  rw [e, e, h, sum_range_parity, show (2 * n + 1 + 1) / 2 = n + 1 by omega, Finset.sum_eq_zero (s := Finset.range ((2 * n + 1) / 2)),
    add_zero]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [← sphS_eq (by have := Finset.mem_range.1 hk; omega), ← (hankelConv_closed (n + 1 / 2) k).1, hankelConv]
  · intro k _
    have := (hankelConv_closed (n + 1 / 2) k).2
    rw [hankelConv] at this
    rw [this, zero_mul]

/-- `T_n(x)T_n(−x) = ∑_{k ≤ n} (−1)ᵏs_k(n + ½)x^{2k}`. -/
theorem sphT_mul_neg (n : ℕ) (x : ℂ) :
    sphT n x * sphT n (-x) = ∑ k ∈ Finset.range (n + 1), (-1) ^ k * sphS n k * x ^ (2 * k) := by
  have h := sphT_mul_I n (-I * x)
  rw [show I * (-I * x) = x by linear_combination (-x) * I_sq, show -I * (-I * x) = -x by linear_combination x * I_sq] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow, pow_mul, neg_sq, I_sq]; ring

/-- **DLMF 10.49.18**: `𝗃_n²(z) + 𝗒_n²(z) = ∑_{k=0}^n s_k(n + ½)/z^{2k+2}`. -/
theorem dlmf_10_49_18 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    sphJ n z ^ 2 + sphY n z ^ 2 = ∑ k ∈ Finset.range (n + 1), sphS n k / z ^ (2 * k + 2) := by
  have h := dlmf_10_47_10 n hz
  have h1 : sphJ n z ^ 2 + sphY n z ^ 2 = sphH1 n z * sphH2 n z := by
    rw [h.1, h.2]; linear_combination (sphY n z ^ 2) * I_sq
  have h2 := sphT_mul_I n (1 / z)
  rw [mul_one_div, mul_one_div] at h2
  have h3 : ((I : ℂ) ^ (n + 1))⁻¹ * ((-I) ^ (n + 1))⁻¹ = 1 := by
    rw [← mul_inv, ← mul_pow, mul_neg, I_mul_I, neg_neg, one_pow, inv_one]
  have h4 : cexp (I * z) * cexp (-(I * z)) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [h1, sphH1_eq_sphT n hz, sphH2_eq_sphT n hz]
  calc _ = (((I : ℂ) ^ (n + 1))⁻¹ * ((-I) ^ (n + 1))⁻¹) * (cexp (I * z) * cexp (-(I * z))) *
        (sphT n (I / z) * sphT n (-I / z)) / z ^ 2 := by ring
    _ = _ := by
        rw [h3, h4, h2, one_mul, one_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [div_pow, one_pow, pow_add]; field_simp

/-- **DLMF 10.49.19**. -/
theorem dlmf_10_49_19 {z : ℂ} (hz : z ≠ 0) :
    sphJ 0 z ^ 2 + sphY 0 z ^ 2 = z ^ (-2 : ℤ) ∧
    sphJ 1 z ^ 2 + sphY 1 z ^ 2 = z ^ (-2 : ℤ) + z ^ (-4 : ℤ) ∧
    sphJ 2 z ^ 2 + sphY 2 z ^ 2 = z ^ (-2 : ℤ) + 3 * z ^ (-4 : ℤ) + 9 * z ^ (-6 : ℤ) := by
  have e : ∀ m : ℕ, z ^ (-(m : ℤ)) = 1 / z ^ m := fun m => by rw [zpow_neg, zpow_natCast, one_div]
  have e2 := e 2
  have e4 := e 4
  have e6 := e 6
  push_cast at e2 e4 e6
  rw [dlmf_10_49_18 0 hz, dlmf_10_49_18 1 hz, dlmf_10_49_18 2 hz, e2, e4, e6]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, sphS]
  norm_num [Nat.factorial]
  ring

/-- **DLMF 10.49.20**. -/
theorem dlmf_10_49_20 (n : ℕ) {z : ℂ} (hz : z ≠ 0) : sphI1 n z ^ 2 - sphI2 n z ^ 2 =
    (-1) ^ (n + 1) * ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (sphS n k / z ^ (2 * k + 2)) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 : sphI1 n z - sphI2 n z = -((-1) ^ n * (2 / π) * sphK n z) := by rw [sphI2_eq_add n hz]; ring
  have h2 : sphI1 n z + sphI2 n z = -(2 / π) * sphK n (-z) := by rw [dlmf_10_47_17 n hz]; field_simp
  have h3 := sphT_mul_neg n (1 / z)
  have h4 : cexp (-z) * cexp z = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have h5 : ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (sphS n k / z ^ (2 * k + 2)) =
      sphT n (1 / z) * sphT n (-(1 / z)) / z ^ 2 := by
    rw [h3, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_pow, one_pow, pow_add]; field_simp
  rw [show sphI1 n z ^ 2 - sphI2 n z ^ 2 = (sphI1 n z - sphI2 n z) * (sphI1 n z + sphI2 n z) by ring, h1, h2,
    sphK_eq_sphT n hz, sphK_neg_eq_sphT n hz, h5, pow_succ]
  field_simp
  linear_combination (-(sphT n (1 / z) * sphT n (-(1 / z)))) * h4

end Azurite.DLMF
