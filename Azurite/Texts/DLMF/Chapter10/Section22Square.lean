/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Mixed

@[expose] public section

/-!
# DLMF §10.22(ii): 10.22.22

`J_μ(z sin²θ) sin^{2μ+1}θ · J_ν(z cos²θ) cos^{2ν+1}θ` is a product of power series in `sin⁴θ` and
`cos⁴θ` (`hasSum_integral_sin_cos_series` with `r = 2`). Legendre's duplication turns
`c_j(μ)Γ(2μ + 2j + 1)` into a multiple of `(μ + ½)_j/j!`, the antidiagonal sums are rising-factorial
Vandermonde sums `(μ + ν + 1)_n`, and duplication once more gives the coefficients of
`J_{μ+ν+½}`.
-/

open Complex Filter Topology Set MeasureTheory Finset
open scoped Real Nat Interval

namespace Azurite.DLMF

/-- Vandermonde for rising factorials: `(a + b)_n = ∑_j C(n,j)(a)_j(b)_{n−j}`. -/
theorem riseProd_add_vandermonde (a b : ℂ) (n : ℕ) :
    riseProd (a + b) n = ∑ j ∈ range (n + 1), (n.choose j : ℂ) * (riseProd a j * riseProd b (n - j)) := by
  have h := fallProdC_add (-a) (-b) n
  rw [show -a + -b = -(a + b) by ring, fallProdC_neg,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [fallProdC_neg] at h
  have key : ∀ j ∈ range (n + 1), (n.choose j : ℂ) * ((-1) ^ j * riseProd a j *
      ((-1) ^ (n - j) * riseProd b (n - j))) =
      (-1) ^ n * ((n.choose j : ℂ) * (riseProd a j * riseProd b (n - j))) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [show (-1 : ℂ) ^ n = (-1) ^ j * (-1) ^ (n - j) by rw [← pow_add, Nat.add_sub_cancel' hjn] ]
    ring
  rw [sum_congr rfl key, ← mul_sum] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) h

/-- Duplication solved for `Γ(2c + 2k + 1)`. -/
theorem Gamma_dup_shift' (c : ℂ) (k : ℕ) :
    Gamma (2 * c + 2 * k + 1) =
      Gamma (c + k + 1 / 2) * Gamma (c + k + 1) * ((2 : ℂ) ^ c) ^ 2 * 4 ^ k / (Real.sqrt π : ℂ) := by
  have h := Gamma_dup_shift c k
  have hP : (2 : ℂ) ^ c ≠ 0 := by simp
  have hπ : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 Real.pi_pos)
  rw [h]
  field_simp
  rw [mul_assoc, ← mul_pow]; norm_num

set_option maxHeartbeats 1600000 in
/-- **DLMF 10.22.22**: for `ℜμ, ℜν > −½` (`z ≠ 0`),
`∫_0^{π/2} J_μ(z sin²θ) J_ν(z cos²θ) sin^{2μ+1}θ cos^{2ν+1}θ dθ =
Γ(μ + ½)Γ(ν + ½) J_{μ+ν+½}(z)/((8πz)^{1/2} Γ(μ + ν + 1))`. -/
theorem dlmf_10_22_22 {μ ν : ℂ} (hμ : -1 / 2 < μ.re) (hν : -1 / 2 < ν.re) {z : ℂ} (hz : z ≠ 0) :
    ∫ θ in (0 : ℝ)..(π / 2), besselJ μ (z * (Real.sin θ : ℂ) ^ 2) *
      besselJ ν (z * (Real.cos θ : ℂ) ^ 2) * (Real.sin θ : ℂ) ^ (2 * μ + 1) *
        (Real.cos θ : ℂ) ^ (2 * ν + 1) =
      Gamma (μ + 1 / 2) * Gamma (ν + 1 / 2) * besselJ (μ + ν + 1 / 2) z /
        ((8 * π * z) ^ (1 / 2 : ℂ) * Gamma (μ + ν + 1)) := by
  have hπ := Real.pi_pos
  set u : ℂ := 1 / 4 * z ^ 2
  have hS := hasSum_integral_sin_cos_series (besselC_entire μ) (besselC_entire ν) 2
    (a := 2 * μ + 1) (b := 2 * ν + 1) (by simp; linarith) (by simp; linarith) u u
  have hint : ∫ θ in (0 : ℝ)..(π / 2), besselJ μ (z * (Real.sin θ : ℂ) ^ 2) *
      besselJ ν (z * (Real.cos θ : ℂ) ^ 2) * (Real.sin θ : ℂ) ^ (2 * μ + 1) *
        (Real.cos θ : ℂ) ^ (2 * ν + 1) =
      (1 / 2 * z) ^ μ * (1 / 2 * z) ^ ν * ∫ θ in (0 : ℝ)..(π / 2),
        pseries (besselC μ) (u * (Real.sin θ : ℂ) ^ (2 * 2)) *
          (Real.sin θ : ℂ) ^ (2 * (2 * μ + 1) - 1) *
          (pseries (besselC ν) (u * (Real.cos θ : ℂ) ^ (2 * 2)) *
            (Real.cos θ : ℂ) ^ (2 * (2 * ν + 1) - 1)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [volume.ae_ne (π / 2)] with θ hne hθ
    rw [uIoc_of_le (by linarith)] at hθ
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2])
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], lt_of_le_of_ne hθ.2 hne⟩
    have hs0 : (Real.sin θ : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
    have hc0 : (Real.cos θ : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
    have e1 : (Real.sin θ : ℂ) ^ (2 * (2 * μ + 1) - 1) =
        (Real.sin θ : ℂ) ^ μ * (Real.sin θ : ℂ) ^ μ * (Real.sin θ : ℂ) ^ (2 * μ + 1) := by
      rw [← cpow_add _ _ hs0, ← cpow_add _ _ hs0]; ring_nf
    have e2 : (Real.cos θ : ℂ) ^ (2 * (2 * ν + 1) - 1) =
        (Real.cos θ : ℂ) ^ ν * (Real.cos θ : ℂ) ^ ν * (Real.cos θ : ℂ) ^ (2 * ν + 1) := by
      rw [← cpow_add _ _ hc0, ← cpow_add _ _ hc0]; ring_nf
    rw [besselJ_eq_mul_besselE, besselJ_eq_mul_besselE,
      show 1 / 2 * (z * (Real.sin θ : ℂ) ^ 2) = (Real.sin θ : ℂ) * ((Real.sin θ : ℂ) * (1 / 2 * z)) by
        ring,
      show 1 / 2 * (z * (Real.cos θ : ℂ) ^ 2) = (Real.cos θ : ℂ) * ((Real.cos θ : ℂ) * (1 / 2 * z)) by
        ring,
      ofReal_pos_mul_cpow hs, ofReal_pos_mul_cpow hs, ofReal_pos_mul_cpow hc, ofReal_pos_mul_cpow hc,
      e1, e2]
    unfold besselE pseries
    rw [show 1 / 4 * (z * (Real.sin θ : ℂ) ^ 2) ^ 2 = u * (Real.sin θ : ℂ) ^ (2 * 2) by
        simp only [u]; ring,
      show 1 / 4 * (z * (Real.cos θ : ℂ) ^ 2) ^ 2 = u * (Real.cos θ : ℂ) ^ (2 * 2) by
        simp only [u]; ring]
    ring
  rw [hint, ← hS.tsum_eq, hS.summable.tsum_prod' fun j => hS.summable.prod_factor j,
    tsum_tsum_eq_tsum_antidiagonal hS.summable]
  -- constants
  have hμ' : 0 < (μ + 1 / 2).re := by simp; linarith
  have hν' : 0 < (ν + 1 / 2).re := by simp; linarith
  have hA : Gamma (μ + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hμ'
  have hB : Gamma (ν + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hν'
  have hP : (2 : ℂ) ^ μ ≠ 0 := by simp
  have hQ : (2 : ℂ) ^ ν ≠ 0 := by simp
  have hSq : (Real.sqrt π : ℂ) ^ 2 = π := by
    rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have hS0 : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 Real.pi_pos)
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hμν1 : 0 < (μ + ν + 1).re := by simp; linarith
  have hGμν := Complex.Gamma_ne_zero_of_re_pos hμν1
  -- the antidiagonal sums
  have hdiag : ∀ n : ℕ, ∑ x ∈ antidiagonal n, besselC μ x.1 * u ^ x.1 * (besselC ν x.2 * u ^ x.2) *
      (1 / 2 * dlmfBeta (2 * μ + 1 + ((2 : ℕ) : ℂ) * x.1) (2 * ν + 1 + ((2 : ℕ) : ℂ) * x.2)) =
      Gamma (μ + 1 / 2) * Gamma (ν + 1 / 2) / (4 * (Real.sqrt π : ℂ) * Gamma (μ + ν + 1)) *
        (besselC (μ + ν + 1 / 2) n * u ^ n) := by
    intro n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hGD : Gamma (2 * (μ + ν + 1 / 2) + 2 * (n : ℂ) + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    have hfn : (n ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    set C : ℂ := u ^ n * (-1) ^ n * ((2 : ℂ) ^ μ) ^ 2 * ((2 : ℂ) ^ ν) ^ 2 * 4 ^ n *
      Gamma (μ + 1 / 2) * Gamma (ν + 1 / 2) /
        (2 * n ! * π * Gamma (2 * (μ + ν + 1 / 2) + 2 * (n : ℂ) + 1))
    have hterm : ∀ j ∈ range (n + 1),
        besselC μ j * u ^ j * (besselC ν (n - j) * u ^ (n - j)) *
          (1 / 2 * dlmfBeta (2 * μ + 1 + ((2 : ℕ) : ℂ) * j) (2 * ν + 1 + ((2 : ℕ) : ℂ) * ((n - j : ℕ) : ℂ))) =
        C * ((n.choose j : ℂ) * (riseProd (μ + 1 / 2) j * riseProd (ν + 1 / 2) (n - j))) := by
      intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hj)
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hk0 : (0 : ℝ) ≤ ((n - j : ℕ) : ℝ) := Nat.cast_nonneg _
      unfold besselC dlmfBeta
      have hG1 : Gamma (μ + j + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
      have hG2 : Gamma (ν + ((n - j : ℕ) : ℂ) + 1) ≠ 0 :=
        Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
      rw [show 2 * μ + 1 + ((2 : ℕ) : ℂ) * j = 2 * μ + 2 * (j : ℂ) + 1 by push_cast; ring,
        show 2 * ν + 1 + ((2 : ℕ) : ℂ) * ((n - j : ℕ) : ℂ) = 2 * ν + 2 * ((n - j : ℕ) : ℂ) + 1 by
          push_cast; ring,
        show 2 * μ + 2 * (j : ℂ) + 1 + (2 * ν + 2 * ((n - j : ℕ) : ℂ) + 1) =
          2 * (μ + ν + 1 / 2) + 2 * (n : ℂ) + 1 by push_cast [Nat.cast_sub hjn]; ring,
        Gamma_dup_shift' μ j, Gamma_dup_shift' ν (n - j),
        show μ + (j : ℂ) + 1 / 2 = μ + 1 / 2 + j by ring,
        show ν + ((n - j : ℕ) : ℂ) + 1 / 2 = ν + 1 / 2 + ((n - j : ℕ) : ℂ) by ring,
        Gamma_add_nat_eq_riseProd hμ', Gamma_add_nat_eq_riseProd hν']
      have hc : ((n.choose j : ℕ) : ℂ) * (j ! : ℂ) * ((n - j) ! : ℂ) = (n ! : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
      have hsign : (-1 : ℂ) ^ j * (-1) ^ (n - j) = (-1) ^ n := by
        rw [← pow_add, Nat.add_sub_cancel' hjn]
      have h4 : (4 : ℂ) ^ j * 4 ^ (n - j) = 4 ^ n := by rw [← pow_add, Nat.add_sub_cancel' hjn]
      have hupow : u ^ j * u ^ (n - j) = u ^ n := by rw [← pow_add, Nat.add_sub_cancel' hjn]
      have hfj : (j ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hfk : ((n - j) ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hch : ((n.choose j : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hjn).ne'
      simp only [C]
      rw [← hsign, ← h4, ← hupow, ← hc, ← hSq]
      field_simp
    rw [sum_congr rfl hterm, ← mul_sum, ← riseProd_add_vandermonde,
      show μ + 1 / 2 + (ν + 1 / 2) = μ + ν + 1 by ring]
    -- duplication for the denominator
    have hd := Gamma_dup_shift' (μ + ν + 1 / 2) n
    rw [show μ + ν + 1 / 2 + (n : ℂ) + 1 / 2 = μ + ν + 1 + n by ring,
      Gamma_add_nat_eq_riseProd hμν1] at hd
    have h2 : ((2 : ℂ) ^ (μ + ν + 1 / 2)) ^ 2 = ((2 : ℂ) ^ μ) ^ 2 * ((2 : ℂ) ^ ν) ^ 2 * 2 := by
      rw [cpow_add _ _ two_ne_zero, cpow_add _ _ two_ne_zero, mul_pow, mul_pow, cpow_half_sq]
    rw [h2] at hd
    have hr := riseProd_ne_zero hμν1 n
    have hG3 : Gamma (μ + ν + 1 / 2 + n + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    simp only [C]
    rw [hd]
    unfold besselC
    rw [← hSq]
    field_simp
    ring
  simp only [hdiag]
  -- the target
  have hz2 : (1 / 2 : ℂ) * z ≠ 0 := mul_ne_zero (by norm_num) hz
  have hsqrt : ∀ x : ℝ, 0 ≤ x → (x : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt x : ℝ) : ℂ) := fun x hx => by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hx, Real.sqrt_eq_rpow]
  have h8 : Real.sqrt (8 * π) = 4 * Real.sqrt (1 / 2) * Real.sqrt π := by
    rw [show 8 * π = 4 ^ 2 * (1 / 2) * π by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hzh : z ^ (1 / 2 : ℂ) ≠ 0 := by rw [cpow_def_of_ne_zero hz]; exact Complex.exp_ne_zero _
  have hh : (0 : ℝ) < Real.sqrt (1 / 2) := Real.sqrt_pos.2 (by norm_num)
  rw [tsum_mul_left, besselJ_eq_mul_besselE]
  unfold besselE
  rw [show (1 / 4 : ℂ) * z ^ 2 = u from rfl,
    show μ + ν + 1 / 2 = μ + (ν + 1 / 2) by ring, cpow_add _ _ hz2, cpow_add _ _ hz2,
    show (8 : ℂ) * π * z = ((8 * π : ℝ) : ℂ) * z by push_cast; ring,
    ofReal_pos_mul_cpow (by positivity), hsqrt _ (by positivity), h8,
    show (1 / 2 : ℂ) * z = ((1 / 2 : ℝ) : ℂ) * z by norm_num,
    ofReal_pos_mul_cpow (by norm_num : (0 : ℝ) < 1 / 2) z (1 / 2 : ℂ), hsqrt _ (by norm_num)]
  have : ((Real.sqrt (1 / 2) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  push_cast
  field_simp

end Azurite.DLMF
