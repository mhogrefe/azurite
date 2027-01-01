/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Double
public import Azurite.Texts.DLMF.Chapter10.Section22Frac
public import Azurite.Texts.DLMF.Chapter10.Section25Def

@[expose] public section

/-!
# DLMF §10.22(ii): 10.22.25

`J_μ(z sin θ) tan^{μ+1}θ · I_ν(z cos θ)` is a product of power series in `sin²θ` and `cos²θ`
(`hasSum_integral_sin_cos_series`); along each antidiagonal the Beta factors leave
`∑_k C(n,k)(−1)^k (b)_k/(ν + 1)_k` with `b = ½ν − ½μ`, which Chu–Vandermonde (`chu_vandermonde`)
sums to `(½ν + ½μ + 1)_n/(ν + 1)_n`.
-/

open Complex Filter Topology Set MeasureTheory Finset
open scoped Real Nat Interval

namespace Azurite.DLMF

/-- `∑_k C(n,k)(−1)^k (b)_k/(c)_k = (c − b)_n/(c)_n` (`ℜc > 0`). -/
theorem chu_vandermonde_div (b : ℂ) {c : ℂ} (hc : 0 < c.re) (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℂ) * ((-1) ^ k * riseProd b k / riseProd c k) =
      riseProd (c - b) n / riseProd c n := by
  have hcn := riseProd_ne_zero hc
  rw [eq_div_iff (hcn n), sum_mul, ← chu_vandermonde b c n]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
  have := riseProd_add c k (n - k)
  rw [Nat.add_sub_cancel' hkn] at this
  rw [this]
  have := hcn k
  field_simp

theorem ofReal_tan_cpow {θ : ℝ} (hs : 0 < Real.sin θ) (hc : 0 < Real.cos θ) (w : ℂ) :
    (Real.tan θ : ℂ) ^ w = (Real.sin θ : ℂ) ^ w / (Real.cos θ : ℂ) ^ w := by
  rw [Real.tan_eq_sin_div_cos, ofReal_div, div_eq_mul_inv, ofReal_pos_mul_cpow hs, inv_cpow,
    div_eq_mul_inv]
  rw [Complex.arg_ofReal_of_nonneg hc.le]; exact Real.pi_ne_zero.symm

/-- **DLMF 10.22.25**: for `ℜν > ℜμ > −1`,
`∫_0^{π/2} J_μ(z sin θ) I_ν(z cos θ) tan^{μ+1}θ dθ = Γ(½ν − ½μ)(½z)^μ/(2Γ(½ν + ½μ + 1)) J_ν(z)`. -/
theorem dlmf_10_22_25 {μ ν : ℂ} (hμ : -1 < μ.re) (hνμ : μ.re < ν.re) (z : ℂ) :
    ∫ θ in (0 : ℝ)..(π / 2), besselJ μ (z * Real.sin θ) * besselI ν (z * Real.cos θ) *
      (Real.tan θ : ℂ) ^ (μ + 1) =
      Gamma (ν / 2 - μ / 2) * (1 / 2 * z) ^ μ / (2 * Gamma (ν / 2 + μ / 2 + 1)) * besselJ ν z := by
  have hπ := Real.pi_pos
  set u : ℂ := 1 / 4 * z ^ 2
  set b : ℂ := ν / 2 - μ / 2
  set β₁ : ℂ := ν / 2 + μ / 2 + 1
  have hb : 0 < b.re := by simp only [b]; simp; linarith
  have hβ : 0 < β₁.re := by simp only [β₁]; simp; linarith
  have hν1 : 0 < (ν + 1).re := by simp; linarith
  have hS := hasSum_integral_sin_cos_series (besselC_entire μ) (besselIC_entire ν) 1
    (a := μ + 1) (b := b) (by simp; linarith) hb u u
  have hint : ∫ θ in (0 : ℝ)..(π / 2), besselJ μ (z * Real.sin θ) * besselI ν (z * Real.cos θ) *
      (Real.tan θ : ℂ) ^ (μ + 1) =
      (1 / 2 * z) ^ μ * (1 / 2 * z) ^ ν * ∫ θ in (0 : ℝ)..(π / 2),
        pseries (besselC μ) (u * (Real.sin θ : ℂ) ^ (2 * 1)) * (Real.sin θ : ℂ) ^ (2 * (μ + 1) - 1) *
          (pseries (besselIC ν) (u * (Real.cos θ : ℂ) ^ (2 * 1)) *
            (Real.cos θ : ℂ) ^ (2 * b - 1)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [volume.ae_ne (π / 2)] with θ hne hθ
    rw [uIoc_of_le (by linarith)] at hθ
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2])
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], lt_of_le_of_ne hθ.2 hne⟩
    have hs0 : (Real.sin θ : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
    have hc0 : (Real.cos θ : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
    have e1 : (Real.sin θ : ℂ) ^ (2 * (μ + 1) - 1) = (Real.sin θ : ℂ) ^ μ * (Real.sin θ : ℂ) ^ (μ + 1) := by
      rw [← cpow_add _ _ hs0]; ring_nf
    have e2 : (Real.cos θ : ℂ) ^ (2 * b - 1) = (Real.cos θ : ℂ) ^ ν / (Real.cos θ : ℂ) ^ (μ + 1) := by
      rw [← cpow_sub _ _ hc0]; congr 1; simp only [b]; ring
    rw [besselJ_eq_mul_besselE, besselI_eq_pseries,
      show 1 / 2 * (z * (Real.sin θ : ℂ)) = (Real.sin θ : ℂ) * (1 / 2 * z) by ring,
      show 1 / 2 * (z * (Real.cos θ : ℂ)) = (Real.cos θ : ℂ) * (1 / 2 * z) by ring,
      ofReal_pos_mul_cpow hs, ofReal_pos_mul_cpow hc, ofReal_tan_cpow hs hc, e1, e2]
    unfold besselE pseries
    rw [show 1 / 4 * (z * (Real.sin θ : ℂ)) ^ 2 = u * (Real.sin θ : ℂ) ^ (2 * 1) by simp only [u]; ring,
      show 1 / 4 * (z * (Real.cos θ : ℂ)) ^ 2 = u * (Real.cos θ : ℂ) ^ (2 * 1) by simp only [u]; ring]
    have : (Real.cos θ : ℂ) ^ (μ + 1) ≠ 0 := by
      rw [cpow_def_of_ne_zero hc0]; exact Complex.exp_ne_zero _
    field_simp
  rw [hint, ← hS.tsum_eq, hS.summable.tsum_prod' fun j => hS.summable.prod_factor j,
    tsum_tsum_eq_tsum_antidiagonal hS.summable]
  -- the antidiagonal sums
  have hdiag : ∀ n : ℕ, ∑ x ∈ antidiagonal n, besselC μ x.1 * u ^ x.1 * (besselIC ν x.2 * u ^ x.2) *
      (1 / 2 * dlmfBeta (μ + 1 + ((1 : ℕ) : ℂ) * x.1) (b + ((1 : ℕ) : ℂ) * x.2)) =
      Gamma b / (2 * Gamma β₁) * (besselC ν n * u ^ n) := by
    intro n
    rw [← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hGb := Complex.Gamma_ne_zero_of_re_pos hb
    have hGβ := Complex.Gamma_ne_zero_of_re_pos hβ
    have hGν := Complex.Gamma_ne_zero_of_re_pos hν1
    have hfn : (n ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    set C : ℂ := u ^ n * (-1) ^ n * Gamma b / (2 * n ! * Gamma (ν + 1) * Gamma (β₁ + n))
    have hterm : ∀ k ∈ range (n + 1),
        (fun x : ℕ × ℕ => besselC μ x.1 * u ^ x.1 * (besselIC ν x.2 * u ^ x.2) *
          (1 / 2 * dlmfBeta (μ + 1 + ((1 : ℕ) : ℂ) * x.1) (b + ((1 : ℕ) : ℂ) * x.2))) (k, n - k).swap =
        C * ((n.choose k : ℂ) * ((-1) ^ k * riseProd b k / riseProd (ν + 1) k)) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hnk0 : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_nonneg _
      simp only [Prod.swap_prod_mk, Nat.cast_one, one_mul]
      unfold besselC dlmfBeta
      rw [besselIC_eq]
      have hG1 : Gamma (μ + ((n - k : ℕ) : ℂ) + 1) ≠ 0 :=
        Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
      rw [show μ + 1 + ((n - k : ℕ) : ℂ) = μ + ((n - k : ℕ) : ℂ) + 1 by ring,
        show μ + ((n - k : ℕ) : ℂ) + 1 + (b + k) = β₁ + n by
          simp only [b, β₁]; push_cast [Nat.cast_sub hkn]; ring,
        Gamma_add_nat_eq_riseProd hb, show ν + (k : ℂ) + 1 = ν + 1 + k by ring,
        Gamma_add_nat_eq_riseProd hν1]
      have hc : ((n.choose k : ℕ) : ℂ) * (k ! : ℂ) * ((n - k) ! : ℂ) = (n ! : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
      have hsign : (-1 : ℂ) ^ (n - k) = (-1) ^ n * (-1) ^ k := by
        have : (-1 : ℂ) ^ n = (-1) ^ (n - k) * (-1) ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn]
        rw [this, mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
      have hupow : u ^ (n - k) * u ^ k = u ^ n := by rw [← pow_add, Nat.sub_add_cancel hkn]
      have hfk : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hfm : ((n - k) ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      have hch : ((n.choose k : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
      have hrb := riseProd_ne_zero hb k
      have hrν := riseProd_ne_zero hν1 k
      have hGβn : Gamma (β₁ + n) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
      simp only [C]
      rw [hsign, ← hupow, ← hc]
      field_simp
    rw [sum_congr rfl hterm, ← mul_sum, chu_vandermonde_div b hν1 n]
    have h1 : ν + 1 - b = β₁ := by simp only [b, β₁]; ring
    rw [h1]
    have e1 := Gamma_add_nat_eq_riseProd hβ n
    have e2 := Gamma_add_nat_eq_riseProd hν1 n
    rw [show ν + 1 + (n : ℂ) = ν + n + 1 by ring] at e2
    have hrβ := riseProd_ne_zero hβ n
    have hrν := riseProd_ne_zero hν1 n
    simp only [C]
    unfold besselC
    rw [e1, e2]
    field_simp
  simp only [hdiag]
  rw [tsum_mul_left, besselJ_eq_mul_besselE]
  unfold besselE
  rw [show (1 / 4 : ℂ) * z ^ 2 = u from rfl]
  field_simp

end Azurite.DLMF
