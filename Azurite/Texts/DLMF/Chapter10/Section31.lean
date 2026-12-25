/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section30
public import Azurite.Texts.DLMF.Chapter10.Section8

@[expose] public section

/-!
# DLMF §10.31: Power series (modified Bessel functions)

* "For `I_ν(z)` see 10.25.2 and 10.27.1"; for `ν ∉ ℤ` the expansion of `K_ν` is 10.27.4 (§10.27).
* **10.31.1** (`dlmf_10_31_1`, `n ∈ ℕ`, `z ≠ 0`; negative `n` by 10.27.3) from 10.27.5 with
  `∂I_ν/∂ν = ln(½z) I_ν + (½z)^ν ∑ c_k′(ν)(−¼z²)^k` (`hasDerivAt_besselI_nu`) and the values of
  `c_k′(±n)` of §10.8.
* **10.31.2** (`dlmf_10_31_2`) is 10.31.1 at `n = 0` with `ψ(k+1) = H_k − γ`.
* **10.31.3** (`dlmf_10_31_3`, `z ≠ 0`): the Cauchy product, with the coefficient identity of 10.8.3.
-/

open Complex Filter Topology Set Finset
open scoped Real Nat

namespace Azurite.DLMF

theorem pseries_besselIC (ν u : ℂ) : pseries (besselIC ν) u = pseries (besselC ν) (-u) := by
  unfold pseries
  exact tsum_congr fun k => by rw [besselIC, neg_pow u]; ring

/-- `∂I_ν/∂ν = ln(½z) I_ν + (½z)^ν ∑ c_k′(ν)(−¼z²)^k`. -/
theorem hasDerivAt_besselI_nu (ν : ℂ) {z : ℂ} (hz : z ≠ 0) : HasDerivAt (fun μ => besselI μ z)
    (log (1 / 2 * z) * besselI ν z +
      (1 / 2 * z) ^ ν * pseries (besselCD ν) (-(1 / 4 * z ^ 2))) ν := by
  have e : (fun μ => besselI μ z) = fun μ =>
      (1 / 2 * z) ^ μ * pseries (besselC μ) (-(1 / 4 * z ^ 2)) :=
    funext fun μ => by rw [besselI_eq_pseries, pseries_besselIC]
  have h1 : HasDerivAt (fun μ : ℂ => (1 / 2 * z) ^ μ) ((1 / 2 * z) ^ ν * log (1 / 2 * z)) ν := by
    simpa using (hasDerivAt_id ν).const_cpow (c := 1 / 2 * z) (Or.inl (half_mul_ne_zero hz))
  rw [e, besselI_eq_pseries, pseries_besselIC]
  refine (h1.mul (hasDerivAt_besselE_nu ν _)).congr_deriv ?_
  ring

/-- The series of `c_k′(−n)`: the terms `k < n`, and the tail. -/
theorem pseries_besselCD_neg_nat (n : ℕ) (u : ℂ) : pseries (besselCD (-(n : ℂ))) u =
    (-1) ^ (n - 1) * ∑ k ∈ range n, ((n - k - 1) ! : ℂ) / k ! * u ^ k +
      u ^ n * ∑' j : ℕ, -(-1) ^ (n + j) * digamma (j + 1) / ((n + j) ! * j !) * u ^ j := by
  rw [pseries_split (besselCD_entire (-(n : ℂ))) n]
  congr 1
  · rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [besselCD_neg_nat_lt (mem_range.1 hk)]; ring
  · rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [add_comm j n, besselCD_neg_nat_add, pow_add]; ring

/-- The `ψ`-series in 10.8.1 and 10.31.1 in terms of `c_k′(n)` and the tail for `−n`. -/
theorem tsum_digamma_add (n : ℕ) (u : ℂ) :
    ∑' k : ℕ, (digamma (k + 1) + digamma ((n + k : ℕ) + 1)) * (-u) ^ k / (k ! * (n + k) !) =
      -pseries (besselCD n) u - (-1) ^ n *
        ∑' j : ℕ, -(-1) ^ (n + j) * digamma (j + 1) / ((n + j) ! * j !) * u ^ j := by
  have hpos : pseries (besselCD n) u =
      ∑' j : ℕ, -(-1) ^ j * digamma ((n + j : ℕ) + 1) / (j ! * (n + j) !) * u ^ j := by
    rw [pseries]; exact tsum_congr fun j => by rw [besselCD_nat]
  have sA : Summable fun j : ℕ =>
      -(-1) ^ j * digamma ((n + j : ℕ) + 1) / (j ! * (n + j) !) * u ^ j :=
    ((besselCD_entire n).summable u).congr fun j => by rw [besselCD_nat]
  have sB : Summable fun j : ℕ =>
      -(-1) ^ (n + j) * digamma (j + 1) / ((n + j) ! * j !) * u ^ j := by
    have := (summable_nat_add_iff n).2 ((besselCD_entire (-(n : ℂ))).summable u)
    by_cases hu : u = 0
    · refine (summable_of_ne_finset_zero (s := {0}) fun j hj => ?_)
      simp only [Finset.mem_singleton] at hj
      simp [hu, zero_pow hj]
    · refine (this.mul_left (u ^ n)⁻¹).congr fun j => ?_
      rw [add_comm j n, besselCD_neg_nat_add]
      have hun : u ^ n ≠ 0 := pow_ne_zero n hu
      rw [pow_add u n j]
      field_simp
  rw [hpos, ← tsum_mul_left, ← tsum_neg, ← sA.neg.tsum_sub (sB.mul_left _)]
  refine tsum_congr fun j => ?_
  rw [neg_pow, pow_add]
  have h1 : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-(digamma (j + 1) * (-1) ^ j * u ^ j / ((n + j) ! * j !))) * h1

/-- **DLMF 10.31.1**: for `n ∈ ℕ` and `z ≠ 0`,
`K_n(z) = ½(½z)^{−n} ∑_{k<n} ((n−k−1)!/k!)(−¼z²)^k + (−1)^{n+1} ln(½z) I_n(z)
  + (−1)^n ½(½z)^n ∑_k (ψ(k+1) + ψ(n+k+1)) (¼z²)^k/(k!(n+k)!)`. -/
theorem dlmf_10_31_1 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    besselK n z =
      1 / 2 * (1 / 2 * z) ^ (-(n : ℂ)) *
          ∑ k ∈ range n, ((n - k - 1) ! : ℂ) / k ! * (-(1 / 4 * z ^ 2)) ^ k +
        (-1) ^ (n + 1) * log (1 / 2 * z) * besselI n z +
      (-1) ^ n * (1 / 2) * (1 / 2 * z) ^ (n : ℂ) * ∑' k : ℕ,
        (digamma (k + 1) + digamma ((n + k : ℕ) + 1)) * (1 / 4 * z ^ 2) ^ k / (k ! * (n + k) !) := by
  have hw : 1 / 2 * z ≠ 0 := half_mul_ne_zero hz
  have hK := dlmf_10_27_5 (n : ℤ) hz
  have hI := dlmf_10_27_1 (n : ℤ) z
  have hT := tsum_digamma_add n (-(1 / 4 * z ^ 2))
  simp only [Int.cast_natCast] at hK hI
  rw [neg_neg] at hT
  have hsgn : (-1 : ℂ) ^ ((n : ℤ) - 1) = -(-1) ^ n := by
    rw [zpow_sub_one₀ (by norm_num), zpow_natCast]; norm_num
  rw [hK, (hasDerivAt_besselI_nu (n : ℂ) hz).deriv, (hasDerivAt_besselI_nu (-(n : ℂ)) hz).deriv, hI,
    pseries_besselCD_neg_nat, hT, hsgn]
  have hwn : (1 / 2 * z) ^ (-(n : ℂ)) * (-(1 / 4 * z ^ 2)) ^ n =
      (-1) ^ n * (1 / 2 * z) ^ (n : ℂ) := by
    rw [cpow_neg, cpow_natCast, show -(1 / 4 * z ^ 2) = (-1) * (1 / 2 * z) ^ 2 by ring,
      mul_pow (-1 : ℂ), ← pow_mul, two_mul, pow_add]
    have hwn0 := pow_ne_zero n hw
    generalize (1 / 2 * z) ^ n = p at hwn0 ⊢
    field_simp
  generalize -(1 / 4 * z ^ 2) = v at hwn ⊢
  generalize 1 / 2 * z = w at hwn ⊢
  generalize ∑' j : ℕ, -(-1) ^ (n + j) * digamma (j + 1) / ((n + j) ! * j !) * v ^ j = B
  generalize pseries (besselCD (n : ℂ)) v = A
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
    linear_combination (-(-1 : ℂ) ^ 0 / 2 * B) * hwn
  · have hpar : ((-1 : ℂ) ^ n) * (-1) ^ (n - 1) = -1 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [show m + 1 - 1 = m by omega, pow_succ, mul_comm, ← mul_assoc, ← mul_pow]; norm_num
    linear_combination (-(-1 : ℂ) ^ n / 2 * B) * hwn -
      (w ^ (-(n : ℂ)) * (∑ k ∈ range n, ((n - k - 1) ! : ℂ) / k ! * v ^ k) / 2) * hpar

/-! ### 10.31.2 -/

theorem besselIC_zero (k : ℕ) : besselIC 0 k = 1 / (k ! : ℂ) ^ 2 := by
  rw [besselIC_eq, zero_add, Complex.Gamma_nat_eq_factorial, sq]

theorem besselI_zero_series (z : ℂ) :
    besselI 0 z = ∑' k : ℕ, (1 / 4 * z ^ 2) ^ k / (k ! : ℂ) ^ 2 := by
  rw [besselI_eq_pseries, cpow_zero, one_mul, pseries]
  exact tsum_congr fun k => by rw [besselIC_zero]; ring

/-- **DLMF 10.31.2**: `K₀(z) = −(ln(½z) + γ) I₀(z) + ∑_{k≥1} H_k (¼z²)^k/(k!)²`
(`H_k = 1 + ½ + ⋯ + 1/k`; the `k = 0` term vanishes), `z ≠ 0`. -/
theorem dlmf_10_31_2 {z : ℂ} (hz : z ≠ 0) :
    besselK 0 z = -(log (1 / 2 * z) + Real.eulerMascheroniConstant) * besselI 0 z +
      ∑' k : ℕ, (harmonic k : ℂ) * (1 / 4 * z ^ 2) ^ k / (k ! : ℂ) ^ 2 := by
  have h := dlmf_10_31_1 0 hz
  simp only [Nat.cast_zero, Finset.range_zero, Finset.sum_empty, mul_zero, cpow_zero,
    zero_add] at h
  set u : ℂ := 1 / 4 * z ^ 2 with hu
  have hψ : ∀ k : ℕ, digamma ((k : ℂ) + 1) = (harmonic k : ℂ) - Real.eulerMascheroniConstant :=
    fun k => digamma_nat_add_one k
  have sJ : Summable fun k : ℕ => u ^ k / (k ! : ℂ) ^ 2 :=
    ((besselIC_entire 0).summable u).congr fun k => by rw [besselIC_zero]; ring
  have sP : Summable fun k : ℕ => digamma ((k : ℂ) + 1) * u ^ k / (k ! : ℂ) ^ 2 := by
    refine (((besselCD_entire 0).summable (-u)).mul_left (-1)).congr fun k => ?_
    have := besselCD_nat 0 k
    simp only [Nat.cast_zero, zero_add] at this
    have h1 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
    rw [this, neg_pow u]
    linear_combination (digamma ((k : ℂ) + 1) * u ^ k / (k ! : ℂ) ^ 2) * h1
  have sH : Summable fun k : ℕ => (harmonic k : ℂ) * u ^ k / (k ! : ℂ) ^ 2 :=
    (sP.add (sJ.mul_left (Real.eulerMascheroniConstant : ℂ))).congr fun k => by
      simp only [hψ]; ring
  have e : ∑' k : ℕ, (digamma ((k : ℂ) + 1) + digamma ((k : ℂ) + 1)) * u ^ k / (k ! * (k ! : ℂ)) =
      2 * ∑' k : ℕ, (harmonic k : ℂ) * u ^ k / (k ! : ℂ) ^ 2 -
        2 * Real.eulerMascheroniConstant * ∑' k : ℕ, u ^ k / (k ! : ℂ) ^ 2 := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (sH.mul_left _).tsum_sub (sJ.mul_left _)]
    exact tsum_congr fun k => by simp only [hψ]; ring
  rw [h, e, besselI_zero_series]
  ring

/-! ### 10.31.3 -/

/-- **DLMF 10.31.3**: `I_ν(z) I_μ(z) = (½z)^{ν+μ} ∑_k (ν+μ+k+1)_k (¼z²)^k/(k! Γ(ν+k+1) Γ(μ+k+1))`,
`z ≠ 0`. -/
theorem dlmf_10_31_3 (ν μ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    besselI ν z * besselI μ z = (1 / 2 * z) ^ (ν + μ) * ∑' k : ℕ,
      (ascPochhammer ℂ k).eval (ν + μ + k + 1) * (1 / 4 * z ^ 2) ^ k /
        (k ! * Gamma (ν + k + 1) * Gamma (μ + k + 1)) := by
  set u : ℂ := 1 / 4 * z ^ 2
  have hn : ∀ {a : ℕ → ℂ}, IsEntireCoeff a → Summable fun k => ‖a k * u ^ k‖ := fun ha => by
    simpa [norm_mul, norm_pow] using ha ‖u‖ (norm_nonneg u)
  have hprod : pseries (besselIC ν) u * pseries (besselIC μ) u = ∑' k : ℕ,
      (ascPochhammer ℂ k).eval (ν + μ + k + 1) * u ^ k /
        (k ! * Gamma (ν + k + 1) * Gamma (μ + k + 1)) := by
    rw [pseries, pseries, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (hn (besselIC_entire ν)) (hn (besselIC_entire μ))]
    refine tsum_congr fun k => ?_
    have e : ∑ kl ∈ antidiagonal k, besselIC ν kl.1 * u ^ kl.1 * (besselIC μ kl.2 * u ^ kl.2) =
        (∑ kl ∈ antidiagonal k, besselC ν kl.1 * besselC μ kl.2) * ((-1) ^ k * u ^ k) := by
      rw [sum_mul]
      refine sum_congr rfl fun kl hkl => ?_
      rw [mem_antidiagonal] at hkl
      rw [← hkl, pow_add, pow_add, besselIC, besselIC]; ring
    have h1 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
    rw [e, besselC_conv]
    linear_combination ((ascPochhammer ℂ k).eval (ν + μ + k + 1) * u ^ k /
        (k ! * Gamma (ν + k + 1) * Gamma (μ + k + 1))) * h1
  rw [besselI_eq_pseries, besselI_eq_pseries μ, cpow_add _ _ (half_mul_ne_zero hz), ← hprod]
  ring

end Azurite.DLMF
