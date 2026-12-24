/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section7
public import Azurite.Texts.DLMF.Chapter5.Section2
public import Azurite.Texts.DLMF.Chapter1.Section2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

@[expose] public section

/-!
# DLMF §10.8: Power series

* "For `J_ν(z)` see 10.2.2 and 10.4.1"; for `ν ∉ ℤ` the expansions of `Y_ν`, `H^{(1,2)}_ν` are
  10.2.3, 10.4.7, 10.4.8 (§10.2, §10.4).
* **10.8.1** (`dlmf_10_8_1`, `n ∈ ℕ`, `z ≠ 0`) from 10.2.4 with `∂J_ν/∂ν = ln(½z) J_ν +
  (½z)^ν ∑ c_k′(ν)(¼z²)^k`: `c_k′(n) = −(−1)^k ψ(n+k+1)/(k!(n+k)!)`, and at `ν = −n` the terms
  `k < n` come from the zeros of `1/Γ` (`(1/Γ)′(−m) = (−1)^m m!`, §10.7), the terms `k = n + j`
  from `(1/Γ)′ = −ψ/Γ` (`besselCD_eq_digamma`).
* **10.8.2** (`dlmf_10_8_2`) from 10.8.1 at `n = 0` with `ψ(k+1) = H_k − γ`.
* **10.8.3** (`dlmf_10_8_3`, `z ≠ 0`): the Cauchy product of the two series; the coefficient
  identity is the Vandermonde convolution for falling factorials (`descPochhammer_smeval_add`).
-/

open Complex Filter Topology Set Finset
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The coefficients `c_k′` -/

/-- `(1/Γ)′(s) = −ψ(s)/Γ(s)` off the poles. -/
theorem hasDerivAt_inv_Gamma {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) :
    HasDerivAt (fun s => (Gamma s)⁻¹) (-digamma s / Gamma s) s := by
  have hd := (differentiableAt_Gamma s hs).hasDerivAt
  have hΓ : Gamma s ≠ 0 := Complex.Gamma_ne_zero hs
  refine (hd.inv hΓ).congr_deriv ?_
  rw [digamma_def, logDeriv_apply]
  field_simp

/-- `c_k′(ν) = −(−1)^k ψ(ν+k+1)/(k! Γ(ν+k+1))` when `ν + k + 1` is not a pole of `Γ`. -/
theorem besselCD_eq_digamma {ν : ℂ} {k : ℕ} (hs : ∀ m : ℕ, ν + k + 1 ≠ -m) :
    besselCD ν k = -(-1) ^ k * digamma (ν + k + 1) / (k ! * Gamma (ν + k + 1)) := by
  have h0 := hasDerivAt_inv_Gamma hs
  rw [show ν + k + 1 = ν + ((k : ℂ) + 1) by ring] at h0
  have h := h0.comp_add_const ν ((k : ℂ) + 1)
  have e : (fun μ => besselC μ k) = fun μ => (-1) ^ k / (k ! : ℂ) * (Gamma (μ + (k + 1)))⁻¹ :=
    funext fun μ => by rw [besselC, add_assoc]; ring
  have h2 := h.const_mul ((-1) ^ k / (k ! : ℂ))
  rw [besselCD, e, add_assoc]
  rw [h2.deriv]
  rw [show ν + ((k : ℂ) + 1) = ν + k + 1 by ring]
  have hk : ((k ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp

/-- `c_k′(n) = −(−1)^k ψ(n+k+1)/(k!(n+k)!)`. -/
theorem besselCD_nat (n k : ℕ) :
    besselCD n k = -(-1) ^ k * digamma ((n + k : ℕ) + 1) / (k ! * (n + k) !) := by
  rw [besselCD_eq_digamma (fun m h => by
    have := congrArg Complex.re h; simp at this; linarith)]
  rw [show (n : ℂ) + k + 1 = ((n + k : ℕ) : ℂ) + 1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial]

/-- `c_{n+j}′(−n) = −(−1)^{n+j} ψ(j+1)/((n+j)! j!)`. -/
theorem besselCD_neg_nat_add (n j : ℕ) :
    besselCD (-(n : ℂ)) (n + j) = -(-1) ^ (n + j) * digamma (j + 1) / ((n + j) ! * j !) := by
  rw [besselCD_eq_digamma (fun m h => by
    have := congrArg Complex.re h; push_cast at this; simp at this; linarith)]
  rw [show -(n : ℂ) + ((n + j : ℕ) : ℂ) + 1 = (j : ℂ) + 1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial]

/-- `c_k′(−n) = (−1)^{n−1} (n−k−1)!/k!` for `k < n`. -/
theorem besselCD_neg_nat_lt {n k : ℕ} (hk : k < n) :
    besselCD (-(n : ℂ)) k = (-1) ^ (n - 1) * (n - k - 1) ! / k ! := by
  set m := n - k - 1
  have hm : n = k + m + 1 := by omega
  have h0 := hasDerivAt_inv_Gamma_neg_nat m
  rw [show -(m : ℂ) = -(n : ℂ) + ((k : ℂ) + 1) by rw [hm]; push_cast; ring] at h0
  have h1 := (h0.comp_add_const (-(n : ℂ)) ((k : ℂ) + 1)).const_mul ((-1) ^ k / (k ! : ℂ))
  have e : (fun μ => besselC μ k) = fun μ => (-1) ^ k / (k ! : ℂ) * (Gamma (μ + (k + 1)))⁻¹ :=
    funext fun μ => by rw [besselC, add_assoc]; ring
  rw [besselCD, e]
  have h2 := h1.deriv
  rw [h2, hm, show k + m + 1 - 1 = k + m by omega, pow_add]
  have hk' : ((k ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp

/-! ### 10.8.1 -/

theorem pseries_split {a : ℕ → ℂ} (ha : IsEntireCoeff a) (n : ℕ) (u : ℂ) :
    pseries a u = ∑ k ∈ range n, a k * u ^ k + ∑' j : ℕ, a (j + n) * u ^ (j + n) :=
  (((summable_nat_add_iff n).2 (ha.summable u)).sum_add_tsum_nat_add').symm

/-- **DLMF 10.8.1**: for `n ∈ ℕ` and `z ≠ 0`,
`Y_n(z) = −((½z)^{−n}/π) ∑_{k<n} ((n−k−1)!/k!)(¼z²)^k + (2/π) ln(½z) J_n(z)
  − ((½z)^n/π) ∑_k (ψ(k+1) + ψ(n+k+1)) (−¼z²)^k/(k!(n+k)!)`. -/
theorem dlmf_10_8_1 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    besselY n z =
      -((1 / 2 * z) ^ (-(n : ℂ)) / π) *
          ∑ k ∈ range n, ((n - k - 1) ! : ℂ) / k ! * (1 / 4 * z ^ 2) ^ k +
        2 / π * log (1 / 2 * z) * besselJ n z -
      (1 / 2 * z) ^ (n : ℂ) / π * ∑' k : ℕ, (digamma (k + 1) + digamma ((n + k : ℕ) + 1)) *
          (-(1 / 4 * z ^ 2)) ^ k / (k ! * (n + k) !) := by
  set u : ℂ := 1 / 4 * z ^ 2
  set w : ℂ := 1 / 2 * z
  have hw : w ≠ 0 := half_mul_ne_zero hz
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hY := dlmf_10_2_4 (n : ℤ) z
  simp only [Int.cast_natCast] at hY
  have hJ := besselJ_neg_int (n : ℤ) z
  simp only [Int.cast_natCast, zpow_natCast] at hJ
  simp only [zpow_natCast] at hY
  rw [hY, besselJD_eq _ hz, besselJD_eq _ hz, hJ]
  simp only [qser]
  -- split the series at `ν = −n`
  have hS := (besselCD_entire (-(n : ℂ))).summable u
  rw [pseries_split (besselCD_entire (-(n : ℂ))) n]
  -- the finite part
  have hfin : ∑ k ∈ range n, besselCD (-(n : ℂ)) k * u ^ k =
      (-1) ^ (n - 1) * ∑ k ∈ range n, ((n - k - 1) ! : ℂ) / k ! * u ^ k := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [besselCD_neg_nat_lt (mem_range.1 hk)]; ring
  -- the tail
  have htail : ∑' j : ℕ, besselCD (-(n : ℂ)) (j + n) * u ^ (j + n) =
      u ^ n * ∑' j : ℕ, -(-1) ^ (n + j) * digamma (j + 1) / ((n + j) ! * j !) * u ^ j := by
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [add_comm j n, besselCD_neg_nat_add, pow_add]; ring
  have hpos : pseries (besselCD n) u =
      ∑' j : ℕ, -(-1) ^ j * digamma ((n + j : ℕ) + 1) / (j ! * (n + j) !) * u ^ j := by
    rw [pseries]; exact tsum_congr fun j => by rw [besselCD_nat]
  rw [hfin, htail, hpos]
  -- summability of the two tails
  have sA : Summable fun j : ℕ =>
      -(-1) ^ j * digamma ((n + j : ℕ) + 1) / (j ! * (n + j) !) * u ^ j :=
    ((besselCD_entire n).summable u).congr fun j => by rw [besselCD_nat]
  have sB : Summable fun j : ℕ =>
      -(-1) ^ (n + j) * digamma (j + 1) / ((n + j) ! * j !) * u ^ j := by
    have := (summable_nat_add_iff n).2 hS
    by_cases hu : u = 0
    · refine (summable_of_ne_finset_zero (s := {0}) fun j hj => ?_)
      simp only [Finset.mem_singleton] at hj
      simp [hu, zero_pow hj]
    · refine (this.mul_left (u ^ n)⁻¹).congr fun j => ?_
      rw [add_comm j n, besselCD_neg_nat_add]
      have hun : u ^ n ≠ 0 := pow_ne_zero n hu
      rw [pow_add u n j]
      field_simp
  have hsum : ∑' k : ℕ, (digamma (k + 1) + digamma ((n + k : ℕ) + 1)) * (-u) ^ k /
      (k ! * (n + k) !) = -(∑' j : ℕ, -(-1) ^ j * digamma ((n + j : ℕ) + 1) / (j ! * (n + j) !) *
        u ^ j) - (-1) ^ n *
          ∑' j : ℕ, -(-1) ^ (n + j) * digamma (j + 1) / ((n + j) ! * j !) * u ^ j := by
    rw [← tsum_mul_left, ← tsum_neg, ← sA.neg.tsum_sub (sB.mul_left _)]
    refine tsum_congr fun j => ?_
    rw [neg_pow, pow_add]
    have h1 : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-(digamma (j + 1) * (-1) ^ j * u ^ j / ((n + j) ! * j !))) * h1
  rw [hsum]
  have hwn : w ^ (-(n : ℂ)) * u ^ n = w ^ (n : ℂ) := by
    rw [cpow_neg, cpow_natCast, show u = w ^ 2 by simp only [u, w]; ring, ← pow_mul]
    field_simp
    ring
  have h1 : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  generalize ∑' j : ℕ, -(-1) ^ j * digamma ((n + j : ℕ) + 1) / (j ! * (n + j) !) * u ^ j = A
  generalize ∑' j : ℕ, -(-1) ^ (n + j) * digamma (j + 1) / ((n + j) ! * j !) * u ^ j = B
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
    linear_combination (log w * besselJ 0 z / π) * h1 + ((-1 : ℂ) ^ 0 * B / π) * hwn
  · have hpar : ((-1 : ℂ) ^ n) * (-1) ^ (n - 1) = -1 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [show m + 1 - 1 = m by omega, pow_succ, mul_comm, ← mul_assoc, ← mul_pow]; norm_num
    linear_combination (log w * besselJ n z / π) * h1 +
      (w ^ (-(n : ℂ)) * (∑ k ∈ range n, ((n - k - 1) ! : ℂ) / k ! * u ^ k) / π) * hpar +
      ((-1 : ℂ) ^ n * B / π) * hwn


/-! ### 10.8.2 -/

theorem besselJ_zero_series (z : ℂ) :
    besselJ 0 z = ∑' k : ℕ, (-(1 / 4 * z ^ 2)) ^ k / (k ! : ℂ) ^ 2 := by
  rw [besselJ, cpow_zero, one_mul]
  refine tsum_congr fun k => ?_
  rw [zero_add, show (k : ℂ) + 1 = ((k : ℕ) : ℂ) + 1 from rfl, Complex.Gamma_nat_eq_factorial,
    neg_pow (1 / 4 * z ^ 2)]
  ring

/-- **DLMF 10.8.2**: `Y₀(z) = (2/π)(ln(½z) + γ) J₀(z) + (2/π) ∑_{k≥1} (−1)^{k+1} H_k (¼z²)^k/(k!)²`
(`H_k = 1 + ½ + ⋯ + 1/k`; the `k = 0` term vanishes), `z ≠ 0`. -/
theorem dlmf_10_8_2 {z : ℂ} (hz : z ≠ 0) :
    besselY 0 z = 2 / π * (log (1 / 2 * z) + Real.eulerMascheroniConstant) * besselJ 0 z +
      2 / π * ∑' k : ℕ,
        (-1) ^ (k + 1) * (harmonic k : ℂ) * (1 / 4 * z ^ 2) ^ k / (k ! : ℂ) ^ 2 := by
  have h := dlmf_10_8_1 0 hz
  simp only [Nat.cast_zero, Finset.range_zero, Finset.sum_empty, mul_zero, neg_zero, cpow_zero,
    zero_add] at h
  set u : ℂ := 1 / 4 * z ^ 2
  have hψ : ∀ k : ℕ, digamma ((k : ℂ) + 1) = (harmonic k : ℂ) - Real.eulerMascheroniConstant :=
    fun k => digamma_nat_add_one k
  have sJ : Summable fun k : ℕ => (-u) ^ k / (k ! : ℂ) ^ 2 := by
    refine ((besselC_entire 0).summable u).congr fun k => ?_
    rw [besselC, zero_add, show (k : ℂ) + 1 = ((k : ℕ) : ℂ) + 1 from rfl,
      Complex.Gamma_nat_eq_factorial, neg_pow u]; ring
  have sP : Summable fun k : ℕ => (digamma ((k : ℂ) + 1) + digamma ((k : ℂ) + 1)) * (-u) ^ k /
      (k ! * (k ! : ℂ)) := by
    refine (((besselCD_entire 0).summable u).mul_left (-2)).congr fun k => ?_
    have := besselCD_nat 0 k
    simp only [Nat.cast_zero, zero_add] at this
    rw [this, neg_pow u]; ring
  have sH : Summable fun k : ℕ => (-1) ^ (k + 1) * (harmonic k : ℂ) * u ^ k / (k ! : ℂ) ^ 2 := by
    refine ((sP.mul_left (-1 / 2)).sub (sJ.mul_left (Real.eulerMascheroniConstant : ℂ))).congr
      fun k => ?_
    simp only [hψ]; rw [neg_pow u]; ring
  have e : ∑' k : ℕ, (digamma ((k : ℂ) + 1) + digamma ((k : ℂ) + 1)) * (-u) ^ k /
      (k ! * (k ! : ℂ)) =
      -2 * ∑' k : ℕ, (-1) ^ (k + 1) * (harmonic k : ℂ) * u ^ k / (k ! : ℂ) ^ 2 -
        2 * Real.eulerMascheroniConstant * ∑' k : ℕ, (-u) ^ k / (k ! : ℂ) ^ 2 := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (sH.mul_left _).tsum_sub (sJ.mul_left _)]
    refine tsum_congr fun k => ?_
    simp only [hψ]; rw [neg_pow u]; ring
  rw [h, e, besselJ_zero_series]
  ring

/-! ### 10.8.3 -/

/-- `∏_{l<j} (a + j − 1 − l) = ∏_{l<j} (a + l)`. -/
theorem prod_desc_eq_asc (a : ℂ) (j : ℕ) :
    ∏ l ∈ range j, (a + j - 1 - l) = ∏ l ∈ range j, (a + l) := by
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
    rw [prod_range_succ', prod_range_succ, ← ih]
    push_cast
    congr 1
    · exact prod_congr rfl fun l _ => by ring
    · ring

/-- The coefficient identity behind 10.8.3. -/
theorem besselC_conv (ν μ : ℂ) (k : ℕ) :
    ∑ ij ∈ antidiagonal k, besselC ν ij.1 * besselC μ ij.2 =
      (-1) ^ k * (ascPochhammer ℂ k).eval (ν + μ + k + 1) /
        (k ! * Gamma (ν + k + 1) * Gamma (μ + k + 1)) := by
  have hk : ((k ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  -- each term
  have hterm : ∀ ij ∈ antidiagonal k, besselC ν ij.1 * besselC μ ij.2 =
      (-1) ^ k / k ! * ((k.choose ij.1 : ℂ) * ((descPochhammer ℤ ij.1).smeval (μ + k) *
        (descPochhammer ℤ ij.2).smeval (ν + k))) * (Gamma (ν + k + 1))⁻¹ *
        (Gamma (μ + k + 1))⁻¹ := by
    rintro ⟨i, j⟩ hij
    rw [mem_antidiagonal] at hij
    simp only
    subst hij
    have hc : ((i + j).choose i : ℂ) * i ! * j ! = (i + j) ! := by
      have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
      rw [Nat.add_sub_cancel_left] at this
      exact_mod_cast this
    have hν := inv_Gamma_eq_prod (ν + i + 1) j
    have hμ := inv_Gamma_eq_prod (μ + j + 1) i
    rw [show ν + i + 1 + j = ν + ((i + j : ℕ) : ℂ) + 1 by push_cast; ring] at hν
    rw [show μ + j + 1 + i = μ + ((i + j : ℕ) : ℂ) + 1 by push_cast; ring] at hμ
    have dν : (descPochhammer ℤ j).smeval (ν + ((i + j : ℕ) : ℂ)) =
        ∏ l ∈ range j, (ν + i + 1 + l) := by
      rw [descPochhammer_smeval_eq_prod, ← prod_desc_eq_asc]
      exact prod_congr rfl fun l _ => by push_cast; ring
    have dμ : (descPochhammer ℤ i).smeval (μ + ((i + j : ℕ) : ℂ)) =
        ∏ l ∈ range i, (μ + j + 1 + l) := by
      rw [descPochhammer_smeval_eq_prod, ← prod_desc_eq_asc]
      exact prod_congr rfl fun l _ => by push_cast; ring
    rw [dν, dμ, besselC, besselC, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv, hν, hμ,
      pow_add]
    have hi : ((i ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
    have hj : ((j ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    have hcn : ((i + j).choose i : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.le_add_right i j)).ne'
    rw [← hc]
    field_simp
  rw [sum_congr rfl hterm, ← sum_mul, ← sum_mul, ← mul_sum]
  have hv := Ring.descPochhammer_smeval_add (r := μ + (k : ℂ)) (s := ν + k) k (Commute.all _ _)
  rw [← hv, descPochhammer_smeval_eq_prod, dlmf_5_2_4, ← prod_desc_eq_asc]
  rw [show ∏ l ∈ range k, (ν + μ + k + 1 + k - 1 - l) = ∏ l ∈ range k, (μ + k + (ν + k) - l) from
    prod_congr rfl fun l _ => by ring]
  field_simp

/-- **DLMF 10.8.3**: `J_ν(z) J_μ(z) = (½z)^{ν+μ} ∑_k (ν+μ+k+1)_k (−¼z²)^k/(k! Γ(ν+k+1) Γ(μ+k+1))`,
`z ≠ 0`. -/
theorem dlmf_10_8_3 (ν μ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    besselJ ν z * besselJ μ z = (1 / 2 * z) ^ (ν + μ) * ∑' k : ℕ,
      (ascPochhammer ℂ k).eval (ν + μ + k + 1) * (-(1 / 4 * z ^ 2)) ^ k /
        (k ! * Gamma (ν + k + 1) * Gamma (μ + k + 1)) := by
  set u : ℂ := 1 / 4 * z ^ 2
  have hn : ∀ {a : ℕ → ℂ}, IsEntireCoeff a → Summable fun k => ‖a k * u ^ k‖ := fun ha => by
    simpa [norm_mul, norm_pow] using ha ‖u‖ (norm_nonneg u)
  rw [besselJ_eq_G, besselJ_eq_G μ, cpow_add _ _ (half_mul_ne_zero hz)]
  have hprod : pseries (besselC ν) u * pseries (besselC μ) u = ∑' k : ℕ,
      (ascPochhammer ℂ k).eval (ν + μ + k + 1) * (-u) ^ k /
        (k ! * Gamma (ν + k + 1) * Gamma (μ + k + 1)) := by
    rw [pseries, pseries, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (hn (besselC_entire ν)) (hn (besselC_entire μ))]
    refine tsum_congr fun k => ?_
    have e : ∑ kl ∈ antidiagonal k, besselC ν kl.1 * u ^ kl.1 * (besselC μ kl.2 * u ^ kl.2) =
        (∑ kl ∈ antidiagonal k, besselC ν kl.1 * besselC μ kl.2) * u ^ k := by
      rw [sum_mul]
      refine sum_congr rfl fun kl hkl => ?_
      rw [mem_antidiagonal] at hkl
      rw [← hkl, pow_add]; ring
    rw [e, besselC_conv, neg_pow]
    ring_nf
  rw [← hprod]
  ring

end Azurite.DLMF
