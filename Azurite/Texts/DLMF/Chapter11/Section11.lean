/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter11.Section10A

@[expose] public section

/-!
# DLMF §11.11(i) Anger–Weber functions for large `|z|`, fixed `ν`

Formalizations of <https://dlmf.nist.gov/11.11>. 11.11.1 (`angerF`, `angerG`, `dlmf_11_11_1`); 11.11.2–11.11.4 for `|ph z| ≤ π − δ` with the remainder after `m`
terms of both sums `O(z^{−2m−1})`, `m ≥ 0`: since `𝐀_ν = (S_{0,ν} − νS_{−1,ν})/π` (`angerAc`) these are 11.9.9 for `μ = 0, −1`.
-/

open Complex Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-- **DLMF 11.11.1**: `F_k(ν) = (ν² − 1²)(ν² − 3²)⋯(ν² − (2k−1)²)`. -/
noncomputable def angerF (k : ℕ) (ν : ℂ) : ℂ := ∏ m ∈ Finset.Icc 1 k, (ν ^ 2 - (2 * m - 1) ^ 2)

/-- **DLMF 11.11.1**: `G_k(ν) = (ν² − 2²)(ν² − 4²)⋯(ν² − (2k)²)`. -/
noncomputable def angerG (k : ℕ) (ν : ℂ) : ℂ := ∏ m ∈ Finset.Icc 1 k, (ν ^ 2 - (2 * m) ^ 2)

theorem angerF_eq (k : ℕ) (ν : ℂ) : angerF k ν = (-1) ^ k * lommelA 0 ν k := by
  have h : (-1 : ℂ) ^ k = ∏ m ∈ Finset.Icc 1 k, (-1 : ℂ) := by simp
  rw [angerF, lommelA, h, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun m _ => by ring

theorem angerG_eq (k : ℕ) (ν : ℂ) : angerG k ν = (-1) ^ k * lommelA 1 ν k := by
  have h : (-1 : ℂ) ^ k = ∏ m ∈ Finset.Icc 1 k, (-1 : ℂ) := by simp
  rw [angerG, lommelA, h, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun m _ => by ring

/-- **DLMF 11.11.1**, the forms with Pochhammer's symbols; `F₀ = G₀ = 1`. -/
theorem dlmf_11_11_1 (k : ℕ) (ν : ℂ) : angerF 0 ν = 1 ∧ angerG 0 ν = 1 ∧
    angerF k ν = (-4) ^ k * (ascPochhammer ℂ k).eval (1 / 2 - ν / 2) * (ascPochhammer ℂ k).eval (1 / 2 + ν / 2) ∧
    angerG k ν = (-4) ^ k * (ascPochhammer ℂ k).eval (1 - ν / 2) * (ascPochhammer ℂ k).eval (1 + ν / 2) := by
  refine ⟨by simp [angerF], by simp [angerG], ?_, ?_⟩
  · rw [angerF_eq, dlmf_11_9_4, neg_pow (4 : ℂ), show (0 - ν + 1) / 2 = 1 / 2 - ν / 2 by ring, show (0 + ν + 1) / 2 = 1 / 2 + ν / 2 by ring]; ring
  · rw [angerG_eq, dlmf_11_9_4, neg_pow (4 : ℂ), show (1 - ν + 1) / 2 = 1 - ν / 2 by ring, show (1 + ν + 1) / 2 = 1 + ν / 2 by ring]; ring

theorem angerF_neg (k : ℕ) (ν : ℂ) : angerF k (-ν) = angerF k ν := by simp only [angerF, neg_sq]
theorem angerG_neg (k : ℕ) (ν : ℂ) : angerG k (-ν) = angerG k ν := by simp only [angerG, neg_sq]

/-- `(πz)^{−1}∑_{k<m} F_k(ν)z^{−2k} − ν(πz²)^{−1}∑_{k<m} G_k(ν)z^{−2k}`. -/
noncomputable def angerLargeZ (m : ℕ) (ν z : ℂ) : ℂ :=
  1 / (π * z) * ∑ k ∈ Finset.range m, angerF k ν / z ^ (2 * k) - ν / (π * z ^ 2) * ∑ k ∈ Finset.range m, angerG k ν / z ^ (2 * k)

/-- **DLMF 11.11.4**, `|ph z| ≤ π − δ`; for `ℜz > 0`, `angerAc = angerA`. -/
theorem dlmf_11_11_4 (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, |arg z| ≤ π - δ → 1 ≤ ‖z‖ →
    ‖angerAc ν z - angerLargeZ m ν z‖ ≤ C / ‖z‖ ^ (2 * m + 1) := by
  obtain ⟨C₁, h1, b1⟩ := dlmf_11_9_9 0 ν hδ m
  obtain ⟨C₂, h2, b2⟩ := dlmf_11_9_9 (-1) ν hδ m
  have hπ : (0 : ℝ) < 1 / π := by positivity
  refine ⟨1 / π * (C₁ + ‖ν‖ * C₂), by positivity, fun z hz hz1 => ?_⟩
  have h0 : 0 < ‖z‖ := by linarith
  have hz0 : z ≠ 0 := norm_pos_iff.1 h0
  have hzp : ∀ k : ℕ, z ^ (-(2 * k : ℤ)) = (z ^ (2 * k))⁻¹ := fun k => by rw [zpow_neg, show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have e1 : z ^ ((0 : ℂ) - 1) = z⁻¹ := by rw [zero_sub, cpow_neg_one]
  have e2 : z ^ ((-1 : ℂ) - 1) = (z ^ 2)⁻¹ := by rw [show (-1 : ℂ) - 1 = -((2 : ℕ) : ℂ) by push_cast; ring, cpow_neg, cpow_natCast]
  have e3 : z ^ ((0 : ℂ) - 1 - 2 * m) = (z ^ (2 * m + 1))⁻¹ := by
    rw [show (0 : ℂ) - 1 - 2 * m = -((2 * m + 1 : ℕ) : ℂ) by push_cast; ring, cpow_neg, cpow_natCast]
  have e4 : z ^ ((-1 : ℂ) - 1 - 2 * m) = (z ^ (2 * m + 2))⁻¹ := by
    rw [show (-1 : ℂ) - 1 - 2 * m = -((2 * m + 2 : ℕ) : ℂ) by push_cast; ring, cpow_neg, cpow_natCast]
  have c1 := b1 z hz hz1
  have c2 := b2 z hz hz1
  rw [e1, e3, neg_zero, norm_inv, norm_pow] at c1
  rw [e2, e4, neg_neg, norm_inv, norm_pow] at c2
  simp_rw [hzp, ← angerF_eq] at c1
  simp_rw [hzp, ← angerG_eq] at c2
  have key : angerAc ν z - angerLargeZ m ν z = ((1 / π : ℝ) : ℂ) * ((lommelS 0 ν z - z⁻¹ * ∑ k ∈ Finset.range m, angerF k ν * (z ^ (2 * k))⁻¹) -
      ν * (lommelS (-1) ν z - (z ^ 2)⁻¹ * ∑ k ∈ Finset.range m, angerG k ν * (z ^ (2 * k))⁻¹)) := by
    rw [angerAc, angerLargeZ]; push_cast; simp only [div_eq_mul_inv, mul_inv]; ring
  have h3 : (‖z‖ ^ (2 * m + 2))⁻¹ ≤ (‖z‖ ^ (2 * m + 1))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hz1 (by omega))
  rw [key, norm_mul, norm_real, Real.norm_of_nonneg hπ.le, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hπ.le
  rw [norm_mul, div_eq_mul_inv, add_mul, mul_assoc ‖ν‖]
  refine add_le_add c1 (mul_le_mul_of_nonneg_left (c2.trans ?_) (norm_nonneg _))
  gcongr

theorem mem_slitPlane_of_arg_le {z : ℂ} {δ : ℝ} (hδ : 0 < δ) (hz : |arg z| ≤ π - δ) (hz1 : 1 ≤ ‖z‖) : z ∈ slitPlane :=
  mem_slitPlane_iff_arg.2 ⟨fun h => by rw [h, abs_of_pos Real.pi_pos] at hz; linarith, norm_pos_iff.1 (by linarith)⟩

/-- **DLMF 11.11.2**, `|ph z| ≤ π − δ`. -/
theorem dlmf_11_11_2 (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, |arg z| ≤ π - δ → 1 ≤ ‖z‖ →
    ‖angerJ ν z - (besselJ ν z + sin (π * ν) / (π * z) * (∑ k ∈ Finset.range m, angerF k ν / z ^ (2 * k) - ν / z * ∑ k ∈ Finset.range m, angerG k ν / z ^ (2 * k)))‖ ≤
      C / ‖z‖ ^ (2 * m + 1) := by
  obtain ⟨C, hC, b⟩ := dlmf_11_11_4 ν hδ m
  refine ⟨‖sin (π * ν)‖ * C, by positivity, fun z hz hz1 => ?_⟩
  have hsl := mem_slitPlane_of_arg_le hδ hz hz1
  have hz0 := slitPlane_ne_zero hsl
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have e : angerJ ν z - (besselJ ν z + sin (π * ν) / (π * z) * (∑ k ∈ Finset.range m, angerF k ν / z ^ (2 * k) - ν / z * ∑ k ∈ Finset.range m, angerG k ν / z ^ (2 * k))) =
      sin (π * ν) * (angerAc ν z - angerLargeZ m ν z) := by
    rw [dlmf_11_10_15_slit ν hsl, angerLargeZ]; field_simp; ring
  rw [e, norm_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (b z hz hz1) (norm_nonneg _)

/-- **DLMF 11.11.3**, `|ph z| ≤ π − δ`. -/
theorem dlmf_11_11_3 (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, |arg z| ≤ π - δ → 1 ≤ ‖z‖ →
    ‖weberEc ν z - (-besselY ν z - (1 + cos (π * ν)) / (π * z) * ∑ k ∈ Finset.range m, angerF k ν / z ^ (2 * k) -
      ν * (1 - cos (π * ν)) / (π * z ^ 2) * ∑ k ∈ Finset.range m, angerG k ν / z ^ (2 * k))‖ ≤ C / ‖z‖ ^ (2 * m + 1) := by
  obtain ⟨C, hC, b⟩ := dlmf_11_11_4 ν hδ m
  obtain ⟨C', hC', b'⟩ := dlmf_11_11_4 (-ν) hδ m
  refine ⟨‖cos (π * ν)‖ * C + C', by positivity, fun z hz hz1 => ?_⟩
  have hsl := mem_slitPlane_of_arg_le hδ hz hz1
  have hz0 := slitPlane_ne_zero hsl
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have e : weberEc ν z - (-besselY ν z - (1 + cos (π * ν)) / (π * z) * ∑ k ∈ Finset.range m, angerF k ν / z ^ (2 * k) -
      ν * (1 - cos (π * ν)) / (π * z ^ 2) * ∑ k ∈ Finset.range m, angerG k ν / z ^ (2 * k)) =
      -(cos (π * ν) * (angerAc ν z - angerLargeZ m ν z)) - (angerAc (-ν) z - angerLargeZ m (-ν) z) := by
    rw [dlmf_11_10_16_slit ν hsl, angerLargeZ, angerLargeZ]; simp_rw [angerF_neg, angerG_neg]; field_simp; ring
  rw [e, add_div, mul_div_assoc]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (b' z hz hz1))
  rw [norm_neg, norm_mul]
  exact mul_le_mul_of_nonneg_left (b z hz hz1) (norm_nonneg _)

end Azurite.DLMF
