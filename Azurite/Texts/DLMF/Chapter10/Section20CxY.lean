/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxDY

@[expose] public section

/-!
# DLMF 10.20.5 for complex `z`

`Y_ν = (H^{(1)}_ν − H^{(2)}_ν)/(2i)` is dominant everywhere, so it follows from the two Hankel
expansions by the connection formula (Olver §10.5): by 9.2.10 the approximants combine to
`(Λ₀W^H_n − Λ̄₀W^{H2}_n)/(2i) = −√2ν^{−1/3}(Bi(u)∑A_k/ν^{2k} + Bi′(u)∑B_k/ν^{2k+4/3})`
(`apprWH_sub_eq`), and the remainder is at most `|η_H(z)| + |η_H(z̄)|`. **`dlmf_10_20_5_complex`**.
-/

open Filter Topology Set Complex
open scoped Real ComplexConjugate

namespace Azurite.DLMF

theorem besselY_eq_hankel (ν w : ℂ) : besselY ν w = (hankelH1 ν w - hankelH2 ν w) / (2 * I) := by
  simp only [hankelH1, hankelH2]; field_simp; ring

/-- **The approximants combine** (9.2.10). -/
theorem apprWH_sub_eq (ν : ℝ) (n : ℕ) (z : ℂ) :
    (lamH ν * apprWH ν n z - conj (lamH ν) * apprWH2 ν n z) / (2 * I) =
      -(((√2 * ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) *
        (airyBi (cN ν * zetaCut z) * sumAc ucAh (cN ν) n z +
          airyBiD (cN ν * zetaCut z) * sumBc ucBh (cN ν) n z)) := by
  have h10 := dlmf_9_2_10 (cN ν * zetaCut z)
  have h10d := dlmf_9_2_10_deriv (cN ν * zetaCut z)
  rw [show cexp (2 * π * I / 3) = omegaA from rfl, show cexp (-(2 * π * I / 3)) = omegaB from rfl,
    exp_pi_sixth_eq, exp_neg_pi_sixth_eq] at h10 h10d
  rw [conj_lamH, show lamH ν = 2 * cexp (-(π * I / 3)) * ((√2 * ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) from rfl,
    exp_neg_pi_third_eq, exp_pi_third_eq]
  set a : ℂ := ((√2 * ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ)
  simp only [apprWH, apprWH2, aiW, aiWD]
  simp only [div_eq_mul_inv, mul_inv, Complex.inv_I]
  linear_combination (a * sumAc ucAh (cN ν) n z) * h10 +
    (a * sumBc ucBh (cN ν) n z) * h10d

/-- **DLMF 10.20.5 for complex `z`**, `|ph z| ≤ π − δ`:
`Y_ν(νz) = −(4ζ/(1 − z²))^{1/4}ν^{−1/3}(Bi(ν^{2/3}ζ)∑_{k<n}A_k/ν^{2k} +
Bi′(ν^{2/3}ζ)∑_{k<n−1}B_k/ν^{2k+4/3} + η)` (prefactor `√2r(z)⁻¹`, see `prefC_pow_four`) with
`|η| ≤ C(1 + ν^{2/3}|ζ|)^{−1/4}(F^ν + F^{−ν})/ν^{2n−1}` — `Y` is dominant on both sides of the
real axis. -/
theorem dlmf_10_20_5_complex {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π) :
    ∃ C ν₀ : ℝ, 0 ≤ C ∧ 1 ≤ ν₀ ∧ ∀ ν ≥ ν₀, ∀ z : ℂ, z ≠ 0 → |arg z| ≤ π - δ → ∃ η : ℂ,
      besselY ν (ν * z) = -(((√2 : ℝ) : ℂ) * (rC z)⁻¹ * ((ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) *
        (airyBi (cN ν * zetaCut z) * sumAc ucAh (cN ν) n z +
          airyBiD (cN ν * zetaCut z) * sumBc ucBh (cN ν) n z + η)) ∧
      ‖η‖ ≤ C * (envP ν z + envPH ν z) / ν ^ (2 * n - 1) := by
  obtain ⟨C, ν₀, hC, hν₀, h⟩ := dlmf_10_20_6_H1_complex hn hδ hδπ
  refine ⟨2 * C, ν₀, by positivity, hν₀, fun ν hν z hz0 ha => ?_⟩
  have hνp : 0 < ν := by linarith [le_trans hν₀ hν]
  have hapi : arg z ≠ π := by intro h; rw [h, abs_of_pos Real.pi_pos] at ha; linarith
  have hz : z ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨hapi, hz0⟩
  have hcz : conj z ∈ slitPlane := by rw [mem_slitPlane_iff] at hz ⊢; simpa using hz
  have hcarg : |arg (conj z)| ≤ π - δ := by
    rw [Complex.arg_conj]; simp only [hapi, ↓reduceIte, abs_neg]; exact ha
  obtain ⟨η₁, e₁, b₁, -⟩ := h ν hν z hz0 ha
  obtain ⟨η₂, e₂, b₂, -⟩ := h ν hν (conj z) (by simpa using hz0) hcarg
  rw [envP_conj ν hz, envPH_conj ν hz] at b₂
  -- `H^{(2)}`
  have hνz : ((ν : ℂ) * z).arg ≠ π :=
    (mem_slitPlane_iff_arg.1 (ofReal_mul_mem_slitPlane hνp hz)).1
  have hνz0 : (ν : ℂ) * z ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hνp.ne') hz0
  have hH2 : hankelH2 ν (ν * z) = conj (lamH ν) * (rC z)⁻¹ * (apprWH2 ν n z + conj η₂) := by
    have := hankelH1_conj hνz hνz0 ν
    rw [map_mul, conj_ofReal, e₂] at this
    have hr : conj (rC (conj z)) = rC z := by rw [← rC_conj hcz, conj_conj]
    have := congrArg conj this
    rw [conj_conj] at this
    rw [← this]
    simp only [map_mul, map_inv₀, map_add, hr, conj_apprWH n hz]
  set a : ℂ := ((√2 * ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ)
  have ha0 : a ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hr := rC_ne_zero hz
  set η := -(lamH ν * η₁ - conj (lamH ν) * conj η₂) / (2 * I * a)
  refine ⟨η, ?_, ?_⟩
  · rw [besselY_eq_hankel, e₁, hH2]
    have hW := apprWH_sub_eq ν n z
    have e : (((√2 : ℝ) : ℂ) * ((ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ)) = a := by simp only [a]; push_cast; ring
    rw [show ((√2 : ℝ) : ℂ) * (rC z)⁻¹ * ((ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) = a * (rC z)⁻¹ by
      rw [← e]; ring]
    have hI : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    calc (lamH ν * (rC z)⁻¹ * (apprWH ν n z + η₁) -
          conj (lamH ν) * (rC z)⁻¹ * (apprWH2 ν n z + conj η₂)) / (2 * I)
        = (rC z)⁻¹ * ((lamH ν * apprWH ν n z - conj (lamH ν) * apprWH2 ν n z) / (2 * I) +
          (lamH ν * η₁ - conj (lamH ν) * conj η₂) / (2 * I)) := by ring
      _ = (rC z)⁻¹ * (-(a * (airyBi (cN ν * zetaCut z) * sumAc ucAh (cN ν) n z +
          airyBiD (cN ν * zetaCut z) * sumBc ucBh (cN ν) n z)) +
          (lamH ν * η₁ - conj (lamH ν) * conj η₂) / (2 * I)) := by rw [hW]
      _ = _ := by simp only [η]; field_simp; ring
  · have hn1 : ‖lamH ν‖ = 2 * ‖a‖ := by
      rw [norm_lamH hνp, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hna : 0 < ‖a‖ := norm_pos_iff.2 ha0
    calc ‖η‖ = ‖lamH ν * η₁ - conj (lamH ν) * conj η₂‖ / (2 * ‖a‖) := by
          simp only [η]; rw [norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_I,
            Complex.norm_two]; ring
      _ ≤ (‖lamH ν‖ * ‖η₁‖ + ‖lamH ν‖ * ‖η₂‖) / (2 * ‖a‖) := by
          gcongr
          refine (norm_sub_le _ _).trans (le_of_eq ?_)
          rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
      _ = ‖η₁‖ + ‖η₂‖ := by rw [hn1]; field_simp
      _ ≤ C * (envP ν z + envPH ν z) / ν ^ (2 * n - 1) +
          C * (envP ν z + envPH ν z) / ν ^ (2 * n - 1) := add_le_add b₁ b₂
      _ = _ := by ring

end Azurite.DLMF
