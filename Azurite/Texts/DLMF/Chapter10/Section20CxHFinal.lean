/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxHMain

@[expose] public section

/-!
# DLMF 10.20.6 for complex `z`

In the closed upper sector `H^{(1)}_ν(νz) = Λ₀r(z)⁻¹(W^H_n + η)`, `|η| ≤ C envPH/ν^{2n−1}`
(`errEH_upper_closed`, recessive envelope). Below the real axis
`H^{(1)} = 2J − H^{(2)}`, `H^{(2)}_ν(νz) = conj H^{(1)}_ν(νz̄)`, and the approximants add up exactly
by 9.2.12 (`two_apprW_eq`: `e^{∓πi/3} = −ω^{±1}`), so `|η| ≤ C(envP + envPH)/ν^{2n−1}`.
`H^{(2)}` follows by conjugation: **`dlmf_10_20_6_H1_complex`**, **`dlmf_10_20_6_H2_complex`**.
-/

open Filter Topology Set Complex
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-- `ω̄ = e^{−2πi/3}`. -/
noncomputable def omegaB : ℂ := cexp (-(2 * π * I / 3))

theorem conj_omegaA : conj omegaA = omegaB := conj_hω

theorem exp_neg_pi_third_eq : cexp (-(π * I / 3)) = -omegaA := by
  rw [omegaA, show -(π * I / 3) = 2 * π * I / 3 + π * I - 2 * π * I by ring, Complex.exp_sub,
    Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_two_pi_mul_I]; ring

theorem exp_pi_third_eq : cexp (π * I / 3) = -omegaB := by
  rw [omegaB, show π * I / 3 = -(2 * π * I / 3) + π * I by ring, Complex.exp_add,
    Complex.exp_pi_mul_I]; ring

/-- The approximant built on `Ai(uω̄)`. -/
noncomputable def apprWH2 (ν : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  airyAi (cN ν * zetaCut z * omegaB) * sumAc ucAh (cN ν) n z +
    omegaB * airyAiD (cN ν * zetaCut z * omegaB) * sumBc ucBh (cN ν) n z

theorem conj_sumAc {z : ℂ} {A : ℕ → ℂ → ℂ} (hA : ∀ s, A s (conj z) = conj (A s z)) (ν : ℝ)
    (n : ℕ) : conj (sumAc A (cN ν) n (conj z)) = sumAc A (cN ν) n z := by
  simp only [sumAc, map_sum, map_div₀, map_pow, hA, conj_conj, cN_conj]

theorem conj_sumBc {z : ℂ} {B : ℕ → ℂ → ℂ} (hB : ∀ s, B s (conj z) = conj (B s z)) (ν : ℝ)
    (n : ℕ) : conj (sumBc B (cN ν) n (conj z)) = sumBc B (cN ν) n z := by
  simp only [sumBc, map_sum, map_div₀, map_mul, map_pow, hB, conj_conj, cN_conj]

theorem conj_apprWH {ν : ℝ} (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    conj (apprWH ν n (conj z)) = apprWH2 ν n z := by
  have hζ : zetaCut (conj z) = conj (zetaCut z) := zetaCut_conj hz
  have e1 := conj_sumAc (z := z) (fun s => ucAh_conj s hz) ν n
  have e2 := conj_sumBc (z := z) (fun s => ucBh_conj s hz) ν n
  simp only [apprWH, aiW, aiWD, map_add, map_mul, hζ, ← airyAi_conj, ← airyAiD_conj, cN_conj,
    conj_omegaA, conj_conj, apprWH2, e1, e2]

theorem conj_lamH (ν : ℝ) : conj (lamH ν) = 2 * cexp (π * I / 3) *
    ((√2 * ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) := by
  simp only [lamH, map_mul, conj_ofReal, conj_cexp_neg_pi_third]
  rw [show (starRingEnd ℂ) 2 = 2 from map_ofNat _ 2]

/-- **The approximants add up** (9.2.12): `2√2ν^{−1/3}W_n = Λ₀W^H_n + Λ̄₀W^{H2}_n`. -/
theorem two_apprW_eq (ν : ℝ) (n : ℕ) (z : ℂ) :
    ((2 * (√2 * ν ^ (-(1 / 3 : ℝ))) : ℝ) : ℂ) * apprW ν n z =
      lamH ν * apprWH ν n z + conj (lamH ν) * apprWH2 ν n z := by
  set u := cN ν * zetaCut z
  have h12 := dlmf_9_2_12 u
  have h12d := dlmf_9_2_12_deriv u
  rw [show cexp (2 * π * I / 3) = omegaA from rfl, show cexp (-(2 * π * I / 3)) = omegaB from rfl]
    at h12 h12d
  rw [conj_lamH, lamH, exp_neg_pi_third_eq, exp_pi_third_eq]
  simp only [apprW, apprWH, apprWH2, aiW, aiWD]
  set a : ℂ := ((√2 * ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ)
  set SA := sumAc ucAh (cN ν) n z
  set SB := sumBc ucBh (cN ν) n z
  rw [show ((2 * (√2 * ν ^ (-(1 / 3 : ℝ))) : ℝ) : ℂ) = 2 * a by simp only [a]; push_cast; ring]
  linear_combination (2 * a * SA) * h12 + (2 * a * SB) * h12d

/-- `H^{(1)}_ν(νz) = Λ₀r⁻¹(W^H_n + E_H)`. -/
theorem hankelH1_eq_errEH {ν : ℝ} (hν : 0 < ν) (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    hankelH1 ν (ν * z) = lamH ν * (rC z)⁻¹ * (apprWH ν n z + errEH ν n (lamH ν) z) := by
  have hr := rC_ne_zero hz
  have hΛ := lamH_ne_zero hν
  rw [errEH, add_sub_cancel, besselYHc, besselHsc]
  field_simp

theorem envPH_conj (ν : ℝ) {z : ℂ} (hz : z ∈ slitPlane) : envPH ν (conj z) = envPH ν z := by
  simp only [envPH, zetaCut_conj hz, kapF_conj]
  congr 3
  rw [← cN_conj ν, ← map_mul, Complex.norm_conj, cN_conj]

theorem norm_lamH {ν : ℝ} (hν : 0 < ν) :
    ‖lamH ν‖ = 2 * (√2 * ν ^ (-(1 / 3 : ℝ))) := by
  rw [lamH, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    show (-(π * I / 3) : ℂ) = ((-(π / 3) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_two]; ring

/-- **DLMF 10.20.6, `H^{(1)}`, for complex `z`**, `|ph z| ≤ π − δ`:
`H^{(1)}_ν(νz) = 2e^{−πi/3}(4ζ/(1 − z²))^{1/4}ν^{−1/3}(Ai(e^{2πi/3}ν^{2/3}ζ)∑_{k<n}A_k/ν^{2k} +
e^{2πi/3}Ai′(e^{2πi/3}ν^{2/3}ζ)∑_{k<n−1}B_k/ν^{2k+4/3} + η)` (`lamH ν * (rC z)⁻¹ = 2e^{−πi/3}√2r⁻¹ν^{−1/3}`,
`apprWH`), with `|η| ≤ C(1 + ν^{2/3}|ζ|)^{−1/4}(F^ν + F^{−ν})/ν^{2n−1}`; in the closed upper
half-plane, where `H^{(1)}` is recessive, `|η| ≤ C(1 + ν^{2/3}|ζ|)^{−1/4}F^{−ν}/ν^{2n−1}`. -/
theorem dlmf_10_20_6_H1_complex {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π) :
    ∃ C ν₀ : ℝ, 0 ≤ C ∧ 1 ≤ ν₀ ∧ ∀ ν ≥ ν₀, ∀ z : ℂ, z ≠ 0 → |arg z| ≤ π - δ → ∃ η : ℂ,
      hankelH1 ν (ν * z) = lamH ν * (rC z)⁻¹ * (apprWH ν n z + η) ∧
      ‖η‖ ≤ C * (envP ν z + envPH ν z) / ν ^ (2 * n - 1) ∧
      (0 ≤ z.im → ‖η‖ ≤ C * envPH ν z / ν ^ (2 * n - 1)) := by
  set δ' := min δ (π / 2)
  have hδ' : 0 < δ' := lt_min hδ (by positivity)
  have hδ'2 : δ' ≤ π / 2 := min_le_right _ _
  have hδδ : δ' ≤ δ := min_le_left _ _
  obtain ⟨KH, νH, hKH, hνH, hU⟩ := errEH_upper_closed hn hδ' hδ'2
  obtain ⟨CJ, νJ, hCJ, hνJ, hJ⟩ := dlmf_10_20_4_complex hn hδ hδπ
  refine ⟨CJ + KH, max νH νJ, by positivity, le_trans hνH (le_max_left _ _),
    fun ν hν z hz0 ha => ?_⟩
  have hνH' : νH ≤ ν := (le_max_left _ _).trans hν
  have hνJ' : νJ ≤ ν := (le_max_right _ _).trans hν
  have hν1 : 1 ≤ ν := le_trans hνH hνH'
  have hνp : 0 < ν := by linarith
  have hapi : arg z ≠ π := by intro h; rw [h, abs_of_pos Real.pi_pos] at ha; linarith
  have hz : z ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨hapi, hz0⟩
  have hpow : 0 < ν ^ (2 * n - 1) := by positivity
  have hP0 := envP_nonneg ν z
  have hQ0 := envPH_nonneg ν z
  have harg : arg z ≤ π - δ' := by linarith [le_abs_self (arg z)]
  rcases le_or_gt 0 z.im with him | him
  · -- the closed upper half-plane: `η = E_H`
    have hE := hU ν hνH' z hz him harg
    refine ⟨errEH ν n (lamH ν) z, hankelH1_eq_errEH hνp n hz, ?_, fun _ => ?_⟩
    · have : KH * envPH ν z ≤ (CJ + KH) * (envP ν z + envPH ν z) := by nlinarith
      exact hE.trans (div_le_div_of_nonneg_right this hpow.le)
    · calc _ ≤ KH * envPH ν z / ν ^ (2 * n - 1) := hE
        _ ≤ (CJ + KH) * envPH ν z / ν ^ (2 * n - 1) := by gcongr; linarith
  · -- below the real axis: `H^{(1)} = 2J − H^{(2)}`
    obtain ⟨ηJ, eJ, hηJ⟩ := hJ ν hνJ' z hz0 ha
    have hcz : conj z ∈ slitPlane := by rw [mem_slitPlane_iff] at hz ⊢; simpa using hz
    have hcim : 0 ≤ (conj z).im := by simp; linarith
    have hcarg : arg (conj z) ≤ π - δ' := by
      rw [Complex.arg_conj]; simp only [hapi, ↓reduceIte]; linarith [neg_abs_le (arg z)]
    have hE := hU ν hνH' (conj z) hcz hcim hcarg
    rw [envPH_conj ν hz] at hE
    set E := errEH ν n (lamH ν) (conj z)
    set a2 : ℂ := ((2 * (√2 * ν ^ (-(1 / 3 : ℝ))) : ℝ) : ℂ)
    have hΛ := lamH_ne_zero hνp
    set η := (a2 * ηJ - conj (lamH ν) * conj E) / lamH ν
    refine ⟨η, ?_, ?_, fun h => absurd h (not_le.2 him)⟩
    · -- the identity
      have hνz : ((ν : ℂ) * z).arg ≠ π :=
        (mem_slitPlane_iff_arg.1 (ofReal_mul_mem_slitPlane hνp hz)).1
      have hνz0 : (ν : ℂ) * z ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hνp.ne') hz0
      have h2 : hankelH2 ν (ν * z) = conj (lamH ν) * (rC z)⁻¹ * (apprWH2 ν n z + conj E) := by
        have := hankelH1_conj hνz hνz0 ν
        rw [map_mul, conj_ofReal] at this
        have h1 := hankelH1_eq_errEH hνp n hcz
        rw [h1] at this
        have hr : conj (rC (conj z)) = rC z := by rw [← rC_conj hcz, conj_conj]
        have := congrArg conj this
        rw [conj_conj] at this
        rw [← this]
        simp only [map_mul, map_inv₀, map_add, hr, conj_apprWH n hz]
        rfl
      have hJ2 : hankelH1 ν (ν * z) = 2 * besselJ ν (ν * z) - hankelH2 ν (ν * z) := by
        simp only [hankelH1, hankelH2]; ring
      have hr := rC_ne_zero hz
      have hW := two_apprW_eq ν n z
      have e1 : (2 : ℂ) * ((√2 : ℝ) : ℂ) * ((ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) = a2 := by
        simp only [a2]; push_cast; ring
      set Wx := airyAi (cN ν * zetaCut z) * sumAc ucAh (cN ν) n z +
          airyAiD (cN ν * zetaCut z) * sumBc ucBh (cN ν) n z
      have hW' : a2 * Wx = lamH ν * apprWH ν n z + conj (lamH ν) * apprWH2 ν n z := hW
      rw [hJ2, h2, eJ]
      calc 2 * (((√2 : ℝ) : ℂ) * (rC z)⁻¹ * ((ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) * (Wx + ηJ)) -
            conj (lamH ν) * (rC z)⁻¹ * (apprWH2 ν n z + conj E)
          = (rC z)⁻¹ * ((2 * ((√2 : ℝ) : ℂ) * ((ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ)) * (Wx + ηJ) -
            conj (lamH ν) * (apprWH2 ν n z + conj E)) := by ring
        _ = (rC z)⁻¹ * (a2 * Wx + a2 * ηJ - conj (lamH ν) * (apprWH2 ν n z + conj E)) := by
            rw [e1]; ring
        _ = (rC z)⁻¹ * (lamH ν * apprWH ν n z + a2 * ηJ - conj (lamH ν) * conj E) := by
            rw [hW']; ring
        _ = lamH ν * (rC z)⁻¹ * (apprWH ν n z + η) := by
            simp only [η]; field_simp; ring
    · -- the bound
      have hn1 : ‖a2‖ = ‖lamH ν‖ := by
        rw [norm_lamH hνp, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hΛn : 0 < ‖lamH ν‖ := norm_pos_iff.2 hΛ
      have hηJ' : ‖ηJ‖ ≤ CJ * envP ν z / ν ^ (2 * n - 1) := hηJ
      calc ‖η‖ = ‖a2 * ηJ - conj (lamH ν) * conj E‖ / ‖lamH ν‖ := by simp only [η]; rw [norm_div]
        _ ≤ (‖a2‖ * ‖ηJ‖ + ‖conj (lamH ν)‖ * ‖conj E‖) / ‖lamH ν‖ := by
            gcongr
            exact (norm_sub_le _ _).trans (le_of_eq (by rw [norm_mul, norm_mul]))
        _ = ‖ηJ‖ + ‖E‖ := by
            rw [hn1, Complex.norm_conj, Complex.norm_conj]; field_simp
        _ ≤ CJ * envP ν z / ν ^ (2 * n - 1) + KH * envPH ν z / ν ^ (2 * n - 1) :=
            add_le_add hηJ' hE
        _ ≤ (CJ + KH) * (envP ν z + envPH ν z) / ν ^ (2 * n - 1) := by
            rw [← add_div]; gcongr; nlinarith

/-- **DLMF 10.20.6, `H^{(2)}`, for complex `z`**, `|ph z| ≤ π − δ`:
`H^{(2)}_ν(νz) = 2e^{πi/3}√2r⁻¹ν^{−1/3}(Ai(e^{−2πi/3}ν^{2/3}ζ)∑A_k/ν^{2k} +
e^{−2πi/3}Ai′(e^{−2πi/3}ν^{2/3}ζ)∑B_k/ν^{2k+4/3} + η)` (`conj (lamH ν)`, `apprWH2`), with
`|η| ≤ C(1 + ν^{2/3}|ζ|)^{−1/4}(F^ν + F^{−ν})/ν^{2n−1}`, and `≤ C(…)^{−1/4}F^{−ν}/ν^{2n−1}` in the
closed lower half-plane, where `H^{(2)}` is recessive. -/
theorem dlmf_10_20_6_H2_complex {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π) :
    ∃ C ν₀ : ℝ, 0 ≤ C ∧ 1 ≤ ν₀ ∧ ∀ ν ≥ ν₀, ∀ z : ℂ, z ≠ 0 → |arg z| ≤ π - δ → ∃ η : ℂ,
      hankelH2 ν (ν * z) = conj (lamH ν) * (rC z)⁻¹ * (apprWH2 ν n z + η) ∧
      ‖η‖ ≤ C * (envP ν z + envPH ν z) / ν ^ (2 * n - 1) ∧
      (z.im ≤ 0 → ‖η‖ ≤ C * envPH ν z / ν ^ (2 * n - 1)) := by
  obtain ⟨C, ν₀, hC, hν₀, h⟩ := dlmf_10_20_6_H1_complex hn hδ hδπ
  refine ⟨C, ν₀, hC, hν₀, fun ν hν z hz0 ha => ?_⟩
  have hνp : 0 < ν := by linarith [le_trans hν₀ hν]
  have hapi : arg z ≠ π := by intro h; rw [h, abs_of_pos Real.pi_pos] at ha; linarith
  have hz : z ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨hapi, hz0⟩
  have hcz : conj z ∈ slitPlane := by rw [mem_slitPlane_iff] at hz ⊢; simpa using hz
  have hcarg : |arg (conj z)| ≤ π - δ := by
    rw [Complex.arg_conj]; simp only [hapi, ↓reduceIte, abs_neg]; exact ha
  obtain ⟨η, e, h1, h2⟩ := h ν hν (conj z) (by simpa using hz0) hcarg
  refine ⟨conj η, ?_, ?_, fun him => ?_⟩
  · have hνz : ((ν : ℂ) * z).arg ≠ π :=
      (mem_slitPlane_iff_arg.1 (ofReal_mul_mem_slitPlane hνp hz)).1
    have hνz0 : (ν : ℂ) * z ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hνp.ne') hz0
    have := hankelH1_conj hνz hνz0 ν
    rw [map_mul, conj_ofReal, e] at this
    have hr : conj (rC (conj z)) = rC z := by rw [← rC_conj hcz, conj_conj]
    have := congrArg conj this
    rw [conj_conj] at this
    rw [← this]
    simp only [map_mul, map_inv₀, map_add, hr, conj_apprWH n hz]
  · rw [Complex.norm_conj]
    rw [envP_conj ν hz, envPH_conj ν hz] at h1
    exact h1
  · rw [Complex.norm_conj]
    have := h2 (by simp; linarith)
    rwa [envPH_conj ν hz] at this

end Azurite.DLMF
