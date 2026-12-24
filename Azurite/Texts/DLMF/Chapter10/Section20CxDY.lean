/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxDHFinal

@[expose] public section

/-!
# DLMF 10.20.8 for complex `z`

`Y_ν = (H^{(1)}_ν − H^{(2)}_ν)/(2i)` is dominant everywhere, so its derivative expansion follows from
the two Hankel ones by the connection formula (Olver §10.5): with 9.2.10
(`Bi(u) = e^{−πi/6}Ai(uω̄) + e^{πi/6}Ai(uω)`, `e^{πi/6} = −iω`), the approximants combine to
`(√2/z)r(Bi(u)ν^{−4/3}∑C_k + Bi′(u)ν^{−2/3}∑D_k)` and `η_Y(z) = (η_H(z) − conj η_H(z̄))/(2i)`
(`etaYD_eq`). **`dlmf_10_20_8_complex`**.
-/

open Filter Topology Set Complex
open scoped Real ComplexConjugate

namespace Azurite.DLMF

theorem exp_pi_sixth_eq : cexp (π * I / 6) = -I * omegaA := by
  rw [omegaA, show π * I / 6 = 2 * π * I / 3 - π * I / 2 by ring, Complex.exp_sub,
    show π * I / 2 = (π / 2 : ℂ) * I by ring, show cexp ((π / 2 : ℂ) * I) = I by
      rw [← Complex.cos_add_sin_I]; simp]
  field_simp
  rw [Complex.I_sq]; ring

theorem exp_neg_pi_sixth_eq : cexp (-(π * I / 6)) = I * omegaB := by
  rw [omegaB, show -(π * I / 6) = π * I / 2 - 2 * π * I / 3 by ring, sub_eq_add_neg,
    Complex.exp_add, show π * I / 2 = (π / 2 : ℂ) * I by ring, show cexp ((π / 2 : ℂ) * I) = I by
      rw [← Complex.cos_add_sin_I]; simp]

/-- The remainder in 10.20.8. -/
noncomputable def etaYD (ν : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  deriv (besselY ν) (ν * z) - ((√2 : ℝ) : ℂ) / z * rC z *
    (airyBi (cN ν * zetaCut z) * ((ν ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * sumCc (cN ν) n z +
      airyBiD (cN ν * zetaCut z) * ((ν ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * sumDc (cN ν) n z)

theorem besselY_deriv_eq (ν : ℝ) {w : ℂ} (hw : w ∈ slitPlane) :
    deriv (besselY ν) w = (deriv (hankelH1 ν) w - deriv (hankelH2 ν) w) / (2 * I) := by
  have hJ := ((differentiableOn_besselJ' (ν : ℂ)).differentiableAt
    (isOpen_slitPlane.mem_nhds hw)).hasDerivAt
  have hY : DifferentiableAt ℂ (besselY ν) w :=
    (isODESolution_besselY (ν : ℂ)).1.differentiableAt (isOpen_slitPlane.mem_nhds hw)
  have e1 : deriv (hankelH1 ν) w = deriv (besselJ ν) w + I * deriv (besselY ν) w :=
    (hJ.add (hY.hasDerivAt.const_mul I)).deriv
  have e2 : deriv (hankelH2 ν) w = deriv (besselJ ν) w - I * deriv (besselY ν) w :=
    (hJ.sub (hY.hasDerivAt.const_mul I)).deriv
  rw [e1, e2]; field_simp; ring

theorem etaYD_eq {ν : ℝ} (hν : 0 < ν) (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    etaYD ν n z = (etaHD ν n z - conj (etaHD ν n (conj z))) / (2 * I) := by
  have hνz := ofReal_mul_mem_slitPlane hν hz
  rw [← etaHD2_eq hν n hz, etaYD, etaHD, besselY_deriv_eq ν hνz]
  have h10 := dlmf_9_2_10 (cN ν * zetaCut z)
  have h10d := dlmf_9_2_10_deriv (cN ν * zetaCut z)
  rw [show cexp (2 * π * I / 3) = omegaA from rfl, show cexp (-(2 * π * I / 3)) = omegaB from rfl,
    exp_pi_sixth_eq, exp_neg_pi_sixth_eq] at h10 h10d
  rw [conj_lamH, show lamH ν = 2 * cexp (-(π * I / 3)) * ((√2 * ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) from rfl,
    exp_neg_pi_third_eq, exp_pi_third_eq]
  have e43 : ((ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) / ν = ((ν ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) := by
    rw [← rpow_neg_four_thirds hν]; push_cast; rfl
  have e23 : ((ν ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * cN ν = ((ν ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) := by
    rw [cN, ← ofReal_mul, rpow_four_thirds_two_thirds hν]
  simp only [aiW, aiWD]
  push_cast at e43 ⊢
  rw [← e23, ← e43]
  set v : ℂ := ((ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ)
  simp only [div_eq_mul_inv, mul_inv, Complex.inv_I]
  linear_combination (-((√2 : ℂ) * v * (ν : ℂ)⁻¹ * (rC z * z⁻¹) *
      sumCc (cN ν) n z)) * h10 +
    (-((√2 : ℂ) * v * (ν : ℂ)⁻¹ * (rC z * z⁻¹) * cN ν *
      sumDc (cN ν) n z)) * h10d

/-- **DLMF 10.20.8 for complex `z`**, `|ph z| ≤ π − δ`:
`Y_ν′(νz) = (2/z)((1 − z²)/(4ζ))^{1/4}(Bi(ν^{2/3}ζ)ν^{−4/3}∑_{k<n}C_k/ν^{2k} +
Bi′(ν^{2/3}ζ)ν^{−2/3}∑_{k<n}D_k/ν^{2k}) + η` (prefactor `(√2/z)r`) with
`|η| ≤ (C/ν^{2n})|(√2/z)r|ν^{−2/3}(1 + ν^{2/3}|ζ|)^{1/4}(F^ν + F^{−ν})` — `Y` is dominant on both
sides of the real axis. -/
theorem dlmf_10_20_8_complex (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π) :
    ∃ C ν₀ : ℝ, 0 ≤ C ∧ 1 ≤ ν₀ ∧ ∀ ν ≥ ν₀, ∀ z : ℂ, z ≠ 0 → |arg z| ≤ π - δ →
      ‖deriv (besselY ν) (ν * z) - ((√2 : ℝ) : ℂ) / z * rC z *
        (airyBi (cN ν * zetaCut z) * ((ν ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * sumCc (cN ν) n z +
          airyBiD (cN ν * zetaCut z) * ((ν ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * sumDc (cN ν) n z)‖ ≤
        C / ν ^ (2 * n) * (prefD z * ν ^ (-(2 / 3 : ℝ)) * (envP1 ν z + envPH1 ν z)) := by
  obtain ⟨C, ν₀, hC, hν₀, h⟩ := dlmf_10_20_9_H1_complex n hδ hδπ
  refine ⟨C, ν₀, hC, hν₀, fun ν hν z hz0 ha => ?_⟩
  have hνp : 0 < ν := by linarith [le_trans hν₀ hν]
  have hapi : arg z ≠ π := by intro h; rw [h, abs_of_pos Real.pi_pos] at ha; linarith
  have hz : z ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨hapi, hz0⟩
  have hcarg : |arg (conj z)| ≤ π - δ := by
    rw [Complex.arg_conj]; simp only [hapi, ↓reduceIte, abs_neg]; exact ha
  have h1 := (h ν hν z hz0 ha).1
  have h2 := (h ν hν (conj z) (by simpa using hz0) hcarg).1
  change ‖etaHD ν n z‖ ≤ _ at h1
  change ‖etaHD ν n (conj z)‖ ≤ _ at h2
  rw [prefD_conj hz, envP1_conj ν hz, envPH1_conj ν hz] at h2
  change ‖etaYD ν n z‖ ≤ _
  rw [etaYD_eq hνp n hz, norm_div, norm_mul, Complex.norm_I, Complex.norm_two, mul_one]
  have := norm_sub_le (etaHD ν n z) (conj (etaHD ν n (conj z)))
  rw [Complex.norm_conj] at this
  have hX : 0 ≤ C / ν ^ (2 * n) * (prefD z * ν ^ (-(2 / 3 : ℝ)) * (envP1 ν z + envPH1 ν z)) := by
    have := envP1_nonneg ν z; have := envPH1_nonneg ν z
    unfold prefD; positivity
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith

end Azurite.DLMF
