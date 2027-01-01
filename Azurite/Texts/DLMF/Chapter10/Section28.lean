/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section27

@[expose] public section

/-!
# DLMF §10.28: Wronskians and Cross-Products (modified Bessel functions)

The cross-products follow from 10.5.1 and 10.5.2 by 10.27.6 and 10.27.8, for every `z ≠ 0` (principal
values). The Wronskians, on the cut plane, follow from them by `I_ν′ = I_{ν+1} + (ν/z)I_ν`,
`I_ν′ = I_{ν−1} − (ν/z)I_ν`, `K_ν′ = −K_{ν+1} + (ν/z)K_ν` (10.29.2; `besselI_deriv_add`, `besselI_deriv_sub`,
`besselK_deriv_add`), continued from `ℜz > 0`.
-/

open Complex Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-! ### Derivatives on the cut plane -/

theorem analyticOnNhd_div_mul {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f slitPlane) (a : ℂ) :
    AnalyticOnNhd ℂ (fun z => a / z * f z) slitPlane := fun z hz =>
  (analyticAt_const.div analyticAt_id (slitPlane_ne_zero hz)).mul (hf z hz)

/-- `I_ν′ = I_{ν+1} + (ν/z)I_ν`. -/
theorem besselI_deriv_add (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselI ν) z = besselI (ν + 1) z + ν / z * besselI ν z :=
  eqOn_slitPlane_of_re_pos (besselI_analytic ν).deriv.differentiableOn
    ((besselI_analytic (ν + 1)).add (analyticOnNhd_div_mul (besselI_analytic ν) ν)).differentiableOn
    (fun _ h => (hasDerivAt_besselI ν h).1.deriv) hz

/-- `I_ν′ = I_{ν−1} − (ν/z)I_ν`. -/
theorem besselI_deriv_sub (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselI ν) z = besselI (ν - 1) z - ν / z * besselI ν z :=
  eqOn_slitPlane_of_re_pos (besselI_analytic ν).deriv.differentiableOn
    ((besselI_analytic (ν - 1)).sub (analyticOnNhd_div_mul (besselI_analytic ν) ν)).differentiableOn
    (fun z h => by
      have := (hasDerivAt_besselI (ν - 1) h).2.deriv
      rwa [sub_add_cancel] at this) hz

theorem besselK_deriv_add_of_re_pos (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    deriv (besselK ν) z = -besselK (ν + 1) z + ν / z * besselK ν z := by
  have hs := I_mul_mem_slit hz
  have hH : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hrep : besselK ν =ᶠ[𝓝 z] fun z => π * I / 2 * cexp (ν * π * I / 2) * hankelH1 ν (I * z) := by
    filter_upwards [hH.mem_nhds hz] with y hy using besselK_eq_hankelH1 ν hy
  have h3 : HasDerivAt (fun z : ℂ => I * z) I z := by simpa using (hasDerivAt_id z).const_mul I
  have hcyl : ∀ μ, hankelH1 μ = cylinderC 1 I μ := fun μ => funext fun z => cylinderC_hankelH1 μ z
  have hd : HasDerivAt (hankelH1 ν) (deriv (hankelH1 ν) (I * z)) (I * z) := by
    rw [hcyl]; exact (hasDerivAt_cylinderC 1 I ν hs).differentiableAt.hasDerivAt
  have d1 := (dlmf_10_6_2 1 I ν hs).2
  rw [← hcyl, ← hcyl] at d1
  have e1 : cexp ((ν + 1) * π * I / 2) = I * cexp (ν * π * I / 2) := by
    rw [show (ν + 1) * π * I / 2 = π / 2 * I + ν * π * I / 2 by ring, Complex.exp_add,
      Complex.exp_pi_div_two_mul_I]
  have hinv : ν / (I * z) = -I * (ν / z) := by rw [div_mul_eq_div_div, div_I]; ring
  rw [hinv] at d1
  rw [(((hd.comp z h3).const_mul _).congr_of_eventuallyEq hrep).deriv, d1, besselK_eq_hankelH1 _ hz,
    besselK_eq_hankelH1 _ hz, e1]
  linear_combination (-(π * I / 2 * cexp (ν * π * I / 2) * (ν / z) * hankelH1 ν (I * z))) * I_sq

/-- `K_ν′ = −K_{ν+1} + (ν/z)K_ν`. -/
theorem besselK_deriv_add (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselK ν) z = -besselK (ν + 1) z + ν / z * besselK ν z :=
  eqOn_slitPlane_of_re_pos (besselK_analytic ν).deriv.differentiableOn
    ((besselK_analytic (ν + 1)).neg.add (analyticOnNhd_div_mul (besselK_analytic ν) ν)).differentiableOn
    (fun _ h => besselK_deriv_add_of_re_pos ν h) hz

/-! ### Cross-products -/

theorem cexp_half_succ (ν : ℂ) : cexp ((ν + 1) * π * I / 2) = I * cexp (ν * π * I / 2) ∧
    cexp (-((ν + 1) * π * I / 2)) = -I * cexp (-(ν * π * I / 2)) := by
  constructor
  · rw [show (ν + 1) * π * I / 2 = π / 2 * I + ν * π * I / 2 by ring, Complex.exp_add,
      Complex.exp_pi_div_two_mul_I]
  · rw [show -((ν + 1) * π * I / 2) = -(π / 2 * I) + -(ν * π * I / 2) by ring, Complex.exp_add,
      Complex.exp_neg (π / 2 * I), Complex.exp_pi_div_two_mul_I, inv_I]

/-- `I_νI_{−ν−1} − I_{ν+1}I_{−ν} = −2 sin(νπ)/(πz)`, `z ≠ 0`. -/
theorem dlmf_10_28_1_cross (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    besselI ν z * besselI (-ν - 1) z - besselI (ν + 1) z * besselI (-ν) z =
      -2 * sin (ν * π) / (π * z) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  obtain ⟨e1, e2⟩ := cexp_half_succ ν
  have hE : cexp (-(ν * π * I / 2)) * cexp (ν * π * I / 2) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have n1 : -((-ν - 1) * π * I / 2) = (ν + 1) * π * I / 2 := by ring
  have n2 : -(-ν * π * I / 2) = ν * π * I / 2 := by ring
  have n3 : (-ν - 1) * π * I / 2 = -((ν + 1) * π * I / 2) := by ring
  have n4 : -ν * π * I / 2 = -(ν * π * I / 2) := by ring
  rcases le_or_gt (arg z) (π / 2) with h | h
  · have hc := dlmf_10_5_1_cross ν (mul_ne_zero I_ne_zero hz)
    rw [(dlmf_10_27_6 ν hz).1 h, (dlmf_10_27_6 (-ν - 1) hz).1 h, (dlmf_10_27_6 (ν + 1) hz).1 h,
      (dlmf_10_27_6 (-ν) hz).1 h, n1, n2, e1, e2]
    have h1 : I * (-2 * sin (ν * π) / (π * (I * z))) = -2 * sin (ν * π) / (π * z) := by
      have := I_ne_zero; field_simp
    rw [← h1, ← hc]
    linear_combination (I * (besselJ (ν + 1) (I * z) * besselJ (-ν) (I * z) +
      besselJ ν (I * z) * besselJ (-ν - 1) (I * z))) * hE
  · have h' : -(π / 2) < arg z := by linarith [Real.pi_pos]
    have hc := dlmf_10_5_1_cross ν (neg_I_mul_ne hz)
    rw [(dlmf_10_27_6 ν hz).2 h', (dlmf_10_27_6 (-ν - 1) hz).2 h', (dlmf_10_27_6 (ν + 1) hz).2 h',
      (dlmf_10_27_6 (-ν) hz).2 h', n3, n4, e1, e2]
    have h1 : -I * (-2 * sin (ν * π) / (π * (-I * z))) = -2 * sin (ν * π) / (π * z) := by
      have := I_ne_zero; field_simp
    rw [← h1, ← hc]
    linear_combination (-I * (besselJ (ν + 1) (-I * z) * besselJ (-ν) (-I * z) +
      besselJ ν (-I * z) * besselJ (-ν - 1) (-I * z))) * hE

/-- `I_νK_{ν+1} + I_{ν+1}K_ν = 1/z`, `z ≠ 0`. -/
theorem dlmf_10_28_2_cross (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    besselI ν z * besselK (ν + 1) z + besselI (ν + 1) z * besselK ν z = 1 / z := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hI := I_ne_zero
  obtain ⟨e1, e2⟩ := cexp_half_succ ν
  have hE : cexp (-(ν * π * I / 2)) * cexp (ν * π * I / 2) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rcases le_or_gt (arg z) (π / 2) with h | h
  · have hc := dlmf_10_5_2_cross ν (mul_ne_zero I_ne_zero hz)
    rw [(dlmf_10_27_6 ν hz).1 h, (dlmf_10_27_6 (ν + 1) hz).1 h, (dlmf_10_27_8 ν hz).1 h,
      (dlmf_10_27_8 (ν + 1) hz).1 h, e1, e2, hankelH1, hankelH1]
    have h1 : π * I / 2 * (2 / (π * (I * z))) = 1 / z := by field_simp
    rw [← h1, ← hc]
    generalize besselJ ν (I * z) = J
    generalize besselJ (ν + 1) (I * z) = J1
    generalize besselY ν (I * z) = Y
    generalize besselY (ν + 1) (I * z) = Y1
    linear_combination (π * I ^ 2 / 2 * (I * (J * Y1 - J1 * Y))) * hE +
      (π / 2 * I * (J * Y1 - J1 * Y)) * I_sq
  · have h' : -(π / 2) < arg z := by linarith [Real.pi_pos]
    have hc := dlmf_10_5_2_cross ν (neg_I_mul_ne hz)
    rw [(dlmf_10_27_6 ν hz).2 h', (dlmf_10_27_6 (ν + 1) hz).2 h', (dlmf_10_27_8 ν hz).2 h',
      (dlmf_10_27_8 (ν + 1) hz).2 h', e1, e2, hankelH2, hankelH2]
    have h1 : -(π * I / 2) * (2 / (π * (-I * z))) = 1 / z := by field_simp
    rw [← h1, ← hc]
    generalize besselJ ν (-I * z) = J
    generalize besselJ (ν + 1) (-I * z) = J1
    generalize besselY ν (-I * z) = Y
    generalize besselY (ν + 1) (-I * z) = Y1
    linear_combination (π * I ^ 2 / 2 * (-I * (J * Y1 - J1 * Y))) * hE -
      (π / 2 * I * (J * Y1 - J1 * Y)) * I_sq

/-! ### Wronskians -/

/-- **DLMF 10.28.1**: `𝒲{I_ν, I_{−ν}} = I_νI_{−ν−1} − I_{ν+1}I_{−ν} = −2 sin(νπ)/(πz)`. -/
theorem dlmf_10_28_1 (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    wronskian (besselI ν) (besselI (-ν)) z =
      besselI ν z * besselI (-ν - 1) z - besselI (ν + 1) z * besselI (-ν) z ∧
    wronskian (besselI ν) (besselI (-ν)) z = -2 * sin (ν * π) / (π * z) := by
  have e : wronskian (besselI ν) (besselI (-ν)) z =
      besselI ν z * besselI (-ν - 1) z - besselI (ν + 1) z * besselI (-ν) z := by
    rw [wronskian, besselI_deriv_sub (-ν) hz, besselI_deriv_add ν hz]; ring
  exact ⟨e, e.trans (dlmf_10_28_1_cross ν (slitPlane_ne_zero hz))⟩

/-- **DLMF 10.28.2**: `𝒲{K_ν, I_ν} = I_νK_{ν+1} + I_{ν+1}K_ν = 1/z`. -/
theorem dlmf_10_28_2 (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    wronskian (besselK ν) (besselI ν) z =
      besselI ν z * besselK (ν + 1) z + besselI (ν + 1) z * besselK ν z ∧
    wronskian (besselK ν) (besselI ν) z = 1 / z := by
  have e : wronskian (besselK ν) (besselI ν) z =
      besselI ν z * besselK (ν + 1) z + besselI (ν + 1) z * besselK ν z := by
    rw [wronskian, besselI_deriv_add ν hz, besselK_deriv_add ν hz]; ring
  exact ⟨e, e.trans (dlmf_10_28_2_cross ν (slitPlane_ne_zero hz))⟩

end Azurite.DLMF
