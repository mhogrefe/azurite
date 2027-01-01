/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21Cross
public import Azurite.Texts.DLMF.Chapter10.Section34
public import Azurite.Texts.DLMF.Chapter10.Section40
public import Azurite.Texts.DLMF.Chapter10.Section43Legendre

@[expose] public section

/-!
# `F(z) = (2z/π)^{½}e^zK_ν(z)`: the axes, `∞` and `0`

The values of `F` (`besselKN`, a function of `v = ln z`) for `ph z = 0` and `ph z = π`, `F → 1` at `∞` and `F(z)z^{ν−½} → 2^νΓ(ν)/(2π)^{½}` at `0`,
all in `|ph z| ≤ π`. Used in `Section18NemesK.lean` and `Section18Nemes.lean`.
-/

open Complex Filter Topology Set MeasureTheory ComplexConjugate
open scoped Real

namespace Azurite.DLMF

/-- `F(x) = (2x/π)^{½}e^xK_ν(x)` on the positive axis. -/
theorem besselKN_log (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    besselKN ν (Real.log x) = ((√(2 / π) * √x * Real.exp x * besselKr ν x : ℝ) : ℂ) := by
  have h1 : cexp ((Real.log x : ℝ) : ℂ) = x := by rw [← ofReal_exp, Real.exp_log hx]
  have h2 : cexp (((Real.log x : ℝ) : ℂ) / 2) = ((√x : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, ofReal_exp]; congr 1; push_cast; ring
  rw [besselKN, ← besselKL_norm_eq, h1, h2, ofReal_log hx.le, besselKL_log _ (ofReal_ne_zero.2 hx.ne'), ← besselKr_eq ν hx]
  push_cast; ring

theorem besselKN_log_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) : 0 < √(2 / π) * √x * Real.exp x * besselKr ν x := by
  have := besselKr_pos ν hx
  have := Real.pi_pos
  positivity

/-! ### The edge `ph z = ±π` -/

theorem besselKN_conj (ν : ℝ) (v : ℂ) : besselKN ν (conj v) = conj (besselKN ν v) := by
  rw [besselKN, besselKN, ← besselKL_norm_eq, ← besselKL_norm_eq, besselKL_conj, conj_ofReal]
  simp only [map_mul, conj_ofReal, ← Complex.exp_conj, map_div₀, map_ofNat]

/-- `F(xe^{πi}) = (2x/π)^{½}e^{−x}(πI_ν(x) + sin(νπ)K_ν(x) + i cos(νπ)K_ν(x))`. -/
theorem besselKN_log_add_pi {ν : ℝ} (hν : ∀ n : ℤ, ν ≠ n) {x : ℝ} (hx : 0 < x) :
    besselKN ν (Real.log x + π * I) = ((√(2 / π) * √x * Real.exp (-x) : ℝ) : ℂ) *
      (((π * besselIr ν x + Real.sin (ν * π) * besselKr ν x : ℝ) : ℂ) + ((Real.cos (ν * π) * besselKr ν x : ℝ) : ℂ) * I) := by
  have h1 : cexp ((Real.log x : ℝ) : ℂ) = x := by rw [← ofReal_exp, Real.exp_log hx]
  have h2 : cexp (((Real.log x : ℝ) : ℂ) / 2) = ((√x : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, ofReal_exp]; congr 1; push_cast; ring
  have hνc : ∀ n : ℤ, (ν : ℂ) ≠ n := fun n h => hν n (by exact_mod_cast h)
  have hs : sin ((ν : ℂ) * π) ≠ 0 := (sin_mul_pi_ne_zero_iff (ν : ℂ)).2 hνc
  have h3 := dlmf_10_34_2 hνc ((Real.log x : ℝ) : ℂ) 1
  rw [Int.cast_one, one_mul, one_mul, mul_div_assoc, div_self hs, mul_one, ofReal_log hx.le, besselKL_log _ (ofReal_ne_zero.2 hx.ne'),
    besselIL_log _ (ofReal_ne_zero.2 hx.ne'), ← besselKr_eq ν hx, ← besselIr_eq ν hx, ← ofReal_log hx.le] at h3
  have h4 : cexp (((Real.log x : ℝ) : ℂ) + π * I) = -x := by rw [Complex.exp_add, h1, Complex.exp_pi_mul_I]; ring
  have h5 : cexp ((((Real.log x : ℝ) : ℂ) + π * I) / 2) = ((√x : ℝ) : ℂ) * I := by
    rw [add_div, Complex.exp_add, h2, show (π : ℂ) * I / 2 = π / 2 * I by ring, Complex.exp_pi_div_two_mul_I]
  rw [besselKN, ← besselKL_norm_eq, h3, h4, h5, show -((ν : ℂ) * π * I) = (-(ν * π)) * I by ring, exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  push_cast
  linear_combination (-(((√(2 / π) : ℝ) : ℂ) * (√x : ℝ) * cexp (-x) * (sin (ν * π) * besselKr ν x + π * besselIr ν x))) * I_sq

/-! ### At `∞` and at `0` -/

theorem norm_besselKN_sub_one_le (ν : ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℂ, 0 ≤ v.re → |v.im| ≤ π → ‖besselKN ν v - 1‖ ≤ C * Real.exp (-v.re) := by
  obtain ⟨C, hC, h⟩ := exists_hankRem1_bound_sector ν 1
  refine ⟨C, hC, fun v h1 h2 => ?_⟩
  obtain ⟨a, b⟩ := abs_le.1 h2
  have := h (v + π / 2 * I) (by simpa using h1) (by simp; linarith) (by simp; linarith)
  simpa [hankRem1, hankS, besselKN, hankelA_zero] using this

theorem continuous_besselKN (ν : ℂ) : Continuous (besselKN ν) :=
  (continuous_iff_continuousAt.2 fun w => (hasDerivAt_hankNorm1L ν w).continuousAt).comp (by fun_prop)

theorem differentiable_besselKN (ν : ℂ) : Differentiable ℂ (besselKN ν) := fun v =>
  ((hasDerivAt_hankNorm1L ν (v + π / 2 * I)).comp_add_const v (π / 2 * I)).differentiableAt

/-- `F(z)z^{ν−½} → 2^νΓ(ν)/(2π)^{½}` as `z → 0`, `ν > 0` not an integer. -/
theorem tendsto_besselKN_zero {ν : ℝ} (h0 : 0 < ν) (hni : ∀ n : ℤ, ν ≠ n) : ∃ c : ℝ, 0 < c ∧
    Tendsto (fun v : ℂ => besselKN ν v * cexp ((ν - 1 / 2) * v)) (comap re atBot) (𝓝 (c : ℂ)) := by
  have hπ := Real.pi_pos
  have hνc : ∀ n : ℤ, (ν : ℂ) ≠ n := fun n h => hni n (by exact_mod_cast h)
  have hs : sin ((ν : ℂ) * π) ≠ 0 := (sin_mul_pi_ne_zero_iff (ν : ℂ)).2 hνc
  have hre : Tendsto re (comap re atBot) atBot := tendsto_comap
  have hexp {μ : ℝ} (hμ : 0 < μ) : Tendsto (fun v : ℂ => cexp (μ * v)) (comap re atBot) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (Real.tendsto_exp_atBot.comp (hre.const_mul_atBot hμ)).congr fun v => ?_
    rw [Complex.norm_exp, re_ofReal_mul]; rfl
  have hz : Tendsto (fun v : ℂ => cexp v) (comap re atBot) (𝓝 0) := by simpa using hexp one_pos
  have hE (μ : ℂ) : Tendsto (fun v : ℂ => besselE μ (I * cexp v)) (comap re atBot) (𝓝 (besselE μ 0)) := by
    have hc : Continuous (besselE μ) := (differentiable_besselE_z μ).continuous
    have := (hc.tendsto (I * 0)).comp (hz.const_mul I)
    rwa [mul_zero] at this
  have hΓ : besselE (-(ν : ℂ)) 0 = (Gamma (1 - ν))⁻¹ := by rw [besselE_zero]; congr 2; ring
  refine ⟨√(2 / π) * 2 ^ ν * Real.Gamma ν / 2, by have := Real.Gamma_pos_of_pos h0; positivity, ?_⟩
  have hmain : Tendsto (fun v : ℂ => ((√(2 / π) : ℝ) : ℂ) * cexp (cexp v) * (π / 2 / sin (ν * π)) *
      (cexp (ν * Real.log 2) * besselE (-(ν : ℂ)) (I * cexp v) - cexp ((2 * ν : ℝ) * v) * (cexp (-(ν * Real.log 2)) * besselE ν (I * cexp v))))
      (comap re atBot) (𝓝 (((√(2 / π) : ℝ) : ℂ) * cexp 0 * (π / 2 / sin (ν * π)) * (cexp (ν * Real.log 2) * besselE (-(ν : ℂ)) 0 -
        0 * (cexp (-(ν * Real.log 2)) * besselE ν 0)))) :=
    ((((Complex.continuous_exp.tendsto 0).comp hz).const_mul _).mul_const _).mul
      (((hE _).const_mul _).sub ((hexp (by positivity)).mul ((hE _).const_mul _)))
  have hval : ((√(2 / π) : ℝ) : ℂ) * cexp 0 * (π / 2 / sin (ν * π)) * (cexp (ν * Real.log 2) * besselE (-(ν : ℂ)) 0 -
      0 * (cexp (-(ν * Real.log 2)) * besselE ν 0)) = ((√(2 / π) * 2 ^ ν * Real.Gamma ν / 2 : ℝ) : ℂ) := by
    have hr := Complex.Gamma_mul_Gamma_one_sub (ν : ℂ)
    have h2 : cexp (ν * Real.log 2) = (((2 : ℝ) ^ ν : ℝ) : ℂ) := by
      rw [Real.rpow_def_of_pos two_pos, ofReal_exp]; congr 1; push_cast; ring
    have hG1 : Gamma (1 - (ν : ℂ)) ≠ 0 := Complex.Gamma_ne_zero fun m h => hνc (m + 1) (by push_cast; linear_combination -h)
    rw [Complex.exp_zero, hΓ, h2, zero_mul, sub_zero]
    push_cast
    rw [← Complex.Gamma_ofReal]
    rw [mul_comm (π : ℂ) ν] at hr
    field_simp at hr ⊢
    linear_combination -hr
  rw [hval] at hmain
  refine hmain.congr fun v => ?_
  rw [besselKN, ← besselKL_norm_eq, besselKL_of_not_int hνc, besselIL, besselIL]
  have e1 : cexp (v / 2) * cexp ((ν - 1 / 2) * v) = cexp (ν * v) := by rw [← Complex.exp_add]; congr 1; ring
  have e2 : cexp (ν * v) * cexp (-(ν : ℂ) * (v - Real.log 2)) = cexp (ν * Real.log 2) := by rw [← Complex.exp_add]; congr 1; ring
  have e3 : cexp (ν * v) * cexp ((ν : ℂ) * (v - Real.log 2)) = cexp ((2 * ν : ℝ) * v) * cexp (-(ν * Real.log 2)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  generalize cexp (v / 2) = a at *
  generalize cexp ((ν - 1 / 2) * v) = b at *
  generalize besselE (-(ν : ℂ)) (I * cexp v) = E at *
  generalize besselE (ν : ℂ) (I * cexp v) = E' at *
  rw [← e2, mul_sub, ← mul_assoc (cexp ((2 * ν : ℝ) * v)), ← e3, ← e1]
  ring

end Azurite.DLMF
