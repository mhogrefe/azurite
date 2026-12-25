/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section6

@[expose] public section

/-!
# DLMF §9.6: principal values, and confluent hypergeometric functions

With principal values, `ζ = ⅔z^{3/2}` has `ln ζ = (3/2)ln z + ln ⅔` exactly for `−⅔π < ph z ≤ ⅔π`, and
9.6.2–9.6.9 hold there (outside, e.g. `ph z = 121°`,
    they fail); the forms with `H⁽¹⁾(ζe^{πi/2})` need `ph z ≤ ⅓π`, those
with `H⁽²⁾(ζe^{−πi/2})` need `ph z > −⅓π`
    (and so 9.6.4–9.6.5 with both). In 9.6.11–9.6.20 the variable is `ζ` and
`z = (3ζ/2)^{2/3}` (9.6.10, `airyZOf`) has `|ph z| ≤ ⅔π`, so these hold for every `ζ ≠ 0`.

**9.6.23–9.6.26**: `f, g, f′, g′` are `e^{−ζ}M(·, ·, 2ζ)` times powers of `z` (Kummer's second transformation,
`gamma_mul_besselE_eq`), for either square root `ζ` of `(4/9)z³`
    (`airy_kummer`). 9.6.21–9.6.22 need Kummer's `U`
and Whittaker's `W` (Chapter 13).
-/

open Complex Filter Topology
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Principal values -/

theorem airyZeta_ne_zero_of_ne {z : ℂ} (hz : z ≠ 0) : airyZeta z ≠ 0 :=
  mul_ne_zero (by norm_num) (by rw [Ne, cpow_eq_zero_iff]; exact fun h => hz h.1)

theorem airyZeta_eq_cexp {z : ℂ} (hz : z ≠ 0) : airyZeta z = cexp (airyLogZeta (log z)) := by
  rw [cexp_airyLogZeta, airyZeta, cpow_def_of_ne_zero hz, mul_comm (log z)]

theorem airyLogZeta_im (w : ℂ) : (airyLogZeta w).im = 3 / 2 * w.im := by
  rw [airyLogZeta, add_im, ofReal_im, add_zero, show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring,
    im_ofReal_mul]

/-- `ln ζ = (3/2)ln z + ln ⅔` (principal values) for `−⅔π < ph z ≤ ⅔π`. -/
theorem airyLogZeta_log {z : ℂ} (hz : z ≠ 0) (h1 : -(2 * π / 3) < arg z) (h2 : arg z ≤ 2 * π / 3) :
    airyLogZeta (log z) = log (airyZeta z) := by
  rw [airyZeta_eq_cexp hz, Complex.log_exp] <;> rw [airyLogZeta_im, log_im] <;> linarith

theorem arg_airyZeta_principal {z : ℂ} (hz : z ≠ 0) (h1 : -(2 * π / 3) < arg z) (h2 : arg z ≤ 2 * π / 3) :
    arg (airyZeta z) = 3 / 2 * arg z := by
  rw [← log_im, ← airyLogZeta_log hz h1 h2, airyLogZeta_im, log_im]

theorem cexp_half_log {z : ℂ} (hz : z ≠ 0) : cexp (log z / 2) = z ^ (1 / 2 : ℂ) := by
  rw [cpow_def_of_ne_zero hz]; ring_nf

theorem cexp_half_log_three : cexp (Real.log 3 / 2) = ((√3 : ℝ) : ℂ) := by
  rw [show ((Real.log 3 : ℝ) / 2 : ℂ) = ((Real.log 3 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_exp,
    ← Real.log_sqrt (by norm_num), Real.exp_log (by positivity)]

theorem half_cpow_div_three {z : ℂ} (hz : z ≠ 0) :
    z ^ (1 / 2 : ℂ) / ((√3 : ℝ) : ℂ) = (z / 3) ^ (1 / 2 : ℂ) := by
  rw [← cexp_half_log hz, cpow_def_of_ne_zero (div_ne_zero hz (by norm_num)),
    show z / 3 = ((1 / 3 : ℝ) : ℂ) * z by push_cast; ring, log_ofReal_mul (by norm_num) hz,
    ← cexp_half_log_three, ← Complex.exp_sub, Real.log_div (by norm_num) (by norm_num), Real.log_one]
  congr 1; push_cast; ring

/-! ### 9.6.2–9.6.9 -/

/-- **DLMF 9.6.2**, principal values, `ζ = ⅔z^{3/2}` (`airyZeta`), `−⅔π < ph z ≤ ⅔π`; the Hankel
forms with `ph z ≤ ⅓π`, `ph z > −⅓π`. -/
theorem dlmf_9_6_2 {z : ℂ} (hz : z ≠ 0) (h1 : -(2 * π / 3) < arg z) (h2 : arg z ≤ 2 * π / 3) :
    airyAi z = (π : ℂ)⁻¹ * (z / 3) ^ (1 / 2 : ℂ) * besselK (1 / 3) (airyZeta z) ∧
    airyAi z = (π : ℂ)⁻¹ * (z / 3) ^ (1 / 2 : ℂ) * besselK (-(1 / 3)) (airyZeta z) ∧
    airyAi z = 1 / 3 * z ^ (1 / 2 : ℂ) * (besselI (-(1 / 3)) (airyZeta z) - besselI (1 / 3) (airyZeta z)) ∧
    (arg z ≤ π / 3 →
      airyAi z = 1 / 2 * (z / 3) ^ (1 / 2 : ℂ) * cexp (2 * π * I / 3) * hankelH1 (1 / 3) (I * airyZeta z) ∧
      airyAi z = 1 / 2 * (z / 3) ^ (1 / 2 : ℂ) * cexp (π * I / 3) * hankelH1 (-(1 / 3)) (I * airyZeta z)) ∧
    (-(π / 3) < arg z →
      airyAi z = 1 / 2 * (z / 3) ^ (1 / 2 : ℂ) * cexp (-(2 * π * I / 3)) * hankelH2 (1 / 3) (-I *
          airyZeta z) ∧
      airyAi z = 1 / 2 * (z / 3) ^ (1 / 2 : ℂ) * cexp (-(π * I / 3)) * hankelH2 (-(1 / 3)) (-I *
          airyZeta z)) := by
  have hζ := airyZeta_ne_zero_of_ne hz
  have hπ := Real.pi_pos
  have ha := arg_airyZeta_principal hz h1 h2
  have h := dlmf_9_6_2_L (log z)
  simp only [half_cpow_div_three hz, cexp_half_log hz, Complex.exp_log hz, airyLogZeta_log hz h1 h2,
      besselIL_log _ hζ, besselJL_log _ hζ, besselKL_log _ hζ, hankelH1L_log _ hζ, hankelH2L_log _ hζ] at h
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := h
  refine ⟨e1, e2, e3, fun h3 => ?_, fun h3 => ?_⟩
  · have hU := (log_I_mul_of_arg hζ (by rw [ha]; linarith)).symm
    simp only [hU, hankelH1L_log _ (mul_ne_zero I_ne_zero hζ), hankelH2L_log _
        (mul_ne_zero I_ne_zero hζ)] at e4 e5
    exact ⟨e4, e5⟩
  · have hV := (log_neg_I_mul_of_arg hζ (by rw [ha]; linarith)).symm
    simp only [hV, hankelH1L_log _ (neg_I_mul_ne hζ), hankelH2L_log _ (neg_I_mul_ne hζ)] at e6 e7
    exact ⟨e6, e7⟩

/-- **DLMF 9.6.3**, principal values, `ζ = ⅔z^{3/2}` (`airyZeta`), `−⅔π < ph z ≤ ⅔π`; the Hankel
forms with `ph z ≤ ⅓π`, `ph z > −⅓π`. -/
theorem dlmf_9_6_3 {z : ℂ} (hz : z ≠ 0) (h1 : -(2 * π / 3) < arg z) (h2 : arg z ≤ 2 * π / 3) :
    airyAiD z = -((π : ℂ)⁻¹ * (z / ((√3 : ℝ) : ℂ)) * besselK (2 / 3) (airyZeta z)) ∧
    airyAiD z = -((π : ℂ)⁻¹ * (z / ((√3 : ℝ) : ℂ)) * besselK (-(2 / 3)) (airyZeta z)) ∧
    airyAiD z = z / 3 * (besselI (2 / 3) (airyZeta z) - besselI (-(2 / 3)) (airyZeta z)) ∧
    (arg z ≤ π / 3 →
      airyAiD z = 1 / 2 * (z / ((√3 : ℝ) : ℂ)) * cexp (-(π * I / 6)) * hankelH1 (2 / 3) (I * airyZeta z) ∧
      airyAiD z = 1 / 2 * (z / ((√3 : ℝ) : ℂ)) * cexp (-(5 * π * I / 6)) * hankelH1 (-(2 / 3)) (I *
          airyZeta z)) ∧
    (-(π / 3) < arg z →
      airyAiD z = 1 / 2 * (z / ((√3 : ℝ) : ℂ)) * cexp (π * I / 6) * hankelH2 (2 / 3) (-I * airyZeta z) ∧
      airyAiD z = 1 / 2 * (z / ((√3 : ℝ) : ℂ)) * cexp (5 * π * I / 6) * hankelH2 (-(2 / 3)) (-I *
          airyZeta z)) := by
  have hζ := airyZeta_ne_zero_of_ne hz
  have hπ := Real.pi_pos
  have ha := arg_airyZeta_principal hz h1 h2
  have h := dlmf_9_6_3_L (log z)
  simp only [half_cpow_div_three hz, cexp_half_log hz, Complex.exp_log hz, airyLogZeta_log hz h1 h2,
      besselIL_log _ hζ, besselJL_log _ hζ, besselKL_log _ hζ, hankelH1L_log _ hζ, hankelH2L_log _ hζ] at h
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := h
  refine ⟨e1, e2, e3, fun h3 => ?_, fun h3 => ?_⟩
  · have hU := (log_I_mul_of_arg hζ (by rw [ha]; linarith)).symm
    simp only [hU, hankelH1L_log _ (mul_ne_zero I_ne_zero hζ), hankelH2L_log _
        (mul_ne_zero I_ne_zero hζ)] at e4 e5
    exact ⟨e4, e5⟩
  · have hV := (log_neg_I_mul_of_arg hζ (by rw [ha]; linarith)).symm
    simp only [hV, hankelH1L_log _ (neg_I_mul_ne hζ), hankelH2L_log _ (neg_I_mul_ne hζ)] at e6 e7
    exact ⟨e6, e7⟩

/-- **DLMF 9.6.4**, principal values, `ζ = ⅔z^{3/2}` (`airyZeta`), `−⅔π < ph z ≤ ⅔π`; the Hankel
forms with `ph z ≤ ⅓π`, `ph z > −⅓π`. -/
theorem dlmf_9_6_4 {z : ℂ} (hz : z ≠ 0) (h1 : -(2 * π / 3) < arg z) (h2 : arg z ≤ 2 * π / 3) :
    airyBi z = (z / 3) ^ (1 / 2 : ℂ) * (besselI (1 / 3) (airyZeta z) + besselI (-(1 / 3)) (airyZeta z)) ∧
    (-(π / 3) < arg z → arg z ≤ π / 3 →
      airyBi z = 1 / 2 * (z / 3) ^ (1 / 2 : ℂ) * (cexp (π * I / 6) * hankelH1 (1 / 3) (-I * airyZeta z) +
          cexp (-(π * I / 6)) * hankelH2 (1 / 3) (I * airyZeta z)) ∧
      airyBi z = 1 / 2 * (z / 3) ^ (1 / 2 : ℂ) * (cexp (-(π * I / 6)) * hankelH1 (-(1 / 3)) (-I *
          airyZeta z) + cexp (π * I / 6) * hankelH2 (-(1 / 3)) (I * airyZeta z))) := by
  have hζ := airyZeta_ne_zero_of_ne hz
  have hπ := Real.pi_pos
  have ha := arg_airyZeta_principal hz h1 h2
  have h := dlmf_9_6_4_L (log z)
  simp only [half_cpow_div_three hz, cexp_half_log hz, Complex.exp_log hz, airyLogZeta_log hz h1 h2,
      besselIL_log _ hζ, besselJL_log _ hζ, besselKL_log _ hζ, hankelH1L_log _ hζ, hankelH2L_log _ hζ] at h
  obtain ⟨e1, e2, e3⟩ := h
  refine ⟨e1, fun h3 h4 => ?_⟩
  have hU := (log_I_mul_of_arg hζ (by rw [ha]; linarith)).symm
  have hV := (log_neg_I_mul_of_arg hζ (by rw [ha]; linarith)).symm
  simp only [hU, hV, hankelH1L_log _ (mul_ne_zero I_ne_zero hζ), hankelH2L_log _
      (mul_ne_zero I_ne_zero hζ), hankelH1L_log _ (neg_I_mul_ne hζ), hankelH2L_log _
      (neg_I_mul_ne hζ)] at e2 e3
  exact ⟨e2, e3⟩

/-- **DLMF 9.6.5**, principal values, `ζ = ⅔z^{3/2}` (`airyZeta`), `−⅔π < ph z ≤ ⅔π`; the Hankel
forms with `ph z ≤ ⅓π`, `ph z > −⅓π`. -/
theorem dlmf_9_6_5 {z : ℂ} (hz : z ≠ 0) (h1 : -(2 * π / 3) < arg z) (h2 : arg z ≤ 2 * π / 3) :
    airyBiD z = (z / ((√3 : ℝ) : ℂ)) * (besselI (2 / 3) (airyZeta z) + besselI (-(2 / 3)) (airyZeta z)) ∧
    (-(π / 3) < arg z → arg z ≤ π / 3 →
      airyBiD z = 1 / 2 * (z / ((√3 : ℝ) : ℂ)) * (cexp (π * I / 3) * hankelH1 (2 / 3) (-I * airyZeta z) +
          cexp (-(π * I / 3)) * hankelH2 (2 / 3) (I * airyZeta z)) ∧
      airyBiD z = 1 / 2 * (z / ((√3 : ℝ) : ℂ)) * (cexp (-(π * I / 3)) * hankelH1 (-(2 / 3)) (-I *
          airyZeta z) + cexp (π * I / 3) * hankelH2 (-(2 / 3)) (I * airyZeta z))) := by
  have hζ := airyZeta_ne_zero_of_ne hz
  have hπ := Real.pi_pos
  have ha := arg_airyZeta_principal hz h1 h2
  have h := dlmf_9_6_5_L (log z)
  simp only [half_cpow_div_three hz, cexp_half_log hz, Complex.exp_log hz, airyLogZeta_log hz h1 h2,
      besselIL_log _ hζ, besselJL_log _ hζ, besselKL_log _ hζ, hankelH1L_log _ hζ, hankelH2L_log _ hζ] at h
  obtain ⟨e1, e2, e3⟩ := h
  refine ⟨e1, fun h3 h4 => ?_⟩
  have hU := (log_I_mul_of_arg hζ (by rw [ha]; linarith)).symm
  have hV := (log_neg_I_mul_of_arg hζ (by rw [ha]; linarith)).symm
  simp only [hU, hV, hankelH1L_log _ (mul_ne_zero I_ne_zero hζ), hankelH2L_log _
      (mul_ne_zero I_ne_zero hζ), hankelH1L_log _ (neg_I_mul_ne hζ), hankelH2L_log _
      (neg_I_mul_ne hζ)] at e2 e3
  exact ⟨e2, e3⟩

/-- **DLMF 9.6.6**, principal values, `ζ = ⅔z^{3/2}` (`airyZeta`), `−⅔π < ph z ≤ ⅔π`. -/
theorem dlmf_9_6_6 {z : ℂ} (hz : z ≠ 0) (h1 : -(2 * π / 3) < arg z) (h2 : arg z ≤ 2 * π / 3) :
    airyAi (-z) = z ^ (1 / 2 : ℂ) / 3 * (besselJ (1 / 3) (airyZeta z) + besselJ (-(1 / 3)) (airyZeta z)) ∧
    airyAi (-z) = 1 / 2 * (z / 3) ^ (1 / 2 : ℂ) * (cexp (π * I / 6) * hankelH1 (1 / 3) (airyZeta z) + cexp
        (-(π * I / 6)) * hankelH2 (1 / 3) (airyZeta z)) ∧
    airyAi (-z) = 1 / 2 * (z / 3) ^ (1 / 2 : ℂ) * (cexp (-(π * I / 6)) * hankelH1 (-(1 / 3)) (airyZeta z) +
        cexp (π * I / 6) * hankelH2 (-(1 / 3)) (airyZeta z)) := by
  have hζ := airyZeta_ne_zero_of_ne hz
  have hπ := Real.pi_pos
  have ha := arg_airyZeta_principal hz h1 h2
  have h := dlmf_9_6_6_L (log z)
  simp only [half_cpow_div_three hz, cexp_half_log hz, Complex.exp_log hz, airyLogZeta_log hz h1 h2,
      besselIL_log _ hζ, besselJL_log _ hζ, besselKL_log _ hζ, hankelH1L_log _ hζ, hankelH2L_log _ hζ] at h
  exact h

/-- **DLMF 9.6.7**, principal values, `ζ = ⅔z^{3/2}` (`airyZeta`), `−⅔π < ph z ≤ ⅔π`. -/
theorem dlmf_9_6_7 {z : ℂ} (hz : z ≠ 0) (h1 : -(2 * π / 3) < arg z) (h2 : arg z ≤ 2 * π / 3) :
    airyAiD (-z) = z / 3 * (besselJ (2 / 3) (airyZeta z) - besselJ (-(2 / 3)) (airyZeta z)) ∧
    airyAiD (-z) = 1 / 2 * (z / ((√3 : ℝ) : ℂ)) * (cexp (-(π * I / 6)) * hankelH1 (2 / 3) (airyZeta z) +
        cexp (π * I / 6) * hankelH2 (2 / 3) (airyZeta z)) ∧
    airyAiD (-z) = 1 / 2 * (z / ((√3 : ℝ) : ℂ)) * (cexp (-(5 * π * I / 6)) * hankelH1 (-(2 / 3))
        (airyZeta z) + cexp (5 * π * I / 6) * hankelH2 (-(2 / 3)) (airyZeta z)) := by
  have hζ := airyZeta_ne_zero_of_ne hz
  have hπ := Real.pi_pos
  have ha := arg_airyZeta_principal hz h1 h2
  have h := dlmf_9_6_7_L (log z)
  simp only [half_cpow_div_three hz, cexp_half_log hz, Complex.exp_log hz, airyLogZeta_log hz h1 h2,
      besselIL_log _ hζ, besselJL_log _ hζ, besselKL_log _ hζ, hankelH1L_log _ hζ, hankelH2L_log _ hζ] at h
  exact h

/-- **DLMF 9.6.8**, principal values, `ζ = ⅔z^{3/2}` (`airyZeta`), `−⅔π < ph z ≤ ⅔π`. -/
theorem dlmf_9_6_8 {z : ℂ} (hz : z ≠ 0) (h1 : -(2 * π / 3) < arg z) (h2 : arg z ≤ 2 * π / 3) :
    airyBi (-z) = (z / 3) ^ (1 / 2 : ℂ) * (besselJ (-(1 / 3)) (airyZeta z) - besselJ (1 / 3) (airyZeta z)) ∧
    airyBi (-z) = 1 / 2 * (z / 3) ^ (1 / 2 : ℂ) * (cexp (2 * π * I / 3) * hankelH1 (1 / 3) (airyZeta z) +
        cexp (-(2 * π * I / 3)) * hankelH2 (1 / 3) (airyZeta z)) ∧
    airyBi (-z) = 1 / 2 * (z / 3) ^ (1 / 2 : ℂ) * (cexp (π * I / 3) * hankelH1 (-(1 / 3)) (airyZeta z) +
        cexp (-(π * I / 3)) * hankelH2 (-(1 / 3)) (airyZeta z)) := by
  have hζ := airyZeta_ne_zero_of_ne hz
  have hπ := Real.pi_pos
  have ha := arg_airyZeta_principal hz h1 h2
  have h := dlmf_9_6_8_L (log z)
  simp only [half_cpow_div_three hz, cexp_half_log hz, Complex.exp_log hz, airyLogZeta_log hz h1 h2,
      besselIL_log _ hζ, besselJL_log _ hζ, besselKL_log _ hζ, hankelH1L_log _ hζ, hankelH2L_log _ hζ] at h
  exact h

/-- **DLMF 9.6.9**, principal values, `ζ = ⅔z^{3/2}` (`airyZeta`), `−⅔π < ph z ≤ ⅔π`. -/
theorem dlmf_9_6_9 {z : ℂ} (hz : z ≠ 0) (h1 : -(2 * π / 3) < arg z) (h2 : arg z ≤ 2 * π / 3) :
    airyBiD (-z) = (z / ((√3 : ℝ) : ℂ)) * (besselJ (-(2 / 3)) (airyZeta z) + besselJ (2 / 3) (airyZeta z)) ∧
    airyBiD (-z) = 1 / 2 * (z / ((√3 : ℝ) : ℂ)) * (cexp (π * I / 3) * hankelH1 (2 / 3) (airyZeta z) + cexp
        (-(π * I / 3)) * hankelH2 (2 / 3) (airyZeta z)) ∧
    airyBiD (-z) = 1 / 2 * (z / ((√3 : ℝ) : ℂ)) * (cexp (-(π * I / 3)) * hankelH1 (-(2 / 3)) (airyZeta z) +
        cexp (π * I / 3) * hankelH2 (-(2 / 3)) (airyZeta z)) := by
  have hζ := airyZeta_ne_zero_of_ne hz
  have hπ := Real.pi_pos
  have ha := arg_airyZeta_principal hz h1 h2
  have h := dlmf_9_6_9_L (log z)
  simp only [half_cpow_div_three hz, cexp_half_log hz, Complex.exp_log hz, airyLogZeta_log hz h1 h2,
      besselIL_log _ hζ, besselJL_log _ hζ, besselKL_log _ hζ, hankelH1L_log _ hζ, hankelH2L_log _ hζ] at h
  exact h

/-! ### 9.6.10–9.6.20 -/

/-- **DLMF 9.6.10**: `z = (3ζ/2)^{2/3}`. -/
noncomputable def airyZOf (ζ : ℂ) : ℂ := (3 / 2 * ζ) ^ (2 / 3 : ℂ)

theorem airyZOf_eq {ζ : ℂ} (hζ : ζ ≠ 0) :
    airyZOf ζ = cexp (2 / 3 * (log ζ + Real.log (3 / 2))) := by
  rw [airyZOf, cpow_def_of_ne_zero (mul_ne_zero (by norm_num) hζ),
    show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring, log_ofReal_mul (by norm_num) hζ]
  congr 1; ring

theorem airyLogZeta_of {ζ : ℂ} : airyLogZeta (2 / 3 * (log ζ + Real.log (3 / 2))) = log ζ := by
  rw [airyLogZeta, Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
  push_cast; ring

theorem airyW_im (ζ : ℂ) : (2 / 3 * (log ζ + Real.log (3 / 2)) : ℂ).im = 2 / 3 * arg ζ := by
  rw [show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by push_cast; ring, im_ofReal_mul, add_im, ofReal_im, add_zero,
      log_im]

theorem log_airyZOf {ζ : ℂ} (hζ : ζ ≠ 0) :
    log (airyZOf ζ) = 2 / 3 * (log ζ + Real.log (3 / 2)) := by
  have hπ := Real.pi_pos
  have h1 := neg_pi_lt_arg ζ
  have h2 := arg_le_pi ζ
  rw [airyZOf_eq hζ, Complex.log_exp] <;> rw [airyW_im] <;> linarith

theorem airyZOf_ne_zero {ζ : ℂ} (hζ : ζ ≠ 0) : airyZOf ζ ≠ 0 := by
  rw [airyZOf_eq hζ]; exact Complex.exp_ne_zero _

/-- 9.6.10 inverts 9.6.1: `ζ = ⅔z^{3/2}` for `z = (3ζ/2)^{2/3}`; and conversely for `−⅔π < ph z ≤ ⅔π`. -/
theorem dlmf_9_6_10 : (∀ ζ : ℂ, ζ ≠ 0 → airyZeta (airyZOf ζ) = ζ) ∧
    ∀ z : ℂ, z ≠ 0 → -(2 * π / 3) < arg z → arg z ≤ 2 * π / 3 → airyZOf (airyZeta z) = z := by
  constructor
  · intro ζ hζ
    rw [airyZeta_eq_cexp (airyZOf_ne_zero hζ), log_airyZOf hζ, airyLogZeta_of, Complex.exp_log hζ]
  · intro z hz h1 h2
    rw [airyZOf_eq (airyZeta_ne_zero_of_ne hz), ← airyLogZeta_log hz h1 h2, airyLogZeta,
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
    conv_rhs => rw [← Complex.exp_log hz]
    congr 1; push_cast; ring

theorem sqrt3_mul_cexp {ζ : ℂ} (hζ : ζ ≠ 0) :
    ((√3 : ℝ) : ℂ) * cexp (-(2 / 3 * (log ζ + Real.log (3 / 2)) / 2)) = (3 / airyZOf ζ) ^ (1 / 2 : ℂ) := by
  have h0 := airyZOf_ne_zero hζ
  have hπ := Real.pi_pos
  have ha : arg (airyZOf ζ) ≠ π := by
    rw [← log_im, log_airyZOf hζ, airyW_im]
    have := arg_le_pi ζ
    intro h; linarith
  rw [cpow_def_of_ne_zero (div_ne_zero (by norm_num) h0),
    show 3 / airyZOf ζ = ((3 : ℝ) : ℂ) * (airyZOf ζ)⁻¹ by push_cast; rw [div_eq_mul_inv],
    log_ofReal_mul (by norm_num) (inv_ne_zero h0), Complex.log_inv _ ha, log_airyZOf hζ,
        ← cexp_half_log_three,
    ← Complex.exp_add]
  congr 1; ring

theorem sqrt3_mul_cexp' {ζ : ℂ} (hζ : ζ ≠ 0) :
    ((√3 : ℝ) : ℂ) * cexp (-(2 / 3 * (log ζ + Real.log (3 / 2)))) = ((√3 : ℝ) : ℂ) / airyZOf ζ := by
  rw [airyZOf_eq hζ, Complex.exp_neg]; exact (div_eq_mul_inv _ _).symm

/-- **DLMF 9.6.11**, principal values, every `ζ ≠ 0`, `z = airyZOf ζ` (9.6.10). -/
theorem dlmf_9_6_11 {ζ : ℂ} (hζ : ζ ≠ 0) :
    besselJ (1 / 3) ζ = 1 / 2 * (3 / airyZOf ζ) ^ (1 / 2 : ℂ) * (((√3 : ℝ) : ℂ) * airyAi (-airyZOf ζ) -
        airyBi (-airyZOf ζ)) ∧
    besselJ (-(1 / 3)) ζ = 1 / 2 * (3 / airyZOf ζ) ^ (1 / 2 : ℂ) * (((√3 : ℝ) : ℂ) * airyAi (-airyZOf ζ) +
        airyBi (-airyZOf ζ)) := by
  have h := dlmf_9_6_11_L (2 / 3 * (log ζ + Real.log (3 / 2)))
  simp only [airyLogZeta_of, sqrt3_mul_cexp hζ, sqrt3_mul_cexp' hζ, ← airyZOf_eq hζ, besselIL_log _ hζ,
      besselJL_log _ hζ,
    besselKL_log _ hζ, hankelH1L_log _ hζ, hankelH2L_log _ hζ] at h
  exact h

/-- **DLMF 9.6.12**, principal values, every `ζ ≠ 0`, `z = airyZOf ζ` (9.6.10). -/
theorem dlmf_9_6_12 {ζ : ℂ} (hζ : ζ ≠ 0) :
    besselJ (2 / 3) ζ = 1 / 2 * (((√3 : ℝ) : ℂ) / airyZOf ζ) * (((√3 : ℝ) : ℂ) * airyAiD (-airyZOf ζ) +
        airyBiD (-airyZOf ζ)) ∧
    besselJ (-(2 / 3)) ζ = 1 / 2 * (((√3 : ℝ) : ℂ) / airyZOf ζ) * (-(((√3 : ℝ) : ℂ) * airyAiD
        (-airyZOf ζ)) + airyBiD (-airyZOf ζ)) := by
  have h := dlmf_9_6_12_L (2 / 3 * (log ζ + Real.log (3 / 2)))
  simp only [airyLogZeta_of, sqrt3_mul_cexp hζ, sqrt3_mul_cexp' hζ, ← airyZOf_eq hζ, besselIL_log _ hζ,
      besselJL_log _ hζ,
    besselKL_log _ hζ, hankelH1L_log _ hζ, hankelH2L_log _ hζ] at h
  exact h

/-- **DLMF 9.6.13**, principal values, every `ζ ≠ 0`, `z = airyZOf ζ` (9.6.10). -/
theorem dlmf_9_6_13 {ζ : ℂ} (hζ : ζ ≠ 0) :
    besselI (1 / 3) ζ = 1 / 2 * (3 / airyZOf ζ) ^ (1 / 2 : ℂ) * (-(((√3 : ℝ) : ℂ) * airyAi (airyZOf ζ)) +
        airyBi (airyZOf ζ)) ∧
    besselI (-(1 / 3)) ζ = 1 / 2 * (3 / airyZOf ζ) ^ (1 / 2 : ℂ) * (((√3 : ℝ) : ℂ) * airyAi (airyZOf ζ) +
        airyBi (airyZOf ζ)) := by
  have h := dlmf_9_6_13_L (2 / 3 * (log ζ + Real.log (3 / 2)))
  simp only [airyLogZeta_of, sqrt3_mul_cexp hζ, sqrt3_mul_cexp' hζ, ← airyZOf_eq hζ, besselIL_log _ hζ,
      besselJL_log _ hζ,
    besselKL_log _ hζ, hankelH1L_log _ hζ, hankelH2L_log _ hζ] at h
  exact h

/-- **DLMF 9.6.14**, principal values, every `ζ ≠ 0`, `z = airyZOf ζ` (9.6.10). -/
theorem dlmf_9_6_14 {ζ : ℂ} (hζ : ζ ≠ 0) :
    besselI (2 / 3) ζ = 1 / 2 * (((√3 : ℝ) : ℂ) / airyZOf ζ) * (((√3 : ℝ) : ℂ) * airyAiD (airyZOf ζ) +
        airyBiD (airyZOf ζ)) ∧
    besselI (-(2 / 3)) ζ = 1 / 2 * (((√3 : ℝ) : ℂ) / airyZOf ζ) * (-(((√3 : ℝ) : ℂ) * airyAiD
        (airyZOf ζ)) + airyBiD (airyZOf ζ)) := by
  have h := dlmf_9_6_14_L (2 / 3 * (log ζ + Real.log (3 / 2)))
  simp only [airyLogZeta_of, sqrt3_mul_cexp hζ, sqrt3_mul_cexp' hζ, ← airyZOf_eq hζ, besselIL_log _ hζ,
      besselJL_log _ hζ,
    besselKL_log _ hζ, hankelH1L_log _ hζ, hankelH2L_log _ hζ] at h
  exact h

/-- **DLMF 9.6.15**, principal values, every `ζ ≠ 0`, `z = airyZOf ζ` (9.6.10). -/
theorem dlmf_9_6_15 {ζ : ℂ} (hζ : ζ ≠ 0) :
    besselK (1 / 3) ζ = π * (3 / airyZOf ζ) ^ (1 / 2 : ℂ) * airyAi (airyZOf ζ) ∧
    besselK (-(1 / 3)) ζ = π * (3 / airyZOf ζ) ^ (1 / 2 : ℂ) * airyAi (airyZOf ζ) := by
  have h := dlmf_9_6_15_L (2 / 3 * (log ζ + Real.log (3 / 2)))
  simp only [airyLogZeta_of, sqrt3_mul_cexp hζ, sqrt3_mul_cexp' hζ, ← airyZOf_eq hζ, besselIL_log _ hζ,
      besselJL_log _ hζ,
    besselKL_log _ hζ, hankelH1L_log _ hζ, hankelH2L_log _ hζ] at h
  exact h

/-- **DLMF 9.6.16**, principal values, every `ζ ≠ 0`, `z = airyZOf ζ` (9.6.10). -/
theorem dlmf_9_6_16 {ζ : ℂ} (hζ : ζ ≠ 0) :
    besselK (2 / 3) ζ = -(π * (((√3 : ℝ) : ℂ) / airyZOf ζ) * airyAiD (airyZOf ζ)) ∧
    besselK (-(2 / 3)) ζ = -(π * (((√3 : ℝ) : ℂ) / airyZOf ζ) * airyAiD (airyZOf ζ)) := by
  have h := dlmf_9_6_16_L (2 / 3 * (log ζ + Real.log (3 / 2)))
  simp only [airyLogZeta_of, sqrt3_mul_cexp hζ, sqrt3_mul_cexp' hζ, ← airyZOf_eq hζ, besselIL_log _ hζ,
      besselJL_log _ hζ,
    besselKL_log _ hζ, hankelH1L_log _ hζ, hankelH2L_log _ hζ] at h
  exact h

/-- **DLMF 9.6.17**, principal values, every `ζ ≠ 0`, `z = airyZOf ζ` (9.6.10). -/
theorem dlmf_9_6_17 {ζ : ℂ} (hζ : ζ ≠ 0) :
    hankelH1 (1 / 3) ζ = cexp (-(π * I / 3)) * hankelH1 (-(1 / 3)) ζ ∧
    hankelH1 (1 / 3) ζ = cexp (-(π * I / 6)) * (3 / airyZOf ζ) ^ (1 / 2 : ℂ) * (airyAi (-airyZOf ζ) - I *
        airyBi (-airyZOf ζ)) := by
  have h := dlmf_9_6_17_L (2 / 3 * (log ζ + Real.log (3 / 2)))
  simp only [airyLogZeta_of, sqrt3_mul_cexp hζ, sqrt3_mul_cexp' hζ, ← airyZOf_eq hζ, besselIL_log _ hζ,
      besselJL_log _ hζ,
    besselKL_log _ hζ, hankelH1L_log _ hζ, hankelH2L_log _ hζ] at h
  exact h

/-- **DLMF 9.6.18**, principal values, every `ζ ≠ 0`, `z = airyZOf ζ` (9.6.10). -/
theorem dlmf_9_6_18 {ζ : ℂ} (hζ : ζ ≠ 0) :
    hankelH1 (2 / 3) ζ = cexp (-(2 * π * I / 3)) * hankelH1 (-(2 / 3)) ζ ∧
    hankelH1 (2 / 3) ζ = cexp (π * I / 6) * (((√3 : ℝ) : ℂ) / airyZOf ζ) * (airyAiD (-airyZOf ζ) - I *
        airyBiD (-airyZOf ζ)) := by
  have h := dlmf_9_6_18_L (2 / 3 * (log ζ + Real.log (3 / 2)))
  simp only [airyLogZeta_of, sqrt3_mul_cexp hζ, sqrt3_mul_cexp' hζ, ← airyZOf_eq hζ, besselIL_log _ hζ,
      besselJL_log _ hζ,
    besselKL_log _ hζ, hankelH1L_log _ hζ, hankelH2L_log _ hζ] at h
  exact h

/-- **DLMF 9.6.19**, principal values, every `ζ ≠ 0`, `z = airyZOf ζ` (9.6.10). -/
theorem dlmf_9_6_19 {ζ : ℂ} (hζ : ζ ≠ 0) :
    hankelH2 (1 / 3) ζ = cexp (π * I / 3) * hankelH2 (-(1 / 3)) ζ ∧
    hankelH2 (1 / 3) ζ = cexp (π * I / 6) * (3 / airyZOf ζ) ^ (1 / 2 : ℂ) * (airyAi (-airyZOf ζ) + I *
        airyBi (-airyZOf ζ)) := by
  have h := dlmf_9_6_19_L (2 / 3 * (log ζ + Real.log (3 / 2)))
  simp only [airyLogZeta_of, sqrt3_mul_cexp hζ, sqrt3_mul_cexp' hζ, ← airyZOf_eq hζ, besselIL_log _ hζ,
      besselJL_log _ hζ,
    besselKL_log _ hζ, hankelH1L_log _ hζ, hankelH2L_log _ hζ] at h
  exact h

/-- **DLMF 9.6.20**, principal values, every `ζ ≠ 0`, `z = airyZOf ζ` (9.6.10). -/
theorem dlmf_9_6_20 {ζ : ℂ} (hζ : ζ ≠ 0) :
    hankelH2 (2 / 3) ζ = cexp (2 * π * I / 3) * hankelH2 (-(2 / 3)) ζ ∧
    hankelH2 (2 / 3) ζ = cexp (-(π * I / 6)) * (((√3 : ℝ) : ℂ) / airyZOf ζ) * (airyAiD (-airyZOf ζ) + I *
        airyBiD (-airyZOf ζ)) := by
  have h := dlmf_9_6_20_L (2 / 3 * (log ζ + Real.log (3 / 2)))
  simp only [airyLogZeta_of, sqrt3_mul_cexp hζ, sqrt3_mul_cexp' hζ, ← airyZOf_eq hζ, besselIL_log _ hζ,
      besselJL_log _ hζ,
    besselKL_log _ hζ, hankelH1L_log _ hζ, hankelH2L_log _ hζ] at h
  exact h

/-! ### 9.6.23–9.6.26 -/

theorem two_mul_add_ne {ν : ℂ} (a : ℤ) (ha : ¬ (3 : ℤ) ∣ a) (h : 2 * ν + 1 = a / 3) (n : ℕ) :
    2 * ν + 1 ≠ -n := by
  rw [h]; have := third_ne_int a ha (-n); push_cast at this; exact this

/-- `f, g, f′, g′` through Kummer's `M`, for either `ζ` with `ζ² = (4/9)z³`. -/
theorem airy_kummer {z ζ : ℂ} (h : ζ ^ 2 = 4 / 9 * z ^ 3) :
    airyF z = cexp (-ζ) * kummerM (1 / 6) (1 / 3) (2 * ζ) ∧
    airyG z = z * (cexp (-ζ) * kummerM (5 / 6) (5 / 3) (2 * ζ)) ∧
    airyFD z = z ^ 2 / 2 * (cexp (-ζ) * kummerM (7 / 6) (7 / 3) (2 * ζ)) ∧
    airyGD z = cexp (-ζ) * kummerM (-(1 / 6)) (-(1 / 3)) (2 * ζ) := by
  have hu : 1 / 4 * (-I * ζ) ^ 2 = -(z ^ 3 / 9) := by linear_combination (-1 / 4) * h + ζ ^ 2 / 4 * I_sq
  have e1 : -I * (-I * ζ) = -ζ := by linear_combination ζ * I_sq
  have e2 : 2 * I * (-I * ζ) = 2 * ζ := by linear_combination (-2 * ζ) * I_sq
  have k1 := gamma_mul_besselE_eq (ν := -(1 / 3)) (two_mul_add_ne 1 (by decide) (by push_cast; ring)) (-I * ζ)
  have k2 := gamma_mul_besselE_eq (ν := 1 / 3) (two_mul_add_ne 5 (by decide) (by push_cast; ring)) (-I * ζ)
  have k3 := gamma_mul_besselE_eq (ν := 2 / 3) (two_mul_add_ne 7 (by decide) (by push_cast; ring)) (-I * ζ)
  have k4 := gamma_mul_besselE_eq (ν := -(2 / 3)) (two_mul_add_ne (-1) (by decide) (by push_cast; ring))
      (-I * ζ)
  rw [e1, e2] at k1 k2 k3 k4
  norm_num at k1 k2 k3 k4
  rw [airyF_eq_besselE hu, airyG_eq_besselE hu, airyFD_eq_besselE hu, airyGD_eq_besselE hu]
  have g : Gamma (5 / 3) = 2 / 3 * Gamma (2 / 3) := by
    rw [show (5 / 3 : ℂ) = 2 / 3 + 1 by norm_num, Complex.Gamma_add_one _ (by norm_num)]
  rw [g] at k3
  norm_num
  refine ⟨k1, Or.inl k2, ?_, k4⟩
  linear_combination z ^ 2 / 2 * k3

theorem three_pow_sixth (n : ℤ) (a : ℂ) (h : a = 1 / 6 * n) : (3 : ℂ) ^ a = ((3 : ℂ) ^ (1 / 6 : ℂ)) ^ n := by
  rw [h, cpow_mul_int]

theorem two_pow_third (n : ℤ) (a : ℂ) (h : a = 1 / 3 * n) : (2 : ℂ) ^ a = ((2 : ℂ) ^ (1 / 3 : ℂ)) ^ n := by
  rw [h, cpow_mul_int]

theorem sqrt3_eq_cpow : ((√3 : ℝ) : ℂ) = ((3 : ℂ) ^ (1 / 6 : ℂ)) ^ (3 : ℤ) := by
  rw [← three_pow_sixth 3 (1 / 2) (by push_cast; norm_num), ← cexp_half_log_three,
    cpow_def_of_ne_zero (by norm_num),
    show log (3 : ℂ) = (Real.log 3 : ℂ) by rw [ofReal_log (by norm_num)]; norm_num]
  congr 1; ring

theorem cexp_mul_airyLogZeta (a w : ℂ) :
    cexp (a * airyLogZeta w) = cexp (3 / 2 * a * w) * (2 ^ a * 3 ^ (-a)) := by
  rw [airyLogZeta, Real.log_div (by norm_num) (by norm_num), cpow_def_of_ne_zero (by norm_num),
    cpow_def_of_ne_zero (by norm_num), ← Complex.exp_add, ← Complex.exp_add,
    show log (3 : ℂ) = (Real.log 3 : ℂ) by rw [ofReal_log (by norm_num)]; norm_num,
    show log (2 : ℂ) = (Real.log 2 : ℂ) by rw [ofReal_log (by norm_num)]; norm_num]
  congr 1; push_cast; ring

theorem three_sixth_facts : (3 : ℂ) ^ (1 / 6 : ℂ) ≠ 0 ∧ ((3 : ℂ) ^ (1 / 6 : ℂ)) ^ 6 = 3 ∧
    (2 : ℂ) ^ (1 / 3 : ℂ) ≠ 0 ∧ ((2 : ℂ) ^ (1 / 3 : ℂ)) ^ 3 = 2 := by
  refine ⟨by simp [cpow_eq_zero_iff], ?_, by simp [cpow_eq_zero_iff], ?_⟩
  · rw [← cpow_nat_mul]; norm_num
  · rw [← cpow_nat_mul]; norm_num

/-- **DLMF 9.6.25** for all phases (`z = eʷ`, `ζ^{2/3} = e^{⅔ ln ζ}`). -/
theorem dlmf_9_6_25_L (w : ℂ) : airyBi (cexp w) =
    1 / (3 ^ (1 / 6 : ℂ) * Gamma (2 / 3)) * cexp (-cexp (airyLogZeta w)) *
      kummerM (1 / 6) (1 / 3) (2 * cexp (airyLogZeta w)) +
    3 ^ (5 / 6 : ℂ) / (2 ^ (2 / 3 : ℂ) * Gamma (1 / 3)) * cexp (2 / 3 * airyLogZeta w) *
      cexp (-cexp (airyLogZeta w)) * kummerM (5 / 6) (5 / 3) (2 * cexp (airyLogZeta w)) := by
  obtain ⟨k1, k2, -, -⟩ := airy_kummer (airyLogZeta_sq w)
  obtain ⟨t0, t6, τ0, τ3⟩ := three_sixth_facts
  have g1 : Gamma (1 / 3) ≠ 0 := by
    have := Gamma_ratCast_ne_zero (x := 1 / 3) (by norm_num); push_cast at this; exact this
  have g2 : Gamma (2 / 3) ≠ 0 := by
    have := Gamma_ratCast_ne_zero (x := 2 / 3) (by norm_num); push_cast at this; exact this
  rw [airyBi, k1, k2, c₁_cast, c₂_cast, cexp_mul_airyLogZeta, sqrt3_eq_cpow,
    three_pow_sixth (-4) (-(2 / 3)) (by push_cast; norm_num), three_pow_sixth (-2) (-(1 / 3))
        (by push_cast; norm_num),
    three_pow_sixth 5 (5 / 6) (by push_cast; norm_num), two_pow_third 2 (2 / 3) (by push_cast; norm_num),
    show (3 / 2 * (2 / 3) * w : ℂ) = w by ring]
  generalize (3 : ℂ) ^ (1 / 6 : ℂ) = t at *
  generalize (2 : ℂ) ^ (1 / 3 : ℂ) = τ at *
  simp only [zpow_neg, zpow_ofNat]
  field_simp

/-- **DLMF 9.6.26** for all phases. -/
theorem dlmf_9_6_26_L (w : ℂ) : airyBiD (cexp w) =
    3 ^ (1 / 6 : ℂ) / Gamma (1 / 3) * cexp (-cexp (airyLogZeta w)) *
      kummerM (-(1 / 6)) (-(1 / 3)) (2 * cexp (airyLogZeta w)) +
    3 ^ (7 / 6 : ℂ) / (2 ^ (7 / 3 : ℂ) * Gamma (2 / 3)) * cexp (4 / 3 * airyLogZeta w) *
      cexp (-cexp (airyLogZeta w)) * kummerM (7 / 6) (7 / 3) (2 * cexp (airyLogZeta w)) := by
  obtain ⟨-, -, k1, k2⟩ := airy_kummer (airyLogZeta_sq w)
  obtain ⟨t0, t6, τ0, τ3⟩ := three_sixth_facts
  have g1 : Gamma (1 / 3) ≠ 0 := by
    have := Gamma_ratCast_ne_zero (x := 1 / 3) (by norm_num); push_cast at this; exact this
  have g2 : Gamma (2 / 3) ≠ 0 := by
    have := Gamma_ratCast_ne_zero (x := 2 / 3) (by norm_num); push_cast at this; exact this
  have hw : cexp (2 * w) = cexp w ^ 2 := by rw [← Complex.exp_nat_mul]; norm_num
  rw [airyBiD, k1, k2, c₁_cast, c₂_cast, cexp_mul_airyLogZeta, sqrt3_eq_cpow,
    three_pow_sixth (-4) (-(2 / 3)) (by push_cast; norm_num), three_pow_sixth (-2) (-(1 / 3))
        (by push_cast; norm_num),
    three_pow_sixth 7 (7 / 6) (by push_cast; norm_num), three_pow_sixth (-8) (-(4 / 3))
        (by push_cast; norm_num),
    two_pow_third 4 (4 / 3) (by push_cast; norm_num), two_pow_third 7 (7 / 3) (by push_cast; norm_num),
    show (3 / 2 * (4 / 3) * w : ℂ) = 2 * w by ring, hw]
  generalize (3 : ℂ) ^ (1 / 6 : ℂ) = t at *
  generalize (2 : ℂ) ^ (1 / 3 : ℂ) = τ at *
  simp only [zpow_neg, zpow_ofNat]
  field_simp
  rw [τ3]; ring

section principal

variable {z : ℂ} (hz : z ≠ 0) (h1 : -(2 * π / 3) < arg z) (h2 : arg z ≤ 2 * π / 3)

include hz h1 h2

theorem airyZeta_cpow (a : ℂ) : cexp (a * airyLogZeta (log z)) = airyZeta z ^ a := by
  rw [airyLogZeta_log hz h1 h2, cpow_def_of_ne_zero (airyZeta_ne_zero_of_ne hz), mul_comm]

/-- **DLMF 9.6.25**, principal values, `−⅔π < ph z ≤ ⅔π`. -/
theorem dlmf_9_6_25 : airyBi z =
    1 / (3 ^ (1 / 6 : ℂ) * Gamma (2 / 3)) * cexp (-airyZeta z) * kummerM (1 / 6) (1 / 3) (2 * airyZeta z) +
    3 ^ (5 / 6 : ℂ) / (2 ^ (2 / 3 : ℂ) * Gamma (1 / 3)) * airyZeta z ^ (2 / 3 : ℂ) * cexp (-airyZeta z) *
      kummerM (5 / 6) (5 / 3) (2 * airyZeta z) := by
  have h := dlmf_9_6_25_L (log z)
  rwa [Complex.exp_log hz, airyZeta_cpow hz h1 h2, ← airyZeta_eq_cexp hz] at h

/-- **DLMF 9.6.26**, principal values, `−⅔π < ph z ≤ ⅔π`. -/
theorem dlmf_9_6_26 : airyBiD z =
    3 ^ (1 / 6 : ℂ) / Gamma (1 / 3) * cexp (-airyZeta z) * kummerM (-(1 / 6)) (-(1 / 3)) (2 * airyZeta z) +
    3 ^ (7 / 6 : ℂ) / (2 ^ (7 / 3 : ℂ) * Gamma (2 / 3)) * airyZeta z ^ (4 / 3 : ℂ) * cexp (-airyZeta z) *
      kummerM (7 / 6) (7 / 3) (2 * airyZeta z) := by
  have h := dlmf_9_6_26_L (log z)
  rwa [Complex.exp_log hz, airyZeta_cpow hz h1 h2, ← airyZeta_eq_cexp hz] at h

/-- `z^{b}M_{0,μ}(2ζ) = z^{b + (3/2)(½+μ)}(4/3)^{½+μ}e^{−ζ}M(½+μ, 1+2μ, 2ζ)`. -/
theorem cpow_mul_whittakerM (b μ : ℂ) : z ^ b * whittakerM 0 μ (2 * airyZeta z) =
    z ^ (b + 3 / 2 * (1 / 2 + μ)) * (2 ^ (2 * (1 / 2 + μ)) * 3 ^ (-(1 / 2 + μ))) * (cexp (-airyZeta z) *
      kummerM (1 / 2 + μ) (1 + 2 * μ) (2 * airyZeta z)) := by
  have hζ := airyZeta_ne_zero_of_ne hz
  have e : (2 * airyZeta z) ^ (1 / 2 + μ) =
      z ^ (3 / 2 * (1 / 2 + μ)) * (2 ^ (2 * (1 / 2 + μ)) * 3 ^ (-(1 / 2 + μ))) := by
    have hl : log (2 * airyZeta z) = log 2 + log (airyZeta z) := by
      have h := log_ofReal_mul (r := 2) (by norm_num) hζ
      rwa [ofReal_log (by norm_num), ofReal_ofNat] at h
    have e0 : (2 * airyZeta z) ^ (1 / 2 + μ) = 2 ^ (1 / 2 + μ) * airyZeta z ^ (1 / 2 + μ) := by
      rw [cpow_def_of_ne_zero (mul_ne_zero two_ne_zero hζ), hl, add_mul, Complex.exp_add,
        ← cpow_def_of_ne_zero two_ne_zero, ← cpow_def_of_ne_zero hζ]
    have e3 : (2 : ℂ) ^ (2 * (1 / 2 + μ)) = 2 ^ (1 / 2 + μ) * 2 ^ (1 / 2 + μ) := by
      rw [two_mul, cpow_add _ _ two_ne_zero]
    rw [e0, ← airyZeta_cpow hz h1 h2, cexp_mul_airyLogZeta, cpow_def_of_ne_zero hz, e3, mul_comm (log z)]
    ring
  rw [whittakerM, e, cpow_add _ _ hz, sub_zero, show -(2 * airyZeta z) / 2 = -airyZeta z by ring]
  ring

/-- **DLMF 9.6.23**, principal values, `−⅔π < ph z ≤ ⅔π`. -/
theorem dlmf_9_6_23 : airyBi z =
    1 / (2 ^ (1 / 3 : ℂ) * Gamma (2 / 3)) * z ^ (-(1 / 4) : ℂ) * whittakerM 0 (-(1 / 3)) (2 * airyZeta z) +
    3 / (2 ^ (5 / 3 : ℂ) * Gamma (1 / 3)) * z ^ (-(1 / 4) : ℂ) * whittakerM 0 (1 / 3) (2 * airyZeta z) := by
  obtain ⟨k1, k2, -, -⟩ := airy_kummer (z := z) (ζ := airyZeta z) (by
    have := airyLogZeta_sq (log z); rwa [← airyZeta_eq_cexp hz, Complex.exp_log hz] at this)
  obtain ⟨t0, t6, τ0, τ3⟩ := three_sixth_facts
  have g1 : Gamma (1 / 3) ≠ 0 := by
    have := Gamma_ratCast_ne_zero (x := 1 / 3) (by norm_num); push_cast at this; exact this
  have g2 : Gamma (2 / 3) ≠ 0 := by
    have := Gamma_ratCast_ne_zero (x := 2 / 3) (by norm_num); push_cast at this; exact this
  rw [mul_assoc, mul_assoc, cpow_mul_whittakerM hz h1 h2, cpow_mul_whittakerM hz h1 h2]
  rw [show (-(1 / 4) + 3 / 2 * (1 / 2 + -(1 / 3)) : ℂ) = 0 by norm_num,
    show (-(1 / 4) + 3 / 2 * (1 / 2 + 1 / 3) : ℂ) = 1 by norm_num, cpow_zero, cpow_one,
    show (1 / 2 + -(1 / 3) : ℂ) = 1 / 6 by norm_num, show (1 / 2 + 1 / 3 : ℂ) = 5 / 6 by norm_num,
    show (1 + 2 * -(1 / 3) : ℂ) = 1 / 3 by norm_num, show (1 + 2 * (1 / 3) : ℂ) = 5 / 3 by norm_num,
    airyBi, k1, k2, c₁_cast, c₂_cast, sqrt3_eq_cpow,
    three_pow_sixth (-4) (-(2 / 3)) (by push_cast; norm_num), three_pow_sixth (-2) (-(1 / 3))
        (by push_cast; norm_num),
    three_pow_sixth (-1) (-(1 / 6)) (by push_cast; norm_num), three_pow_sixth (-5) (-(5 / 6))
        (by push_cast; norm_num),
    two_pow_third 1 (2 * (1 / 6)) (by push_cast; norm_num), two_pow_third 5 (2 * (5 / 6))
        (by push_cast; norm_num),
    two_pow_third 5 (5 / 3) (by push_cast; norm_num)]
  generalize (3 : ℂ) ^ (1 / 6 : ℂ) = t at *
  generalize (2 : ℂ) ^ (1 / 3 : ℂ) = τ at *
  simp only [zpow_neg, zpow_ofNat, zpow_one]
  rw [← t6]
  field_simp

/-- **DLMF 9.6.24**, principal values, `−⅔π < ph z ≤ ⅔π`. -/
theorem dlmf_9_6_24 : airyBiD z =
    2 ^ (1 / 3 : ℂ) / Gamma (1 / 3) * z ^ (1 / 4 : ℂ) * whittakerM 0 (-(2 / 3)) (2 * airyZeta z) +
    3 / (2 ^ (10 / 3 : ℂ) * Gamma (2 / 3)) * z ^ (1 / 4 : ℂ) * whittakerM 0 (2 / 3) (2 * airyZeta z) := by
  obtain ⟨-, -, k1, k2⟩ := airy_kummer (z := z) (ζ := airyZeta z) (by
    have := airyLogZeta_sq (log z); rwa [← airyZeta_eq_cexp hz, Complex.exp_log hz] at this)
  obtain ⟨t0, t6, τ0, τ3⟩ := three_sixth_facts
  have g1 : Gamma (1 / 3) ≠ 0 := by
    have := Gamma_ratCast_ne_zero (x := 1 / 3) (by norm_num); push_cast at this; exact this
  have g2 : Gamma (2 / 3) ≠ 0 := by
    have := Gamma_ratCast_ne_zero (x := 2 / 3) (by norm_num); push_cast at this; exact this
  rw [mul_assoc, mul_assoc, cpow_mul_whittakerM hz h1 h2, cpow_mul_whittakerM hz h1 h2]
  rw [show (1 / 4 + 3 / 2 * (1 / 2 + -(2 / 3)) : ℂ) = 0 by norm_num,
    show (1 / 4 + 3 / 2 * (1 / 2 + 2 / 3) : ℂ) = ((2 : ℕ) : ℂ) by push_cast; norm_num, cpow_zero,
        cpow_natCast,
    show (1 / 2 + -(2 / 3) : ℂ) = -(1 / 6) by norm_num, show (1 / 2 + 2 / 3 : ℂ) = 7 / 6 by norm_num,
    show (1 + 2 * -(2 / 3) : ℂ) = -(1 / 3) by norm_num, show (1 + 2 * (2 / 3) : ℂ) = 7 / 3 by norm_num,
    neg_neg, airyBiD, k1, k2, c₁_cast, c₂_cast, sqrt3_eq_cpow,
    three_pow_sixth (-4) (-(2 / 3)) (by push_cast; norm_num), three_pow_sixth (-2) (-(1 / 3))
        (by push_cast; norm_num),
    three_pow_sixth (-7) (-(7 / 6)) (by push_cast; norm_num),
    two_pow_third (-1) (2 * -(1 / 6)) (by push_cast; norm_num), two_pow_third 7 (2 * (7 / 6))
        (by push_cast; norm_num),
    two_pow_third 10 (10 / 3) (by push_cast; norm_num)]
  generalize (3 : ℂ) ^ (1 / 6 : ℂ) = t at *
  generalize (2 : ℂ) ^ (1 / 3 : ℂ) = τ at *
  simp only [zpow_neg, zpow_ofNat, zpow_one]
  rw [← t6]
  field_simp
  rw [τ3]; ring

end principal

end Azurite.DLMF
