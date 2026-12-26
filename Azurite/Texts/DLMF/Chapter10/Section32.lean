/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.HalfPlane
public import Azurite.Texts.DLMF.Chapter10.Section9Zeta
public import Azurite.Texts.DLMF.Chapter10.Section9MellinBarnes
public import Azurite.Texts.DLMF.Chapter10.Section9Products
public import Azurite.Texts.DLMF.Chapter10.Section22WSTail
public import Azurite.Texts.DLMF.Chapter10.Section31

@[expose] public section

/-!
# DLMF §10.32: Integral representations (modified Bessel functions), stage A

The formulas that follow from §10.9 by rotation (`besselI_eq_of_besselJ`: a formula
`J_ν(iz) = (½iz)^ν P` gives `I_ν(z) = (½z)^ν P`), or from §9's loops:

* 10.32.1, 10.32.2 (Poisson) from 10.9.4; 10.32.3 from 10.9.2; 10.32.4 from 10.9.13 with its `z = 0`;
* 10.32.5 from 10.9.3 by 10.27.8, for every `z ≠ 0`;
* 10.32.8–10.32.10 from `Section32K`; 10.32.10 is continued to `|ph z| < ¼π`;
* 10.32.12 from the Schläfli loop, 10.32.13 from 10.9.24;
* 10.32.15 from 10.9.26.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### Tools -/

/-- Rotation: `J_ν(iz) = (½iz)^ν P` gives `I_ν(z) = (½z)^ν P`. -/
theorem besselI_eq_of_besselJ {ν z P : ℂ} (h : besselJ ν (I * z) = (1 / 2 * (I * z)) ^ ν * P) :
    besselI ν z = (1 / 2 * z) ^ ν * P := by
  rw [besselI_eq_mul_besselE]
  rw [besselJ_eq_mul_besselE] at h
  by_cases hν : ν = 0
  · subst hν; simpa using h
  by_cases hz : z = 0
  · subst hz; simp [zero_cpow hν]
  · have h0 : (1 / 2 * (I * z)) ^ ν ≠ 0 := half_cpow_ne_zero (mul_ne_zero I_ne_zero hz) ν
    rw [mul_left_cancel₀ h0 h]

theorem intervalIntegrable_log_sin_ofReal (b : ℝ) :
    IntervalIntegrable (fun θ => ((Real.log (Real.sin θ) : ℝ) : ℂ)) volume 0 b := by
  have h : IntervalIntegrable (fun θ => Real.log (Real.sin θ)) volume 0 b := intervalIntegrable_log_sin
  exact ⟨h.1.ofReal, h.2.ofReal⟩

theorem cos_I_mul_mul (z : ℂ) (c : ℂ) : cos (I * z * c) = cosh (z * c) := by
  rw [← Complex.cos_mul_I]; congr 1; ring

theorem intervalIntegrable_sin_rpow_pi {p : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun θ : ℝ => Real.sin θ ^ p) volume 0 π := by
  have h := intervalIntegrable_sin_rpow hp
  have h2 := h.comp_sub_left π
  rw [sub_zero, show π - π / 2 = π / 2 by ring] at h2
  refine h.trans (h2.symm.congr fun θ _ => ?_)
  simp only [Real.sin_pi_sub]

theorem integral_reflect_pi (f : ℝ → ℂ) :
    ∫ θ in (0 : ℝ)..π, f (π - θ) = ∫ θ in (0 : ℝ)..π, f θ := by
  rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]

/-! ### 10.32.1, 10.32.2 -/

theorem intervalIntegrable_exp_cos_sin {ν : ℂ} (hν : -1 / 2 < ν.re) (z : ℂ) :
    IntervalIntegrable (fun θ : ℝ => cexp (z * Real.cos θ) * ((Real.sin θ : ℝ) : ℂ) ^ (2 * ν))
      volume 0 π := by
  have hp : -1 < (2 * ν).re := by simp; linarith
  refine ((intervalIntegrable_sin_rpow_pi hp).const_mul (Real.exp ‖z‖)).mono_fun' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with θ hθ
  rw [uIoc_of_le Real.pi_pos.le] at hθ
  rw [norm_mul, norm_exp]
  refine mul_le_mul (Real.exp_le_exp.2 ?_) (norm_ofReal_cpow_le
    (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2) _) (norm_nonneg _) (Real.exp_pos _).le
  refine (re_le_norm _).trans ?_
  rw [norm_mul, norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg z) (Real.abs_cos_le_one θ)

/-- **DLMF 10.32.2**, first form (`±z` by `z ↦ −z` in the integral): for `ℜν > −½`,
`I_ν(z) = (½z)^ν/(π^{1/2} Γ(ν+½)) ∫₀^π e^{±z cos θ} (sin θ)^{2ν} dθ`. -/
theorem dlmf_10_32_2_theta {ν : ℂ} (hν : -1 / 2 < ν.re) (z : ℂ) :
    besselI ν z = (1 / 2 * z) ^ ν / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) *
        ∫ θ in (0 : ℝ)..π, cexp (z * Real.cos θ) * ((Real.sin θ : ℝ) : ℂ) ^ (2 * ν) ∧
    besselI ν z = (1 / 2 * z) ^ ν / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) *
        ∫ θ in (0 : ℝ)..π, cexp (-(z * Real.cos θ)) * ((Real.sin θ : ℝ) : ℂ) ^ (2 * ν) := by
  set A := ∫ θ in (0 : ℝ)..π, cexp (z * Real.cos θ) * ((Real.sin θ : ℝ) : ℂ) ^ (2 * ν) with hA
  set B := ∫ θ in (0 : ℝ)..π, cexp (-(z * Real.cos θ)) * ((Real.sin θ : ℝ) : ℂ) ^ (2 * ν) with hB
  have hAB : B = A := by
    rw [hA, ← integral_reflect_pi]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [Real.cos_pi_sub, Real.sin_pi_sub, ofReal_neg, mul_neg]
  have hsum : ∫ θ in (0 : ℝ)..π, cos (I * z * Real.cos θ) * ((Real.sin θ : ℝ) : ℂ) ^ (2 * ν) = A := by
    have h1 := intervalIntegrable_exp_cos_sin hν z
    have h2 := intervalIntegrable_exp_cos_sin hν (-z)
    simp only [neg_mul] at h2
    have h3 := intervalIntegral.integral_add h1 h2
    rw [← hA, ← hB, hAB] at h3
    have h4 : ∫ θ in (0 : ℝ)..π, cos (I * z * Real.cos θ) * ((Real.sin θ : ℝ) : ℂ) ^ (2 * ν) =
        1 / 2 * ∫ θ in (0 : ℝ)..π, (cexp (z * Real.cos θ) * ((Real.sin θ : ℝ) : ℂ) ^ (2 * ν) +
          cexp (-(z * Real.cos θ)) * ((Real.sin θ : ℝ) : ℂ) ^ (2 * ν)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [cos_I_mul_mul, Complex.cosh]; ring
    rw [h4, h3]; ring
  have h := dlmf_10_9_4_theta hν (I * z)
  rw [hsum] at h
  have key : besselI ν z = (1 / 2 * z) ^ ν / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) * A := by
    rw [besselI_eq_of_besselJ (P := A / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2))) (by rw [h]; ring)]
    ring
  exact ⟨key, by rw [hAB]; exact key⟩

/-- `∫₀^π e^{z cos θ}(sin θ)^{2ν} dθ = ∫_{−1}^1 (1 − t²)^{ν−½} e^{zt} dt`. -/
theorem integral_exp_cos_sin_eq (ν z : ℂ) :
    ∫ θ in (0 : ℝ)..π, cexp (z * Real.cos θ) * ((Real.sin θ : ℝ) : ℂ) ^ (2 * ν) =
      ∫ t in (-1 : ℝ)..1, ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * cexp (z * t) := by
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, ← cos_image_Ioo,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun θ _ => (Real.hasDerivAt_cos θ).hasDerivWithinAt)
      (Real.injOn_cos.mono Ioo_subset_Icc_self)]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  rw [abs_neg, abs_of_pos hs, real_smul, show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by
    rw [← Real.sin_sq_add_cos_sq θ]; ring, ← sq_cpow_mul_self hs ν]
  ring

/-- **DLMF 10.32.2**, second form: for `ℜν > −½`,
`I_ν(z) = (½z)^ν/(π^{1/2} Γ(ν+½)) ∫_{−1}^1 (1 − t²)^{ν−½} e^{±zt} dt`. -/
theorem dlmf_10_32_2_t {ν : ℂ} (hν : -1 / 2 < ν.re) (z : ℂ) :
    besselI ν z = (1 / 2 * z) ^ ν / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) *
        ∫ t in (-1 : ℝ)..1, ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * cexp (z * t) ∧
    besselI ν z = (1 / 2 * z) ^ ν / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) *
        ∫ t in (-1 : ℝ)..1, ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * cexp (-(z * t)) := by
  obtain ⟨h1, h2⟩ := dlmf_10_32_2_theta hν z
  have e := integral_exp_cos_sin_eq ν (-z)
  simp only [neg_mul] at e
  exact ⟨by rw [← integral_exp_cos_sin_eq]; exact h1, by rw [← e]; exact h2⟩

/-- **DLMF 10.32.1**: `I₀(z) = (1/π)∫₀^π e^{±z cos θ} dθ = (1/π)∫₀^π cosh(z cos θ) dθ`. -/
theorem dlmf_10_32_1 (z : ℂ) :
    besselI 0 z = 1 / π * ∫ θ in (0 : ℝ)..π, cexp (z * Real.cos θ) ∧
    besselI 0 z = 1 / π * ∫ θ in (0 : ℝ)..π, cexp (-(z * Real.cos θ)) ∧
    besselI 0 z = 1 / π * ∫ θ in (0 : ℝ)..π, cosh (z * Real.cos θ) := by
  have hs : ((√π : ℝ) : ℂ) * ((√π : ℝ) : ℂ) = π := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have h := dlmf_10_32_2_theta (ν := 0) (by norm_num) z
  simp only [cpow_zero, mul_zero, zero_add, Gamma_one_half_eq_sqrt, mul_one, hs] at h
  refine ⟨h.1, h.2, ?_⟩
  have h3 := (dlmf_10_9_1 (I * z)).2
  simp only [cos_I_mul_mul] at h3
  have := besselI_eq_of_besselJ (ν := 0) (z := z) (P := besselJ 0 (I * z)) (by simp)
  rw [cpow_zero, one_mul] at this
  rw [this, h3]

/-! ### 10.32.3, 10.32.4 -/

/-- **DLMF 10.32.3**: `I_n(z) = (1/π)∫₀^π e^{z cos θ} cos(nθ) dθ`, `n ∈ ℤ`. -/
theorem dlmf_10_32_3 (n : ℤ) (z : ℂ) :
    besselI n z = 1 / π * ∫ θ in (0 : ℝ)..π, cexp (z * Real.cos θ) * cos (n * θ) := by
  have h := (dlmf_10_9_2 n (-(I * z))).2
  have e : ∀ θ : ℝ, cexp (I * -(I * z) * Real.cos θ) = cexp (z * Real.cos θ) := fun θ => by
    congr 1; linear_combination (-(z * Real.cos θ)) * I_sq
  simp only [e] at h
  rw [besselJ_eq_mul_besselE, besselE_neg, cpow_intCast,
    show 1 / 2 * -(I * z) = (-I) * (1 / 2 * z) by ring, mul_zpow] at h
  have h1 : I ^ n * (-I) ^ n = 1 := by
    rw [← mul_zpow, mul_neg, I_mul_I, neg_neg, one_zpow]
  have h2 : I ^ n * I ^ (-n) = 1 := by rw [← zpow_add₀ I_ne_zero, add_neg_cancel, zpow_zero]
  rw [besselI_eq_mul_besselE, cpow_intCast]
  linear_combination I ^ n * h - ((1 / 2 * z) ^ n * besselE n (I * z)) * h1 +
    (1 / π * ∫ θ in (0 : ℝ)..π, cexp (z * Real.cos θ) * cos (n * θ)) * h2

theorem zetaSer_neg_self (ν z : ℂ) : zetaSer ν z (-z) = besselI ν z := by
  rw [zetaSer, besselI_eq_pseries, pseries_besselIC]; congr 2; ring

/-- **DLMF 10.32.4**: for `|ph z| < ½π`,
`I_ν(z) = (1/π)∫₀^π e^{z cos θ} cos(νθ) dθ − (sin(νπ)/π)∫₀^∞ e^{−z cosh t − νt} dt`. -/
theorem dlmf_10_32_4 (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    besselI ν z = 1 / π * (∫ θ in (0 : ℝ)..π, cexp (z * Real.cos θ) * cos (ν * θ)) -
      sin (ν * π) / π * ∫ t in Ioi (0 : ℝ), cexp (-(z * Real.cosh t) - ν * t) := by
  have h := dlmf_10_9_13_ser ν 0 z (by simpa using hz)
  simp only [zero_mul, zero_sub, Complex.cos_neg, sub_zero, zero_add] at h
  rw [← h, besselI_eq_pseries, pseries_besselIC]
  congr 2; ring

/-! ### 10.32.5 -/

/-- `∫₀^b g(θ)(γ + ln(2w sin²θ)) dθ = (γ + ln 2w)∫₀^b g + 2∫₀^b g ln sin`, `0 < b ≤ π`. -/
theorem integral_mul_log_sin_sq {g : ℝ → ℂ} (hg : Continuous g) {w : ℂ} (hw : w ≠ 0) {b : ℝ}
    (hb0 : 0 < b) (hb : b ≤ π) (c : ℂ) :
    ∫ θ in (0 : ℝ)..b, g θ * (c + log (2 * w * (Real.sin θ : ℂ) ^ 2)) =
      (c + log (2 * w)) * (∫ θ in (0 : ℝ)..b, g θ) +
        2 * ∫ θ in (0 : ℝ)..b, g θ * ((Real.log (Real.sin θ) : ℝ) : ℂ) := by
  have hls : IntervalIntegrable (fun θ => ((Real.log (Real.sin θ) : ℝ) : ℂ)) volume 0 b :=
    intervalIntegrable_log_sin_ofReal _
  have h2 : IntervalIntegrable (fun θ => g θ * ((Real.log (Real.sin θ) : ℝ) : ℂ)) volume 0 b :=
    hls.continuousOn_mul hg.continuousOn
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((hg.intervalIntegrable _ _).const_mul _) (h2.const_mul _),
    intervalIntegral.integral_of_le hb0.le, intervalIntegral.integral_of_le hb0.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans_le hb)
  have e : log (2 * w * (Real.sin θ : ℂ) ^ 2) = 2 * ((Real.log (Real.sin θ) : ℝ) : ℂ) + log (2 * w) := by
    rw [show 2 * w * (Real.sin θ : ℂ) ^ 2 = ((Real.sin θ ^ 2 : ℝ) : ℂ) * (2 * w) by push_cast; ring,
      log_ofReal_mul (by positivity) (mul_ne_zero two_ne_zero hw), Real.log_pow]
    push_cast; ring
  simp only [e]; ring

/-- Folding at `½π`. -/
theorem integral_exp_cos_fold (z : ℂ) {H : ℝ → ℂ} (hH : IntervalIntegrable H volume 0 π)
    (hs : ∀ θ, H (π - θ) = H θ) :
    ∫ θ in (0 : ℝ)..π, cexp (z * Real.cos θ) * H θ =
      2 * ∫ θ in (0 : ℝ)..(π / 2), cosh (z * Real.cos θ) * H θ := by
  have hπ := Real.pi_pos
  have hi : ∀ z : ℂ, IntervalIntegrable (fun θ : ℝ => cexp (z * Real.cos θ) * H θ) volume 0 π :=
    fun z => hH.continuousOn_mul (by fun_prop)
  have hsub1 : uIcc (0 : ℝ) (π / 2) ⊆ uIcc 0 π := by
    rw [uIcc_of_le (by linarith), uIcc_of_le hπ.le]; exact Icc_subset_Icc le_rfl (by linarith)
  have hsub2 : uIcc (π / 2) π ⊆ uIcc 0 π := by
    rw [uIcc_of_le (by linarith), uIcc_of_le hπ.le]; exact Icc_subset_Icc (by linarith) le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals ((hi z).mono_set hsub1)
    ((hi z).mono_set hsub2)]
  have e := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := π / 2)
    (fun θ : ℝ => cexp (z * Real.cos θ) * H θ) π
  rw [sub_zero, show π - π / 2 = π / 2 by ring] at e
  have e2 : ∫ θ in (0 : ℝ)..(π / 2), cexp (z * Real.cos (π - θ)) * H (π - θ) =
      ∫ θ in (0 : ℝ)..(π / 2), cexp (-z * Real.cos θ) * H θ :=
    intervalIntegral.integral_congr fun θ _ => by
      simp only [hs, Real.cos_pi_sub, ofReal_neg, mul_neg, neg_mul]
  rw [← e, e2, ← intervalIntegral.integral_add ((hi z).mono_set hsub1) ((hi (-z)).mono_set hsub1),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [Complex.cosh, neg_mul]; ring

/-- **DLMF 10.32.5** on `[0, ½π]`: `K₀(z) = −(2/π)∫₀^{½π} cosh(z cos θ)(γ + ln(2z sin²θ)) dθ`. -/
theorem besselK_zero_eq_integral {z : ℂ} (hz : z ≠ 0) :
    besselK 0 z = -(2 / π) * ∫ θ in (0 : ℝ)..(π / 2), cosh (z * Real.cos θ) *
      ((Real.eulerMascheroniConstant : ℝ) + log (2 * z * (Real.sin θ : ℂ) ^ 2)) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h2 : ∀ {w : ℂ}, w ≠ 0 → log (2 * w) = Real.log 2 + log w := fun {w} hw => by
    rw [show (2 : ℂ) * w = ((2 : ℝ) : ℂ) * w by norm_num, log_ofReal_mul two_pos hw]
  have hgc : Continuous fun θ : ℝ => cosh (z * Real.cos θ) := by fun_prop
  have hb : π / 2 ≤ π := by linarith [Real.pi_pos]
  have hb0 : 0 < π / 2 := by positivity
  rw [integral_mul_log_sin_sq hgc hz hb0 hb]
  have hc2 : ∀ θ : ℝ, cos (-I * z * Real.cos θ) = cosh (z * Real.cos θ) := fun θ => by
    rw [← cos_I_mul_mul, ← Complex.cos_neg]; congr 1; ring
  rcases le_or_gt (arg z) (π / 2) with h | h
  · have hw := mul_ne_zero I_ne_zero hz
    have hY := dlmf_10_9_3 hw
    have hJ := integral_cos_cos_half (I * z)
    simp only [cos_I_mul_mul] at hY hJ
    rw [integral_mul_log_sin_sq hgc hw hb0 hb, h2 hw, log_I_mul_of_arg hz h] at hY
    rw [(dlmf_10_27_8 0 hz).1 h, hankelH1, hY, h2 hz]
    simp only [zero_mul, zero_div, Complex.exp_zero, mul_one]
    generalize ∫ θ in (0 : ℝ)..(π / 2), cosh (z * Real.cos θ) * ((Real.log (Real.sin θ) : ℝ) : ℂ) = L
    rw [hJ]
    field_simp
    ring_nf
    simp only [I_sq, I_pow_three]
    ring
  · have h' : -(π / 2) < arg z := by linarith [Real.pi_pos]
    have hw := neg_I_mul_ne hz
    have hY := dlmf_10_9_3 hw
    have hJ := integral_cos_cos_half (-I * z)
    simp only [hc2] at hY hJ
    rw [integral_mul_log_sin_sq hgc hw hb0 hb, h2 hw, log_neg_I_mul_of_arg hz h'] at hY
    rw [(dlmf_10_27_8 0 hz).2 h', hankelH2, hY, h2 hz]
    simp only [zero_mul, zero_div, neg_zero, Complex.exp_zero, mul_one]
    generalize ∫ θ in (0 : ℝ)..(π / 2), cosh (z * Real.cos θ) * ((Real.log (Real.sin θ) : ℝ) : ℂ) = L
    rw [hJ]
    generalize besselJ 0 (-I * z) = J
    field_simp
    ring_nf
    simp only [I_sq, I_pow_three]
    ring

/-- **DLMF 10.32.5**: `K₀(z) = −(1/π)∫₀^π e^{±z cos θ}(γ + ln(2z(sin θ)²)) dθ`, `z ≠ 0`. -/
theorem dlmf_10_32_5 {z : ℂ} (hz : z ≠ 0) :
    besselK 0 z = -(1 / π) * (∫ θ in (0 : ℝ)..π, cexp (z * Real.cos θ) *
      ((Real.eulerMascheroniConstant : ℝ) + log (2 * z * (Real.sin θ : ℂ) ^ 2))) ∧
    besselK 0 z = -(1 / π) * ∫ θ in (0 : ℝ)..π, cexp (-(z * Real.cos θ)) *
      ((Real.eulerMascheroniConstant : ℝ) + log (2 * z * (Real.sin θ : ℂ) ^ 2)) := by
  have hπ := Real.pi_pos
  have hls : IntervalIntegrable (fun θ => ((Real.log (Real.sin θ) : ℝ) : ℂ)) volume 0 π :=
    intervalIntegrable_log_sin_ofReal _
  have key : ∀ u : ℂ, ∫ θ in (0 : ℝ)..π, cexp (u * Real.cos θ) *
      ((Real.eulerMascheroniConstant : ℝ) + log (2 * z * (Real.sin θ : ℂ) ^ 2)) =
      2 * ∫ θ in (0 : ℝ)..(π / 2), cosh (u * Real.cos θ) *
        ((Real.eulerMascheroniConstant : ℝ) + log (2 * z * (Real.sin θ : ℂ) ^ 2)) := fun u => by
    rw [integral_mul_log_sin_sq (by fun_prop) hz hπ le_rfl,
      integral_mul_log_sin_sq (by fun_prop) hz (by positivity : 0 < π / 2) (by linarith),
      integral_exp_cos_fold u hls (fun θ => by rw [Real.sin_pi_sub])]
    have h1 := integral_exp_cos_fold u (H := fun _ => 1) (by simp) (fun _ => rfl)
    simp only [mul_one] at h1
    rw [h1]; ring
  have k2 := key (-z)
  simp only [neg_mul, Complex.cosh_neg] at k2
  rw [besselK_zero_eq_integral hz]
  exact ⟨by rw [key z]; ring, by rw [k2]; ring⟩

/-! ### 10.32.8–10.32.10 -/

theorem cosh_image_Ioi : Real.cosh '' Ioi 0 = Ioi 1 := by
  ext s; constructor
  · rintro ⟨t, ht, rfl⟩; exact Real.one_lt_cosh.2 (ne_of_gt ht)
  · intro hs
    have hs' : (1 : ℝ) < s := hs
    exact ⟨Real.arcosh s, Real.arcosh_pos hs', Real.cosh_arcosh hs'.le⟩

/-- **DLMF 10.32.8**, second form: for `ℜν > −½`, `|ph z| < ½π`,
`K_ν(z) = π^{1/2}(½z)^ν/Γ(ν+½) ∫₁^∞ e^{−zt}(t² − 1)^{ν−½} dt`. -/
theorem dlmf_10_32_8_t {ν : ℂ} (hν : -1 / 2 < ν.re) {z : ℂ} (hz : 0 < z.re) :
    besselK ν z = ((√π : ℝ) : ℂ) * (1 / 2 * z) ^ ν / Gamma (ν + 1 / 2) *
      ∫ t in Ioi (1 : ℝ), cexp (-(z * t)) * ((t : ℂ) ^ 2 - 1) ^ (ν - 1 / 2) := by
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; exact lt_irrefl _ hz
  have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hΓ : Gamma (ν + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    simp only [add_re, one_div, inv_re, re_ofNat, normSq_ofNat]; linarith)
  have h := integral_exp_mul_sq_sub_one (α := ν - 1 / 2) (by
    simp only [sub_re, one_div, inv_re, re_ofNat, normSq_ofNat]; linarith) hz
  rw [show ν - 1 / 2 + 1 = ν + 1 / 2 by ring, sub_add_cancel] at h
  rw [h]
  have h1 := cpow_mul_cpow_neg hz0 ν
  generalize Gamma (ν + 1 / 2) = G at hΓ ⊢
  field_simp
  field_simp at h1
  linear_combination (-besselK ν z) * h1

/-- **DLMF 10.32.8**, first form: for `ℜν > −½`, `|ph z| < ½π`,
`K_ν(z) = π^{1/2}(½z)^ν/Γ(ν+½) ∫₀^∞ e^{−z cosh t}(sinh t)^{2ν} dt`. -/
theorem dlmf_10_32_8_cosh {ν : ℂ} (hν : -1 / 2 < ν.re) {z : ℂ} (hz : 0 < z.re) :
    besselK ν z = ((√π : ℝ) : ℂ) * (1 / 2 * z) ^ ν / Gamma (ν + 1 / 2) *
      ∫ t in Ioi (0 : ℝ), cexp (-(z * Real.cosh t)) * ((Real.sinh t : ℝ) : ℂ) ^ (2 * ν) := by
  rw [dlmf_10_32_8_t hν hz, ← cosh_image_Ioi, integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi (fun t _ => (Real.hasDerivAt_cosh t).hasDerivWithinAt)
    (Real.cosh_strictMonoOn.injOn.mono Ioi_subset_Ici_self)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hs : 0 < Real.sinh t := Real.sinh_pos_iff.2 ht
  rw [abs_of_pos hs, real_smul, show ((Real.cosh t : ℝ) : ℂ) ^ 2 - 1 = ((Real.sinh t ^ 2 : ℝ) : ℂ) by
    rw [Real.sinh_sq]; push_cast; ring, ← sq_cpow_mul_self hs ν]
  ring

/-- **DLMF 10.32.9**: for `|ph z| < ½π`, `K_ν(z) = ∫₀^∞ e^{−z cosh t} cosh(νt) dt`. -/
theorem dlmf_10_32_9 (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    besselK ν z = ∫ t in Ioi (0 : ℝ), cexp (-(z * Real.cosh t)) * cosh (ν * t) := by
  rw [besselK_eq_integral ν hz, integral_eq_integral_Ioi_add_neg (integrable_besselK_integrand ν hz),
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [Real.cosh_neg, Complex.cosh, sub_eq_add_neg, Complex.exp_add]
  push_cast; ring_nf

/-- The integrand of 10.32.10. -/
theorem integrand_10_32_10 {x t : ℝ} (hx : 0 < x) (ht : 0 < t) (ν : ℂ) :
    cexp (-(t : ℂ) - (x : ℂ) ^ 2 / (4 * t)) * (t : ℂ) ^ (-ν - 1) =
      (t : ℂ) ^ (-ν - 1) * cexp (-(x / 2 * (t / ((x / 2 : ℝ) : ℂ) + ((x / 2 : ℝ) : ℂ) / t))) := by
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  rw [mul_comm]; congr 2; push_cast; field_simp; ring

theorem abs_im_lt_re_of_arg {z : ℂ} (hz : z ≠ 0) (h : |arg z| < π / 4) : |z.im| < z.re := by
  have hπ := Real.pi_pos
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [← norm_mul_cos_arg z, ← norm_mul_sin_arg z, abs_mul, abs_of_pos hn]
  refine mul_lt_mul_of_pos_left ?_ hn
  have h0 := abs_nonneg (arg z)
  rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith), ← Real.cos_abs]
  calc Real.sin |arg z| < Real.sin (π / 4) :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) h
    _ = Real.cos (π / 4) := by rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
    _ < Real.cos |arg z| := Real.cos_lt_cos_of_nonneg_of_le_pi h0 (by linarith) h

/-- **DLMF 10.32.10**: for `|ph z| < ¼π`,
`K_ν(z) = ½(½z)^ν ∫₀^∞ exp(−t − z²/(4t)) dt/t^{ν+1}`. -/
theorem dlmf_10_32_10 (ν : ℂ) {z : ℂ} (hz : z ≠ 0) (h : |arg z| < π / 4) :
    besselK ν z = 1 / 2 * (1 / 2 * z) ^ ν *
      ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) - z ^ 2 / (4 * t)) / (t : ℂ) ^ (ν + 1) := by
  set F : ℂ → ℝ → ℂ := fun z t => cexp (-(t : ℂ) - z ^ 2 / (4 * t)) * (t : ℂ) ^ (-ν - 1) with hF
  have hFe : ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) - z ^ 2 / (4 * t)) / (t : ℂ) ^ (ν + 1) =
      ∫ t in Ioi (0 : ℝ), F z t := by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [hF]
    rw [show -ν - 1 = -(ν + 1) by ring, cpow_neg, div_eq_mul_inv]
  rw [hFe]
  set U : Set ℂ := {z | |z.im| < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_im.abs continuous_re
  have hUc : Convex ℝ U := by
    have : U = {z : ℂ | 0 < (z.re - z.im)} ∩ {z | 0 < z.re + z.im} := by
      ext z; simp only [hU, mem_ofPred_eq, mem_inter_iff, abs_lt]
      constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    rw [this]
    refine Convex.inter ?_ ?_
    · exact convex_halfSpace_gt (f := fun z : ℂ => z.re - z.im) (reLm - imLm).isLinear 0
    · exact convex_halfSpace_gt (f := fun z : ℂ => z.re + z.im) (reLm + imLm).isLinear 0
  have hUre : ∀ z ∈ U, 0 < z.re := fun z hz => (abs_nonneg _).trans_lt hz
  have hL : DifferentiableOn ℂ (fun z => ∫ t in Ioi (0 : ℝ), F z t) U := by
    refine differentiableOn_param_integral measurableSet_Ioi hUo ?_ ?_ ?_
    · exact fun z => by simp only [hF]; fun_prop
    · exact fun t _ => by simp only [hF]; fun_prop
    · intro z₀ hz₀
      have hsq : 0 < (z₀ ^ 2).re := by
        have h1 := abs_lt.1 (show |z₀.im| < z₀.re from hz₀)
        rw [sq, mul_re]; nlinarith [h1.1, h1.2]
      have hcont : ContinuousAt (fun z : ℂ => (z ^ 2).re) z₀ := by fun_prop
      obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1
        (hcont.eventually (lt_mem_nhds (half_lt_self hsq)))
      set m := √((z₀ ^ 2).re / 2) with hm
      have hm0 : 0 < m := Real.sqrt_pos.2 (by positivity)
      have hm2 : m ^ 2 = (z₀ ^ 2).re / 2 := Real.sq_sqrt (by positivity)
      have hint : IntegrableOn (fun t => ‖F m t‖) (Ioi 0) := by
        refine IntegrableOn.congr_fun
          (integrableOn_cpow_mul_exp_add_inv hm0 (half_pos hm0) (-ν)).norm (fun t ht => ?_)
          measurableSet_Ioi
        simp only [hF]; rw [integrand_10_32_10 hm0 ht]
      refine ⟨δ / 2, half_pos hδ, _, hint, fun z hz t ht => ?_⟩
      have ht' : (0 : ℝ) < t := ht
      have h1 := hb (y := z) (by rw [dist_eq_norm]; linarith)
      have hre : ∀ w : ℂ, (-(t : ℂ) - w / (4 * t)).re = -t - w.re / (4 * t) := fun w => by
        rw [show (4 * (t : ℂ)) = ((4 * t : ℝ) : ℂ) by push_cast; rfl, sub_re, neg_re, ofReal_re,
          div_ofReal_re]
      simp only [hF, norm_mul, norm_exp, hre]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
      have h2 : ((m : ℂ) ^ 2).re = (z₀ ^ 2).re / 2 := by
        rw [← hm2, ← ofReal_pow, ofReal_re]
      rw [h2]
      have := div_le_div_of_nonneg_right h1.le (by positivity : 0 ≤ 4 * t)
      linarith
  have hR : DifferentiableOn ℂ (fun z => 1 / 2 * (1 / 2 * z) ^ ν * ∫ t in Ioi (0 : ℝ), F z t) U := by
    refine DifferentiableOn.mul (fun z hz => ?_) hL
    have hz2 : 1 / 2 * z ∈ slitPlane := by
      rw [mem_slitPlane_iff]; left
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]
      have := hUre z hz
      positivity
    exact (((by fun_prop : DifferentiableAt ℂ (fun z : ℂ => 1 / 2 * z) z).cpow_const
      hz2).const_mul _).differentiableWithinAt
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (((differentiableOn_besselK ν).mono hUre).analyticOnNhd hUo) (hR.analyticOnNhd hUo)
    hUc.isPreconnected (z₀ := 1) (by simp [hU]) ?_ (abs_im_lt_re_of_arg hz h)
  refine frequently_real_near_one fun x hx => ?_
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have h1 := integral_cpow_mul_exp_add_inv hx (half_pos hx) (-ν)
  have h2 : ∫ t in Ioi (0 : ℝ), F x t = 2 * ((x / 2 : ℝ) : ℂ) ^ (-ν) * besselK (-ν) x := by
    rw [← h1]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => integrand_10_32_10 hx ht ν
  rw [h2, dlmf_10_27_3 ν hxc, show ((x / 2 : ℝ) : ℂ) = 1 / 2 * x by push_cast; ring]
  linear_combination (-besselK ν x) * cpow_mul_cpow_neg hxc ν

/-! ### 10.32.12, 10.32.13 -/

theorem zetaG_neg_self (ν z w : ℂ) : zetaG ν z (-z) w = cexp (z * Complex.cosh w - ν * w) := by
  rw [zetaG, Complex.cosh]; congr 1; ring

/-- **DLMF 10.32.12**: for `|ph z| < ½π`, `I_ν(z) = (2πi)⁻¹ ∫_{∞−πi}^{∞+πi} e^{z cosh t − νt} dt`,
along `∞ − πi → α − πi → α + πi → ∞ + πi` for any real `α`. -/
theorem dlmf_10_32_12 (ν : ℂ) {z : ℂ} (hz : 0 < z.re) (α : ℝ) :
    besselI ν z = 1 / (2 * π * I) *
      (I * (∫ θ in (-π)..π, cexp (z * Complex.cosh (α + θ * I) - ν * (α + θ * I))) +
        ∫ t in Ioi α, (cexp (z * Complex.cosh (t + π * I) - ν * (t + π * I)) -
          cexp (z * Complex.cosh (t - π * I) - ν * (t - π * I)))) := by
  have h0 : (2 * π * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) I_ne_zero
  symm
  rw [one_div_mul_eq_div, div_eq_iff h0]
  convert (zetaLoop_eq ν hz (-z) α).trans (zetaLoop_eq_ser ν hz (-z)) using 1
  · simp only [zetaLoop, zetaG_neg_self]
  · rw [zetaSer_neg_self]; ring

/-- **DLMF 10.32.13**: for `c > max(ℜν, 0)`, `|ph z| < ½π`,
`K_ν(z) = ((½z)^ν/(4πi)) ∫_{c−i∞}^{c+i∞} Γ(t)Γ(t−ν)(½z)^{−2t} dt`. -/
theorem dlmf_10_32_13 (ν : ℂ) {c : ℝ} (hc : 0 < c) (hcν : ν.re < c) {z : ℂ} (hz : 0 < z.re) :
    besselK ν z = (1 / 2 * z) ^ ν / (4 * π * I) * (I * ∫ τ : ℝ, Gamma (c + τ * I) *
      Gamma (c + τ * I - ν) * (1 / 2 * z) ^ (-2 * (c + τ * I))) := by
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; exact lt_irrefl _ hz
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hI := I_ne_zero
  have h := dlmf_10_9_24 ν hc hcν (z := I * z) (by rwa [I_mul_im])
  have e : ∀ τ : ℝ, Gamma (c + τ * I) * Gamma (c + τ * I - ν) *
      (-(I * (I * z)) / 2) ^ (ν - 2 * (c + τ * I)) =
      (1 / 2 * z) ^ ν * (Gamma (c + τ * I) * Gamma (c + τ * I - ν) *
        (1 / 2 * z) ^ (-2 * (c + τ * I))) := fun τ => by
    rw [show -(I * (I * z)) / 2 = 1 / 2 * z by linear_combination (-z / 2) * I_sq,
      show ν - 2 * (c + τ * I) = ν + -2 * (c + τ * I) by ring, cpow_add _ _ (half_mul_ne_zero hz0)]
    ring
  simp only [e] at h
  rw [integral_const_mul] at h
  have hE : cexp (ν * π * I / 2) * cexp (-(ν * π * I / 2)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [besselK_eq_hankelH1 ν hz, h]
  generalize ∫ τ : ℝ, Gamma (c + τ * I) * Gamma (c + τ * I - ν) * (1 / 2 * z) ^ (-2 * (c + τ * I)) = T
  generalize (1 / 2 * z) ^ ν = p
  generalize cexp (ν * π * I / 2) = E at hE ⊢
  generalize cexp (-(ν * π * I / 2)) = E' at hE ⊢
  have r1 : p / (4 * π * I) * (I * T) = p * T / (4 * π) := by field_simp
  have r2 : π * I / 2 * E * (-(E' / (2 * π ^ 2)) * (I * (p * T))) =
      -(I ^ 2) * (E * E') * (p * T / (4 * π)) := by field_simp; ring
  rw [r1, r2, hE, I_sq]; ring

/-! ### 10.32.15 -/

/-- **DLMF 10.32.15**: for `ℜ(μ + ν) > −1`, `z ≠ 0`,
`I_μ(z) I_ν(z) = (2/π)∫₀^{½π} I_{μ+ν}(2z cos θ) cos((μ − ν)θ) dθ`. -/
theorem dlmf_10_32_15 (μ ν : ℂ) (h : -1 < (μ + ν).re) {z : ℂ} (hz : z ≠ 0) :
    besselI μ z * besselI ν z =
      2 / π * ∫ θ in (0 : ℝ)..(π / 2), besselI (μ + ν) (2 * z * Real.cos θ) * cos ((μ - ν) * θ) := by
  have hπ := Real.pi_pos
  set l := μ + ν with hl
  set P := ∫ θ in (0 : ℝ)..(π / 2), ((2 * Real.cos θ : ℝ) : ℂ) ^ l *
    besselE l (2 * (I * z) * Real.cos θ) * cos ((μ - ν) * θ) with hP
  have hfac : ∀ w : ℂ, ∀ θ ∈ Ioo 0 (π / 2),
      (1 / 2 * (2 * w * Real.cos θ)) ^ l = (1 / 2 * w) ^ l * ((2 * Real.cos θ : ℝ) : ℂ) ^ l :=
    fun w θ hθ => by
      have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
      rw [show 1 / 2 * (2 * w * Real.cos θ) = ((2 * Real.cos θ : ℝ) : ℂ) * (1 / 2 * w) by
        push_cast; ring]
      by_cases hw : w = 0
      · subst hw
        by_cases hl0 : l = 0
        · simp [hl0]
        · simp [zero_cpow hl0]
      · have h2c : (0 : ℝ) < 2 * Real.cos θ := by positivity
        rw [cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 h2c.ne') (half_mul_ne_zero hw)),
          log_ofReal_mul h2c (half_mul_ne_zero hw), cpow_def_of_ne_zero (half_mul_ne_zero hw),
          cpow_def_of_ne_zero (ofReal_ne_zero.2 h2c.ne'), ← Complex.exp_add, ofReal_log h2c.le]
        congr 1; ring
  have hle : (0 : ℝ) ≤ π / 2 := by positivity
  have hJ : ∫ θ in (0 : ℝ)..(π / 2), besselJ l (2 * (I * z) * Real.cos θ) * cos ((μ - ν) * θ) =
      (1 / 2 * (I * z)) ^ l * P := by
    rw [hP, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    rw [besselJ_eq_mul_besselE, hfac _ θ hθ]; ring
  have hI : ∫ θ in (0 : ℝ)..(π / 2), besselI l (2 * z * Real.cos θ) * cos ((μ - ν) * θ) =
      (1 / 2 * z) ^ l * P := by
    rw [hP, ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    rw [besselI_eq_mul_besselE, hfac _ θ hθ, show I * (2 * z * Real.cos θ) = 2 * (I * z) * Real.cos θ by
      ring]; ring
  have hw := mul_ne_zero I_ne_zero hz
  have h1 := dlmf_10_9_26 μ ν h hw
  rw [← hl, hJ, besselJ_eq_mul_besselE, besselJ_eq_mul_besselE ν, hl,
    cpow_add _ _ (half_mul_ne_zero hw)] at h1
  have h2 := mul_ne_zero (half_cpow_ne_zero hw μ) (half_cpow_ne_zero hw ν)
  have h3 : besselE μ (I * z) * besselE ν (I * z) = 2 / π * P :=
    mul_left_cancel₀ h2 (by linear_combination h1)
  rw [hI, besselI_eq_mul_besselE, besselI_eq_mul_besselE ν, hl, cpow_add _ _ (half_mul_ne_zero hz)]
  linear_combination ((1 / 2 * z) ^ μ * (1 / 2 * z) ^ ν) * h3

end Azurite.DLMF
