/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section9Products
public import Azurite.Texts.DLMF.Chapter10.Section2Y
public import Azurite.Texts.DLMF.Chapter10.Section19Limits
public import Azurite.Texts.DLMF.Chapter10.Section22Fin
public import Azurite.Texts.DLMF.Chapter8.Section7

@[expose] public section

/-!
# DLMF §10.22(ii): trigonometric arguments (10.22.13–10.22.17)

10.22.13 is 10.9.26 with `μ, ν ↦ ν + μ, ν − μ`. 10.22.14–10.22.16 follow by folding `[0, π]` (or
`[0, ½π]`) about `½π`, which turns `sin θ` into `cos t`; 10.22.17 writes `Y_{2ν}` through `J_{±2ν}`
(10.2.3).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat Interval

namespace Azurite.DLMF

/-- `θ ↦ J_ℓ(2z cos θ) g(θ)` is integrable on `[0, ½π]` for `ℜℓ > −1` and continuous `g`. -/
theorem intervalIntegrable_besselJ_cos_mul {l : ℂ} (hl : -1 < l.re) (z : ℂ) {g : ℝ → ℂ}
    (hg : Continuous g) :
    IntervalIntegrable (fun θ : ℝ => besselJ l (2 * z * Real.cos θ) * g θ) volume 0 (π / 2) := by
  have hπ := Real.pi_pos
  obtain ⟨C, hC0, hC⟩ := exists_norm_inv_Gamma_bound l
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := π / 2)).exists_bound_of_continuousOn
    hg.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, by linarith⟩)
  set K := ‖z ^ l‖ * (C * Real.exp ((2 * ‖z‖) ^ 2 / 4)) * M
  have hdom : IntervalIntegrable (fun θ => K * Real.cos θ ^ l.re) volume 0 (π / 2) :=
    (intervalIntegrable_cos_rpow hl).const_mul K
  refine hdom.mono_fun ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    have : (fun θ : ℝ => besselJ l (2 * z * Real.cos θ) * g θ) = fun θ =>
        (1 / 2 * (2 * z * (Real.cos θ : ℂ))) ^ l * besselE l (2 * z * Real.cos θ) * g θ :=
      funext fun θ => by rw [besselJ_eq_mul_besselE]
    rw [this]
    have hE := (continuous_besselE l).measurable
    have hgm := hg.measurable
    fun_prop
  · rw [uIoc_of_le (by linarith)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (volume.ae_ne (π / 2))]
      with θ hθ hne
    have hθ2 : θ ∈ Ioo (0 : ℝ) (π / 2) := ⟨hθ.1, lt_of_le_of_ne hθ.2 hne⟩
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ2.1], hθ2.2⟩
    have hc1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
    rw [besselJ_eq_mul_besselE, show 1 / 2 * (2 * z * (Real.cos θ : ℂ)) = (Real.cos θ : ℂ) * z by ring,
      ofReal_pos_mul_cpow hc, norm_mul, norm_mul, norm_mul,
      norm_cpow_eq_rpow_re_of_pos hc, Real.norm_eq_abs,
      abs_of_nonneg (by have := Real.rpow_nonneg hc.le l.re; positivity)]
    have hE := norm_besselE_le hC (2 * z * Real.cos θ)
    have hn : ‖2 * z * (Real.cos θ : ℂ)‖ ≤ 2 * ‖z‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
      norm_num
      nlinarith [norm_nonneg z]
    have hE2 : ‖besselE l (2 * z * Real.cos θ)‖ ≤ C * Real.exp ((2 * ‖z‖) ^ 2 / 4) :=
      hE.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by gcongr)) hC0)
    have hg2 := hM θ ⟨hθ2.1.le, hθ2.2.le⟩
    have := Real.rpow_nonneg hc.le l.re
    calc Real.cos θ ^ l.re * ‖z ^ l‖ * ‖besselE l (2 * z * Real.cos θ)‖ * ‖g θ‖ ≤
        Real.cos θ ^ l.re * ‖z ^ l‖ * (C * Real.exp ((2 * ‖z‖) ^ 2 / 4)) * M := by gcongr
      _ = _ := by simp only [K]; ring

/-- **DLMF 10.22.13**: `∫_0^{π/2} J_{2ν}(2z cos θ) cos(2μθ) dθ = ½π J_{ν+μ}(z) J_{ν−μ}(z)`,
`ℜν > −½` (`z ≠ 0`). -/
theorem dlmf_10_22_13 {ν : ℂ} (hν : -1 / 2 < ν.re) (μ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    ∫ θ in (0 : ℝ)..(π / 2), besselJ (2 * ν) (2 * z * Real.cos θ) * cos (2 * μ * θ) =
      π / 2 * (besselJ (ν + μ) z * besselJ (ν - μ) z) := by
  have h := dlmf_10_9_26 (ν + μ) (ν - μ) (by simp; linarith) hz
  rw [show ν + μ + (ν - μ) = 2 * ν by ring, show ν + μ - (ν - μ) = 2 * μ by ring] at h
  rw [h]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp

/-- Folding `[0, π]` about `½π`. -/
theorem integral_zero_pi_fold (f : ℝ → ℂ)
    (h1 : IntervalIntegrable (fun t => f (π / 2 - t)) volume 0 (π / 2))
    (h2 : IntervalIntegrable (fun t => f (π / 2 + t)) volume 0 (π / 2)) :
    ∫ θ in (0 : ℝ)..π, f θ = ∫ t in (0 : ℝ)..(π / 2), (f (π / 2 - t) + f (π / 2 + t)) := by
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_comp_sub_left,
    intervalIntegral.integral_comp_add_left]
  have hA : IntervalIntegrable f volume 0 (π / 2) := by
    have := h1.comp_sub_left (π / 2)
    simp only [sub_sub_cancel, sub_self, sub_zero] at this
    exact this.symm
  have hB : IntervalIntegrable f volume (π / 2) π := by
    have := h2.comp_sub_right (π / 2)
    simp only [add_sub_cancel, zero_add] at this
    rwa [show π / 2 + π / 2 = π by ring] at this
  rw [sub_self, sub_zero, add_zero, show π / 2 + π / 2 = π by ring,
    intervalIntegral.integral_add_adjacent_intervals hA hB]

/-- The two folded halves of `θ ↦ J_ℓ(2z sin θ) g(θ)` over `[0, π]`. -/
theorem besselJ_sin_fold_integrable {l : ℂ} (hl : -1 < l.re) (z : ℂ) {g : ℝ → ℂ}
    (hg : Continuous g) :
    IntervalIntegrable (fun t => (fun θ : ℝ => besselJ l (2 * z * Real.sin θ) * g θ) (π / 2 - t))
      volume 0 (π / 2) ∧
    IntervalIntegrable (fun t => (fun θ : ℝ => besselJ l (2 * z * Real.sin θ) * g θ) (π / 2 + t))
      volume 0 (π / 2) := by
  constructor
  · have := intervalIntegrable_besselJ_cos_mul hl z (g := fun t => g (π / 2 - t)) (by fun_prop)
    convert this using 2 with t
    simp only [Real.sin_pi_div_two_sub]
  · have := intervalIntegrable_besselJ_cos_mul hl z (g := fun t => g (π / 2 + t)) (by fun_prop)
    convert this using 2 with t
    simp only [add_comm (π / 2), Real.sin_add_pi_div_two]

theorem cast_fold_sub (μ : ℂ) (t : ℝ) : 2 * μ * (((π / 2 - t : ℝ)) : ℂ) = μ * π - 2 * μ * t := by
  push_cast; ring

theorem cast_fold_add (μ : ℂ) (t : ℝ) : 2 * μ * (((π / 2 + t : ℝ)) : ℂ) = μ * π + 2 * μ * t := by
  push_cast; ring

/-- **DLMF 10.22.14**: `∫_0^π J_{2ν}(2z sin θ) cos(2μθ) dθ = π cos(μπ) J_{ν+μ}(z) J_{ν−μ}(z)`,
`ℜν > −½` (`z ≠ 0`). -/
theorem dlmf_10_22_14 {ν : ℂ} (hν : -1 / 2 < ν.re) (μ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    ∫ θ in (0 : ℝ)..π, besselJ (2 * ν) (2 * z * Real.sin θ) * cos (2 * μ * θ) =
      π * cos (μ * π) * (besselJ (ν + μ) z * besselJ (ν - μ) z) := by
  have hl : -1 < (2 * ν).re := by simp; linarith
  obtain ⟨h1, h2⟩ := besselJ_sin_fold_integrable hl z (g := fun θ : ℝ => cos (2 * μ * θ))
    (by fun_prop)
  rw [integral_zero_pi_fold _ h1 h2]
  rw [intervalIntegral.integral_congr (g := fun t : ℝ => 2 * cos (μ * π) *
    (besselJ (2 * ν) (2 * z * Real.cos t) * cos (2 * μ * t))) (fun t _ => by
      simp only [Real.sin_pi_div_two_sub, add_comm (π / 2), Real.sin_add_pi_div_two]
      rw [add_comm t, cast_fold_sub, cast_fold_add, cos_sub, cos_add]
      ring),
    intervalIntegral.integral_const_mul, dlmf_10_22_13 hν μ hz]
  ring

/-- **DLMF 10.22.15**: `∫_0^π J_{2ν}(2z sin θ) sin(2μθ) dθ = π sin(μπ) J_{ν+μ}(z) J_{ν−μ}(z)`,
for `ℜν > −½` (`z ≠ 0`). DLMF states `ℜν > −1`; for `−1 < ℜν ≤ −½` and `2μ ∉ ℤ` the integrand is
not integrable at `θ = π` (see the errata). -/
theorem dlmf_10_22_15 {ν : ℂ} (hν : -1 / 2 < ν.re) (μ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    ∫ θ in (0 : ℝ)..π, besselJ (2 * ν) (2 * z * Real.sin θ) * sin (2 * μ * θ) =
      π * sin (μ * π) * (besselJ (ν + μ) z * besselJ (ν - μ) z) := by
  have hl : -1 < (2 * ν).re := by simp; linarith
  obtain ⟨h1, h2⟩ := besselJ_sin_fold_integrable hl z (g := fun θ : ℝ => sin (2 * μ * θ))
    (by fun_prop)
  rw [integral_zero_pi_fold _ h1 h2]
  rw [intervalIntegral.integral_congr (g := fun t : ℝ => 2 * sin (μ * π) *
    (besselJ (2 * ν) (2 * z * Real.cos t) * cos (2 * μ * t))) (fun t _ => by
      simp only [Real.sin_pi_div_two_sub, add_comm (π / 2), Real.sin_add_pi_div_two]
      rw [add_comm t, cast_fold_sub, cast_fold_add, sin_sub, sin_add]
      ring),
    intervalIntegral.integral_const_mul, dlmf_10_22_13 hν μ hz]
  ring

/-- **DLMF 10.22.16**: `∫_0^{π/2} J_0(2z sin θ) cos(2nθ) dθ = ½π J_n(z)²` (`z ≠ 0`). -/
theorem dlmf_10_22_16 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ∫ θ in (0 : ℝ)..(π / 2), besselJ 0 (2 * z * Real.sin θ) * cos (2 * n * θ) =
      π / 2 * besselJ n z ^ 2 := by
  have h := dlmf_10_22_13 (ν := 0) (by norm_num) (n : ℂ) hz
  rw [mul_zero, zero_add, zero_sub, show -(n : ℂ) = -((n : ℤ) : ℂ) by simp, besselJ_neg_int] at h
  rw [show ∫ θ in (0 : ℝ)..(π / 2), besselJ 0 (2 * z * Real.sin θ) * cos (2 * n * θ) =
      ∫ t in (0 : ℝ)..(π / 2), besselJ 0 (2 * z * Real.sin (π / 2 - t)) *
        cos (2 * n * (((π / 2 - t : ℝ)) : ℂ)) by
    rw [intervalIntegral.integral_comp_sub_left (fun θ : ℝ =>
      besselJ 0 (2 * z * Real.sin θ) * cos (2 * n * θ)) (π / 2), sub_self, sub_zero]
    ]
  rw [intervalIntegral.integral_congr (g := fun t : ℝ => (-1 : ℂ) ^ n *
    (besselJ 0 (2 * z * Real.cos t) * cos (2 * n * t))) (fun t _ => by
      simp only [Real.sin_pi_div_two_sub]
      rw [cast_fold_sub, cos_sub, show (n : ℂ) * π = ((n * π : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_cos, ← ofReal_sin, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
      push_cast
      ring),
    intervalIntegral.integral_const_mul, h]
  simp only [Int.cast_natCast, zpow_natCast]
  rw [show (-1 : ℂ) ^ n * (π / 2 * (besselJ n z * ((-1) ^ n * besselJ n z))) =
    ((-1) ^ n) ^ 2 * (π / 2 * besselJ n z ^ 2) by ring, ← pow_mul, mul_comm n 2, pow_mul]
  norm_num

/-- **DLMF 10.22.17**: for `|ℜν| < ½`, `ν ≠ 0` (`z ≠ 0`),
`∫_0^{π/2} Y_{2ν}(2z cos θ) cos(2μθ) dθ = ½π cot(2νπ) J_{ν+μ}(z)J_{ν−μ}(z) −
½π csc(2νπ) J_{μ−ν}(z) J_{−μ−ν}(z)`. -/
theorem dlmf_10_22_17 {ν : ℂ} (hν : |ν.re| < 1 / 2) (hν0 : ν ≠ 0) (μ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    ∫ θ in (0 : ℝ)..(π / 2), besselY (2 * ν) (2 * z * Real.cos θ) * cos (2 * μ * θ) =
      π / 2 * (cos (2 * ν * π) / sin (2 * ν * π)) * (besselJ (ν + μ) z * besselJ (ν - μ) z) -
        π / 2 * (1 / sin (2 * ν * π)) * (besselJ (μ - ν) z * besselJ (-μ - ν) z) := by
  rw [abs_lt] at hν
  have hint : ∀ n : ℤ, 2 * ν ≠ n := by
    intro n hn
    have hre : (2 * ν).re = n := by rw [hn]; simp
    simp at hre
    have h1 : (-1 : ℝ) < n := by linarith [hν.1]
    have h2 : (n : ℝ) < 1 := by linarith [hν.2]
    have : n = 0 := by
      have := Int.cast_lt.1 (show ((-1 : ℤ) : ℝ) < n by simpa using h1)
      have := Int.cast_lt.1 (show (n : ℝ) < ((1 : ℤ) : ℝ) by simpa using h2)
      omega
    subst this
    exact hν0 (by simpa using hn)
  rw [besselY_eq_of_not_int hint]
  have hJ1 := intervalIntegrable_besselJ_cos_mul (l := 2 * ν) (by simp; linarith) z
    (g := fun θ : ℝ => cos (2 * μ * θ)) (by fun_prop)
  have hJ2 := intervalIntegrable_besselJ_cos_mul (l := -(2 * ν)) (by simp; linarith) z
    (g := fun θ : ℝ => cos (2 * μ * θ)) (by fun_prop)
  rw [intervalIntegral.integral_congr (g := fun θ : ℝ =>
    cos (2 * ν * π) / sin (2 * ν * π) * (besselJ (2 * ν) (2 * z * Real.cos θ) * cos (2 * μ * θ)) +
      -1 / sin (2 * ν * π) * (besselJ (-(2 * ν)) (2 * z * Real.cos θ) * cos (2 * μ * θ)))
    (fun θ _ => by simp only; ring)]
  rw [intervalIntegral.integral_add (hJ1.const_mul _) (hJ2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    dlmf_10_22_13 (by linarith [hν.2]) μ hz]
  have h2 := dlmf_10_22_13 (ν := -ν) (by simp; linarith [hν.2]) μ hz
  rw [show 2 * -ν = -(2 * ν) by ring] at h2
  rw [h2, show -ν + μ = μ - ν by ring, show -ν - μ = -μ - ν by ring]
  ring

end Azurite.DLMF
