/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21Cross
public import Azurite.Texts.DLMF.Chapter10.Section21Sigma

@[expose] public section

/-!
# DLMF 10.21.3: `ν ≤ j′_{ν,1} < y_{ν,1} < y′_{ν,1} < j_{ν,1} < j′_{ν,2} < ⋯`

By Nicholson's integral, `M_ν(x)² = (4/π²)∫₀^∞ (e^{2νt} + e^{−2νt})K₀(2x sinh t) dt` is strictly decreasing
(`besselM_sq_deriv_neg`: `J_νJ′_ν + Y_νY′_ν < 0`; `strictAntiOn_besselM`). As
`J_νJ′_ν + Y_νY′_ν = M_νN_ν cos(φ_ν − θ_ν)` and `φ_ν − θ_ν ∈ (0, π)`, this says `φ_ν − θ_ν ∈ (½π, π)`
(`besselPhiD_sub_theta_mem`). Comparing the values of the phases at the zeros (10.21.12–10.21.13) gives **10.21.3**
(`dlmf_10_21_3`); and `φ_ν > θ_ν + ½π > 0` shows that the `y′_{ν,m}` are all the positive zeros of `Y′_ν`
(`dlmf_10_21_i_Yd`).
-/

open Set Filter Topology MeasureTheory
open scoped Real

namespace Azurite.DLMF

theorem crossB_neg {δ : ℝ} (hδ : |δ| < 1) (κ : ℝ) {x : ℝ} (hx : 0 < x) : crossB δ κ x < 0 := by
  have hp : ∀ t ∈ Ioi (0 : ℝ), 0 < -(Real.exp (-(κ * t)) *
      (2 * x * Real.sinh t * besselKrD δ (2 * x * Real.sinh t))) := fun t ht =>
    neg_pos.2 (mul_neg_of_pos_of_neg (Real.exp_pos _)
      (mul_neg_of_pos_of_neg (two_mul_sinh_pos hx ht) (besselKrD_neg δ (two_mul_sinh_pos hx ht))))
  have h : 0 < ∫ t in Ioi (0 : ℝ), -(Real.exp (-(κ * t)) *
      (2 * x * Real.sinh t * besselKrD δ (2 * x * Real.sinh t))) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => (hp t ht).le) (integrableOn_crossB hδ κ hx).neg]
    refine lt_of_lt_of_le ?_ (measure_mono (show Ioi (0 : ℝ) ⊆ _ from fun t ht => ⟨(hp t ht).ne', ht⟩))
    simp
  rw [integral_neg] at h
  rw [crossB]; linarith

/-- Nicholson's integral 10.9.30 for real `ν`: `J_ν² + Y_ν² = (4/π²)∫₀^∞ (e^{−2νt} + e^{2νt})K₀(2x sinh t) dt`. -/
theorem besselJr_sq_add_sq (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    besselJr ν x ^ 2 + besselYr ν x ^ 2 = 4 / π ^ 2 * (crossA 0 (2 * ν) x + crossA 0 (-(2 * ν)) x) := by
  have h := nicholson_real (ν : ℂ) hx
  have h0 : |(0 : ℝ)| < 1 := by simp
  have i1 := integrableOn_exp_besselKr h0 hx (-(2 * ν))
  have i2 := integrableOn_exp_besselKr h0 hx (-(-(2 * ν)))
  have e : ∫ t in Ioi (0 : ℝ), Complex.cosh (2 * ν * t) * besselK 0 (2 * x * Real.sinh t) =
      ((1 / 2 * (crossA 0 (2 * ν) x + crossA 0 (-(2 * ν)) x) : ℝ) : ℂ) := by
    simp only [neg_mul (2 * ν)] at i1
    simp only [neg_mul (-(2 * ν))] at i2
    rw [crossA, crossA, ← integral_add i1 i2, ← integral_const_mul,
      ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have hk := besselKr_eq 0 (two_mul_sinh_pos hx ht)
    rw [Complex.ofReal_zero] at hk
    rw [show (2 * x * Real.sinh t : ℂ) = ((2 * x * Real.sinh t : ℝ) : ℂ) by push_cast; ring, ← hk, Complex.cosh]
    push_cast; ring_nf
  have hj : besselJ ν x = (besselJr ν x : ℂ) :=
    Complex.ext (by simp [besselJr]) (by simp [besselJ_ofReal_im ν hx])
  have hy : besselY ν x = (besselYr ν x : ℂ) :=
    Complex.ext (by simp [besselYr]) (by simp [besselY_ofReal_im ν hx])
  rw [e, hj, hy] at h
  have h2 : besselJr ν x ^ 2 + besselYr ν x ^ 2 =
      8 / π ^ 2 * (1 / 2 * (crossA 0 (2 * ν) x + crossA 0 (-(2 * ν)) x)) := by exact_mod_cast h
  rw [h2]; ring

/-- `½(M_ν²)′ = J_νJ′_ν + Y_νY′_ν < 0` on `(0, ∞)`, every real `ν`. -/
theorem besselM_sq_deriv_neg (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    besselJr ν x * besselJrD ν x + besselYr ν x * besselYrD ν x < 0 := by
  have h0 : |(0 : ℝ)| < 1 := by simp
  have h1 := ((hasDerivAt_besselJr (ν := ν) hx).pow 2).add ((hasDerivAt_besselYr (ν := ν) hx).pow 2)
  have h2 := ((hasDerivAt_crossA h0 (2 * ν) hx).add (hasDerivAt_crossA h0 (-(2 * ν)) hx)).const_mul (4 / π ^ 2)
  have h3 := h1.unique (h2.congr_of_eventuallyEq (by
    filter_upwards [eventually_gt_nhds hx] with u hu using besselJr_sq_add_sq ν hu))
  have n1 := div_neg_of_neg_of_pos (crossB_neg h0 (2 * ν) hx) hx
  have n2 := div_neg_of_neg_of_pos (crossB_neg h0 (-(2 * ν)) hx) hx
  have h4 : 4 / π ^ 2 * (crossB 0 (2 * ν) x / x + crossB 0 (-(2 * ν)) x / x) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) (by linarith)
  rw [← h3] at h4
  norm_num at h4
  linarith

/-- `M_ν(x)` is strictly decreasing on `(0, ∞)`, every real `ν`. -/
theorem strictAntiOn_besselM (ν : ℝ) : StrictAntiOn (besselM ν) (Ioi 0) := by
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt (fun x => besselJr ν x ^ 2 + besselYr ν x ^ 2) _ x := fun x hx =>
    ((hasDerivAt_besselJr (ν := ν) hx).pow 2).add ((hasDerivAt_besselYr (ν := ν) hx).pow 2)
  have h : StrictAntiOn (fun x => besselJr ν x ^ 2 + besselYr ν x ^ 2) (Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      fun x hx => ?_
    rw [interior_Ioi] at hx
    rw [(hd x hx).deriv]
    have := besselM_sq_deriv_neg ν hx
    norm_num; linarith
  intro x hx y hy hxy
  exact Real.sqrt_lt_sqrt (by positivity) (h hx hy hxy)

variable {ν : ℝ}

/-- `½π < φ_ν(x) − θ_ν(x) < π`. -/
theorem besselPhiD_sub_theta_mem (hν : 0 ≤ ν) {x : ℝ} (hx : 0 < x) :
    besselPhiD ν x - besselTheta ν x ∈ Ioo (π / 2) π := by
  obtain ⟨h1, h2⟩ := besselPhiD_sub_mem hν hx
  refine ⟨?_, h2⟩
  by_contra hle
  push Not at hle
  have hc : 0 ≤ Real.cos (besselPhiD ν x - besselTheta ν x) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hle
  have hd := besselM_sq_deriv_neg ν hx
  rw [besselJr, besselYr, besselJrD, besselYrD, (dlmf_10_18_4 hν hx).1, (dlmf_10_18_4 hν hx).2,
    (dlmf_10_18_5 hν hx).1, (dlmf_10_18_5 hν hx).2] at hd
  simp only [Complex.ofReal_re] at hd
  rw [Real.cos_sub] at hc
  have := mul_nonneg (mul_pos (besselM_pos ν hx) (besselN_pos ν hx)).le hc
  linarith

/-- **DLMF 10.21.3**: `ν ≤ j′_{ν,1} < y_{ν,1} < y′_{ν,1} < j_{ν,1} < j′_{ν,2} < y_{ν,2} < ⋯`, `ν ≥ 0`. -/
theorem dlmf_10_21_3 (hν : 0 ≤ ν) : ν ≤ besselJdZero ν 1 ∧ ∀ m : ℕ, 1 ≤ m →
    besselJdZero ν m < besselYZero ν m ∧ besselYZero ν m < besselYdZero ν m ∧
      besselYdZero ν m < besselJZero ν m ∧ besselJZero ν m < besselJdZero ν (m + 1) := by
  have hπ := Real.pi_pos
  refine ⟨?_, fun m hm => ?_⟩
  · rcases hν.lt_or_eq with h | rfl
    · exact (dlmf_10_21_i_Jd h).2.2.2.le
    · rw [dlmf_10_21_1.1]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hθ := strictMonoOn_besselTheta hν
  obtain ⟨y0, y1⟩ := besselRho_spec hν (t := m - 1 / 2) (by linarith)
  obtain ⟨j0, j1⟩ := besselRho_spec hν (t := m) (by linarith)
  have ayd := sigmaAdm_of_pos hν (t := m - 1 / 2) (by linarith)
  have aj2 := sigmaAdm_of_pos hν (t := ((m + 1 : ℕ) : ℝ) - 1) (by push_cast; linarith)
  have yd0 := besselSigma_pos ayd
  have yd1 := (besselSigma_spec ayd).2
  have jd0 := besselSigma_pos aj2
  have jd1 := (besselSigma_spec aj2).2
  obtain ⟨a1, a2⟩ := besselPhiD_sub_theta_mem hν yd0
  obtain ⟨b1, b2⟩ := besselPhiD_sub_theta_mem hν jd0
  rw [yd1] at a1 a2
  rw [jd1] at b1 b2
  push_cast at b1 b2
  refine ⟨?_, (hθ.lt_iff_lt (mem_Ioi.2 y0) (mem_Ioi.2 yd0)).1 ?_, (hθ.lt_iff_lt (mem_Ioi.2 yd0)
    (mem_Ioi.2 j0)).1 ?_, (hθ.lt_iff_lt (mem_Ioi.2 j0) (mem_Ioi.2 jd0)).1 ?_⟩
  · by_cases hadm : SigmaAdm ν ((m : ℝ) - 1)
    · have c0 := besselSigma_pos hadm
      obtain ⟨c1, -⟩ := besselPhiD_sub_theta_mem hν c0
      rw [(besselSigma_spec hadm).2] at c1
      refine (hθ.lt_iff_lt (mem_Ioi.2 c0) (mem_Ioi.2 y0)).1 ?_
      rw [y1]; linarith
    · rw [besselJdZero, besselSigma, dite_eq_right hadm]; exact y0
  · rw [y1]; linarith
  · rw [j1]; linarith
  · rw [j1]; push_cast; linarith

/-- **`y′_{ν,m}` is the `m`-th positive zero of `Y′_ν`** (`ν ≥ 0`), and `ν < y′_{ν,1}`. -/
theorem dlmf_10_21_i_Yd (hν : 0 ≤ ν) :
    (∀ m : ℕ, 1 ≤ m → 0 < besselYdZero ν m ∧ deriv (besselY ν) (besselYdZero ν m) = 0) ∧
      StrictMono (fun m : ℕ => besselYdZero ν (m + 1)) ∧
      (∀ x : ℝ, 0 < x → deriv (besselY ν) x = 0 → ∃ m : ℕ, 1 ≤ m ∧ x = besselYdZero ν m) ∧
      ν < besselYdZero ν 1 := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := besselYdZero_spec hν
  refine ⟨fun m hm => ⟨hν.trans_lt (h1 m hm).1, (h1 m hm).2⟩, h2, fun x hx h0 => ?_, (h1 1 le_rfl).1⟩
  rw [(dlmf_10_18_5 hν hx).2, Complex.ofReal_eq_zero, mul_eq_zero, or_iff_right (besselN_pos ν hx).ne',
    Real.sin_eq_zero_iff] at h0
  obtain ⟨k, hk⟩ := h0
  have hθ := neg_pi_div_two_lt_besselTheta hν hx
  have hφ := (besselPhiD_sub_theta_mem hν hx).1
  have hk0 : 0 < k := by
    have : 0 < (k : ℝ) * π := by rw [hk]; linarith
    exact_mod_cast pos_of_mul_pos_left this hπ.le
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m := ⟨k.toNat, (Int.toNat_of_nonneg hk0.le).symm⟩
  have hm : 1 ≤ m := by omega
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  push_cast at hk
  have hxν : ν < x := by
    by_contra hle
    push Not at hle
    have := besselPhiD_lt_pi_div_two hν hx hle
    nlinarith
  refine ⟨m, hm, ((besselSigma_eq_iff (sigmaAdm_of_pos hν (by linarith)) hxν).2 ?_).symm⟩
  rw [← hk]; ring

end Azurite.DLMF
