/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21Nu
public import Azurite.Texts.DLMF.Chapter10.Section14Hansen

@[expose] public section

/-!
# §10.21(iv): `j_{ν,m}/ν` and `j′_{ν,m}/ν` are decreasing

For `ν, μ > 0`, `x(J′_νJ_μ − J_νJ′_μ) = (ν² − μ²)∫₀ˣ J_νJ_μ dt/t` (`besselWr_eq_integral`). At a zero `x = c` of
`J_ν` or `J′_ν`, dividing by `μ − ν` and letting `μ → ν` expresses `dc/dν` (10.21.17–10.21.18) by
`∫₀ᶜ J_ν² dt/t`. On the other hand `(xJ′_ν)² + (x² − ν²)J_ν² + 2xJ_νJ′_ν − 2ν²∫₀ˣ J_ν² dt/t` has derivative
`2xJ′_ν² ≥ 0` and limit `0` at `0+`, so it is positive (`two_mul_integral_lt`); at the zeros this says exactly
`dc/dν < c/ν`.
-/

open Set Filter Topology MeasureTheory
open scoped Real

namespace Azurite.DLMF

variable {ν : ℝ}

theorem abs_besselJr_le (hν : 0 ≤ ν) {t : ℝ} (ht : 0 < t) :
    |besselJr ν t| ≤ (t / 2) ^ ν / Real.Gamma (ν + 1) := abs_besselJR_le hν ht

theorem abs_besselJr_le_one (hν : 0 ≤ ν) (t : ℝ) : |besselJr ν t| ≤ 1 := abs_besselJR_le_one hν t

theorem integrableOn_half_rpow_div (hν : 0 < ν) (x : ℝ) :
    IntegrableOn (fun t : ℝ => (t / 2) ^ ν / Real.Gamma (ν + 1) / t) (Ioc 0 x) := by
  rcases le_or_gt x 0 with hx | hx
  · rw [Ioc_eq_empty (not_lt.2 hx)]; exact integrableOn_empty
  have h := ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x) (r := ν - 1) (by linarith)).1).const_mul
    ((1 / 2) ^ ν / Real.Gamma (ν + 1))
  refine IntegrableOn.congr_fun h (fun t ht => ?_) measurableSet_Ioc
  have ht0 : 0 < t := ht.1
  rw [Real.rpow_sub_one ht0.ne', div_eq_mul_one_div t 2, Real.mul_rpow ht0.le (by norm_num)]
  field_simp

theorem continuousOn_besselJr_mul_div (ν μ : ℝ) :
    ContinuousOn (fun t => besselJr ν t * besselJr μ t / t) (Ioi 0) :=
  ((continuousOn_besselJr' ν).mul (continuousOn_besselJr' μ)).div continuousOn_id fun _ ht => (mem_Ioi.1 ht).ne'

theorem norm_besselJr_mul_div_le {μ : ℝ} (hν : 0 ≤ ν) (hμ : 0 ≤ μ) {t : ℝ} (ht : 0 < t) :
    ‖besselJr ν t * besselJr μ t / t‖ ≤ (t / 2) ^ ν / Real.Gamma (ν + 1) / t := by
  rw [norm_div, Real.norm_of_nonneg ht.le, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine div_le_div_of_nonneg_right ?_ ht.le
  have h1 := abs_besselJr_le hν ht
  have h2 := abs_besselJr_le_one hμ t
  exact (mul_le_of_le_one_right (abs_nonneg _) h2).trans h1

theorem integrableOn_besselJr_mul_div {μ : ℝ} (hν : 0 < ν) (hμ : 0 ≤ μ) (x : ℝ) :
    IntegrableOn (fun t => besselJr ν t * besselJr μ t / t) (Ioc 0 x) := by
  refine (integrableOn_half_rpow_div hν x).mono' (((continuousOn_besselJr_mul_div ν μ).mono
    fun t (ht : t ∈ Ioc 0 x) => ht.1).aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using norm_besselJr_mul_div_le hν.le hμ ht.1

/-- `x(J′_νJ_μ − J_νJ′_μ) = (ν² − μ²)∫₀ˣ J_νJ_μ dt/t`, `ν, μ, x > 0`. -/
theorem besselWr_eq_integral {μ : ℝ} (hν : 0 < ν) (hμ : 0 < μ) {x : ℝ} (hx : 0 < x) :
    besselWr ν μ x = (ν ^ 2 - μ ^ 2) * ∫ t in Ioc 0 x, besselJr ν t * besselJr μ t / t := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (f := besselWr ν μ)
    (f' := fun t => (ν ^ 2 - μ ^ 2) * (besselJr ν t * besselJr μ t / t)) hx
    (fun t ht => (hasDerivAt_besselWr ν μ ht.1).congr_deriv (by ring))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).2
      ((integrableOn_besselJr_mul_div hν hμ.le x).const_mul _))
    (tendsto_besselWr_zero hν.le hμ)
    ((hasDerivAt_besselWr ν μ hx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [intervalIntegral.integral_of_le hx.le, integral_const_mul, sub_zero] at h
  exact h.symm

/-- `x(J′_νJ_μ − J_νJ′_μ)/(μ − ν) → −2ν∫₀ˣ J_ν² dt/t` as `μ → ν`. -/
theorem tendsto_besselWr_div (hν : 0 < ν) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun μ => besselWr ν μ x / (μ - ν)) (𝓝[≠] ν)
      (𝓝 (-(2 * ν * ∫ t in Ioc 0 x, besselJr ν t ^ 2 / t))) := by
  have h1 : Tendsto (fun μ => ∫ t in Ioc 0 x, besselJr ν t * besselJr μ t / t) (𝓝 ν)
      (𝓝 (∫ t in Ioc 0 x, besselJr ν t * besselJr ν t / t)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun μ =>
      ((continuousOn_besselJr_mul_div ν μ).mono fun t (ht : t ∈ Ioc 0 x) => ht.1).aestronglyMeasurable measurableSet_Ioc)
      ?_ (integrableOn_half_rpow_div hν x) ?_
    · filter_upwards [eventually_gt_nhds hν] with μ hμ
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        using norm_besselJr_mul_div_le hν.le hμ.le ht.1
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hc : Tendsto (fun μ : ℝ => besselJr μ t) (𝓝 ν) (𝓝 (besselJr ν t)) :=
        (continuousAt_besselJYr₂ (p := (ν, t)) ht.1).1.tendsto.comp
          ((by fun_prop : Continuous fun μ : ℝ => (μ, t)).tendsto ν)
      exact (hc.const_mul _).div_const _
  have h2 : Tendsto (fun μ : ℝ => -(ν + μ)) (𝓝 ν) (𝓝 (-(ν + ν))) :=
    (by fun_prop : Continuous fun μ : ℝ => -(ν + μ)).tendsto ν
  have h3 := (h2.mul h1).mono_left (nhdsWithin_le_nhds (s := {ν}ᶜ))
  have e : -(ν + ν) * ∫ t in Ioc 0 x, besselJr ν t * besselJr ν t / t =
      -(2 * ν * ∫ t in Ioc 0 x, besselJr ν t ^ 2 / t) := by
    simp only [← pow_two]; ring
  rw [e] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_gt_nhds hν)] with μ h4 h5
  have h6 : μ - ν ≠ 0 := sub_ne_zero.2 h4
  rw [besselWr_eq_integral hν h5 hx]
  field_simp; ring

/-- `2ν²∫₀ˣ J_ν² dt/t < (xJ′_ν)² + (x² − ν²)J_ν² + 2xJ_νJ′_ν`, `ν, x > 0`. -/
theorem two_mul_integral_lt (hν : 0 < ν) {x : ℝ} (hx : 0 < x) :
    2 * ν ^ 2 * ∫ t in Ioc 0 x, besselJr ν t ^ 2 / t <
      (x * besselJrD ν x) ^ 2 + (x ^ 2 - ν ^ 2) * besselJr ν x ^ 2 +
        2 * (besselJr ν x * (x * besselJrD ν x)) := by
  have hint : ∀ x : ℝ, IntegrableOn (fun t => besselJr ν t ^ 2 / t) (Ioc 0 x) := fun x => by
    simpa only [← pow_two] using integrableOn_besselJr_mul_div hν hν.le x
  have hcont : ContinuousOn (fun t => besselJr ν t ^ 2 / t) (Ioi 0) := by
    simpa only [← pow_two] using continuousOn_besselJr_mul_div ν ν
  set R : ℝ → ℝ := fun x => (x * besselJrD ν x) ^ 2 + (x ^ 2 - ν ^ 2) * besselJr ν x ^ 2 +
    2 * (besselJr ν x * (x * besselJrD ν x)) - 2 * ν ^ 2 * ∫ t in Ioc 0 x, besselJr ν t ^ 2 / t with hR
  have hd : ∀ y : ℝ, 0 < y → HasDerivAt R (2 * y * besselJrD ν y ^ 2) y := fun y hy => by
    have a1 := hasDerivAt_besselJr (ν := ν) hy
    have a2 := (hasDerivAt_id' y).mul (hasDerivAt_besselJrD (ν := ν) hy)
    have a3 := hasDerivAt_setIntegral_Ioc_zero hcont (fun x _ => hint x) hy
    have a4 := (((a2.pow 2).add ((((hasDerivAt_id' y).pow 2).sub_const (ν ^ 2)).mul (a1.pow 2))).add
      ((a1.mul a2).const_mul 2)).sub (a3.const_mul (2 * ν ^ 2))
    refine a4.congr_deriv ?_
    simp only [Pi.mul_apply, Pi.pow_apply]
    field_simp; ring
  have hcR : ContinuousOn R (Ioi 0) := fun y hy => (hd y hy).continuousAt.continuousWithinAt
  have hlim : Tendsto R (𝓝[>] 0) (𝓝 0) := by
    have b1 := tendsto_mul_besselJrD hν
    have b2 := tendsto_besselJr_zero hν
    have b3 := tendsto_setIntegral_Ioc_zero (hint 1)
    have b4 : Tendsto (fun x : ℝ => x ^ 2 - ν ^ 2) (𝓝[>] 0) (𝓝 (0 ^ 2 - ν ^ 2)) :=
      ((by fun_prop : Continuous fun x : ℝ => x ^ 2 - ν ^ 2).tendsto 0).mono_left nhdsWithin_le_nhds
    have h := (((b1.pow 2).add (b4.mul (b2.pow 2))).add ((b2.mul b1).const_mul 2)).sub (b3.const_mul (2 * ν ^ 2))
    simpa using h
  have hmono : MonotoneOn R (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) hcR
      (fun y hy => ?_) fun y hy => ?_ <;> rw [interior_Ioi] at hy
    · exact (hd y hy).differentiableAt.differentiableWithinAt
    · have : (0 : ℝ) < y := hy
      rw [(hd y hy).deriv]; positivity
  have hstrict : StrictMonoOn R (Ioc 0 ν) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 ν) (hcR.mono fun y hy => hy.1) fun y hy => ?_
    rw [interior_Ioc] at hy
    have h1 := (besselJrD_pos hν).2 y hy.1 hy.2.le
    have h2 : 0 < y := hy.1
    rw [(hd y hy.1).deriv]; positivity
  set a := min x ν with ha
  have ha0 : 0 < a := lt_min hx hν
  have hnn : 0 ≤ R (a / 2) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < a / 2 by positivity)] with y hy
    exact hmono (mem_Ioi.2 hy.1) (mem_Ioi.2 (by positivity)) hy.2.le
  have h1 : R (a / 2) < R a := hstrict ⟨by positivity, by linarith [min_le_right x ν]⟩
    ⟨ha0, min_le_right _ _⟩ (by linarith)
  have h2 : R a ≤ R x := hmono (mem_Ioi.2 ha0) (mem_Ioi.2 hx) (min_le_left _ _)
  have h3 : 0 < R x := by linarith
  simp only [hR] at h3
  linarith

/-- `dc/dν < c/ν` at a positive zero `c` of `J_ν`, `ν > 0` (`dc/dν` from 10.21.17). -/
theorem dcdnu_lt (hν : 0 < ν) {x : ℝ} (hx : 0 < x) (h0 : besselJr ν x = 0) :
    2 * x * ∫ t in Ioi (0 : ℝ), besselKr 0 (2 * x * Real.sinh t) * Real.exp (-(2 * ν * t)) < x / ν := by
  rw [← crossInt_17]
  set A := crossInt 0 1 0 (2 * ν) x
  set K := ∫ t in Ioc 0 x, besselJr ν t ^ 2 / t with hK
  have hπ := Real.pi_pos
  have h1 := tendsto_besselCross_div (ν := ν) (c := fun _ => x) hx tendsto_const_nhds
  have h2 := (tendsto_besselWr_div hν hx).mul_const (besselYr ν x)
  have h3 : -(2 * ν * K) * besselYr ν x = x * besselJrD ν x * (4 / π * A) := by
    refine tendsto_nhds_unique (h2.congr fun μ => ?_) (h1.const_mul (x * besselJrD ν x))
    rw [besselWr, besselCross, h0]; ring
  have hW := besselJr_wronskian (ν := ν) hx
  rw [h0, zero_mul, zero_sub] at hW
  have h4 : ν * K = (x * besselJrD ν x) ^ 2 * A := by
    have h5 : 2 * ν * K * (2 / (π * x)) = x * besselJrD ν x ^ 2 * (4 / π * A) := by
      rw [← hW]; linear_combination besselJrD ν x * h3
    field_simp at h5
    linear_combination h5 / 4
  have h6 := two_mul_integral_lt hν hx
  rw [h0, ← hK] at h6
  have hJ : 0 < (x * besselJrD ν x) ^ 2 := by
    have hne : besselJrD ν x ≠ 0 := fun h => by
      rw [h, mul_zero, neg_zero] at hW
      exact absurd hW.symm (by positivity)
    positivity
  have h7 : 2 * ν * A < 1 := by
    refine lt_of_mul_lt_mul_left ?_ hJ.le
    linear_combination h6 - 2 * ν * h4
  rw [lt_div_iff₀ hν]
  nlinarith

/-- `dc′/dν < c′/ν` at a zero `c′ > ν > 0` of `J′_ν` (`dc′/dν` from 10.21.18). -/
theorem dcddnu_lt (hν : 0 < ν) {x : ℝ} (hx : ν < x) (h0 : besselJrD ν x = 0) :
    2 * x / (x ^ 2 - ν ^ 2) * ∫ t in Ioi (0 : ℝ), (x ^ 2 * Real.cosh (2 * t) - ν ^ 2) *
      besselKr 0 (2 * x * Real.sinh t) * Real.exp (-(2 * ν * t)) < x / ν := by
  have hx0 : 0 < x := hν.trans hx
  have hE : 0 < x ^ 2 - ν ^ 2 := by nlinarith
  rw [← crossInt_18]
  set A := crossInt (x ^ 2) (-ν ^ 2) 0 (2 * ν) x
  set K := ∫ t in Ioc 0 x, besselJr ν t ^ 2 / t with hK
  have hπ := Real.pi_pos
  have h1 := tendsto_besselCrossD_div (ν := ν) (c := fun _ => x) hx0 tendsto_const_nhds
  have h2 := (tendsto_besselWr_div hν hx0).mul_const (besselYrD ν x)
  have h3 : -(2 * ν * K) * besselYrD ν x = -(x * besselJr ν x) * (4 / π * A / x ^ 2) := by
    refine tendsto_nhds_unique (h2.congr fun μ => ?_) (h1.const_mul (-(x * besselJr ν x)))
    rw [besselWr, besselCrossD, h0]; ring
  have hW := besselJr_wronskian (ν := ν) hx0
  rw [h0, mul_zero, sub_zero] at hW
  have h4 : ν * K = besselJr ν x ^ 2 * A := by
    have h5 : 2 * ν * K * (2 / (π * x)) = x * besselJr ν x ^ 2 * (4 / π * A / x ^ 2) := by
      rw [← hW]; linear_combination (-besselJr ν x) * h3
    field_simp at h5
    linear_combination h5 / 4
  have h6 := two_mul_integral_lt hν hx0
  rw [h0, ← hK] at h6
  have hJ : 0 < besselJr ν x ^ 2 := by
    have hne : besselJr ν x ≠ 0 := fun h => by
      rw [h, zero_mul] at hW
      exact absurd hW.symm (by positivity)
    positivity
  have h7 : 2 * ν * A < x ^ 2 - ν ^ 2 := by
    refine lt_of_mul_lt_mul_left ?_ hJ.le
    linear_combination h6 - 2 * ν * h4
  rw [div_mul_eq_mul_div, div_lt_div_iff₀ hE hν]
  nlinarith

/-- `c(ν)/ν` decreases on `(0, ∞)` when `c′(ν) < c(ν)/ν`. -/
theorem strictAntiOn_div_of_deriv_lt {c c' : ℝ → ℝ} (hd : ∀ ν : ℝ, 0 < ν → HasDerivAt c (c' ν) ν)
    (hlt : ∀ ν : ℝ, 0 < ν → c' ν < c ν / ν) : StrictAntiOn (fun ν => c ν / ν) (Ioi 0) := by
  have h : ∀ ν : ℝ, 0 < ν → HasDerivAt (fun ν => c ν / ν) ((c' ν * ν - c ν * 1) / ν ^ 2) ν := fun ν hν =>
    (hd ν hν).div (hasDerivAt_id' ν) hν.ne'
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun ν hν => (h ν hν).continuousAt.continuousWithinAt) fun ν hν => ?_
  rw [interior_Ioi] at hν
  have hν0 : (0 : ℝ) < ν := hν
  rw [(h ν hν).deriv]
  have := (lt_div_iff₀ hν0).1 (hlt ν hν)
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- **§10.21(iv)**: `j_{ν,m}/ν` and `j′_{ν,m}/ν` are decreasing functions of `ν > 0`, `m = 1, 2, …`. -/
theorem dlmf_10_21_iv_ratio {m : ℕ} (hm : 1 ≤ m) :
    StrictAntiOn (fun ν => besselJZero ν m / ν) (Ioi 0) ∧
      StrictAntiOn (fun ν => besselJdZero ν m / ν) (Ioi 0) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  constructor
  · refine strictAntiOn_div_of_deriv_lt (fun ν hν => hasDerivAt_besselRho_nu (t := m) hν (by linarith))
      fun ν hν => ?_
    obtain ⟨h1, h2⟩ := (dlmf_10_21_i_J hν.le).1 m hm
    exact dcdnu_lt hν h1 ((besselJ_ofReal_eq_zero_iff h1).1 h2)
  · refine strictAntiOn_div_of_deriv_lt (fun ν hν => hasDerivAt_besselSigma_nu (t := m - 1) hν (by linarith))
      fun ν hν => ?_
    have h1 : ν < besselJdZero ν m := (besselSigma_spec (Or.inl ⟨hν, by linarith⟩)).1
    have h2 := ((dlmf_10_21_i_Jd hν).1 m hm).2
    refine dcddnu_lt hν h1 ?_
    change (deriv (besselJ ν) (besselJdZero ν m : ℂ)).re = 0
    rw [h2, Complex.zero_re]

end Azurite.DLMF
