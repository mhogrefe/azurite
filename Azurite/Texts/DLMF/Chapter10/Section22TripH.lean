/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Cauchy
public import Azurite.Texts.DLMF.Chapter10.Section22Trip

@[expose] public section

/-!
# DLMF §10.22(iv): 10.22.75

`∫₀^∞ t^{1+ν}K_ν(xt)J_ν(bt)J_ν(ct)dt` is elementary (`integral_mix_JJ` with `m = ν + 1`), and extends
to `ℜz > 0`; with `z = −iζ` it is the integral of `H^{(1)}_ν(ζt)`, `ℑζ > 0`. The regularized value
(`tripVal`) is continuous up to `ζ = a > 0` (`a ≠ b + c, |b − c|`). The factors
`((b ± c)² − ζ²)^{−ν−½}` pick up a phase when `(b ± c)² < a²`; `Y_ν = (H^{(1)}_ν − H^{(2)}_ν)/(2i)` is
**10.22.75**.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real Nat ComplexConjugate

namespace Azurite.DLMF

/-! ### The integral with `K_ν` -/

/-- `t^{1+ν}J_ν(bt)J_ν(ct)`. -/
noncomputable def tripYw (b c : ℝ) (ν : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (1 + ν) * (besselJ ν (b * t) * besselJ ν (c * t))

noncomputable def tripD (b c : ℝ) (ν : ℂ) : ℂ :=
  ((2 : ℝ) : ℂ) ^ ν * Gamma (2 * ν + 1) / Gamma (ν + 1) * ((b * c : ℝ) : ℂ) ^ ν

noncomputable def tripKv (b c : ℝ) (ν z : ℂ) : ℂ :=
  tripD b c ν * z ^ ν * (z ^ 2 + ((b + c : ℝ) : ℂ) ^ 2) ^ (-ν - 1 / 2) *
    (z ^ 2 + ((b - c : ℝ) : ℂ) ^ 2) ^ (-ν - 1 / 2)

theorem continuousOn_tripYw {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (ν : ℂ) :
    ContinuousOn (tripYw b c ν) (Ioi 0) :=
  (ws_continuousOn_cpow _).mul ((continuousOn_besselJ_scaled ν hb).mul
    (continuousOn_besselJ_scaled ν hc))

theorem exists_norm_tripYw_le {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {ν : ℂ} (hν : -(1 / 2) < ν.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ‖tripYw b c ν t‖ ≤ C * t ^ (1 + 3 * ν.re) := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_besselJ_scaled_le_rpow hb hν.le
  obtain ⟨C, hC0, hC⟩ := exists_norm_besselJ_scaled_le_rpow hc hν.le
  refine ⟨B * C, by positivity, fun t ht => ?_⟩
  rw [tripYw, norm_mul, norm_mul, norm_cpow_ofReal_pos ht, add_re, one_re]
  calc _ ≤ t ^ (1 + ν.re) * (B * t ^ ν.re * (C * t ^ ν.re)) := by
        gcongr
        · exact hB t ht
        · exact hC t ht
    _ = _ := by
      rw [show 1 + 3 * ν.re = (1 + ν.re) + ν.re + ν.re by ring,
        Real.rpow_add ht (1 + ν.re + ν.re) ν.re, Real.rpow_add ht (1 + ν.re) ν.re]
      ring

theorem integral_tripK_real {b c x : ℝ} (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) {ν : ℂ}
    (hν : -(1 / 2) < ν.re) :
    ∫ t in Ioi (0 : ℝ), besselK ν (x * t) * tripYw b c ν t = tripKv b c ν x := by
  have hν1 : 0 < (ν + 1).re := by rw [add_re, one_re]; linarith
  have hm : 0 < ((ν + 1) + ν).re := by rw [add_re, add_re, one_re]; linarith
  have h := (integral_mix_JJ hb hc hx hν (m := ν + 1) hm).2
  have hx2 : 0 < x / 2 := by positivity
  have e : ∀ t ∈ Ioi (0 : ℝ), besselK ν (x * t) * tripYw b c ν t =
      1 / 2 * ((x / 2 : ℝ) : ℂ) ^ ν * (t * besselJ ν (b * t) * besselJ ν (c * t) *
        ∫ u in Ioi (0 : ℝ), gaussMixK x (ν + 1) t u) := fun t ht => by
    have ht0 : (0 : ℝ) < t := ht
    have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht0.ne'
    have hre : 0 < ((x : ℂ) * t).re := by rw [← ofReal_mul, ofReal_re]; positivity
    have n1 := ofReal_cpow_ne ht0 ν
    have e0 : besselK (-ν) (x * t) = 1 / 2 * ((x / 2 : ℝ) : ℂ) ^ ν * (t : ℂ) ^ (-ν) *
        ∫ u in Ioi (0 : ℝ), gaussMixK x (ν + 1) t u := by
      rw [besselK_eq_gauss (-ν) hx ht0, neg_neg]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      simp only [gaussMixK]
      rw [show -(ν + 1) = -ν - 1 by ring]
    rw [← besselK_neg ν hre, e0, tripYw, cpow_add _ _ htc, cpow_one, cpow_neg]
    generalize ∫ u in Ioi (0 : ℝ), gaussMixK x (ν + 1) t u = Q
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, h]
  set P : ℝ := x ^ 2 + b ^ 2 + c ^ 2 with hP
  have hP0 : 0 < P := by positivity
  set M1 : ℝ := x ^ 2 + (b + c) ^ 2 with hM1
  set M2 : ℝ := x ^ 2 + (b - c) ^ 2 with hM2
  have m1 : 0 < M1 := by positivity
  have m2 : 0 < M2 := by positivity
  have hMM : 1 - (2 * b * c / P) ^ 2 = M1 * M2 / P ^ 2 := by
    rw [eq_div_iff (by positivity), sub_mul, div_pow, div_mul_cancel₀ _ (by positivity)]
    rw [hM1, hM2, hP]; ring
  have hq : ‖(((2 * b * c / P) ^ 2 : ℝ) : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_of_nonneg (by positivity)]
    have : 0 < M1 * M2 / P ^ 2 := by positivity
    linarith
  have hbc : 0 < b * c := mul_pos hb hc
  rw [show (ν + 1 + ν + 1) / 2 = ν + 1 by ring, hypRegSeries_comm, hypRegSeries_cancel hν1 _ hq,
    show (1 : ℂ) - (((2 * b * c / P) ^ 2 : ℝ) : ℂ) = ((M1 * M2 / P ^ 2 : ℝ) : ℂ) by
      rw [← hMM]; push_cast; ring, tripKv, tripD,
    show (x : ℂ) ^ 2 + ((b + c : ℝ) : ℂ) ^ 2 = (M1 : ℂ) by rw [hM1]; push_cast; ring,
    show (x : ℂ) ^ 2 + ((b - c : ℝ) : ℂ) ^ 2 = (M2 : ℂ) by rw [hM2]; push_cast; ring,
    show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, show ν + 1 + ν = 2 * ν + 1 by ring]
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have key : 1 / 2 * ((x / 2 : ℝ) : ℂ) ^ ν * (1 / 2 * ((4 : ℝ) : ℂ) ^ (ν + 1) *
      (((P : ℝ) : ℂ) ^ (2 * ν + 1))⁻¹ * ((M1 * M2 / P ^ 2 : ℝ) : ℂ) ^ (-((2 * ν + 1) / 2))) =
      ((2 : ℝ) : ℂ) ^ ν * (x : ℂ) ^ ν * (M1 : ℂ) ^ (-ν - 1 / 2) * (M2 : ℂ) ^ (-ν - 1 / 2) := by
    rw [cpow_add _ _ (by norm_num : ((4 : ℝ) : ℂ) ≠ 0), cpow_one, ofReal_cpow_exp hx2,
      ofReal_cpow_exp (by norm_num : (0 : ℝ) < 4), ofReal_cpow_exp hP0,
      ofReal_cpow_exp (by positivity : 0 < M1 * M2 / P ^ 2), ofReal_cpow_exp two_pos,
      ofReal_cpow_exp hx, ofReal_cpow_exp m1, ofReal_cpow_exp m2, ← Complex.exp_neg,
      Real.log_div hx.ne' two_ne_zero, Real.log_div (by positivity) (by positivity),
      Real.log_mul m1.ne' m2.ne', Real.log_pow, hl4]
    calc _ = cexp (((Real.log x - Real.log 2 : ℝ) : ℂ) * ν) *
          cexp (((2 * Real.log 2 : ℝ) : ℂ) * ν) * cexp (-((Real.log P : ℂ) * (2 * ν + 1))) *
          cexp (((Real.log M1 + Real.log M2 - (2 : ℕ) * Real.log P : ℝ) : ℂ) *
            -((2 * ν + 1) / 2)) := by push_cast; ring
      _ = _ := by
        simp only [← Complex.exp_add]
        congr 1; push_cast; ring
  linear_combination (((b * c : ℝ) : ℂ) ^ ν * Gamma (2 * ν + 1) / Gamma (ν + 1)) * key

theorem integral_tripK {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {ν : ℂ} (hν : -(1 / 2) < ν.re) {z : ℂ}
    (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => besselK ν (z * t) * tripYw b c ν t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), besselK ν (z * t) * tripYw b c ν t = tripKv b c ν z := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_tripYw_le hb hc hν
  set U : Set ℂ := {z | 0 < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hKd := differentiableOn_besselK ν
  have hJc := continuousOn_tripYw hb hc ν
  have hcont : ∀ z ∈ U, ContinuousOn (fun t : ℝ => besselK ν (z * t) * tripYw b c ν t) (Ioi 0) :=
    fun z hz => (continuousOn_besselK_scaled ν hz).mul hJc
  -- domination
  have hdom : ∀ ρ : ℝ, 0 < ρ → ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧ ∀ z : ℂ, ρ ≤ z.re →
      ∀ t ∈ Ioi (0 : ℝ), ‖besselK ν (z * t) * tripYw b c ν t‖ ≤ g t := fun ρ hρ => by
    have hm := integral_besselK_mellin (s := ((2 + 3 * ν.re : ℝ) : ℂ)) (ν := (ν.re : ℂ))
      (by rw [ofReal_re, ofReal_re, abs_lt]; constructor <;> linarith) hρ
    refine ⟨_, hm.1.norm.const_mul C, fun z hz t ht => ?_⟩
    have ht0 : (0 : ℝ) < t := ht
    have h1 := norm_besselK_le ν (w := z * t) (ρ := ρ * t) (by positivity)
      (by rw [re_mul_ofReal]; gcongr)
    rw [ofReal_mul] at h1
    rw [norm_mul, norm_mul, norm_cpow_ofReal_pos ht0, sub_re, ofReal_re, one_re,
      show 2 + 3 * ν.re - 1 = 1 + 3 * ν.re by ring]
    calc _ ≤ ‖besselK (ν.re : ℂ) (ρ * t)‖ * (C * t ^ (1 + 3 * ν.re)) := by
          gcongr; exact hC t ht0
      _ = _ := by ring
  constructor
  · obtain ⟨g, hg, hgb⟩ := hdom z.re hz
    exact Integrable.mono' hg ((hcont z hz).aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => hgb z le_rfl t ht)
  have hL : DifferentiableOn ℂ (fun z => ∫ t in Ioi (0 : ℝ), besselK ν (z * t) * tripYw b c ν t) U := by
    refine differentiableOn_integral_of_holo
      (F := fun z (t : ℝ) => besselK ν (z * t) * tripYw b c ν t)
      (F' := fun z (t : ℝ) => deriv (besselK ν) (z * t) * t * tripYw b c ν t)
      (fun z hz => (hcont z hz).aestronglyMeasurable measurableSet_Ioi)
      (fun z hz => ((((hKd.deriv hUo).continuousOn.comp (by fun_prop)
        fun t (ht : t ∈ Ioi (0 : ℝ)) => mem_halfPlane_mul hz ht).mul (by fun_prop)).mul
          hJc).aestronglyMeasurable measurableSet_Ioi) ?_
    intro z₀ hz₀
    have hz₀' : 0 < z₀.re := hz₀
    have hre : ∀ z ∈ Metric.closedBall z₀ (2 * (z₀.re / 4)), z₀.re / 2 ≤ z.re := fun z hz => by
      have h1 := (abs_le.1 (abs_re_le_norm (z - z₀))).1
      rw [mem_closedBall_iff_norm] at hz
      rw [sub_re] at h1; linarith
    obtain ⟨g, hg, hgb⟩ := hdom _ (half_pos hz₀')
    refine ⟨z₀.re / 4, by positivity, fun z hz => ?_, g, hg, ?_, ?_⟩
    · have := hre z (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by linarith)) hz)
      change 0 < z.re; linarith
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
      have hzU : z * t ∈ U := mem_halfPlane_mul (by linarith [hre z hz]) ht
      have h1 := (hKd.differentiableAt (hUo.mem_nhds hzU)).hasDerivAt
      have h2 : HasDerivAt (fun z : ℂ => z * (t : ℂ)) (t : ℂ) z := by
        simpa using (hasDerivAt_id z).mul_const (t : ℂ)
      exact (h1.comp z h2).mul_const _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
      exact hgb z (hre z hz) t ht
  have hfac : ∀ r : ℝ, DifferentiableOn ℂ (fun z : ℂ => (z ^ 2 + (r : ℂ) ^ 2) ^ (-ν - 1 / 2)) U :=
    fun r z hz => (DifferentiableAt.cpow_const (f := fun z : ℂ => z ^ 2 + (r : ℂ) ^ 2)
      (by fun_prop) (laplace_sq_add_sq_mem (a := z) (b := (r : ℂ))
      (by rw [ofReal_im, abs_zero]; exact hz))).differentiableWithinAt
  have hR : DifferentiableOn ℂ (tripKv b c ν) U :=
    (((DifferentiableOn.const_mul (fun z hz => (differentiableAt_id.cpow_const
      (by rw [mem_slitPlane_iff]; exact Or.inl hz)).differentiableWithinAt) _)).mul
        (hfac (b + c))).mul (hfac (b - c))
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (hL.analyticOnNhd hUo)
    (hR.analyticOnNhd hUo) (convex_halfSpace_re_gt 0).isPreconnected
    (by change (0 : ℝ) < (1 : ℂ).re; rw [one_re]; exact one_pos)
    (frequently_real_near_one (P := fun z => ∫ t in Ioi (0 : ℝ), besselK ν (z * t) *
      tripYw b c ν t = tripKv b c ν z) fun x hx => integral_tripK_real hb hc hx hν) hz

/-! ### `H^{(1)}_ν(ζt)` on the ray `ζ = a(1 + iε)` -/

noncomputable def tripHf (b c : ℝ) (ν ζ : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (1 + ν) * (hankelH1 ν (ζ * t) * besselJ ν (b * t) * besselJ ν (c * t))

noncomputable def tripHv (b c : ℝ) (ν ζ : ℂ) : ℂ :=
  2 / (π * I) * cexp (-(ν * π * I / 2)) * tripKv b c ν (-I * ζ)

theorem integral_tripH_upper {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {ν : ℂ} (hν : -(1 / 2) < ν.re)
    {ζ : ℂ} (hζ : 0 < ζ.im) : IntegrableOn (tripHf b c ν ζ) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), tripHf b c ν ζ t = tripHv b c ν ζ := by
  have hzre : 0 < (-I * ζ).re := by simpa using hζ
  have hIz : I * (-I * ζ) = ζ := by rw [← mul_assoc, mul_neg, I_mul_I]; ring
  obtain ⟨h1, h2⟩ := integral_tripK hb hc hν hzre
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hE : cexp (-(ν * π * I / 2)) * cexp (ν * π * I / 2) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have e1 : ∀ t ∈ Ioi (0 : ℝ), 2 / (π * I) * cexp (-(ν * π * I / 2)) *
      (besselK ν (-I * ζ * t) * tripYw b c ν t) = tripHf b c ν ζ t := fun t ht => by
    rw [tripYw, tripHf, besselK_eq_hankelH1 ν (mem_halfPlane_mul hzre ht), ← mul_assoc I (-I * ζ), hIz]
    have hI := I_ne_zero
    calc _ = (cexp (-(ν * π * I / 2)) * cexp (ν * π * I / 2)) * (2 / (π * I) * (π * I / 2)) *
          ((t : ℂ) ^ (1 + ν) * (hankelH1 ν (ζ * t) * besselJ ν (b * t) * besselJ ν (c * t))) := by ring
      _ = _ := by rw [hE]; field_simp
  constructor
  · exact (h1.const_mul (2 / (π * I) * cexp (-(ν * π * I / 2)))).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi e1)
  · rw [← setIntegral_congr_fun measurableSet_Ioi e1, integral_const_mul, h2, tripHv]

theorem besselPair_H {ζ : ℂ} (hζ : ∀ t : ℝ, 0 < t → ζ * t ∈ slitPlane) (hζ0 : ζ ≠ 0) (ν : ℂ) :
    BesselPair ζ ν (fun t : ℝ => hankelH1 ν (ζ * t)) (fun t : ℝ => hankelH1 (ν + 1) (ζ * t)) :=
  fun t ht => by
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    simp only [cylinderC_hankelH1]
    constructor
    · refine (hasDerivAt_cylinderC_mul 1 I ν ζ (hζ t ht)).comp_ofReal.congr_deriv ?_
      field_simp
    · refine (hasDerivAt_cylinderC_mul_sub 1 I (ν + 1) ζ (hζ t ht)).comp_ofReal.congr_deriv ?_
      rw [add_sub_cancel_right]; field_simp

theorem sonineRay_sq (a ε : ℝ) :
    sonineRay a ε ^ 2 = ((a ^ 2 * (1 - ε ^ 2) : ℝ) : ℂ) + ((2 * a ^ 2 * ε : ℝ) : ℂ) * I := by
  unfold sonineRay; push_cast; linear_combination ((a : ℂ) ^ 2 * ε ^ 2) * I_sq

theorem tripDen_ray_ne {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h1 : a ≠ b + c)
    (h2 : a ≠ |b - c|) (ε : ℝ) : tripDen (sonineRay a ε) b c ≠ 0 := by
  by_cases h0 : ε = 0
  · rw [h0, sonineRay_zero]; exact tripDen_ne ha hb hc h1 h2
  · have him : ∀ r : ℝ, (r : ℂ) ^ 2 - sonineRay a ε ^ 2 ≠ 0 := fun r h => by
      have h3 := congrArg im h
      rw [sonineRay_sq, ← ofReal_pow] at h3
      simp only [sub_im, add_im, ofReal_im, im_ofReal_mul, I_im, zero_im, mul_one, zero_add] at h3
      have : 2 * a ^ 2 * ε ≠ 0 := mul_ne_zero (by positivity) h0
      exact this (by linarith)
    rw [tripDen_eq, neg_ne_zero]
    have h3 := him (b + c)
    have h4 := him (b - c)
    push_cast at h3 h4
    exact mul_ne_zero h3 h4

theorem exists_norm_hankelH1_ray_head' {a : ℝ} (ha : 0 < a) (ν : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖hankelH1 ν (sonineRay a ε * t)‖ ≤ C * t ^ (-(|ν.re| + δ)) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_hankel_disk_le ν hδ hδ1
  set r := min 1 (1 / (2 * a)) with hr
  have hr0 : 0 < r := by positivity
  have hr2 : r ≤ 1 / (2 * a) := min_le_right _ _
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := r) (b := 1)) |>.exists_bound_of_continuousOn
    (f := fun p : ℝ × ℝ => hankelH1 ν (sonineRay a p.1 * p.2))
    ((continuousOn_hankelH1_slitPlane ν).comp (by unfold sonineRay; fun_prop)
      fun p hp => sonineRay_mul_mem ha (hr0.trans_le hp.2.1))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, 1) ⟨⟨le_rfl, zero_le_one⟩,
    ⟨min_le_left _ _, le_rfl⟩⟩)
  have hκ : 0 ≤ |ν.re| + δ := by positivity
  refine ⟨C * a ^ (-(|ν.re| + δ)) + M, by positivity, fun ε hε t ht => ?_⟩
  have ht0 := ht.1
  have hp : 0 < t ^ (-(|ν.re| + δ)) := Real.rpow_pos_of_pos ht0 _
  have hp1 : 1 ≤ t ^ (-(|ν.re| + δ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht.2 (by linarith)
  have hq : 0 ≤ C * a ^ (-(|ν.re| + δ)) := by positivity
  rcases le_or_gt r t with h | h
  · have := hM (ε, t) ⟨hε, ⟨h, ht.2⟩⟩
    calc _ ≤ M := this
      _ ≤ M * t ^ (-(|ν.re| + δ)) := le_mul_of_one_le_right hM0 hp1
      _ ≤ _ := by nlinarith [mul_nonneg hq hp.le]
  · have hlo : a * t ≤ ‖sonineRay a ε * t‖ := by
      have := re_le_norm (sonineRay a ε * t)
      rwa [re_mul_ofReal, sonineRay_re] at this
    have hhi : ‖sonineRay a ε * t‖ ≤ 1 := by
      have h3 : ‖sonineRay a ε‖ ≤ 2 * a := by
        unfold sonineRay
        rw [norm_mul, norm_real, Real.norm_of_nonneg ha.le]
        have h4 : ‖(1 : ℂ) + ε * I‖ ≤ 1 + 1 := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_one, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hε.1]
          linarith [hε.2]
        nlinarith
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht0.le]
      have h5 : t ≤ 1 / (2 * a) := h.le.trans hr2
      rw [le_div_iff₀ (by positivity)] at h5
      nlinarith
    have h6 := (hC _ (slitPlane_ne_zero (sonineRay_mul_mem (ε := ε) ha ht0)) hhi).1
    have h7 : ‖sonineRay a ε * t‖ ^ (-(|ν.re| + δ)) ≤ (a * t) ^ (-(|ν.re| + δ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlo (by linarith)
    rw [Real.mul_rpow ha.le ht0.le] at h7
    calc _ ≤ C * (a ^ (-(|ν.re| + δ)) * t ^ (-(|ν.re| + δ))) := h6.trans (by gcongr)
      _ ≤ _ := by nlinarith [mul_nonneg hM0 hp.le]

theorem continuousAt_tripPhi {ζ b c : ℂ} (hD : tripDen ζ b c ≠ 0) (u u1 v v1 w w1 : ℂ) :
    ContinuousAt (fun p : ℂ × ℂ × ℂ => tripPhi p.1 b c p.2.1 p.2.2 v v1 w w1) (ζ, u, u1) := by
  unfold tripPhi
  refine ContinuousAt.div (by fun_prop) ?_ hD
  unfold tripDen; fun_prop

theorem continuousAt_tripPsi {ζ b c : ℂ} (hD : tripDen ζ b c ≠ 0) (l μ ν u u1 v v1 w w1 : ℂ) :
    ContinuousAt (fun p : ℂ × ℂ × ℂ => tripPsi p.1 b c l μ ν p.2.1 p.2.2 v v1 w w1) (ζ, u, u1) := by
  unfold tripPsi
  refine ContinuousAt.div (by fun_prop) ?_ hD
  unfold tripDen; fun_prop

theorem continuousAt_tripM {ζ b c : ℂ} (hD : tripDen ζ b c ≠ 0) :
    ContinuousAt (fun z => tripM z b c) ζ := by
  unfold tripM
  refine ContinuousAt.div (by fun_prop) ?_ (norm_ne_zero_iff.2 hD)
  unfold tripDen; fun_prop

/-- The tail integrand. -/
noncomputable def tripHr (b c : ℝ) (ν ζ : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (1 + ν - 1) * tripPsi ζ b c (1 + ν) ν ν (hankelH1 ν (ζ * t)) (hankelH1 (ν + 1) (ζ * t))
    (besselJ ν (b * t)) (besselJ (ν + 1) (b * t)) (besselJ ν (c * t)) (besselJ (ν + 1) (c * t))

noncomputable def tripHp (b c : ℝ) (ν ζ : ℂ) (t : ℝ) : ℂ :=
  tripPhi ζ b c (hankelH1 ν (ζ * t)) (hankelH1 (ν + 1) (ζ * t))
    (besselJ ν (b * t)) (besselJ (ν + 1) (b * t)) (besselJ ν (c * t)) (besselJ (ν + 1) (c * t))

/-- The regularized value. -/
noncomputable def tripHR (b c : ℝ) (ν ζ : ℂ) : ℂ :=
  tripVal ζ b c (1 + ν) ν ν (fun t : ℝ => hankelH1 ν (ζ * t)) (fun t : ℝ => hankelH1 (ν + 1) (ζ * t))
    (fun t : ℝ => besselJ ν (b * t)) (fun t : ℝ => besselJ (ν + 1) (b * t))
    (fun t : ℝ => besselJ ν (c * t)) (fun t : ℝ => besselJ (ν + 1) (c * t))

theorem tripHR_eq (b c : ℝ) (ν ζ : ℂ) : tripHR b c ν ζ = (∫ t in Ioc (0 : ℝ) 1, tripHf b c ν ζ t) -
    tripHp b c ν ζ (1 : ℝ) - ∫ t in Ioi (1 : ℝ), tripHr b c ν ζ t := rfl

theorem exists_tripH_decay {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ν : ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ ε ∈ Icc (0 : ℝ) 1, HalfDecay K fun t : ℝ => hankelH1 ν (sonineRay a ε * t)) ∧
      (∀ ε ∈ Icc (0 : ℝ) 1, HalfDecay K fun t : ℝ => hankelH1 (ν + 1) (sonineRay a ε * t)) ∧
      (HalfDecay K fun t : ℝ => besselJ ν (b * t)) ∧
      (HalfDecay K fun t : ℝ => besselJ (ν + 1) (b * t)) ∧
      (HalfDecay K fun t : ℝ => besselJ ν (c * t)) ∧
      HalfDecay K fun t : ℝ => besselJ (ν + 1) (c * t) := by
  obtain ⟨A, hA0, hA⟩ := exists_norm_hankelH1_ray_le ν ha
  obtain ⟨A1, hA10, hA1⟩ := exists_norm_hankelH1_ray_le (ν + 1) ha
  obtain ⟨B, hB0, hB⟩ := exists_norm_besselJ_uniform hb (‖ν‖ + 1)
  obtain ⟨C, hC0, hC⟩ := exists_norm_besselJ_uniform hc (‖ν‖ + 1)
  have hn : ‖ν + 1‖ ≤ ‖ν‖ + 1 := (norm_add_le _ _).trans (by rw [norm_one])
  have hn0 : ‖ν‖ ≤ ‖ν‖ + 1 := by linarith
  set K := A + A1 + B + C with hK
  have hK0 : 0 ≤ K := by positivity
  have hw : ∀ {D : ℝ} {f : ℝ → ℂ}, D ≤ K → (∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ D * t ^ (-(1 / 2) : ℝ)) →
      HalfDecay K f := fun hD h t ht => (h t ht).trans (by gcongr)
  have dH : ∀ ε ∈ Icc (0 : ℝ) 1, HalfDecay K fun t : ℝ => hankelH1 ν (sonineRay a ε * t) :=
    fun ε hε => hw (by linarith) (hA ε hε)
  have dH1 : ∀ ε ∈ Icc (0 : ℝ) 1, HalfDecay K fun t : ℝ => hankelH1 (ν + 1) (sonineRay a ε * t) :=
    fun ε hε => hw (by linarith) (hA1 ε hε)
  have dv : HalfDecay K fun t : ℝ => besselJ ν (b * t) := hw (by linarith) (hB ν hn0)
  have dv1 : HalfDecay K fun t : ℝ => besselJ (ν + 1) (b * t) := hw (by linarith) (hB _ hn)
  have dw : HalfDecay K fun t : ℝ => besselJ ν (c * t) := hw (by linarith) (hC ν hn0)
  have dw1 : HalfDecay K fun t : ℝ => besselJ (ν + 1) (c * t) := hw (by linarith) (hC _ hn)
  exact ⟨K, hK0, dH, dH1, dv, dv1, dw, dw1⟩

theorem exists_tripHf_dom {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {ν : ℂ}
    (hν : -(1 / 2) < ν.re) : ∃ g : ℝ → ℝ, IntegrableOn g (Ioc 0 1) ∧ ∀ ε ∈ Icc (0 : ℝ) 1,
      ∀ t ∈ Ioc (0 : ℝ) 1, ‖tripHf b c ν (sonineRay a ε) t‖ ≤ g t := by
  set δ := min (1 / 2) (1 + 2 * ν.re) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ2 : δ ≤ 1 + 2 * ν.re := min_le_right _ _
  have hδ3 : δ ≤ 1 / 2 := min_le_left _ _
  obtain ⟨H, hH0, hH⟩ := exists_norm_hankelH1_ray_head' ha ν hδ0 hδ1
  obtain ⟨W, hW0, hW⟩ := exists_norm_tripYw_le hb hc hν
  set g : ℝ → ℝ := fun t => H * W * t ^ (1 + 3 * ν.re - (|ν.re| + δ)) with hg
  have hexp : -1 < 1 + 3 * ν.re - (|ν.re| + δ) := by
    rcases abs_cases ν.re with h | h <;> linarith [h.1, h.2]
  have hgi : IntegrableOn g (Ioc 0 1) := ((intervalIntegrable_iff_integrableOn_Ioc_of_le
    zero_le_one).1 (intervalIntegral.intervalIntegrable_rpow' hexp)).const_mul _
  have hfb : ∀ ε ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, ‖tripHf b c ν (sonineRay a ε) t‖ ≤ g t :=
    fun ε hε t ht => by
      have ht0 := ht.1
      rw [show tripHf b c ν (sonineRay a ε) t = hankelH1 ν (sonineRay a ε * t) * tripYw b c ν t by
        rw [tripHf, tripYw]; ring, norm_mul]
      calc _ ≤ H * t ^ (-(|ν.re| + δ)) * (W * t ^ (1 + 3 * ν.re)) := by
            gcongr
            · exact hH ε hε t ht
            · exact hW t ht0
        _ = _ := by
          simp only [hg]
          rw [show 1 + 3 * ν.re - (|ν.re| + δ) = -(|ν.re| + δ) + (1 + 3 * ν.re) by ring,
            Real.rpow_add ht0 (-(|ν.re| + δ)) (1 + 3 * ν.re)]; ring
  exact ⟨g, hgi, hfb⟩

theorem continuousOn_tripHf {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ν : ℂ) (ε : ℝ) :
    ContinuousOn (tripHf b c ν (sonineRay a ε)) (Ioi 0) :=
  (ws_continuousOn_cpow _).mul (((continuousOn_hankelH1_ray ν ha ε).mul
    (continuousOn_besselJ_scaled ν hb)).mul (continuousOn_besselJ_scaled ν hc))

theorem tendsto_tripHR {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h1 : a ≠ b + c)
    (h2 : a ≠ |b - c|) {ν : ℂ} (hν : -(1 / 2) < ν.re) (hν2 : ν.re < 1 / 2) {ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) 1) : Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R,
      tripHf b c ν (sonineRay a ε) t) atTop (𝓝 (tripHR b c ν (sonineRay a ε))) := by
  obtain ⟨K, hK0, dH, dH1, dv, dv1, dw, dw1⟩ := exists_tripH_decay ha hb hc ν
  obtain ⟨g, hgi, hfb⟩ := exists_tripHf_dom ha hb hc hν
  have hslit : ∀ t : ℝ, 0 < t → sonineRay a ε * t ∈ slitPlane := fun t ht => sonineRay_mul_mem ha ht
  refine tendsto_tripVal (tripDen_ray_ne ha hb hc h1 h2 ε) (by rw [add_re, one_re]; linarith)
    (besselPair_H hslit (sonineRay_ne_zero ha ε) ν) (besselPair_J hb ν) (besselPair_J hc ν)
    (dH ε hε) (dH1 ε hε) dv dv1 dw dw1 ?_
  exact hgi.mono' (((continuousOn_tripHf ha hb hc ν ε).mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
    (ae_restrict_of_forall_mem measurableSet_Ioc (hfb ε hε))

theorem tendsto_ray {a : ℝ} : Tendsto (sonineRay a) (𝓝[>] 0) (𝓝 (a : ℂ)) := by
  have := ((continuous_sonineRay a).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rwa [sonineRay_zero] at this

theorem tendsto_hankelH1_ray {a : ℝ} (ha : 0 < a) (e : ℂ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ε => hankelH1 e (sonineRay a ε * t)) (𝓝[>] 0) (𝓝 (hankelH1 e (a * t))) :=
  ((continuousOn_hankelH1_slitPlane e).continuousAt (isOpen_slitPlane.mem_nhds
    (ofReal_mul_ofReal_mem_slitPlane ha ht))).tendsto.comp (tendsto_ray.mul_const _)

theorem tendsto_ray_prod {a : ℝ} (ha : 0 < a) (ν : ℂ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ε => (sonineRay a ε, hankelH1 ν (sonineRay a ε * t),
      hankelH1 (ν + 1) (sonineRay a ε * t))) (𝓝[>] 0)
      (𝓝 ((a : ℂ), hankelH1 ν (a * t), hankelH1 (ν + 1) (a * t))) :=
  tendsto_ray.prodMk_nhds ((tendsto_hankelH1_ray ha ν ht).prodMk_nhds
    (tendsto_hankelH1_ray ha (ν + 1) ht))

theorem eventually_ray_small : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Icc (0 : ℝ) 1 := by
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε using ⟨hε.1.le, hε.2.le⟩

theorem tendsto_tripPhi_ray {a : ℝ} (ha : 0 < a) {b c : ℂ} (hD : tripDen a b c ≠ 0) (ν : ℂ)
    {t : ℝ} (ht : 0 < t) (v v1 w w1 : ℂ) :
    Tendsto (fun ε => tripPhi (sonineRay a ε) b c (hankelH1 ν (sonineRay a ε * t))
      (hankelH1 (ν + 1) (sonineRay a ε * t)) v v1 w w1) (𝓝[>] 0)
      (𝓝 (tripPhi a b c (hankelH1 ν (a * t)) (hankelH1 (ν + 1) (a * t)) v v1 w w1)) := by
  have h1 := (continuousAt_tripPhi hD (hankelH1 ν (a * t)) (hankelH1 (ν + 1) (a * t)) v v1 w w1).tendsto
  have h2 := h1.comp (tendsto_ray_prod ha ν ht)
  simpa only [Function.comp_def] using h2

theorem tendsto_tripHp_ray {a b c : ℝ} (ha : 0 < a) (hD : tripDen a b c ≠ 0)
    (ν : ℂ) {t : ℝ} (ht : 0 < t) : Tendsto (fun ε => tripHp b c ν (sonineRay a ε) t) (𝓝[>] 0)
      (𝓝 (tripHp b c ν a t)) := by
  unfold tripHp
  exact tendsto_tripPhi_ray ha hD ν ht _ _ _ _

theorem tendsto_tripHr_ray {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hD : tripDen a b c ≠ 0)
    (ν : ℂ) {t : ℝ} (ht : 0 < t) : Tendsto (fun ε => tripHr b c ν (sonineRay a ε) t) (𝓝[>] 0)
      (𝓝 (tripHr b c ν a t)) :=
  (Tendsto.comp (g := fun p : ℂ × ℂ × ℂ => tripPsi p.1 b c (1 + ν) ν ν p.2.1 p.2.2
    (besselJ ν (b * t)) (besselJ (ν + 1) (b * t)) (besselJ ν (c * t)) (besselJ (ν + 1) (c * t)))
    (continuousAt_tripPsi hD _ _ _ _ _ _ _ _ _) (tendsto_ray_prod ha ν ht)).const_mul _

theorem tendsto_tripHf_head {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {ν : ℂ}
    (hν : -(1 / 2) < ν.re) : Tendsto (fun ε => ∫ t in Ioc (0 : ℝ) 1, tripHf b c ν (sonineRay a ε) t)
      (𝓝[>] 0) (𝓝 (∫ t in Ioc (0 : ℝ) 1, tripHf b c ν a t)) := by
  obtain ⟨g, hgi, hfb⟩ := exists_tripHf_dom ha hb hc hν
  have hfc := continuousOn_tripHf ha hb hc ν
  refine tendsto_integral_filter_of_dominated_convergence g (Eventually.of_forall fun ε =>
    ((hfc ε).mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_ hgi ?_
  · filter_upwards [eventually_ray_small] with ε hε
    exact ae_restrict_of_forall_mem measurableSet_Ioc (hfb ε hε)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (((tendsto_hankelH1_ray ha ν ht.1).mul_const _).mul_const _).const_mul _

theorem continuousOn_tripHr {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ν : ℂ) (ε : ℝ) :
    ContinuousOn (tripHr b c ν (sonineRay a ε)) (Ioi 0) := by
  have cu := continuousOn_hankelH1_ray ν ha ε
  have cu1 := continuousOn_hankelH1_ray (ν + 1) ha ε
  have cv := continuousOn_besselJ_scaled ν hb
  have cv1 := continuousOn_besselJ_scaled (ν + 1) hb
  have cw := continuousOn_besselJ_scaled ν hc
  have cw1 := continuousOn_besselJ_scaled (ν + 1) hc
  refine (ws_continuousOn_cpow _).mul ?_
  unfold tripPsi
  exact (((((continuousOn_const.mul ((cu1.mul cv).mul cw)).add
    (continuousOn_const.mul ((cu.mul cv1).mul cw))).add
    (continuousOn_const.mul ((cu.mul cv).mul cw1))).add
    (continuousOn_const.mul ((cu1.mul cv1).mul cw1)))).div_const _

theorem tendsto_tripHr_tail {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hD : tripDen a b c ≠ 0)
    {ν : ℂ} (hν2 : ν.re < 1 / 2) :
    Tendsto (fun ε => ∫ t in Ioi (1 : ℝ), tripHr b c ν (sonineRay a ε) t)
      (𝓝[>] 0) (𝓝 (∫ t in Ioi (1 : ℝ), tripHr b c ν a t)) := by
  obtain ⟨K, hK0, dH, dH1, dv, dv1, dw, dw1⟩ := exists_tripH_decay ha hb hc ν
  have hMb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), tripM (sonineRay a ε) b c ≤ tripM a b c + 1 :=
    ((((continuousAt_tripM hD).tendsto.comp tendsto_ray).eventually
      (gt_mem_nhds (lt_add_one (tripM (a : ℂ) b c))))).mono fun ε h => le_of_lt h
  set L := ‖1 + ν‖ + ‖ν‖ + 2 * ‖ν‖ + 3 with hL
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => (tripM a b c + 1) * L * K ^ 3 * t ^ (ν.re - 3 / 2)) (Eventually.of_forall fun ε => ?_)
    ?_ ((integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _) ?_
  · exact ((continuousOn_tripHr ha hb hc ν ε).mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [eventually_ray_small, hMb] with ε hε hM
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : 0 < t := one_pos.trans ht1
    have h3 := norm_tripPsi_le (sonineRay a ε) b c (1 + ν) ν ν (dH ε hε t ht1.le)
      (dH1 ε hε t ht1.le) (dv t ht1.le) (dv1 t ht1.le) (dw t ht1.le) (dw1 t ht1.le)
    rw [half_cube ht0] at h3
    rw [tripHr, norm_mul, norm_cpow_ofReal_pos ht0, show (1 + ν - 1).re = ν.re by simp]
    calc _ ≤ t ^ ν.re * ((tripM a b c + 1) * L * (K ^ 3 * t ^ (-(3 / 2) : ℝ))) := by
          gcongr
          exact h3.trans (by gcongr)
      _ = _ := by
        beta_reduce
        rw [show ν.re - 3 / 2 = ν.re + -(3 / 2) by ring, Real.rpow_add ht0]; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := one_pos.trans ht
    exact tendsto_tripHr_ray ha hb hc hD ν ht0

theorem tendsto_tripHR_ray {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h1 : a ≠ b + c)
    (h2 : a ≠ |b - c|) {ν : ℂ} (hν : -(1 / 2) < ν.re) (hν2 : ν.re < 1 / 2) :
    Tendsto (fun ε => tripHR b c ν (sonineRay a ε)) (𝓝[>] 0) (𝓝 (tripHR b c ν a)) := by
  have hD := tripDen_ne ha hb hc h1 h2
  exact ((tendsto_tripHf_head ha hb hc hν).sub (tendsto_tripHp_ray ha hD ν one_pos)).sub
    (tendsto_tripHr_tail ha hb hc hD hν2)

end Azurite.DLMF
