/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22WS
public import Azurite.Texts.DLMF.Chapter10.Section9Products

@[expose] public section

/-!
# DLMF 10.22.57, and 10.22.62–10.22.64 at `a = b`

**10.22.57** comes from the product formula 10.9.26: on `(0, R)` the order of integration can be
changed, the `t`-integral is a bounded function of `R cos θ` that converges by 10.22.43, and the
remaining integral is 5.12.5. The values at `a = b` of **10.22.63** and **10.22.64** (`λ = 0`,
conditionally convergent) follow from the recurrence for `J_μ` and `∫₀^∞ J_{μ+1}²dt/t`.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Absolute convergence for `ℜλ > 0` -/

/-- `t^{−λ}J_μ(at)J_ν(bt)` is integrable on `(0, ∞)` for `0 < ℜλ < ℜ(μ + ν + 1)`, `a, b > 0`. -/
theorem integrableOn_wsIntegrand {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {l μ ν : ℂ} (h0 : 0 < l.re)
    (h1 : l.re < (μ + ν + 1).re) : IntegrableOn (wsIntegrand a b l μ ν) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine (integrableOn_wsIntegrand_head ha hb h1).union ?_
  obtain ⟨A, hA0, hA⟩ := exists_norm_besselJ_uniform ha ‖μ‖
  obtain ⟨B, hB0, hB⟩ := exists_norm_besselJ_uniform hb ‖ν‖
  refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (a := -l.re - 1) (by linarith)
    one_pos).const_mul (A * B)) (((continuousOn_wsIntegrand ha hb l μ ν).mono
      (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : (1 : ℝ) < t := ht
  have ht0 : 0 < t := one_pos.trans ht1
  have e : t ^ (-l.re - 1) = t ^ (-l.re) * (t ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ)) := by
    rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 1; ring
  rw [wsIntegrand, norm_mul, norm_mul, norm_cpow_ofReal_pos ht0, neg_re, e]
  calc _ ≤ t ^ (-l.re) * ((A * t ^ (-(1 / 2) : ℝ)) * (B * t ^ (-(1 / 2) : ℝ))) := by
        gcongr
        · exact hA μ le_rfl t ht1.le
        · exact hB ν le_rfl t ht1.le
    _ = _ := by ring

/-! ### DLMF 10.22.57 -/

/-- `∫₀^y s^{−λ}J_κ(s)ds` is bounded for `y ≥ 0`. -/
theorem exists_mellin_partial_bound {l κ : ℂ} (h : -1 < (-l + κ).re) (hl : 0 < l.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 0 ≤ y →
      ‖∫ s in (0 : ℝ)..y, (s : ℂ) ^ (-l) * besselJ κ s‖ ≤ C := by
  have hlim := dlmf_10_22_43 h (by rw [neg_re]; linarith : (-l).re < 1 / 2)
  obtain ⟨Y, hY⟩ := eventually_atTop.1 (hlim.norm.eventually_le_const (lt_add_one _))
  set M := ‖(2 : ℂ) ^ (-l) * Gamma (1 / 2 * κ + 1 / 2 * -l + 1 / 2) /
    Gamma (1 / 2 * κ - 1 / 2 * -l + 1 / 2)‖
  have hi := intervalIntegrable_cpow_mul_besselJ h (le_max_right Y 0)
  refine ⟨max (M + 1) (∫ s in (0 : ℝ)..max Y 0, ‖(s : ℂ) ^ (-l) * besselJ κ s‖),
    (by positivity : (0 : ℝ) ≤ M + 1).trans (le_max_left _ _), fun y hy => ?_⟩
  rcases le_total Y y with h1 | h1
  · exact (hY y h1).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    refine (intervalIntegral.norm_integral_le_integral_norm hy).trans ?_
    exact intervalIntegral.integral_mono_interval le_rfl hy (h1.trans (le_max_left _ _))
      (Eventually.of_forall fun _ => norm_nonneg _) hi.norm

theorem integral_scaled_mellin (l κ : ℂ) {c : ℝ} (hc : 0 < c) {R : ℝ} (_hR : 0 ≤ R) :
    ∫ t in (0 : ℝ)..R, (t : ℂ) ^ (-l) * besselJ κ (c * t) =
      (c : ℂ) ^ (l - 1) * ∫ s in (0 : ℝ)..(c * R), (s : ℂ) ^ (-l) * besselJ κ s := by
  have hcc : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := R)
    (fun s : ℝ => (s : ℂ) ^ (-l) * besselJ κ s) hc.ne'
  rw [mul_zero] at h
  have e : ∀ t : ℝ, ((c * t : ℝ) : ℂ) ^ (-l) * besselJ κ ((c * t : ℝ) : ℂ) =
      (c : ℂ) ^ (-l) * ((t : ℂ) ^ (-l) * besselJ κ (c * t)) := fun t => by
    rw [ofReal_mul, ofReal_pos_mul_cpow hc]; ring
  simp only [e] at h
  rw [intervalIntegral.integral_const_mul, real_smul, ofReal_inv] at h
  have h1 : (c : ℂ) ^ (-l) ≠ 0 := by simp [cpow_eq_zero_iff, hcc]
  refine mul_left_cancel₀ h1 (h.trans ?_)
  rw [← mul_assoc, ← cpow_add _ _ hcc, show -l + (l - 1) = -1 by ring, cpow_neg_one]

theorem tendsto_integral_ws_eq {a : ℝ} (ha : 0 < a) {l μ ν : ℂ} (h0 : 0 < l.re)
    (h1 : l.re < (μ + ν + 1).re) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, wsIntegrand a a l μ ν t) atTop
      (𝓝 (((a / 2 : ℝ) : ℂ) ^ (l - 1) * Gamma (1 / 2 * μ + 1 / 2 * ν - 1 / 2 * l + 1 / 2) *
        Gamma l / (2 * Gamma (1 / 2 * l + 1 / 2 * ν - 1 / 2 * μ + 1 / 2) *
          Gamma (1 / 2 * l + 1 / 2 * μ - 1 / 2 * ν + 1 / 2) *
            Gamma (1 / 2 * l + 1 / 2 * μ + 1 / 2 * ν + 1 / 2)))) := by
  have hπ := Real.pi_pos
  have hπ2 : (0 : ℝ) ≤ π / 2 := by positivity
  set κ := μ + ν with hκ
  have h1' : l.re < κ.re + 1 := by rw [← one_re, ← add_re]; exact h1
  have hκ1 : -1 < κ.re := by linarith
  have hm : -1 < (-l + κ).re := by rw [add_re, neg_re]; linarith
  obtain ⟨C, hC0, hC⟩ := exists_mellin_partial_bound hm h0
  have hlim := dlmf_10_22_43 hm (by rw [neg_re]; linarith : (-l).re < 1 / 2)
  set M := (2 : ℂ) ^ (-l) * Gamma (1 / 2 * κ + 1 / 2 * -l + 1 / 2) /
    Gamma (1 / 2 * κ - 1 / 2 * -l + 1 / 2) with hM
  have hcos : ∀ θ ∈ Ioo (0 : ℝ) (π / 2), 0 < Real.cos θ := fun θ hθ =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
  have hac : 0 < 2 * a := by positivity
  -- the bound on `cos((μ − ν)θ)`
  obtain ⟨E, hE⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := π / 2)).exists_bound_of_continuousOn
    (f := fun θ : ℝ => Complex.cos ((μ - ν) * θ)) (by fun_prop)
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hE 0 ⟨le_rfl, hπ2⟩)
  -- Fubini on `(0, R) × (0, ½π)`
  have hfub : ∀ R : ℝ, 0 < R → ∫ t in (0 : ℝ)..R, wsIntegrand a a l μ ν t =
      2 / π * ∫ θ in Ioo (0 : ℝ) (π / 2), Complex.cos ((μ - ν) * θ) *
        (((2 * a * Real.cos θ : ℝ) : ℂ) ^ (l - 1) *
          ∫ s in (0 : ℝ)..(2 * a * Real.cos θ * R), (s : ℂ) ^ (-l) * besselJ κ s) := by
    intro R hR
    set f : ℝ → ℝ → ℂ := fun t θ => (t : ℂ) ^ (-l) *
      besselJ κ (((2 * a * Real.cos θ : ℝ) : ℂ) * t) * Complex.cos ((μ - ν) * θ) with hf
    have hfi : Integrable (Function.uncurry f)
        ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioo 0 (π / 2)))) := by
      obtain ⟨A, hA0, hA⟩ := exists_besselJ_mul_ofReal_bound (z := ((2 * a * R : ℝ) : ℂ))
        (ofReal_ne_zero.2 (by positivity)) (ρ := ‖κ‖) (norm_nonneg _)
      have m1 : IntegrableOn (fun t : ℝ => t ^ (-l.re + κ.re)) (Ioc 0 R) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).1
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      have m2 : IntegrableOn (fun θ : ℝ => Real.cos θ ^ κ.re) (Ioo 0 (π / 2)) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hπ2).1 (intervalIntegrable_cos_rpow hκ1)
      have m3 := (Integrable.mul_prod m1 m2).const_mul (A * R ^ (-κ.re) * E)
      refine m3.mono' ?_ ?_
      · rw [Measure.prod_restrict]
        refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioc.prod measurableSet_Ioo)
        have c1 : ContinuousOn (fun p : ℝ × ℝ => (p.1 : ℂ) ^ (-l)) (Ioc 0 R ×ˢ Ioo 0 (π / 2)) :=
          ContinuousOn.comp (g := fun t : ℝ => (t : ℂ) ^ (-l)) (t := Ioi 0)
            (ws_continuousOn_cpow _) continuousOn_fst fun p hp => hp.1.1
        have c2 : ContinuousOn (fun p : ℝ × ℝ =>
            besselJ κ (((2 * a * Real.cos p.2 : ℝ) : ℂ) * p.1)) (Ioc 0 R ×ˢ Ioo 0 (π / 2)) := by
          refine ContinuousOn.comp (g := besselJ κ) (t := slitPlane)
            (fun z hz => (hasDerivAt_besselJ κ hz).continuousAt.continuousWithinAt)
            (by fun_prop) fun p hp => ?_
          exact ofReal_mul_ofReal_mem_slitPlane (mul_pos hac (hcos _ hp.2)) hp.1.1
        exact (c1.mul c2).mul (by fun_prop)
      · rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioo)] with p hp
        obtain ⟨t, θ⟩ := p
        have ht : t ∈ Ioc 0 R := hp.1
        have hθ : θ ∈ Ioo 0 (π / 2) := hp.2
        have hc := hcos θ hθ
        have ht0 := ht.1
        have hs0 : 0 < Real.cos θ * t / R := by positivity
        have hs1 : Real.cos θ * t / R ≤ 1 := by
          rw [div_le_one hR]
          calc Real.cos θ * t ≤ 1 * t := by gcongr; exact Real.cos_le_one θ
            _ ≤ R := by rw [one_mul]; exact ht.2
        have h2 := hA κ le_rfl _ hs0 hs1
        have e1 : ((2 * a * R : ℝ) : ℂ) * ((Real.cos θ * t / R : ℝ) : ℂ) =
            ((2 * a * Real.cos θ : ℝ) : ℂ) * t := by
          rw [← ofReal_mul, ← ofReal_mul]; congr 1; field_simp
        rw [e1] at h2
        have e2 : (Real.cos θ * t / R) ^ κ.re = R ^ (-κ.re) * (Real.cos θ ^ κ.re * t ^ κ.re) := by
          rw [Real.div_rpow (by positivity) hR.le, Real.mul_rpow hc.le ht0.le, Real.rpow_neg hR.le]
          ring
        rw [e2] at h2
        simp only [Function.uncurry_apply_pair, hf]
        rw [norm_mul, norm_mul, norm_cpow_ofReal_pos ht0, neg_re]
        calc _ ≤ t ^ (-l.re) * (A * (R ^ (-κ.re) * (Real.cos θ ^ κ.re * t ^ κ.re))) * E := by
              gcongr
              exact hE θ (Ioo_subset_Icc_self hθ)
          _ = _ := by rw [Real.rpow_add ht0]; ring
    have hswap := integral_integral_swap hfi
    rw [intervalIntegral.integral_of_le hR.le]
    have eL : ∀ t ∈ Ioc 0 R, wsIntegrand a a l μ ν t =
        2 / π * ∫ θ in Ioo (0 : ℝ) (π / 2), f t θ := fun t ht => by
      have hz : (a : ℂ) * t ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 ha.ne') (ofReal_ne_zero.2 ht.1.ne')
      rw [wsIntegrand, dlmf_10_9_26 μ ν hκ1 hz, intervalIntegral.integral_of_le hπ2,
        integral_Ioc_eq_integral_Ioo, mul_left_comm, ← integral_const_mul]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
      simp only [hf]
      rw [show 2 * ((a : ℂ) * t) * (Real.cos θ : ℂ) = ((2 * a * Real.cos θ : ℝ) : ℂ) * t by
        push_cast; ring]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioc eL, integral_const_mul, hswap]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    simp only [hf]
    rw [integral_mul_const, ← intervalIntegral.integral_of_le hR.le,
      integral_scaled_mellin l κ (mul_pos hac (hcos θ hθ)) hR.le]
    ring
  -- the limit
  have hcosi : IntegrableOn (fun θ : ℝ => Real.cos θ ^ (l.re - 1)) (Ioo 0 (π / 2)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hπ2).1 (intervalIntegrable_cos_rpow (by linarith))
  have hc1 : ContinuousOn (fun θ : ℝ => ((2 * a * Real.cos θ : ℝ) : ℂ) ^ (l - 1))
      (Ioo 0 (π / 2)) := fun θ hθ => by
    refine (ContinuousAt.cpow (by fun_prop) continuousAt_const ?_).continuousWithinAt
    exact Complex.ofReal_mem_slitPlane.2 (mul_pos hac (hcos θ hθ))
  have hprim : ∀ R : ℝ, 0 < R → ContinuousOn (fun θ : ℝ =>
      ∫ s in (0 : ℝ)..(2 * a * Real.cos θ * R), (s : ℂ) ^ (-l) * besselJ κ s)
        (Ioo 0 (π / 2)) := fun R hR => by
    have hi := intervalIntegrable_cpow_mul_besselJ hm (by positivity : (0 : ℝ) ≤ 2 * a * R)
    have hcp := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    refine ContinuousOn.comp (g := fun y => ∫ s in (0 : ℝ)..y, (s : ℂ) ^ (-l) * besselJ κ s)
      (t := uIcc 0 (2 * a * R)) hcp (by fun_prop) fun θ hθ => ?_
    have hc := hcos θ hθ
    rw [uIcc_of_le (by positivity)]
    refine ⟨by positivity, ?_⟩
    calc 2 * a * Real.cos θ * R ≤ 2 * a * 1 * R := by gcongr; exact Real.cos_le_one θ
      _ = _ := by ring
  have hT : Tendsto (fun R : ℝ => ∫ θ in Ioo (0 : ℝ) (π / 2), Complex.cos ((μ - ν) * θ) *
      (((2 * a * Real.cos θ : ℝ) : ℂ) ^ (l - 1) *
        ∫ s in (0 : ℝ)..(2 * a * Real.cos θ * R), (s : ℂ) ^ (-l) * besselJ κ s)) atTop
      (𝓝 (∫ θ in Ioo (0 : ℝ) (π / 2), Complex.cos ((μ - ν) * θ) *
        (((2 * a * Real.cos θ : ℝ) : ℂ) ^ (l - 1) * M))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun θ => E * ((2 * a) ^ (l.re - 1) * C) * Real.cos θ ^ (l.re - 1)) ?_ ?_
      (hcosi.const_mul _) ?_
    · filter_upwards [eventually_gt_atTop 0] with R hR
      exact ((by fun_prop : Continuous fun θ : ℝ => Complex.cos ((μ - ν) * θ)).continuousOn.mul
        (hc1.mul (hprim R hR))).aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [eventually_gt_atTop 0] with R hR
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      have hc := hcos θ hθ
      rw [norm_mul, norm_mul, norm_cpow_ofReal_pos (mul_pos hac hc), sub_re, one_re,
        Real.mul_rpow hac.le hc.le]
      calc _ ≤ E * ((2 * a) ^ (l.re - 1) * Real.cos θ ^ (l.re - 1) * C) := by
            gcongr
            · exact hE θ (Ioo_subset_Icc_self hθ)
            · exact hC _ (by positivity)
        _ = _ := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      exact ((hlim.comp (tendsto_id.const_mul_atTop (mul_pos hac (hcos θ hθ)))).const_mul
        _).const_mul _
  have hval : 2 / π * ∫ θ in Ioo (0 : ℝ) (π / 2), Complex.cos ((μ - ν) * θ) *
      (((2 * a * Real.cos θ : ℝ) : ℂ) ^ (l - 1) * M) =
      ((a / 2 : ℝ) : ℂ) ^ (l - 1) * Gamma (1 / 2 * μ + 1 / 2 * ν - 1 / 2 * l + 1 / 2) *
        Gamma l / (2 * Gamma (1 / 2 * l + 1 / 2 * ν - 1 / 2 * μ + 1 / 2) *
          Gamma (1 / 2 * l + 1 / 2 * μ - 1 / 2 * ν + 1 / 2) *
            Gamma (1 / 2 * l + 1 / 2 * μ + 1 / 2 * ν + 1 / 2)) := by
    have hc := dlmf_5_12_5 h0 (μ - ν)
    rw [intervalIntegral.integral_of_le hπ2, integral_Ioc_eq_integral_Ioo] at hc
    have e : ∫ θ in Ioo (0 : ℝ) (π / 2), Complex.cos ((μ - ν) * θ) *
        (((2 * a * Real.cos θ : ℝ) : ℂ) ^ (l - 1) * M) = ((2 * a : ℝ) : ℂ) ^ (l - 1) * M *
          ∫ θ in Ioo (0 : ℝ) (π / 2), (Real.cos θ : ℂ) ^ (l - 1) * Complex.cos ((μ - ν) * θ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
      rw [ofReal_mul (2 * a), ofReal_pos_mul_cpow hac]; ring
    have hl0 : l ≠ 0 := by intro e; rw [e, zero_re] at h0; exact lt_irrefl _ h0
    have hGl := Complex.Gamma_add_one l hl0
    have hπc : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
    have h2 : (2 : ℂ) ^ l ≠ 0 := by simp [cpow_eq_zero_iff]
    have e2 : ((2 * a : ℝ) : ℂ) ^ (l - 1) = 2 ^ (l - 1) * (a : ℂ) ^ (l - 1) := by
      rw [ofReal_mul, ofReal_pos_mul_cpow two_pos]; push_cast; rfl
    have e3 : ((a / 2 : ℝ) : ℂ) ^ (l - 1) = (a : ℂ) ^ (l - 1) * (2 ^ (l - 1))⁻¹ := by
      rw [show (a / 2 : ℝ) = a * 2⁻¹ by ring, ofReal_mul, ofReal_pos_mul_cpow ha, ofReal_inv,
        inv_cpow _ _ (arg_ofReal_pos_ne_pi two_pos)]
      push_cast; rfl
    have h2' : (2 : ℂ) ^ (l - 1) = 2 ^ l / 2 := by rw [cpow_sub _ _ two_ne_zero, cpow_one]
    rw [e, hc, hM, dlmfBeta, show (l + (μ - ν) + 1) / 2 + (l - (μ - ν) + 1) / 2 = l + 1 by ring,
      hGl, e2, e3, h2', cpow_neg, hκ,
      show 1 / 2 * (μ + ν) + 1 / 2 * -l + 1 / 2 = 1 / 2 * μ + 1 / 2 * ν - 1 / 2 * l + 1 / 2 by ring,
      show 1 / 2 * (μ + ν) - 1 / 2 * -l + 1 / 2 = 1 / 2 * l + 1 / 2 * μ + 1 / 2 * ν + 1 / 2 by ring,
      show (l + (μ - ν) + 1) / 2 = 1 / 2 * l + 1 / 2 * μ - 1 / 2 * ν + 1 / 2 by ring,
      show (l - (μ - ν) + 1) / 2 = 1 / 2 * l + 1 / 2 * ν - 1 / 2 * μ + 1 / 2 by ring]
    have hG0 := Gamma_ne_zero_of_re_pos h0
    generalize Gamma (1 / 2 * l + 1 / 2 * μ + 1 / 2 * ν + 1 / 2) = g1
    generalize Gamma (1 / 2 * l + 1 / 2 * μ - 1 / 2 * ν + 1 / 2) = g2
    generalize Gamma (1 / 2 * l + 1 / 2 * ν - 1 / 2 * μ + 1 / 2) = g3
    generalize Gamma (1 / 2 * μ + 1 / 2 * ν - 1 / 2 * l + 1 / 2) = g4
    simp only [div_eq_mul_inv, mul_inv, inv_inv, one_mul]
    field_simp
  rw [← hval]
  refine (hT.const_mul (2 / π : ℂ)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR using (hfub R hR).symm

/-- **DLMF 10.22.57**: for `a > 0`, `ℜ(μ + ν + 1) > ℜλ > 0`,
`∫₀^∞ J_μ(at)J_ν(at)/t^λ dt = (½a)^{λ−1}Γ(½μ + ½ν − ½λ + ½)Γ(λ)
  /(2Γ(½λ + ½ν − ½μ + ½)Γ(½λ + ½μ − ½ν + ½)Γ(½λ + ½μ + ½ν + ½))`. -/
theorem dlmf_10_22_57 {a : ℝ} (ha : 0 < a) {l μ ν : ℂ} (h0 : 0 < l.re)
    (h1 : l.re < (μ + ν + 1).re) :
    ∫ t in Ioi (0 : ℝ), besselJ μ (a * t) * besselJ ν (a * t) / (t : ℂ) ^ l =
      (1 / 2 * (a : ℂ)) ^ (l - 1) * Gamma (1 / 2 * μ + 1 / 2 * ν - 1 / 2 * l + 1 / 2) *
        Gamma l / (2 * Gamma (1 / 2 * l + 1 / 2 * ν - 1 / 2 * μ + 1 / 2) *
          Gamma (1 / 2 * l + 1 / 2 * μ - 1 / 2 * ν + 1 / 2) *
            Gamma (1 / 2 * l + 1 / 2 * μ + 1 / 2 * ν + 1 / 2)) := by
  have h2 := tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0
    (integrableOn_wsIntegrand ha ha h0 h1) tendsto_id) (tendsto_integral_ws_eq ha h0 h1)
  rw [show 1 / 2 * (a : ℂ) = ((a / 2 : ℝ) : ℂ) by push_cast; ring, ← h2]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [wsIntegrand]; rw [cpow_neg]; ring

/-! ### DLMF 10.22.62 at `a = b` -/

/-- **DLMF 10.22.62** at `a = b`, where it needs `ℜν > ℜμ + 1`: the integral is `0`. (For
`ℜν ≤ ℜμ + 1` the right side of 10.22.62 is infinite or `0⁰`.) -/
theorem dlmf_10_22_62_eq {a : ℝ} (ha : 0 < a) {μ ν : ℂ} (hμ : -1 < μ.re)
    (hν : μ.re + 1 < ν.re) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, (t : ℂ) ^ (μ - ν + 1) * besselJ μ (a * t) *
        besselJ ν (a * t)) atTop (𝓝 0) := by
  have h := tendsto_integral_ws_eq ha (l := ν - μ - 1) (μ := μ) (ν := ν) (by simp; linarith)
    (by simp; linarith)
  rw [show 1 / 2 * (ν - μ - 1) + 1 / 2 * μ - 1 / 2 * ν + 1 / 2 = 0 by ring, Gamma_zero, mul_zero,
    zero_mul, div_zero] at h
  refine h.congr fun R => intervalIntegral.integral_congr fun t _ => ?_
  simp only [wsIntegrand]
  rw [show -(ν - μ - 1) = μ - ν + 1 by ring]; ring

/-! ### DLMF 10.22.64 at `a = b` -/

theorem intervalIntegrable_besselJ_mul_besselJ {κ ρ : ℂ} (h : -1 < (κ + ρ).re) {R : ℝ}
    (hR : 0 ≤ R) :
    IntervalIntegrable (fun t : ℝ => besselJ κ t * besselJ ρ t) volume 0 R := by
  have h1 := integrableOn_wsIntegrand_head (l := 0) one_pos one_pos (μ := κ) (ν := ρ)
    (by simp at h ⊢; linarith)
  have hc := continuousOn_wsIntegrand one_pos one_pos 0 κ ρ
  have h2 : IntegrableOn (wsIntegrand 1 1 0 κ ρ) (Icc 1 (max 1 R)) :=
    (hc.mono fun t (ht : t ∈ Icc 1 (max 1 R)) => one_pos.trans_le ht.1).integrableOn_compact
      isCompact_Icc
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
  have h3 : IntegrableOn (wsIntegrand 1 1 0 κ ρ) (Ioc 0 R) := by
    refine (h1.union h2).mono_set fun t ht => ?_
    rcases le_total t 1 with h | h
    · exact Or.inl ⟨ht.1, h⟩
    · exact Or.inr ⟨h, ht.2.trans (le_max_right _ _)⟩
  refine h3.congr_fun (fun t _ => ?_) measurableSet_Ioc
  simp [wsIntegrand]

/-- `∫₀^R J_κ(J_ρ + J_{ρ+2}) = 2(ρ + 1)∫₀^R J_κJ_{ρ+1}dt/t`. -/
theorem integral_besselJ_mul_recurrence (κ ρ : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ t in (0 : ℝ)..R, besselJ κ t * (besselJ ρ t + besselJ (ρ + 2) t) =
      2 * (ρ + 1) * ∫ t in (0 : ℝ)..R, (t : ℂ)⁻¹ * besselJ κ t * besselJ (ρ + 1) t := by
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hR,
    intervalIntegral.integral_of_le hR]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  have h := besselJ_rec (ρ + 1) (ofReal_ne_zero.2 ht.1.ne')
  rw [add_sub_cancel_right, show ρ + 1 + 1 = ρ + 2 by ring] at h
  rw [h]; ring

theorem tendsto_integral_besselJ_mul_eq (n : ℕ) : ∀ μ : ℂ, -(n : ℝ) - 1 < μ.re →
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, besselJ (μ + 2 * n + 1) t * besselJ μ t) atTop
      (𝓝 ((-1) ^ n / 2)) := by
  induction n with
  | zero =>
    intro μ hμ
    have hμ' : -1 < μ.re := by simpa using hμ
    have hμ1 : 0 < (μ + 1).re := by simp; linarith
    have hμ0 : μ + 1 ≠ 0 := by intro e; rw [e, zero_re] at hμ1; exact lt_irrefl _ hμ1
    have t1 := (intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_inv_mul_besselJ_mul (μ := μ + 1) (ρ := μ + 1) (by rw [add_re]; linarith))
        tendsto_id).const_mul (μ + 1)
    rw [integral_inv_mul_besselJ_sq hμ1] at t1
    have t2 := ((tendsto_besselJ_ofReal_atTop (μ + 1)).pow 2).const_mul (1 / 2 : ℂ)
    have t3 := t1.add t2
    have hv : (μ + 1) * (1 / (2 * (μ + 1))) + 1 / 2 * (0 : ℂ) ^ 2 = (-1) ^ 0 / 2 := by
      field_simp; ring
    rw [hv] at t3
    refine t3.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with R hR
    have i1 := intervalIntegrable_besselJ_mul_besselJ (κ := μ + 1) (ρ := μ)
      (by simp; linarith) hR
    have i2 := intervalIntegrable_besselJ_mul_besselJ (κ := μ + 1) (ρ := μ + 2)
      (by simp; linarith) hR
    have h1 := integral_besselJ_mul_recurrence (μ + 1) μ hR
    -- `(J²)′ = J_{μ+1}(J_μ − J_{μ+2})`
    have h2 : ∫ t in (0 : ℝ)..R, (besselJ (μ + 1) t * besselJ μ t -
        besselJ (μ + 1) t * besselJ (μ + 2) t) = besselJ (μ + 1) R ^ 2 := by
      have hd : ∀ t ∈ Ioo 0 R, HasDerivAt (fun t : ℝ => besselJ (μ + 1) t ^ 2)
          (besselJ (μ + 1) t * besselJ μ t - besselJ (μ + 1) t * besselJ (μ + 2) t) t := by
        intro t ht
        have h := besselJ_rec (μ + 1) (ofReal_ne_zero.2 ht.1.ne')
        rw [add_sub_cancel_right, show μ + 1 + 1 = μ + 2 by ring] at h
        refine ((hasDerivAt_besselJ_ofReal_sub (μ + 1) ht.1).pow 2).congr_deriv ?_
        rw [add_sub_cancel_right]
        push_cast
        have h' : besselJ (μ + 2) (t : ℂ) = 2 * (μ + 1) / t * besselJ (μ + 1) t - besselJ μ t := by
          linear_combination h
        rw [h']; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
        ((continuousOn_besselJ_Icc hμ1 R).pow 2) hd (i1.sub i2)]
      simp only [Pi.pow_apply, ofReal_zero]
      rw [besselJ_zero_arg hμ0]
      ring
    simp only [mul_add] at h1
    rw [intervalIntegral.integral_add i1 i2] at h1
    rw [intervalIntegral.integral_sub i1 i2] at h2
    simp only [id, Nat.cast_zero, mul_zero, add_zero]
    linear_combination (-1 / 2 : ℂ) * h1 - 1 / 2 * h2
  | succ n ih =>
    intro μ hμ
    push_cast at hμ
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 := ih (μ + 2) (by simp; linarith)
    set κ := μ + 2 + 2 * (n : ℂ) + 1 with hκ
    have e : μ + 2 * ((n + 1 : ℕ) : ℂ) + 1 = κ := by rw [hκ]; push_cast; ring
    have hκre : κ.re = μ.re + 2 * n + 3 := by rw [hκ]; simp; ring
    have hpos : 0 < (κ + (μ + 1)).re := by rw [add_re, hκre]; simp; linarith
    have hne : κ ≠ μ + 1 := by
      intro h
      have := congrArg re h
      rw [hκre] at this; simp at this; linarith
    have t1 := (intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_inv_mul_besselJ_mul hpos)
      tendsto_id).const_mul (2 * (μ + 1))
    have hsin : Complex.sin ((κ - (μ + 1)) * π / 2) = 0 := by
      rw [show (κ - (μ + 1)) * π / 2 = ((n + 1 : ℤ) : ℂ) * π by rw [hκ]; push_cast; ring]
      exact Complex.sin_int_mul_pi _
    rw [integral_inv_mul_besselJ_mul hpos hne, hsin, mul_zero, zero_div, mul_zero] at t1
    have t2 := t1.sub h1
    rw [show (0 : ℂ) - (-1) ^ n / 2 = (-1) ^ (n + 1) / 2 by rw [pow_succ]; ring] at t2
    refine t2.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with R hR
    have i1 := intervalIntegrable_besselJ_mul_besselJ (κ := κ) (ρ := μ)
      (by rw [add_re, hκre]; linarith) hR
    have i2 := intervalIntegrable_besselJ_mul_besselJ (κ := κ) (ρ := μ + 2)
      (by rw [add_re, hκre]; simp; linarith) hR
    have h2 := integral_besselJ_mul_recurrence κ μ hR
    simp only [mul_add] at h2
    rw [intervalIntegral.integral_add i1 i2] at h2
    simp only [id]
    rw [e]
    linear_combination -h2

/-- **DLMF 10.22.64** at `a = b > 0`: the value is `(−1)ⁿ/(2a)`. -/
theorem dlmf_10_22_64_eq {a : ℝ} (ha : 0 < a) (n : ℕ) {μ : ℂ} (hμ : -(n : ℝ) - 1 < μ.re) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, besselJ (μ + 2 * n + 1) (a * t) * besselJ μ (a * t))
      atTop (𝓝 ((-1) ^ n / (2 * a))) := by
  have hac : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have h := ((tendsto_integral_besselJ_mul_eq n μ hμ).comp
    (tendsto_id.const_mul_atTop ha)).const_mul (a : ℂ)⁻¹
  rw [show (a : ℂ)⁻¹ * ((-1) ^ n / 2) = (-1) ^ n / (2 * a) by field_simp] at h
  refine h.congr fun R => ?_
  have hsub := intervalIntegral.integral_comp_mul_left (a := 0) (b := R)
    (fun s : ℝ => besselJ (μ + 2 * n + 1) (s : ℂ) * besselJ μ s) ha.ne'
  rw [mul_zero, real_smul, ofReal_inv] at hsub
  simp only [Function.comp, id]
  rw [← hsub]
  refine intervalIntegral.integral_congr fun t _ => ?_
  push_cast; rfl

/-- **DLMF 10.22.63** at `a = b > 0`, `ℜμ > 0`: the value is `1/(2b)`. -/
theorem dlmf_10_22_63_eq {b : ℝ} (hb : 0 < b) {μ : ℂ} (hμ : 0 < μ.re) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, besselJ μ (b * t) * besselJ (μ - 1) (b * t))
      atTop (𝓝 ((2 * b : ℂ)⁻¹)) := by
  have h := dlmf_10_22_64_eq hb 0 (μ := μ - 1) (by simp; linarith)
  simpa using h

end Azurite.DLMF
