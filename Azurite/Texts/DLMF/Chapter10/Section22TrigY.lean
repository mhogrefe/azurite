/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Trig
public import Mathlib.Analysis.Complex.AbsMax

@[expose] public section

/-!
# DLMF §10.22(ii): 10.22.18 as the limit `ν → 0` of 10.22.17

For `‖ν‖ ≤ ¼` and `0 < c ≤ 1`, `‖Y_{2ν}(2zc)‖ ≤ K c^{−1/2}`: on the circle `‖ν‖ = ¼` this follows
from 10.2.3 (`sin(2νπ)` is bounded below there), inside by the maximum modulus principle in `ν`.
Dominated convergence makes `ν ↦ ∫_0^{π/2} Y_{2ν}(2z cos θ) cos(2μθ) dθ` continuous at `0`, and the
right side of 10.22.17 tends (l'Hôpital, by slopes) to `½(∂_νJ_μ · J_{−μ} + J_μ · ∂_νJ_{−μ})`.
With `μ = n` this is `(−1)ⁿ ½π J_n Y_n` (10.2.4), and folding gives 10.22.18.
-/

open Complex Filter Topology Set MeasureTheory Metric
open scoped Real Nat Interval

namespace Azurite.DLMF

/-- `‖1/Γ(μ + k + 1)‖ ≤ B` uniformly for `‖μ‖ ≤ ½` and all `k`. -/
theorem exists_norm_inv_Gamma_le_half : ∃ B : ℝ, 0 ≤ B ∧ ∀ μ : ℂ, ‖μ‖ ≤ 1 / 2 → ∀ k : ℕ,
    ‖(Gamma (μ + k + 1))⁻¹‖ ≤ B := by
  obtain ⟨B₁, hB₁⟩ := exists_norm_inv_Gamma_le (1 / 2)
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
    (f := fun μ => (Gamma (μ + 1))⁻¹)
    ((Complex.differentiable_one_div_Gamma.continuous.comp
      (continuous_id.add (continuous_const : Continuous fun _ : ℂ => (1 : ℂ)))).continuousOn.congr fun μ _ => by simp)
  refine ⟨max (max B₀ B₁) 0, le_max_right _ _, fun μ hμ k => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have := hB₀ μ (by simpa using hμ)
    simp only [Nat.cast_zero, add_zero]
    exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
  · have hc : ⌈(1 / 2 : ℝ)⌉₊ = 1 := by rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
    have := hB₁ μ hμ k (by rw [hc]; exact hk)
    exact this.trans ((le_max_right _ _).trans (le_max_left _ _))

/-- `‖x^s‖ ≤ ‖x‖^{ℜs} e^{π|ℑs|}`. -/
theorem norm_cpow_le_exp_pi (x s : ℂ) : ‖x ^ s‖ ≤ ‖x‖ ^ s.re * Real.exp (π * |s.im|) := by
  refine (Complex.norm_cpow_le x s).trans ?_
  rw [div_eq_mul_inv, ← Real.exp_neg]
  gcongr
  have h1 := Complex.abs_arg_le_pi x
  calc -(x.arg * s.im) ≤ |x.arg * s.im| := neg_le_abs _
    _ = |x.arg| * |s.im| := abs_mul _ _
    _ ≤ π * |s.im| := by gcongr

/-- `t^a ≤ t^{1/2} + t^{−1/2}` for `t > 0`, `|a| ≤ ½`. -/
theorem rpow_le_sqrt_add_inv_sqrt {t a : ℝ} (ht : 0 < t) (ha : |a| ≤ 1 / 2) :
    t ^ a ≤ t ^ (1 / 2 : ℝ) + t ^ (-(1 / 2) : ℝ) := by
  rw [abs_le] at ha
  have h1 := Real.rpow_nonneg ht.le (1 / 2 : ℝ)
  have h2 := Real.rpow_nonneg ht.le (-(1 / 2) : ℝ)
  rcases le_total t 1 with h | h
  · have := Real.rpow_le_rpow_of_exponent_ge ht h ha.1
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h ha.2
    linarith

/-- `‖J_s(2zc)‖ ≤ A c^{−1/2}` uniformly for `‖s‖ ≤ ½`, `0 < c ≤ 1`. -/
theorem exists_besselJ_two_mul_bound (z : ℂ) (hz : z ≠ 0) : ∃ A : ℝ, 0 ≤ A ∧ ∀ s : ℂ, ‖s‖ ≤ 1 / 2 →
    ∀ c : ℝ, 0 < c → c ≤ 1 → ‖besselJ s (2 * z * c)‖ ≤ A * c ^ (-(1 / 2) : ℝ) := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_inv_Gamma_le_half
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  set A := (‖z‖ ^ (1 / 2 : ℝ) + ‖z‖ ^ (-(1 / 2) : ℝ)) * Real.exp (π / 2) *
    (B * Real.exp (‖z‖ ^ 2))
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A, hA0, fun s hs c hc hc1 => ?_⟩
  have hre : |s.re| ≤ 1 / 2 := (abs_re_le_norm s).trans hs
  have him : |s.im| ≤ 1 / 2 := (abs_im_le_norm s).trans hs
  rw [besselJ_eq_mul_besselE, show 1 / 2 * (2 * z * (c : ℂ)) = (c : ℂ) * z by ring,
    ofReal_pos_mul_cpow hc, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hc]
  have hE := norm_besselE_le (hB s hs) (2 * z * c)
  have hn : ‖2 * z * (c : ℂ)‖ ^ 2 / 4 ≤ ‖z‖ ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc,
      show ‖(2 : ℂ)‖ = 2 by simp]
    have hc2 : c ^ 2 ≤ 1 := by nlinarith
    calc (2 * ‖z‖ * c) ^ 2 / 4 = ‖z‖ ^ 2 * c ^ 2 := by ring
      _ ≤ ‖z‖ ^ 2 * 1 := by gcongr
      _ = _ := by ring
  have hE2 : ‖besselE s (2 * z * c)‖ ≤ B * Real.exp (‖z‖ ^ 2) :=
    hE.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hn) hB0)
  have hzs : ‖z ^ s‖ ≤ (‖z‖ ^ (1 / 2 : ℝ) + ‖z‖ ^ (-(1 / 2) : ℝ)) * Real.exp (π / 2) := by
    refine (norm_cpow_le_exp_pi z s).trans ?_
    gcongr
    · exact rpow_le_sqrt_add_inv_sqrt hz0 hre
    · nlinarith [Real.pi_pos]
  have hcs : c ^ s.re ≤ c ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hc hc1 (by rw [abs_le] at hre; linarith [hre.1])
  have := Real.rpow_nonneg hc.le s.re
  calc c ^ s.re * ‖z ^ s‖ * ‖besselE s (2 * z * c)‖ ≤
      c ^ (-(1 / 2) : ℝ) * ((‖z‖ ^ (1 / 2 : ℝ) + ‖z‖ ^ (-(1 / 2) : ℝ)) * Real.exp (π / 2)) *
        (B * Real.exp (‖z‖ ^ 2)) := by gcongr
    _ = _ := by simp only [A]; ring

theorem two_mul_ne_int_of_norm {ν : ℂ} (hν : ‖ν‖ = 1 / 4) (n : ℤ) : 2 * ν ≠ n := by
  intro h
  have h1 : ‖(2 : ℂ) * ν‖ = 1 / 2 := by rw [norm_mul, hν]; norm_num
  rw [h, Complex.norm_intCast] at h1
  have h2 : ((2 * |n| : ℤ) : ℝ) = 1 := by push_cast; rw [h1]; norm_num
  have h3 : 2 * |n| = 1 := by exact_mod_cast h2
  rcases abs_choice n with h | h <;> rw [h] at h3 <;> omega

/-- `‖Y_{2ν}(2zc)‖ ≤ K c^{−1/2}` uniformly for `‖ν‖ ≤ ¼`, `0 < c ≤ 1`. -/
theorem exists_besselY_two_mul_bound {z : ℂ} (hz : z ≠ 0) : ∃ K : ℝ, 0 ≤ K ∧ ∀ ν : ℂ,
    ‖ν‖ ≤ 1 / 4 → ∀ c : ℝ, 0 < c → c ≤ 1 →
      ‖besselY (2 * ν) (2 * z * c)‖ ≤ K * c ^ (-(1 / 2) : ℝ) := by
  obtain ⟨A, hA0, hA⟩ := exists_besselJ_two_mul_bound z hz
  obtain ⟨ν₀, hν₀, hmin⟩ := (isCompact_sphere (0 : ℂ) (1 / 4)).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 (by norm_num))
    (f := fun ν => ‖sin (2 * ν * π)‖) (by fun_prop)
  have hsin : ∀ ν : ℂ, ‖ν‖ = 1 / 4 → sin (2 * ν * π) ≠ 0 := fun ν hν =>
    (sin_mul_pi_ne_zero_iff (2 * ν)).2 (two_mul_ne_int_of_norm hν)
  have hν₀' : ‖ν₀‖ = 1 / 4 := by simpa using hν₀
  set m := ‖sin (2 * ν₀ * π)‖
  have hm : 0 < m := norm_pos_iff.2 (hsin ν₀ hν₀')
  set K := (Real.exp (π / 2) + 1) * A / m
  refine ⟨K, by positivity, fun ν hν c hc hc1 => ?_⟩
  have hw : 2 * z * (c : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hz) (ofReal_ne_zero.2 hc.ne')
  have hcp := Real.rpow_nonneg hc.le (-(1 / 2) : ℝ)
  -- the circle
  have hcirc : ∀ ν ∈ frontier (ball (0 : ℂ) (1 / 4)),
      ‖besselY (2 * ν) (2 * z * c)‖ ≤ K * c ^ (-(1 / 2) : ℝ) := by
    intro ν hν
    rw [frontier_ball _ (by norm_num), mem_sphere_zero_iff_norm] at hν
    have hs := hsin ν hν
    have hmle : m ≤ ‖sin (2 * ν * π)‖ := hmin (by simpa using hν)
    rw [dlmf_10_2_3 (fun n => two_mul_ne_int_of_norm hν n), norm_div]
    have h1 := hA (2 * ν) (by rw [norm_mul, hν]; norm_num) c hc hc1
    have h2 := hA (-(2 * ν)) (by rw [norm_neg, norm_mul, hν]; norm_num) c hc hc1
    have h3 : ‖cos (2 * ν * π)‖ ≤ Real.exp (π / 2) := by
      refine (norm_cos_le_exp _).trans (Real.exp_le_exp.2 (le_of_eq ?_))
      rw [norm_mul, norm_mul, hν, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      norm_num; ring
    rw [div_le_iff₀ (norm_pos_iff.2 hs)]
    calc ‖besselJ (2 * ν) (2 * z * c) * cos (2 * ν * π) - besselJ (-(2 * ν)) (2 * z * c)‖ ≤
        A * c ^ (-(1 / 2) : ℝ) * Real.exp (π / 2) + A * c ^ (-(1 / 2) : ℝ) := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul]
          gcongr
      _ = K * c ^ (-(1 / 2) : ℝ) * m := by simp only [K]; field_simp
      _ ≤ K * c ^ (-(1 / 2) : ℝ) * ‖sin (2 * ν * π)‖ := by gcongr
  have hd : Differentiable ℂ fun ν : ℂ => besselY (2 * ν) (2 * z * c) :=
    (dlmf_10_2_3_entire_nu hw).comp (differentiable_id.const_mul 2)
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd.diffContOnCl hcirc
    (by rw [closure_ball _ (by norm_num)]; simpa using hν)

theorem measurable_besselJ_two_mul_cos (s z : ℂ) :
    Measurable fun θ : ℝ => besselJ s (2 * z * Real.cos θ) := by
  have : (fun θ : ℝ => besselJ s (2 * z * Real.cos θ)) = fun θ =>
      (1 / 2 * (2 * z * (Real.cos θ : ℂ))) ^ s * besselE s (2 * z * Real.cos θ) :=
    funext fun θ => by rw [besselJ_eq_mul_besselE]
  rw [this]
  have hE := (continuous_besselE s).measurable
  fun_prop

theorem measurable_besselY_two_mul_cos {ν : ℂ} (hν : ∀ n : ℤ, 2 * ν ≠ n) (z : ℂ) :
    Measurable fun θ : ℝ => besselY (2 * ν) (2 * z * Real.cos θ) := by
  rw [besselY_eq_of_not_int hν]
  have h1 := measurable_besselJ_two_mul_cos (2 * ν) z
  have h2 := measurable_besselJ_two_mul_cos (-(2 * ν)) z
  exact (h1.const_mul _).add (h2.const_mul _)

/-- `ν ↦ ∫_0^{π/2} Y_{2ν}(2z cos θ) cos(2μθ) dθ` is continuous at `0`. -/
theorem continuousAt_integral_besselY_cos (μ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    ContinuousAt (fun ν : ℂ => ∫ θ in (0 : ℝ)..(π / 2),
      besselY (2 * ν) (2 * z * Real.cos θ) * cos (2 * μ * θ)) 0 := by
  have hπ := Real.pi_pos
  obtain ⟨K, hK0, hK⟩ := exists_besselY_two_mul_bound hz
  set M := Real.exp (‖2 * μ‖ * (π / 2))
  have hwθ : ∀ θ : ℝ, θ ∈ Ioo (0 : ℝ) (π / 2) → 2 * z * (Real.cos θ : ℂ) ≠ 0 := fun θ hθ => by
    exact mul_ne_zero (mul_ne_zero two_ne_zero hz)
      (ofReal_ne_zero.2 (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩).ne')
  have hae : ∀ᵐ θ ∂volume, θ ∈ Ι (0 : ℝ) (π / 2) → θ ∈ Ioo (0 : ℝ) (π / 2) := by
    filter_upwards [volume.ae_ne (π / 2)] with θ hne hθ
    rw [uIoc_of_le (by linarith)] at hθ
    exact ⟨hθ.1, lt_of_le_of_ne hθ.2 hne⟩
  have hcontν : ∀ θ : ℝ, θ ∈ Ioo (0 : ℝ) (π / 2) →
      Continuous fun ν : ℂ => besselY (2 * ν) (2 * z * Real.cos θ) := fun θ hθ =>
    ((dlmf_10_2_3_entire_nu (hwθ θ hθ)).comp (differentiable_id.const_mul 2)).continuous
  -- measurability at `ν = 0` by an ae limit
  have hmeas0 : AEStronglyMeasurable (fun θ : ℝ => besselY (2 * 0) (2 * z * Real.cos θ) *
      cos (2 * μ * θ)) (volume.restrict (Ι 0 (π / 2))) := by
    set νk : ℕ → ℂ := fun k => ((1 / ((k : ℝ) + 1) / 8 : ℝ) : ℂ)
    have hνk : Tendsto νk atTop (𝓝 0) := by
      have := ((tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0)).div_const 8)
      have := (Complex.continuous_ofReal.tendsto _).comp this
      rw [zero_div, ofReal_zero] at this
      exact this
    have hint : ∀ k, ∀ n : ℤ, 2 * νk k ≠ n := by
      intro k n h
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h1 : (2 * (1 / ((k : ℝ) + 1) / 8) : ℝ) = n := by
        have hre : (2 * νk k).re = (n : ℝ) := by rw [h]; simp
        have hv : (2 * νk k).re = 2 * (1 / ((k : ℝ) + 1) / 8) := by
          rw [show (2 : ℂ) * νk k = ((2 * (1 / ((k : ℝ) + 1) / 8) : ℝ) : ℂ) by
            simp only [νk]; push_cast; ring, ofReal_re]
        rw [← hv, hre]
      have h2 : (0 : ℝ) < n := by rw [← h1]; positivity
      have h3 : (n : ℝ) < 1 := by
        rw [← h1]
        have : 1 / ((k : ℝ) + 1) ≤ 1 := by rw [div_le_one hk]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        linarith
      have := Int.cast_pos.1 h2
      have : n < 1 := by exact_mod_cast h3
      omega
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun k θ =>
      besselY (2 * νk k) (2 * z * Real.cos θ) * cos (2 * μ * θ)) (fun k => ?_) ?_
    · exact ((measurable_besselY_two_mul_cos (hint k) z).mul (by fun_prop)).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hae] with θ hθ hθ'
      exact (((hcontν θ (hθ hθ')).tendsto 0).comp hνk).mul_const _
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun θ => K * M * Real.cos θ ^ (-(1 / 2) : ℝ)) ?_ ?_ ?_ ?_
  · filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)] with ν hν
    by_cases h0 : ν = 0
    · subst h0; exact hmeas0
    · have hint : ∀ n : ℤ, 2 * ν ≠ n := by
        intro n hn
        have h1 : ‖(2 : ℂ) * ν‖ < 1 / 2 := by
          rw [norm_mul]; rw [mem_ball_zero_iff] at hν; norm_num; linarith
        rw [hn, Complex.norm_intCast] at h1
        have : |n| < 1 := by
          have : (|n| : ℝ) < 1 := by linarith
          exact_mod_cast this
        have hn0 : n = 0 := by have := abs_lt.1 this; omega
        subst hn0
        exact h0 (by simpa using hn)
      exact ((measurable_besselY_two_mul_cos hint z).mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards [closedBall_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)] with ν hν
    filter_upwards [hae] with θ hθ hθ'
    have hθ2 := hθ hθ'
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ2.1], hθ2.2⟩
    rw [norm_mul]
    have h1 := hK ν (by simpa using hν) (Real.cos θ) hc (Real.cos_le_one θ)
    have h2 : ‖cos (2 * μ * θ)‖ ≤ M := by
      refine (norm_cos_le_exp _).trans (Real.exp_le_exp.2 ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hθ2.1]
      gcongr; exact hθ2.2.le
    calc ‖besselY (2 * ν) (2 * z * Real.cos θ)‖ * ‖cos (2 * μ * θ)‖ ≤
        K * Real.cos θ ^ (-(1 / 2) : ℝ) * M := by gcongr
      _ = _ := by ring
  · exact (intervalIntegrable_cos_rpow (by norm_num)).const_mul _
  · filter_upwards [hae] with θ hθ hθ'
    exact ((hcontν θ (hθ hθ')).mul continuous_const).continuousAt

/-- The `ν → 0` limit of 10.22.17:
`∫_0^{π/2} Y_0(2z cos θ) cos(2μθ) dθ = ½(∂_νJ_μ(z) J_{−μ}(z) + J_μ(z) ∂_νJ_{−μ}(z))`. -/
theorem integral_besselY_zero_cos (μ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    ∫ θ in (0 : ℝ)..(π / 2), besselY 0 (2 * z * Real.cos θ) * cos (2 * μ * θ) =
      (besselJD μ z * besselJ (-μ) z + besselJ μ z * besselJD (-μ) z) / 2 := by
  have hπ := Real.pi_pos
  set F : ℂ → ℂ := fun ν => ∫ θ in (0 : ℝ)..(π / 2),
    besselY (2 * ν) (2 * z * Real.cos θ) * cos (2 * μ * θ)
  have hF := (continuousAt_integral_besselY_cos μ hz).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
  -- derivatives in `ν`
  have hJ : ∀ a : ℂ, HasDerivAt (fun ν => besselJ ν z) (besselJD a z) a := fun a =>
    ((dlmf_10_2_2_entire_nu hz) a).hasDerivAt
  set P : ℂ → ℂ := fun ν => besselJ (ν + μ) z * besselJ (ν - μ) z
  set Q : ℂ → ℂ := fun ν => besselJ (μ - ν) z * besselJ (-μ - ν) z
  set S : ℂ → ℂ := fun ν => sin (2 * ν * π)
  set N : ℂ → ℂ := fun ν => cos (2 * ν * π) * P ν - Q ν
  have hP : HasDerivAt P (besselJD μ z * besselJ (-μ) z + besselJ μ z * besselJD (-μ) z) 0 := by
    have h1 := (hJ (0 + μ)).comp_add_const 0 μ
    have h2 := (hJ (0 - μ)).comp_sub_const 0 μ
    simp only [zero_add, zero_sub] at h1 h2
    convert h1.mul h2 using 1
    simp
  have hQ : HasDerivAt Q (-(besselJD μ z * besselJ (-μ) z + besselJ μ z * besselJD (-μ) z)) 0 := by
    have h1 := (hJ (μ - 0)).comp_const_sub μ 0
    have h2 := (hJ (-μ - 0)).comp_const_sub (-μ) 0
    simp only [sub_zero] at h1 h2
    convert h1.mul h2 using 1
    ring
  have hc : HasDerivAt (fun ν : ℂ => cos (2 * ν * π)) 0 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).const_mul 2 |>.mul_const (π : ℂ)).ccos
    simpa using this
  have hS : HasDerivAt S (2 * π) 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).const_mul 2 |>.mul_const (π : ℂ)).csin
    simpa using this
  set L := besselJD μ z * besselJ (-μ) z + besselJ μ z * besselJD (-μ) z
  have hN : HasDerivAt N (2 * L) 0 := by
    convert (hc.mul hP).sub hQ using 1
    simp only [P, mul_zero, zero_mul, cos_zero, one_mul, zero_add, L]; ring
  have hN0 : N 0 = 0 := by simp [N, P, Q]
  have hS0 : S 0 = 0 := by simp [S]
  have hlim : Tendsto (fun ν => π / 2 * (N ν / S ν)) (𝓝[≠] 0) (𝓝 (π / 2 * (2 * L / (2 * π)))) := by
    have h1 := hN.tendsto_slope_zero
    have h2 := hS.tendsto_slope_zero
    have h3 := (h1.div h2 (by simp [Real.pi_ne_zero])).const_mul ((π : ℂ) / 2)
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ν hν
    simp only [Pi.div_apply, zero_add, hN0, hS0, sub_zero, smul_eq_mul]
    have : ν ≠ 0 := hν
    rw [mul_div_mul_left _ _ (inv_ne_zero this)]
  have hFR : F =ᶠ[𝓝[≠] 0] fun ν => π / 2 * (N ν / S ν) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ)
      (by norm_num : (0 : ℝ) < 1 / 2))] with ν hν hb
    have hre : |ν.re| < 1 / 2 := (abs_re_le_norm ν).trans_lt (by simpa using hb)
    simp only [F]
    rw [dlmf_10_22_17 hre hν μ hz]
    simp only [N, P, Q, S]
    ring
  have hlim2 := tendsto_nhds_unique hF (hlim.congr' hFR.symm)
  simp only [mul_zero] at hlim2
  rw [hlim2]
  field_simp

/-- **DLMF 10.22.18**: `∫_0^{π/2} Y_0(2z sin θ) cos(2nθ) dθ = ½π J_n(z) Y_n(z)` (`z ≠ 0`). -/
theorem dlmf_10_22_18 (n : ℕ) {z : ℂ} (hz : z ≠ 0) :
    ∫ θ in (0 : ℝ)..(π / 2), besselY 0 (2 * z * Real.sin θ) * cos (2 * n * θ) =
      π / 2 * (besselJ n z * besselY n z) := by
  have h := integral_besselY_zero_cos (n : ℂ) hz
  rw [show -(n : ℂ) = -((n : ℤ) : ℂ) by simp, besselJ_neg_int] at h
  rw [show ∫ θ in (0 : ℝ)..(π / 2), besselY 0 (2 * z * Real.sin θ) * cos (2 * n * θ) =
      ∫ t in (0 : ℝ)..(π / 2), besselY 0 (2 * z * Real.sin (π / 2 - t)) *
        cos (2 * n * (((π / 2 - t : ℝ)) : ℂ)) by
    rw [intervalIntegral.integral_comp_sub_left (fun θ : ℝ =>
      besselY 0 (2 * z * Real.sin θ) * cos (2 * n * θ)) (π / 2), sub_self, sub_zero]
    ]
  rw [intervalIntegral.integral_congr (g := fun t : ℝ => (-1 : ℂ) ^ n *
    (besselY 0 (2 * z * Real.cos t) * cos (2 * n * t))) (fun t _ => by
      simp only [Real.sin_pi_div_two_sub]
      rw [cast_fold_sub, cos_sub, show (n : ℂ) * π = ((n * π : ℝ) : ℂ) by push_cast; ring,
        ← ofReal_cos, ← ofReal_sin, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
      push_cast
      ring),
    intervalIntegral.integral_const_mul, h]
  have hY := dlmf_10_2_4 n z
  simp only [Int.cast_natCast, zpow_natCast] at hY ⊢
  rw [hY]
  have hsq : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
  linear_combination (besselJD n z * besselJ n z) * hsq

end Azurite.DLMF
