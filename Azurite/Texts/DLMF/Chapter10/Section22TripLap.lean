/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Weber
public import Azurite.Texts.DLMF.Chapter10.Section22TripTail

@[expose] public section

/-!
# DLMF §10.22(iv): the Laplace transform in `a²` of the triple product

`tripL b c μ ν x = x_+^{μ/2}∫₀^∞ J_μ(√x·t)J_ν(bt)J_ν(ct)t^{1−μ}dt` is continuous for
`1 < ℜμ < 2ℜν + 2`, and by 10.22.51 and 10.22.67 its Laplace transform is
`2(2s)^{−μ}e^{−(b²+c²)s}I_ν(2bcs)`.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-- `x_+^{μ/2}J_μ(√x·t)`, continuous in `x`. -/
noncomputable def tripKer (μ : ℂ) (x t : ℝ) : ℂ :=
  ((max x 0 : ℝ) : ℂ) ^ (μ / 2) * besselJ μ (√x * t)

/-- The weight `t^{1−μ}J_ν(bt)J_ν(ct)`. -/
noncomputable def tripWt (b c : ℝ) (μ ν : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (1 - μ) * (besselJ ν (b * t) * besselJ ν (c * t))

noncomputable def tripL (b c : ℝ) (μ ν : ℂ) (x : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), tripKer μ x t * tripWt b c μ ν t

theorem continuousOn_tripWt {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (μ ν : ℂ) :
    ContinuousOn (tripWt b c μ ν) (Ioi 0) :=
  (ws_continuousOn_cpow _).mul ((continuousOn_besselJ_scaled ν hb).mul
    (continuousOn_besselJ_scaled ν hc))

theorem integrableOn_tripWt {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {μ ν : ℂ} (h1 : 1 < μ.re)
    (h2 : μ.re < 2 * ν.re + 2) : IntegrableOn (tripWt b c μ ν) (Ioi 0) := by
  have hm := continuousOn_tripWt hb hc μ ν
  obtain ⟨A, hA0, hA⟩ := exists_besselJ_mul_ofReal_bound (z := (b : ℂ)) (ofReal_ne_zero.2 hb.ne')
    (ρ := ‖ν‖) (norm_nonneg _)
  obtain ⟨A', hA0', hA'⟩ := exists_besselJ_mul_ofReal_bound (z := (c : ℂ)) (ofReal_ne_zero.2 hc.ne')
    (ρ := ‖ν‖) (norm_nonneg _)
  obtain ⟨B, hB0, hB⟩ := exists_norm_besselJ_uniform hb ‖ν‖
  obtain ⟨B', hB0', hB'⟩ := exists_norm_besselJ_uniform hc ‖ν‖
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine Integrable.mono' (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < 1 - μ.re + ν.re + ν.re))).const_mul
      (A * A')) ((hm.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 := ht.1
    rw [tripWt, norm_mul, norm_mul, norm_cpow_ofReal_pos ht0, sub_re, one_re, Real.rpow_add ht0,
      Real.rpow_add ht0]
    calc _ ≤ t ^ (1 - μ.re) * (A * t ^ ν.re * (A' * t ^ ν.re)) := by
          gcongr
          · exact hA ν le_rfl t ht0 ht.2
          · exact hA' ν le_rfl t ht0 ht.2
      _ = _ := by ring
  · refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (by linarith : -μ.re < -1)
      one_pos).const_mul (B * B')) ((hm.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : 0 < t := one_pos.trans ht1
    have e : t ^ (-μ.re) = t ^ (1 - μ.re) * (t ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ)) := by
      rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 1; ring
    rw [tripWt, norm_mul, norm_mul, norm_cpow_ofReal_pos ht0, sub_re, one_re, e]
    calc _ ≤ t ^ (1 - μ.re) * (B * t ^ (-(1 / 2) : ℝ) * (B' * t ^ (-(1 / 2) : ℝ))) := by
          gcongr
          · exact hB ν le_rfl t ht1.le
          · exact hB' ν le_rfl t ht1.le
      _ = _ := by ring

theorem half_re {μ : ℂ} : (μ / 2).re = μ.re / 2 := by
  rw [show μ / 2 = ((1 / 2 : ℝ) : ℂ) * μ by push_cast; ring, re_ofReal_mul]; ring

theorem half_pos_mul_cpow {t : ℝ} (ht : 0 < t) (z e : ℂ) :
    (1 / 2 * (z * t)) ^ e = ((t / 2 : ℝ) : ℂ) ^ e * z ^ e := by
  rw [show 1 / 2 * (z * (t : ℂ)) = ((t / 2 : ℝ) : ℂ) * z by push_cast; ring,
    ofReal_pos_mul_cpow (by positivity)]

/-- `|J_μ(y)| ≤ C` for `y ≥ 0` (`ℜμ > 0`). -/
theorem exists_norm_besselJ_bounded {μ : ℂ} (hμ : 0 < μ.re) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 0 ≤ y →
    ‖besselJ μ y‖ ≤ C := by
  obtain ⟨A, hA0, hA⟩ := exists_besselJ_mul_ofReal_bound (z := ((1 : ℝ) : ℂ))
    (by simp) (ρ := ‖μ‖) (norm_nonneg _)
  obtain ⟨B, hB0, hB⟩ := exists_norm_besselJ_uniform one_pos ‖μ‖
  refine ⟨A + B, by positivity, fun y hy => ?_⟩
  have hμ0 : μ ≠ 0 := by intro e; rw [e, zero_re] at hμ; exact lt_irrefl _ hμ
  rcases hy.eq_or_lt with h | h
  · rw [← h, besselJ_eq_mul_besselE, ofReal_zero, mul_zero, zero_cpow hμ0, zero_mul, norm_zero]
    positivity
  · rcases le_total y 1 with h1 | h1
    · have h2 := hA μ le_rfl y h h1
      rw [ofReal_one, one_mul] at h2
      have h3 : y ^ μ.re ≤ 1 := Real.rpow_le_one hy h1 hμ.le
      nlinarith
    · have h2 := hB μ le_rfl y h1
      rw [ofReal_one, one_mul] at h2
      have h3 : y ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
      nlinarith

theorem continuous_tripKer {μ : ℂ} (hμ : 0 < μ.re) {t : ℝ} (ht : 0 < t) :
    Continuous fun x => tripKer μ x t := by
  unfold tripKer
  refine ((continuous_ofReal_cpow_const (by rw [half_re]; positivity)).comp (by fun_prop)).mul ?_
  have e : (fun x : ℝ => besselJ μ (√x * t)) = fun x : ℝ => ((t / 2 : ℝ) : ℂ) ^ μ *
      ((√x : ℝ) : ℂ) ^ μ * besselE μ (√x * t) := funext fun x => by
    rw [besselJ_eq_mul_besselE, half_pos_mul_cpow ht]
  rw [e]
  exact (continuous_const.mul ((continuous_ofReal_cpow_const hμ).comp Real.continuous_sqrt)).mul
    ((continuous_besselE μ).comp (by fun_prop))

theorem norm_tripKer_le {μ : ℂ} (hμ : 0 < μ.re) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x t : ℝ, 0 < t →
    ‖tripKer μ x t‖ ≤ C * (max x 0) ^ (μ.re / 2) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_besselJ_bounded hμ
  refine ⟨C, hC0, fun x t ht => ?_⟩
  have h1 := hC (√x * t) (by positivity)
  rw [ofReal_mul] at h1
  rw [tripKer, norm_mul, norm_cpow_eq_rpow_re_of_nonneg (le_max_right _ _)
    (by rw [half_re]; positivity), half_re, mul_comm]
  gcongr

theorem continuous_tripL {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {μ ν : ℂ} (h1 : 1 < μ.re)
    (h2 : μ.re < 2 * ν.re + 2) : Continuous (tripL b c μ ν) := by
  have hμ : 0 < μ.re := by linarith
  obtain ⟨C, hC0, hC⟩ := norm_tripKer_le hμ
  have hw := integrableOn_tripWt hb hc h1 h2
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  refine continuousAt_of_dominated (bound := fun t => C * (|x₀| + 1) ^ (μ.re / 2) *
    ‖tripWt b c μ ν t‖) ?_ ?_ (hw.norm.const_mul _) ?_
  · refine Eventually.of_forall fun x => ?_
    refine ContinuousOn.aestronglyMeasurable (ContinuousOn.mul ?_ (continuousOn_tripWt hb hc μ ν))
      measurableSet_Ioi
    unfold tripKer
    refine continuousOn_const.mul ?_
    rcases le_or_gt x 0 with hx | hx
    · rw [Real.sqrt_eq_zero_of_nonpos hx]; simp only [ofReal_zero, zero_mul]; exact continuousOn_const
    · exact continuousOn_besselJ_scaled μ (Real.sqrt_pos.2 hx)
  · filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ((hC x t ht).trans ?_) (norm_nonneg _)
    have h3 : max x 0 ≤ |x₀| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      exact max_le (by linarith [le_abs_self x₀, hx.2]) (by positivity)
    have h4 : 0 ≤ max x 0 := le_max_right _ _
    gcongr
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact ((continuous_tripKer hμ ht).mul continuous_const).continuousAt

/-- `∫₀^∞ e^{−sx}x^{μ/2}J_μ(√x·t)dx = 2t^μ(2s)^{−μ−1}e^{−t²/(4s)}`. -/
theorem laplace_tripKer {μ : ℂ} (hμ : 0 < μ.re) {s : ℂ} (hs : 0 < s.re) {t : ℝ} (_ht : 0 < t) :
    ∫ x in Ioi (0 : ℝ), cexp (-(s * x)) * tripKer μ x t =
      2 * (t : ℂ) ^ μ / (2 * s) ^ (μ + 1) * cexp (-((t : ℂ) ^ 2 / (4 * s))) := by
  have hs0 : s ≠ 0 := by intro e; rw [e, zero_re] at hs; exact lt_irrefl _ hs
  have hp2 : (s ^ (1 / 2 : ℂ)) ^ 2 = s := by
    rw [← cpow_nat_mul]; norm_num
  have h := dlmf_10_22_51 (ν := μ) (p := s ^ (1 / 2 : ℂ)) (by linarith) (by rwa [hp2]) (t : ℂ)
  rw [hp2] at h
  rw [← integral_comp_rpow_Ioi_of_pos two_pos, mul_div_assoc, mul_assoc, ← h, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
  have ha0 : (0 : ℝ) < a := ha
  have hac : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha0.ne'
  have e1 : ((a ^ 2 : ℝ) : ℂ) ^ (μ / 2) = (a : ℂ) ^ μ := by
    rw [ofReal_pow, sq_cpow (by rwa [ofReal_re])]; congr 1; ring
  simp only [Real.rpow_two, tripKer, real_smul]
  rw [max_eq_left (by positivity), Real.sqrt_sq ha0.le, e1, show (2 : ℝ) - 1 = 1 by norm_num,
    Real.rpow_one, cpow_add _ _ hac, cpow_one, mul_comm (a : ℂ) (t : ℂ)]
  push_cast; ring

/-- The Laplace transform of `tripL`. -/
theorem laplace_tripL {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {μ ν : ℂ} (h1 : 1 < μ.re)
    (h2 : μ.re < 2 * ν.re + 2) {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun x : ℝ => cexp (-(s * x)) * tripL b c μ ν x) ∧
    ∫ x : ℝ, cexp (-(s * x)) * tripL b c μ ν x =
      2 / (2 * s) ^ μ * cexp (-((b ^ 2 + c ^ 2) * s)) * besselI ν (2 * b * c * s) := by
  have hμ : 0 < μ.re := by linarith
  have hμ0 : μ / 2 ≠ 0 := by
    intro e; have : (μ / 2).re = 0 := by rw [e, zero_re]
    rw [half_re] at this; linarith
  have hs0 : s ≠ 0 := by intro e; rw [e, zero_re] at hs; exact lt_irrefl _ hs
  obtain ⟨C, hC0, hC⟩ := norm_tripKer_le hμ
  have hw := integrableOn_tripWt hb hc h1 h2
  have hL0 : ∀ x ∉ Ioi (0 : ℝ), cexp (-(s * x)) * tripL b c μ ν x = 0 := fun x hx => by
    have hx' : x ≤ 0 := not_lt.1 hx
    have : ∀ t : ℝ, tripKer μ x t * tripWt b c μ ν t = 0 := fun t => by
      rw [tripKer, max_eq_right hx', ofReal_zero, zero_cpow hμ0, zero_mul, zero_mul]
    simp only [tripL, this, integral_zero, mul_zero]
  set F : ℝ → ℝ → ℂ := fun x t => cexp (-(s * x)) * (tripKer μ x t * tripWt b c μ ν t) with hF
  have hin : ∀ x : ℝ, ∫ t in Ioi (0 : ℝ), F x t = cexp (-(s * x)) * tripL b c μ ν x := fun x =>
    integral_const_mul _ _
  have hFi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have i1 := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := μ.re / 2) (by linarith) one_pos
      hs).const_mul C
    refine (i1.mul_prod hw.norm).mono' ?_ ?_
    · rw [Measure.prod_restrict]
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod measurableSet_Ioi)
      have m1 : MapsTo Prod.fst (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (Ioi 0) := fun p hp => hp.1
      have m2 : MapsTo Prod.snd (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (Ioi 0) := fun p hp => hp.2
      refine (by fun_prop : Continuous fun p : ℝ × ℝ => cexp (-(s * p.1))).continuousOn.mul
        (ContinuousOn.mul ?_ ((continuousOn_tripWt hb hc μ ν).comp continuousOn_snd m2))
      have e : EqOn (fun p : ℝ × ℝ => tripKer μ p.1 p.2) (fun p : ℝ × ℝ =>
          ((max p.1 0 : ℝ) : ℂ) ^ (μ / 2) * (((p.2 / 2 : ℝ) : ℂ) ^ μ * ((√p.1 : ℝ) : ℂ) ^ μ *
            besselE μ (√p.1 * p.2))) (Ioi 0 ×ˢ Ioi 0) := fun p hp => by
        beta_reduce
        rw [tripKer, besselJ_eq_mul_besselE, half_pos_mul_cpow hp.2]
      refine ContinuousOn.congr ?_ e
      have k1 := continuous_ofReal_cpow_const (y := μ / 2) (by rw [half_re]; positivity)
      have k2 := continuous_ofReal_cpow_const hμ
      have k3 := continuous_besselE μ
      exact (((k1.comp (by fun_prop : Continuous fun p : ℝ × ℝ => max p.1 0)).mul
        (((k2.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.2 / 2)).mul
          (k2.comp (by fun_prop : Continuous fun p : ℝ × ℝ => √p.1))).mul
          (k3.comp (by fun_prop : Continuous fun p : ℝ × ℝ => ((√p.1 : ℝ) : ℂ) * p.2))))).continuousOn
    · rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
      have h3 : (0 : ℝ) < p.1 := hp.1
      have h4 := hC p.1 p.2 hp.2
      rw [max_eq_left h3.le] at h4
      simp only [Function.uncurry, hF]
      rw [norm_mul, norm_mul, norm_exp, neg_re, re_mul_ofReal, Real.rpow_one, ← neg_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc _ ≤ Real.exp (-s.re * p.1) * (C * p.1 ^ (μ.re / 2)) := by gcongr
        _ = _ := by ring
  constructor
  · refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := Ioi 0) ?_ hL0
    exact hFi.integral_prod_left.congr (Eventually.of_forall hin)
  · set q : ℂ := 1 / (4 * s) with hq
    have hqre : 0 < q.re := by
      rw [hq, one_div, inv_re, show (4 * s).re = 4 * s.re by simp]
      have : 0 < normSq (4 * s) := normSq_pos.2 (mul_ne_zero (by norm_num) hs0)
      positivity
    have h2s : (2 * s) ≠ 0 := mul_ne_zero two_ne_zero hs0
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hL0,
      ← integral_congr_ae (Eventually.of_forall hin), integral_integral_swap hFi]
    have e : ∀ t ∈ Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ), F x t =
        2 / (2 * s) ^ (μ + 1) * gaussJJ b c ν q t := fun t ht => by
      have ht0 : (0 : ℝ) < t := ht
      have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht0.ne'
      have e1 : ∀ x : ℝ, F x t = tripWt b c μ ν t * (cexp (-(s * x)) * tripKer μ x t) := fun x => by
        simp only [hF]; ring
      simp only [e1]
      rw [integral_const_mul, laplace_tripKer hμ hs ht0, tripWt, gaussJJ, hq,
        show (t : ℂ) ^ 2 / (4 * s) = 1 / (4 * s) * (t : ℂ) ^ 2 by ring, cpow_sub _ _ htc, cpow_one]
      have n1 : (t : ℂ) ^ μ ≠ 0 := by
        rw [Ne, cpow_eq_zero_iff]; push Not; intro h; exact absurd h htc
      field_simp
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
      integral_gaussJJ hb hc (by linarith) hqre,
      show 1 / (2 * q) = 2 * s by rw [hq]; field_simp; norm_num,
      show ((b : ℂ) ^ 2 + c ^ 2) / (4 * q) = (b ^ 2 + c ^ 2) * s by rw [hq]; field_simp,
      show (b : ℂ) * c / (2 * q) = 2 * b * c * s by rw [hq]; field_simp; norm_num,
      cpow_add _ _ h2s, cpow_one]
    field_simp

end Azurite.DLMF
