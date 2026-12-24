/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Hyp
public import Azurite.Texts.DLMF.Chapter10.Section22GaussY

@[expose] public section

/-!
# DLMF 10.22.49 and 10.22.50: Laplace integrals

For `ℜa` large the integral of `t^{μ−1}e^{−at}J_ν(bt)` is computed termwise; both sides are
holomorphic in `a` on `ℜa > |ℑb|` (that is, `ℜ(a ± ib) > 0`), where `|J_ν(bt)| = O(e^{|ℑb|t})` by
the Hankel expansion 10.17.3, and there `−b²/a²` and `b²/(a² + b²)` avoid the cut `[1, ∞)`. This is
**10.22.49**; Pfaff's transformation gives the form in `b²/(a² + b²)`, and 10.2.3 then gives
**10.22.50**.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Exponential growth of `J_ν(bt)` -/

theorem one_le_norm_cpow_half {z : ℂ} (hz : 1 ≤ ‖z‖) : 1 ≤ ‖z ^ (1 / 2 : ℂ)‖ := by
  have h := Complex.cpow_nat_inv_pow z (two_ne_zero)
  have h' : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by rw [one_div]; exact_mod_cast h
  have h2 : ‖z ^ (1 / 2 : ℂ)‖ ^ 2 = ‖z‖ := by rw [← norm_pow, h']
  nlinarith [norm_nonneg (z ^ (1 / 2 : ℂ))]

/-- `‖J_ν(z)‖ ≤ Ke^{|ℑz|}` for `ℜz ≥ 0` and `|z|` large. -/
theorem exists_norm_besselJ_le_exp_im (ν : ℂ) : ∃ K R : ℝ, 0 ≤ K ∧ 1 ≤ R ∧ ∀ z : ℂ, 0 ≤ z.re →
    R ≤ ‖z‖ → ‖besselJ ν z‖ ≤ K * Real.exp |z.im| := by
  obtain ⟨C, R, h⟩ := dlmf_10_17_3 ν (δ := π / 2) (by positivity) le_rfl 1
  set E := Real.exp (π / 2 * |ν.im|)
  refine ⟨E + E * ‖hankelA ν 1‖ + |C|, max R 1, by positivity, le_max_right _ _,
    fun z hz hR => ?_⟩
  have hz1 : 1 ≤ ‖z‖ := (le_max_right _ _).trans hR
  have hz0 : 0 < ‖z‖ := one_pos.trans_le hz1
  have b := h z (by
    have := abs_arg_le_pi_div_two_iff.2 hz
    linarith) ((le_max_left _ _).trans hR)
  have hE1 : evenSum (hankelA ν) 1 z = 1 := by simp [evenSum, hankelA_zero]
  have hO1 : oddSum (hankelA ν) 1 z = hankelA ν 1 / z := by simp [oddSum]
  rw [hE1, hO1, mul_one] at b
  obtain ⟨k1, k2⟩ := norm_cexp_I_omega_le ν z
  rw [Real.exp_add] at k1 k2
  have hs : ‖Complex.sin (hankelOmega ν z)‖ ≤ Real.exp |z.im| * E := by
    rw [sin_omega_eq, norm_div, norm_mul, norm_I]; norm_num
    linarith [norm_sub_le (cexp (I * hankelOmega ν z)) (cexp (-(I * hankelOmega ν z)))]
  have hc : ‖Complex.cos (hankelOmega ν z)‖ ≤ Real.exp |z.im| * E := by
    rw [cos_omega_eq, norm_div]; norm_num
    linarith [norm_add_le (cexp (I * hankelOmega ν z)) (cexp (-(I * hankelOmega ν z)))]
  have hsq : 1 ≤ √(π / 2) := by
    rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]
  have hz2 : ‖z‖ ^ (-((2 * 1 : ℕ) : ℤ)) ≤ 1 := by
    rw [zpow_neg]
    exact inv_le_one_of_one_le₀ (one_le_zpow₀ hz1 (by positivity))
  have hA : ‖hankelA ν 1 / z‖ ≤ ‖hankelA ν 1‖ := by
    rw [norm_div]; exact div_le_self (norm_nonneg _) hz1
  have h1 : ‖besselJ ν z‖ ≤ ‖((√(π / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) * besselJ ν z‖ := by
    rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    exact le_mul_of_one_le_left (norm_nonneg _)
      (one_le_mul_of_one_le_of_one_le hsq (one_le_norm_cpow_half hz1))
  set X := ((√(π / 2) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) * besselJ ν z
  set Y := Complex.cos (hankelOmega ν z) - Complex.sin (hankelOmega ν z) * (hankelA ν 1 / z) with hY
  have h2 : ‖X‖ ≤ ‖X - Y‖ + ‖Y‖ := by
    have := norm_add_le (X - Y) Y; rwa [sub_add_cancel] at this
  have h3 : ‖Y‖ ≤ Real.exp |z.im| * E + Real.exp |z.im| * E * ‖hankelA ν 1‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]; gcongr
  have h4 : ‖X - Y‖ ≤ |C| * Real.exp |z.im| := by
    refine b.trans ?_
    calc _ ≤ |C| * Real.exp |z.im| * 1 := by gcongr; exact le_abs_self C
      _ = _ := mul_one _
  calc _ ≤ _ := h1.trans (h2.trans (add_le_add h4 h3))
    _ = _ := by ring

/-- `‖J_ν(bt)‖ ≤ Ke^{|ℑb|t}` for `t ≥ 1`. -/
theorem exists_norm_besselJ_mul_le_exp (ν : ℂ) {b : ℂ} (hb : b ≠ 0) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ t : ℝ, 1 ≤ t → ‖besselJ ν (b * t)‖ ≤ K * Real.exp (|b.im| * t) := by
  have key : ∀ b : ℂ, b ≠ 0 → 0 ≤ b.re → ∃ K : ℝ, 0 ≤ K ∧
      ∀ t : ℝ, 1 ≤ t → ‖besselJ ν (b * t)‖ ≤ K * Real.exp (|b.im| * t) := by
    intro b hb hre
    obtain ⟨K, R, hK0, hR1, hK⟩ := exists_norm_besselJ_le_exp_im ν
    have hb0 : 0 < ‖b‖ := norm_pos_iff.2 hb
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := R / ‖b‖)).exists_bound_of_continuousOn
      ((continuousOn_besselJ_mul_ofReal ν hb).mono fun t ht => one_pos.trans_le ht.1)
    refine ⟨K + |M|, by positivity, fun t ht => ?_⟩
    have ht0 : 0 < t := one_pos.trans_le ht
    have hexp : 1 ≤ Real.exp (|b.im| * t) := Real.one_le_exp (by positivity)
    rcases le_total t (R / ‖b‖) with h | h
    · have := (hM t ⟨ht, h⟩).trans (le_abs_self M)
      nlinarith [abs_nonneg M]
    · have h1 := hK (b * t) (by rw [re_mul_ofReal]; positivity) (by
        rw [norm_mul, norm_real, Real.norm_of_nonneg ht0.le]
        rw [div_le_iff₀ hb0] at h; linarith)
      rw [im_mul_ofReal, abs_mul, abs_of_pos ht0] at h1
      nlinarith [abs_nonneg M]
  rcases le_total 0 b.re with h | h
  · exact key b hb h
  · obtain ⟨K, hK0, hK⟩ := key (-b) (neg_ne_zero.2 hb) (by rw [neg_re]; linarith)
    have hq : (1 / 2 * -b) ^ ν ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]; push Not; intro h0; exfalso
      exact mul_ne_zero (by norm_num) (neg_ne_zero.2 hb) h0
    refine ⟨‖(1 / 2 * b) ^ ν / (1 / 2 * -b) ^ ν‖ * K, by positivity, fun t ht => ?_⟩
    have ht0 : 0 < t := one_pos.trans_le ht
    have e : besselJ ν (b * t) = (1 / 2 * b) ^ ν / (1 / 2 * -b) ^ ν * besselJ ν (-b * t) := by
      rw [besselJ_eq_mul_besselE, besselJ_eq_mul_besselE,
        show 1 / 2 * (b * (t : ℂ)) = (t : ℂ) * (1 / 2 * b) by ring,
        show 1 / 2 * (-b * (t : ℂ)) = (t : ℂ) * (1 / 2 * -b) by ring, ofReal_pos_mul_cpow ht0,
        ofReal_pos_mul_cpow ht0]
      have : besselE ν (-b * t) = besselE ν (b * t) := by
        simp only [besselE]; congr 1; funext k; congr 2; ring
      rw [this]
      generalize (1 / 2 * -b) ^ ν = Q at hq
      field_simp
    rw [e, norm_mul, mul_assoc]
    have := hK t ht
    rw [neg_im, abs_neg] at this
    gcongr

/-- `‖t^{μ−1}J_ν(bt)‖ ≤ K(t^{σ−1} + t^{m−1})e^{|ℑb|t}`, `σ = ℜ(μ + ν)`, `m > 0`. -/
theorem exists_norm_laplace_integrand_le {μ ν : ℂ} (h : 0 < (μ + ν).re) {b : ℂ} (hb : b ≠ 0) :
    ∃ K m : ℝ, 0 ≤ K ∧ 0 < m ∧ ∀ t : ℝ, 0 < t → ‖(t : ℂ) ^ (μ - 1) * besselJ ν (b * t)‖ ≤
      K * ((t ^ ((μ + ν).re - 1) + t ^ (m - 1)) * Real.exp (|b.im| * t)) := by
  obtain ⟨A, hA0, hA⟩ := exists_besselJ_mul_ofReal_bound hb (ρ := ‖ν‖) (norm_nonneg _)
  obtain ⟨K, hK0, hK⟩ := exists_norm_besselJ_mul_le_exp ν hb
  refine ⟨A + K, max (μ + ν).re μ.re, by positivity, lt_max_of_lt_left h, fun t ht => ?_⟩
  have hexp : 1 ≤ Real.exp (|b.im| * t) := Real.one_le_exp (by positivity)
  set m := max (μ + ν).re μ.re
  have p1 : 0 < t ^ ((μ + ν).re - 1) := Real.rpow_pos_of_pos ht _
  have p2 : 0 < t ^ (m - 1) := Real.rpow_pos_of_pos ht _
  rw [norm_mul, norm_cpow_ofReal_pos ht, sub_re, one_re]
  rcases le_total t 1 with h1 | h1
  · calc _ ≤ t ^ (μ.re - 1) * (A * t ^ ν.re) := by gcongr; exact hA ν le_rfl t ht h1
      _ = A * t ^ ((μ + ν).re - 1) * 1 := by
          rw [show (μ + ν).re - 1 = (μ.re - 1) + ν.re by rw [add_re]; ring, Real.rpow_add ht]; ring
      _ ≤ (A + K) * (t ^ ((μ + ν).re - 1) + t ^ (m - 1)) * Real.exp (|b.im| * t) := by
          gcongr <;> linarith
      _ = _ := by ring
  · have h2 : t ^ (μ.re - 1) ≤ t ^ (m - 1) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by linarith [le_max_right (μ + ν).re μ.re])
    calc _ ≤ t ^ (m - 1) * (K * Real.exp (|b.im| * t)) := by gcongr; exact hK t h1
      _ = K * t ^ (m - 1) * Real.exp (|b.im| * t) := by ring
      _ ≤ (A + K) * (t ^ ((μ + ν).re - 1) + t ^ (m - 1)) * Real.exp (|b.im| * t) := by
          gcongr <;> linarith
      _ = _ := by ring

theorem integrableOn_laplace_dom {s m c : ℝ} (hs : 0 < s) (hm : 0 < m) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => (t ^ (s - 1) + t ^ (m - 1)) * Real.exp (-c * t)) (Ioi 0) := by
  have key : ∀ s : ℝ, 0 < s → IntegrableOn (fun t : ℝ => t ^ (s - 1) * Real.exp (-c * t)) (Ioi 0) :=
    fun s hs => by
      have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := s - 1) (by linarith) one_pos hc
      simpa only [Real.rpow_one] using this
  refine ((key s hs).add (key m hm)).congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply]; ring

/-- The integrand of 10.22.49. -/
noncomputable def laplaceJ (μ ν b a : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (μ - 1) * cexp (-(a * t)) * besselJ ν (b * t)

theorem continuousOn_laplaceJ (μ ν : ℂ) {b : ℂ} (hb : b ≠ 0) (a : ℂ) :
    ContinuousOn (laplaceJ μ ν b a) (Ioi 0) :=
  ((show ContinuousOn (fun t : ℝ => (t : ℂ) ^ (μ - 1)) (Ioi 0) from fun _ ht =>
    (hasDerivAt_cpow_ofReal (μ - 1) ht).continuousAt.continuousWithinAt).mul
    (by fun_prop)).mul (continuousOn_besselJ_mul_ofReal ν hb)

theorem norm_laplaceJ (μ ν b a : ℂ) (t : ℝ) : ‖laplaceJ μ ν b a t‖ =
    ‖(t : ℂ) ^ (μ - 1) * besselJ ν (b * t)‖ * Real.exp (-a.re * t) := by
  rw [laplaceJ, norm_mul, norm_mul, norm_mul, norm_exp, neg_re, re_mul_ofReal, neg_mul]; ring

theorem exists_laplaceJ_dom {μ ν : ℂ} (h : 0 < (μ + ν).re) {b : ℂ} (hb : b ≠ 0) {A : ℝ}
    (hA : |b.im| < A) : ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧
      ∀ a : ℂ, A ≤ a.re → ∀ t : ℝ, 0 < t → ‖laplaceJ μ ν b a t‖ ≤ g t := by
  obtain ⟨K, m, hK0, hm, hK⟩ := exists_norm_laplace_integrand_le h hb
  refine ⟨_, (integrableOn_laplace_dom h hm (sub_pos.2 hA)).const_mul K, fun a ha t ht => ?_⟩
  rw [norm_laplaceJ]
  have p1 : 0 < t ^ ((μ + ν).re - 1) := Real.rpow_pos_of_pos ht _
  have p2 : 0 < t ^ (m - 1) := Real.rpow_pos_of_pos ht _
  calc _ ≤ K * ((t ^ ((μ + ν).re - 1) + t ^ (m - 1)) * Real.exp (|b.im| * t)) *
        Real.exp (-A * t) := by
        have h1 := hK t ht
        have h2 : Real.exp (-a.re * t) ≤ Real.exp (-A * t) := Real.exp_le_exp.2 (by nlinarith)
        gcongr
    _ = K * ((t ^ ((μ + ν).re - 1) + t ^ (m - 1)) * (Real.exp (|b.im| * t) *
        Real.exp (-A * t))) := by ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

theorem integrableOn_laplaceJ {μ ν : ℂ} (h : 0 < (μ + ν).re) {a b : ℂ} (hb : b ≠ 0)
    (ha : |b.im| < a.re) : IntegrableOn (laplaceJ μ ν b a) (Ioi 0) := by
  obtain ⟨g, hg, hgb⟩ := exists_laplaceJ_dom h hb ha
  exact Integrable.mono' hg ((continuousOn_laplaceJ μ ν hb a).aestronglyMeasurable
    measurableSet_Ioi) (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => hgb a le_rfl t ht)

theorem isOpen_laplace_halfPlane (β : ℝ) : IsOpen {a : ℂ | β < a.re} :=
  isOpen_lt continuous_const continuous_re

theorem differentiableOn_integral_laplaceJ {μ ν : ℂ} (h : 0 < (μ + ν).re) {b : ℂ} (hb : b ≠ 0) :
    DifferentiableOn ℂ (fun a => ∫ t in Ioi (0 : ℝ), laplaceJ μ ν b a t) {a | |b.im| < a.re} := by
  refine differentiableOn_integral_of_holo (F := fun a (t : ℝ) => laplaceJ μ ν b a t)
    (F' := fun a (t : ℝ) => -(t : ℂ) * laplaceJ μ ν b a t)
    (fun a _ => (continuousOn_laplaceJ μ ν hb a).aestronglyMeasurable measurableSet_Ioi)
    (fun a _ => ((by fun_prop : Continuous fun t : ℝ => -(t : ℂ)).continuousOn.mul
      (continuousOn_laplaceJ μ ν hb a)).aestronglyMeasurable measurableSet_Ioi) ?_
  intro a₀ ha₀
  have ha₀' : |b.im| < a₀.re := ha₀
  set r := (a₀.re - |b.im|) / 4 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hre : ∀ a ∈ Metric.closedBall a₀ (2 * r), |b.im| + 2 * r ≤ a.re := fun a ha => by
    have h1 := (abs_le.1 (abs_re_le_norm (a - a₀))).1
    rw [mem_closedBall_iff_norm] at ha
    rw [sub_re] at h1
    linarith
  obtain ⟨g, hg, hgb⟩ := exists_laplaceJ_dom h hb (A := |b.im| + 2 * r) (by linarith)
  refine ⟨r, hr0, fun a ha => ?_, g, hg, ?_, ?_⟩
  · have := hre a (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith)) ha)
    change |b.im| < a.re; linarith
  · filter_upwards with t a _
    have h1 : HasDerivAt (fun a : ℂ => cexp (-(a * t))) (cexp (-(a * t)) * -(t : ℂ)) a := by
      have : HasDerivAt (fun a : ℂ => -(a * (t : ℂ))) (-(t : ℂ)) a := by
        have h2 : HasDerivAt (fun a : ℂ => a * (t : ℂ)) (t : ℂ) a := by
          simpa using (hasDerivAt_id a).mul_const (t : ℂ)
        exact h2.neg
      exact this.cexp
    refine ((h1.const_mul ((t : ℂ) ^ (μ - 1))).mul_const (besselJ ν (b * t))).congr_deriv ?_
    rw [laplaceJ]; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht a ha
    exact hgb a (hre a ha) t ht

/-! ### The termwise integral -/

theorem summable_norm_besselC_mul_Gamma_two (ν : ℂ) {σ : ℝ} (hσ : 0 < σ) {R : ℝ} (hR : 0 ≤ R)
    (hR1 : R ≤ 1 / 64) :
    Summable fun k : ℕ => ‖besselC ν k‖ * Real.Gamma (σ + 2 * k) * R ^ k := by
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [eventually_ge_atTop ⌈σ + 1 + 2 * ‖ν‖⌉₊] with k hk
  have hk' : σ + 1 + 2 * ‖ν‖ ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have hν0 := norm_nonneg ν
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hΓ : 0 < Real.Gamma (σ + 2 * k) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ' : Real.Gamma (σ + 2 * (k + 1 : ℕ)) =
      (σ + 2 * k + 1) * ((σ + 2 * k) * Real.Gamma (σ + 2 * k)) := by
    rw [← Real.Gamma_add_one (by linarith), ← Real.Gamma_add_one (by linarith)]
    congr 1; push_cast; ring
  have hrec : ((k : ℝ) + 1) * ‖ν + (k + 1 : ℕ)‖ * ‖besselC ν (k + 1)‖ = ‖besselC ν k‖ := by
    have := congrArg norm (besselC_rec ν k)
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_natCast] at this
    push_cast at this ⊢; exact this
  have hn : (k : ℝ) + 1 - ‖ν‖ ≤ ‖ν + (k + 1 : ℕ)‖ := by
    have := norm_sub_norm_le (((k + 1 : ℕ) : ℂ)) (-ν)
    rw [Complex.norm_natCast, norm_neg, sub_neg_eq_add, add_comm (((k + 1 : ℕ) : ℂ))] at this
    push_cast at this ⊢; exact this
  have hc := norm_nonneg (besselC ν (k + 1))
  rw [Real.norm_of_nonneg (by rw [hΓ']; positivity), Real.norm_of_nonneg (by positivity), hΓ',
    ← hrec, pow_succ]
  have key : (σ + 2 * k + 1) * (σ + 2 * k) * R ≤ 1 / 2 * (((k : ℝ) + 1) * ‖ν + (k + 1 : ℕ)‖) := by
    have h1 : (σ + 2 * k + 1) * (σ + 2 * k) ≤ (3 * k) * (3 * k) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have h2 : (k : ℝ) * (k / 2) ≤ ((k : ℝ) + 1) * ‖ν + (k + 1 : ℕ)‖ :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have h3 : (σ + 2 * k + 1) * (σ + 2 * k) * R ≤ (3 * k) * (3 * k) * (1 / 64) :=
      mul_le_mul h1 hR1 hR (by positivity)
    nlinarith
  have h4 : 0 ≤ ‖besselC ν (k + 1)‖ * Real.Gamma (σ + 2 * k) * R ^ k := by positivity
  calc _ = (‖besselC ν (k + 1)‖ * Real.Gamma (σ + 2 * k) * R ^ k) *
        ((σ + 2 * k + 1) * (σ + 2 * k) * R) := by ring
    _ ≤ (‖besselC ν (k + 1)‖ * Real.Gamma (σ + 2 * k) * R ^ k) *
          (1 / 2 * (((k : ℝ) + 1) * ‖ν + (k + 1 : ℕ)‖)) := mul_le_mul_of_nonneg_left key h4
    _ = _ := by ring

theorem riseProd_two_mul (w : ℂ) (k : ℕ) :
    riseProd w (2 * k) = 4 ^ k * (riseProd (w / 2) k * riseProd ((w + 1) / 2) k) := by
  induction k with
  | zero => simp [riseProd]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, riseProd_succ, riseProd_succ, ih, riseProd_succ,
      riseProd_succ, pow_succ]
    push_cast; ring

/-- 10.22.49 for `ℜa` large. -/
theorem integral_laplaceJ_of_large {μ ν : ℂ} (h : 0 < (μ + ν).re) {a b : ℂ} (hb : b ≠ 0)
    (ha : 4 * ‖b‖ < a.re) :
    ∫ t in Ioi (0 : ℝ), laplaceJ μ ν b a t = (1 / 2 * b) ^ ν * a ^ (-(μ + ν)) * Gamma (μ + ν) *
      hypRegSeries ((μ + ν) / 2) ((μ + ν + 1) / 2) (ν + 1) (-(b ^ 2 / a ^ 2)) := by
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 hb
  have ha0 : 0 < a.re := by linarith
  have hane : a ≠ 0 := by intro e; rw [e, zero_re] at ha0; exact lt_irrefl _ ha0
  set w := μ + ν with hw
  set F : ℕ → ℝ → ℂ := fun k t => (1 / 2 * b) ^ ν * (besselC ν k * (1 / 4 * b ^ 2) ^ k) *
    ((t : ℂ) ^ ((w + 2 * k) - 1) * cexp (-(a * t))) with hF
  have hre : ∀ k : ℕ, (w + 2 * k).re = w.re + 2 * k := fun k => by simp
  have hre0 : ∀ k : ℕ, 0 < (w + 2 * k).re := fun k => by
    rw [hre]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have hnF : ∀ k, ∀ t ∈ Ioi (0 : ℝ), ‖F k t‖ = ‖(1 / 2 * b) ^ ν‖ * (‖besselC ν k‖ *
      ‖1 / 4 * b ^ 2‖ ^ k) * (t ^ ((w.re + 2 * k) - 1) * Real.exp (-(a.re * t))) := fun k t ht => by
    simp only [hF]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_cpow_ofReal_pos ht, norm_exp,
      neg_re, re_mul_ofReal, sub_re, one_re, hre]
  have hint : ∀ k, IntegrableOn (F k) (Ioi 0) := fun k => by
    have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := w.re + 2 * k - 1)
      (by have := hre0 k; rw [hre] at this; linarith) one_pos ha0
    refine Integrable.mono' (h1.const_mul (‖(1 / 2 * b) ^ ν‖ * (‖besselC ν k‖ *
      ‖1 / 4 * b ^ 2‖ ^ k))) (ContinuousOn.aestronglyMeasurable (fun t ht =>
        (continuousAt_const.mul ((hasDerivAt_cpow_ofReal _ ht).continuousAt.mul
          (by fun_prop : ContinuousAt (fun t : ℝ => cexp (-(a * t))) t))).continuousWithinAt)
            measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [hnF k t ht, Real.rpow_one, neg_mul]
  have hsum : Summable fun k => ∫ t in Ioi (0 : ℝ), ‖F k t‖ := by
    have hR : ‖1 / 4 * b ^ 2‖ / a.re ^ 2 ≤ 1 / 64 := by
      rw [norm_mul, norm_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
      rw [this]; nlinarith
    refine ((summable_norm_besselC_mul_Gamma_two ν h (by positivity) hR).mul_left
      (‖(1 / 2 * b) ^ ν‖ * (1 / a.re) ^ w.re)).congr fun k => ?_
    rw [setIntegral_congr_fun measurableSet_Ioi (hnF k), integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi (by have := hre0 k; rwa [hre] at this) ha0,
      Real.rpow_add (by positivity), div_pow, show (2 : ℝ) * k = ((2 * k : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_natCast, pow_mul (1 / a.re),
      show ((1 / a.re) ^ 2) ^ k = ((a.re ^ 2) ^ k)⁻¹ by rw [one_div, inv_pow, inv_pow]]
    ring
  have hH := hasSum_integral_of_summable_integral_norm hint hsum
  have hlhs : ∫ t in Ioi (0 : ℝ), ∑' k, F k t = ∫ t in Ioi (0 : ℝ), laplaceJ μ ν b a t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt ht)
    have e : ∀ k : ℕ, F k t = (1 / 2 * b) ^ ν * (t : ℂ) ^ (w - 1) * cexp (-(a * t)) *
        (besselC ν k * (1 / 4 * (b * t) ^ 2) ^ k) := fun k => by
      simp only [hF]
      rw [show w + 2 * (k : ℂ) - 1 = (w - 1) + ((2 * k : ℕ) : ℂ) by push_cast; ring,
        cpow_add _ _ ht0, cpow_natCast, pow_mul, show 1 / 4 * (b * (t : ℂ)) ^ 2 =
          1 / 4 * b ^ 2 * (t : ℂ) ^ 2 by ring, mul_pow (1 / 4 * b ^ 2)]
      ring
    simp only [e]
    rw [tsum_mul_left, laplaceJ, besselJ_eq_mul_besselE, besselE,
      show 1 / 2 * (b * (t : ℂ)) = (t : ℂ) * (1 / 2 * b) by ring, ofReal_pos_mul_cpow ht,
      show w - 1 = (μ - 1) + ν by rw [hw]; ring, cpow_add _ _ ht0]
    ring
  rw [← hlhs, ← hH.tsum_eq, hypRegSeries, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  simp only [hF]
  rw [integral_const_mul, integral_cpow_mul_cexp_neg (hre0 k) ha0,
    show w + 2 * (k : ℂ) = w + ((2 * k : ℕ) : ℂ) by push_cast; rfl, Gamma_add_nat_eq_riseProd h,
    riseProd_two_mul, hypRegCoeff, besselC, neg_add, cpow_add _ _ hane, cpow_neg a ((2 * k : ℕ) : ℂ),
    cpow_natCast, neg_pow (b ^ 2 / a ^ 2), div_pow, mul_pow, pow_mul a,
    show ν + 1 + (k : ℂ) = ν + k + 1 by ring]
  have h4 : (1 / 4 : ℂ) ^ k * 4 ^ k = 1 := by rw [← mul_pow]; norm_num
  have e' : ∀ x y w : ℂ, x / (y * w) = x * (y⁻¹ * w⁻¹) := fun x y w => by
    rw [div_eq_mul_inv, mul_inv]
  rw [e', e']
  linear_combination ((1 / 2 * b) ^ ν * ((-1) ^ k * ((k ! : ℂ)⁻¹ * (Gamma (ν + k + 1))⁻¹) *
    (b ^ 2) ^ k) * (Gamma w * (riseProd (w / 2) k * riseProd ((w + 1) / 2) k)) *
      (a ^ (-w) * ((a ^ 2) ^ k)⁻¹)) * h4

/-! ### The half-plane `ℜ(a ± ib) > 0` -/

theorem laplace_halfPlane_iff {a b : ℂ} :
    (0 < (a + I * b).re ∧ 0 < (a - I * b).re) ↔ |b.im| < a.re := by
  have e1 : (a + I * b).re = a.re - b.im := by simp; ring
  have e2 : (a - I * b).re = a.re + b.im := by simp
  rw [e1, e2, abs_lt]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- A product of two numbers with positive real part is off the cut `(−∞, 0]`. -/
theorem mul_mem_slitPlane_of_re_pos {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    x * y ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  rw [mul_re] at h1
  rw [mul_im] at h2
  have h3 : x.re * (x.re * y.re - x.im * y.im) = y.re * (x.re ^ 2 + x.im ^ 2) := by
    linear_combination (-x.im) * h2
  have h4 : 0 < y.re * (x.re ^ 2 + x.im ^ 2) := by positivity
  nlinarith

theorem laplace_sq_add_sq_mem {a b : ℂ} (h : |b.im| < a.re) : a ^ 2 + b ^ 2 ∈ slitPlane := by
  obtain ⟨h1, h2⟩ := laplace_halfPlane_iff.2 h
  have := mul_mem_slitPlane_of_re_pos h1 h2
  rwa [show (a + I * b) * (a - I * b) = a ^ 2 + b ^ 2 by linear_combination (-b ^ 2) * I_sq] at this

theorem laplace_ne_zero {a b : ℂ} (h : |b.im| < a.re) : a ≠ 0 := by
  intro e; rw [e, zero_re] at h; exact absurd h (not_lt.2 (abs_nonneg _))

theorem laplace_inv_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) : z⁻¹ ∈ slitPlane := by
  have h0 : 0 < normSq z := normSq_pos.2 (slitPlane_ne_zero hz)
  rw [mem_slitPlane_iff] at hz ⊢
  rw [inv_re, inv_im]
  rcases hz with h | h
  · left; positivity
  · right; exact div_ne_zero (neg_ne_zero.2 h) h0.ne'

/-- `1 + b²/a² ∉ (−∞, 0]`. -/
theorem laplace_ratio_mem {a b : ℂ} (h : |b.im| < a.re) : 1 + b ^ 2 / a ^ 2 ∈ slitPlane := by
  have ha := laplace_ne_zero h
  by_contra hc
  rw [mem_slitPlane_iff] at hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  set s := -(1 + b ^ 2 / a ^ 2).re with hs
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  have e : 1 + b ^ 2 / a ^ 2 = ((-s : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [ofReal_re, hs, neg_neg]
    · rw [ofReal_im, h2]
  have hr : ((√(1 + s) : ℝ) : ℂ) ^ 2 = 1 + s := by
    rw [← ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; rfl
  have hbsq : b ^ 2 = (I * ((√(1 + s) : ℝ) : ℂ) * a) ^ 2 := by
    rw [mul_pow, mul_pow, I_sq, hr]
    have h3 : b ^ 2 / a ^ 2 = -(1 + s) := by push_cast at e; linear_combination e
    rw [div_eq_iff (pow_ne_zero 2 ha)] at h3
    rw [h3]; ring
  have hsq1 : 1 ≤ √(1 + s) := by rw [Real.one_le_sqrt]; linarith
  have him : |b.im| = √(1 + s) * a.re := by
    have ha0 : 0 ≤ a.re := (abs_nonneg _).trans h.le
    have e1 : (I * ((√(1 + s) : ℝ) : ℂ) * a).im = √(1 + s) * a.re := by
      rw [mul_assoc, I_mul_im, re_ofReal_mul]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hbsq with h3 | h3
    · rw [h3, e1, abs_of_nonneg (by positivity)]
    · rw [h3, neg_im, e1, abs_neg, abs_of_nonneg (by positivity)]
  have ha0 : 0 ≤ a.re := (abs_nonneg _).trans h.le
  nlinarith

theorem laplace_arg1_mem {a b : ℂ} (h : |b.im| < a.re) : -(b ^ 2 / a ^ 2) ∈ cutOne := by
  change 1 - -(b ^ 2 / a ^ 2) ∈ slitPlane
  rw [sub_neg_eq_add]; exact laplace_ratio_mem h

theorem laplace_arg2_mem {a b : ℂ} (h : |b.im| < a.re) : b ^ 2 / (a ^ 2 + b ^ 2) ∈ cutOne := by
  change 1 - b ^ 2 / (a ^ 2 + b ^ 2) ∈ slitPlane
  have h1 := laplace_inv_mem_slitPlane (laplace_ratio_mem h)
  have ha := laplace_ne_zero h
  have h2 := slitPlane_ne_zero (laplace_sq_add_sq_mem h)
  have h3 := slitPlane_ne_zero (laplace_ratio_mem h)
  have e : (1 + b ^ 2 / a ^ 2)⁻¹ = 1 - b ^ 2 / (a ^ 2 + b ^ 2) := by
    rw [inv_eq_one_div, div_eq_iff h3]; field_simp; ring
  rwa [e] at h1

theorem isPreconnected_laplace_halfPlane (β : ℝ) : IsPreconnected {a : ℂ | β < a.re} :=
  (convex_halfSpace_re_gt β).isPreconnected

/-! ### DLMF 10.22.49 -/

/-- **DLMF 10.22.49**: for `ℜ(μ + ν) > 0`, `ℜ(a ± ib) > 0`, `b ≠ 0`,
`∫₀^∞ t^{μ−1}e^{−at}J_ν(bt)dt
  = (½b)^νa^{−μ−ν}Γ(μ + ν)𝐅(½(μ + ν), ½(μ + ν + 1); ν + 1; −b²/a²)`. -/
theorem dlmf_10_22_49 {μ ν a b : ℂ} (h : 0 < (μ + ν).re) (hb : b ≠ 0) (h1 : 0 < (a + I * b).re)
    (h2 : 0 < (a - I * b).re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (μ - 1) * cexp (-(a * t)) * besselJ ν (b * t) =
      (1 / 2 * b) ^ ν / a ^ (μ + ν) * Gamma (μ + ν) *
        hyp2F1Reg ((μ + ν) / 2) ((μ + ν + 1) / 2) (ν + 1) (-(b ^ 2 / a ^ 2)) := by
  have ha : a ∈ {a : ℂ | |b.im| < a.re} := laplace_halfPlane_iff.1 ⟨h1, h2⟩
  have hU := isOpen_laplace_halfPlane |b.im|
  set RHS : ℂ → ℂ := fun a => (1 / 2 * b) ^ ν * a ^ (-(μ + ν)) * Gamma (μ + ν) *
    hyp2F1Reg ((μ + ν) / 2) ((μ + ν + 1) / 2) (ν + 1) (-(b ^ 2 / a ^ 2)) with hRHS
  have hd : DifferentiableOn ℂ RHS {a : ℂ | |b.im| < a.re} := by
    refine DifferentiableOn.mul (DifferentiableOn.mul_const (DifferentiableOn.const_mul
      (fun a ha => ?_) _) _) ((differentiableOn_hyp2F1Reg _ _ _).comp (fun a ha => ?_)
        fun a ha => laplace_arg1_mem ha)
    · have : a ∈ slitPlane := by
        rw [mem_slitPlane_iff]; left; exact (abs_nonneg _).trans_lt ha
      exact (differentiableAt_id.cpow_const this).differentiableWithinAt
    · have := laplace_ne_zero ha
      have hd : DifferentiableAt ℂ (fun a : ℂ => b ^ 2 / a ^ 2) a :=
        (differentiableAt_const (b ^ 2)).div (differentiableAt_pow 2) (pow_ne_zero 2 this)
      exact hd.neg.differentiableWithinAt
  set a₀ : ℂ := ((4 * ‖b‖ + 1 : ℝ) : ℂ) with ha₀
  have him : |b.im| ≤ ‖b‖ := abs_im_le_norm b
  have hb0 := norm_nonneg b
  have ha₀m : a₀ ∈ {a : ℂ | |b.im| < a.re} := by
    change |b.im| < a₀.re; rw [ha₀, ofReal_re]; linarith
  have heq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    ((differentiableOn_integral_laplaceJ h hb).analyticOnNhd hU) (hd.analyticOnNhd hU)
    (isPreconnected_laplace_halfPlane _) ha₀m (by
      filter_upwards [(isOpen_laplace_halfPlane (4 * ‖b‖)).mem_nhds
        (show 4 * ‖b‖ < a₀.re by rw [ha₀, ofReal_re]; linarith)] with a ha
      have ha' : 4 * ‖b‖ < a.re := ha
      have hna : 4 * ‖b‖ < ‖a‖ := ha'.trans_le (re_le_norm a)
      have hz : ‖-(b ^ 2 / a ^ 2)‖ < 1 := by
        have hna0 : 0 < ‖a‖ := by linarith
        rw [norm_neg, norm_div, norm_pow, norm_pow, div_lt_one (by positivity)]
        exact pow_lt_pow_left₀ (by linarith) hb0 two_ne_zero
      simp only [hRHS]
      rw [integral_laplaceJ_of_large h hb ha', hyp2F1Reg_eq_series _ _ _ hz]) ha
  simp only [hRHS, laplaceJ] at heq
  rw [heq, cpow_neg]; ring

/-- 10.22.49 after Pfaff's transformation. -/
theorem integral_laplaceJ_pfaff {μ ν a b : ℂ} (h : 0 < (μ + ν).re) (hb : b ≠ 0)
    (ha : |b.im| < a.re) :
    ∫ t in Ioi (0 : ℝ), laplaceJ μ ν b a t =
      (1 / 2 * b) ^ ν * Gamma (μ + ν) * (a ^ 2 + b ^ 2) ^ (-((μ + ν) / 2)) *
        hyp2F1Reg ((μ + ν) / 2) ((1 - μ + ν) / 2) (ν + 1) (b ^ 2 / (a ^ 2 + b ^ 2)) := by
  have hU := isOpen_laplace_halfPlane |b.im|
  set RHS : ℂ → ℂ := fun a => (1 / 2 * b) ^ ν * Gamma (μ + ν) *
    (a ^ 2 + b ^ 2) ^ (-((μ + ν) / 2)) *
      hyp2F1Reg ((μ + ν) / 2) ((1 - μ + ν) / 2) (ν + 1) (b ^ 2 / (a ^ 2 + b ^ 2)) with hRHS
  have hq : ∀ a : ℂ, DifferentiableAt ℂ (fun a : ℂ => a ^ 2 + b ^ 2) a := fun a => by fun_prop
  have hd : DifferentiableOn ℂ RHS {a : ℂ | |b.im| < a.re} := by
    refine DifferentiableOn.mul (DifferentiableOn.const_mul
      (fun a ha => ?_) _) ((differentiableOn_hyp2F1Reg _ _ _).comp (fun a ha => ?_)
        fun a ha => laplace_arg2_mem ha)
    · exact ((hq a).cpow_const (laplace_sq_add_sq_mem ha)).differentiableWithinAt
    · exact ((differentiableAt_const _).div (hq a)
        (slitPlane_ne_zero (laplace_sq_add_sq_mem ha))).differentiableWithinAt
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := pfaff_near_zero ((μ + ν) / 2) ((μ + ν + 1) / 2) (ν + 1)
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 hb
  set A : ℝ := 4 * ‖b‖ + ‖b‖ / ρ + 1 with hA
  have hA0 : 0 < A := by positivity
  have hq0 : 0 < ‖b‖ / ρ := by positivity
  have him : |b.im| ≤ ‖b‖ := abs_im_le_norm b
  have hAm : (A : ℂ) ∈ {a : ℂ | |b.im| < a.re} := by
    change |b.im| < (A : ℂ).re; rw [ofReal_re]; linarith
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    ((differentiableOn_integral_laplaceJ h hb).analyticOnNhd hU) (hd.analyticOnNhd hU)
    (isPreconnected_laplace_halfPlane _) hAm ?_ ha
  have e1 : ∀ᶠ a : ℂ in 𝓝 (A : ℂ), 4 * ‖b‖ + ‖b‖ / ρ < a.re :=
    (isOpen_laplace_halfPlane _).mem_nhds (show _ < (A : ℂ).re by rw [ofReal_re]; linarith)
  have e2 : ∀ᶠ a : ℂ in 𝓝 (A : ℂ), 0 < (a ^ 2).re :=
    ((by fun_prop : Continuous fun a : ℂ => (a ^ 2).re).continuousAt).eventually_const_lt
      (by beta_reduce; rw [← ofReal_pow, ofReal_re]; positivity)
  filter_upwards [e1, e2] with a ha1 ha2
  have ha' : 4 * ‖b‖ < a.re := by linarith
  have hab : |b.im| < a.re := by linarith
  have hane := laplace_ne_zero hab
  have hna : ‖b‖ / ρ < ‖a‖ := lt_of_lt_of_le (by linarith) (re_le_norm a)
  have hz : ‖-(b ^ 2 / a ^ 2)‖ < ρ := by
    rw [norm_neg, norm_div, norm_pow, norm_pow]
    have h3 : ‖b‖ / ‖a‖ < ρ := by
      rw [div_lt_iff₀ hρ0] at hna
      rw [div_lt_iff₀ (norm_pos_iff.2 hane)]; linarith
    have h4 : 0 ≤ ‖b‖ / ‖a‖ := by positivity
    rw [← div_pow]; nlinarith
  have hz' := hρ _ hz
  have hs0 := slitPlane_ne_zero (laplace_sq_add_sq_mem hab)
  have harg : -(b ^ 2 / a ^ 2) / (-(b ^ 2 / a ^ 2) - 1) = b ^ 2 / (a ^ 2 + b ^ 2) := by
    have h3 : -(b ^ 2 / a ^ 2) - 1 ≠ 0 := by
      intro e; apply hs0
      have : b ^ 2 / a ^ 2 = -1 := by linear_combination -e
      rw [div_eq_iff (pow_ne_zero 2 hane)] at this
      linear_combination this
    rw [div_eq_div_iff h3 hs0]; field_simp; ring
  have hq1 : ‖b ^ 2 / (a ^ 2 + b ^ 2)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 hs0), norm_pow]
    have h3 : 4 * ‖b‖ < ‖a‖ := ha'.trans_le (re_le_norm a)
    have h4 := norm_sub_norm_le (a ^ 2) (-(b ^ 2))
    rw [sub_neg_eq_add, norm_neg, norm_pow, norm_pow] at h4
    nlinarith
  have hre1 : 0 < (1 - -(b ^ 2 / a ^ 2)).re := by
    have := (abs_le.1 (abs_re_le_norm (-(b ^ 2 / a ^ 2)))).2
    rw [sub_re, one_re]; linarith
  have hpow : (a ^ 2 + b ^ 2) ^ (-((μ + ν) / 2)) =
      a ^ (-(μ + ν)) * (1 - -(b ^ 2 / a ^ 2)) ^ (-((μ + ν) / 2)) := by
    have a1 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl ha2))
    have a2 := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hre1))
    rw [show a ^ 2 + b ^ 2 = a ^ 2 * (1 - -(b ^ 2 / a ^ 2)) by field_simp; ring,
      mul_cpow ⟨by linarith, by linarith⟩, sq_cpow (by linarith)]
    congr 2; ring
  simp only [hRHS]
  rw [integral_laplaceJ_of_large h hb ha', hz', harg, hyp2F1Reg_eq_series _ _ _ hq1, hpow,
    show ν + 1 - (μ + ν + 1) / 2 = (1 - μ + ν) / 2 by ring]
  ring

/-! ### DLMF 10.22.50 -/

/-- **DLMF 10.22.50**: for `ℜμ > |ℜν|`, `ℜ(a ± ib) > 0`, `b ≠ 0` and `ν ∉ ℤ` (where the right side
is defined),
`∫₀^∞ t^{μ−1}e^{−at}Y_ν(bt)dt
  = cot(νπ)(½b)^νΓ(μ + ν)(a² + b²)^{−½(μ+ν)}𝐅(½(μ + ν), ½(1 − μ + ν); ν + 1; b²/(a² + b²))
  − csc(νπ)(½b)^{−ν}Γ(μ − ν)(a² + b²)^{−½(μ−ν)}𝐅(½(μ − ν), ½(1 − μ − ν); 1 − ν; b²/(a² + b²))`. -/
theorem dlmf_10_22_50 {μ ν a b : ℂ} (hν : ∀ n : ℤ, ν ≠ n) (h : |ν.re| < μ.re) (hb : b ≠ 0)
    (h1 : 0 < (a + I * b).re) (h2 : 0 < (a - I * b).re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (μ - 1) * cexp (-(a * t)) * besselY ν (b * t) =
      Complex.cos (ν * π) / Complex.sin (ν * π) * ((1 / 2 * b) ^ ν * Gamma (μ + ν) /
          (a ^ 2 + b ^ 2) ^ (1 / 2 * (μ + ν))) *
          hyp2F1Reg ((μ + ν) / 2) ((1 - μ + ν) / 2) (ν + 1) (b ^ 2 / (a ^ 2 + b ^ 2)) -
        1 / Complex.sin (ν * π) * ((1 / 2 * b) ^ (-ν) * Gamma (μ - ν) /
          (a ^ 2 + b ^ 2) ^ (1 / 2 * (μ - ν))) *
          hyp2F1Reg ((μ - ν) / 2) ((1 - μ - ν) / 2) (1 - ν) (b ^ 2 / (a ^ 2 + b ^ 2)) := by
  have ha := laplace_halfPlane_iff.1 ⟨h1, h2⟩
  rw [abs_lt] at h
  have c1 : 0 < (μ + ν).re := by rw [add_re]; linarith
  have c2 : 0 < (μ + -ν).re := by rw [add_re, neg_re]; linarith
  have e : ∀ t : ℝ, (t : ℂ) ^ (μ - 1) * cexp (-(a * t)) * besselY ν (b * t) =
      Complex.cos (ν * π) / Complex.sin (ν * π) * laplaceJ μ ν b a t +
        (-1 / Complex.sin (ν * π)) * laplaceJ μ (-ν) b a t := fun t => by
    rw [besselY_eq_of_not_int hν, laplaceJ, laplaceJ]; ring
  simp only [e]
  rw [integral_add ((integrableOn_laplaceJ c1 hb ha).const_mul _)
    ((integrableOn_laplaceJ c2 hb ha).const_mul _), integral_const_mul, integral_const_mul,
    integral_laplaceJ_pfaff c1 hb ha, integral_laplaceJ_pfaff c2 hb ha, cpow_neg (a ^ 2 + b ^ 2),
    cpow_neg (a ^ 2 + b ^ 2),
    show (μ + ν) / 2 = 1 / 2 * (μ + ν) by ring, show (μ + -ν) / 2 = 1 / 2 * (μ - ν) by ring,
    show (μ - ν) / 2 = 1 / 2 * (μ - ν) by ring, show (1 - μ + -ν) / 2 = (1 - μ - ν) / 2 by ring,
    show -ν + 1 = 1 - ν by ring, show μ + -ν = μ - ν by ring]
  ring

end Azurite.DLMF
