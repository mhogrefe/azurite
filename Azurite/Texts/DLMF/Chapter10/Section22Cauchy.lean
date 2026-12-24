/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Exp
public import Azurite.Texts.DLMF.Chapter9.Section9Complex

@[expose] public section

/-!
# DLMF §10.22(iv): 10.22.69 and 10.22.70

`w ↦ J_μ(be^w)H^{(1)}_ν(ae^w)e^{2w}/(e^{2w} − z²)` on the logarithmic surface, integrated around
`[−X, X] × [0, π]`: the residue at `w = ln z` is `½J_μ(bz)H^{(1)}_ν(az)`, and on `ℑw = π` the
integrand is `−e^{(μ−ν)πi}J_μH^{(2)}_ν` (`cauchy_JH`, `b ≤ a`, `|ℜν| < ℜμ + 2`). Then `μ = ν` is
**10.22.69** and `μ = ν + 2n − 3` is **10.22.70** with the extension stated after it.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real Nat ComplexConjugate

namespace Azurite.DLMF

/-! ### Bounds near `0` -/

/-- `‖J_l(z)‖ ≤ A‖z‖^{ℜl}` for `0 < ‖z‖ ≤ 1`, uniformly for `‖l‖ ≤ ρ`. -/
theorem exists_norm_besselJ_disk_le {ρ : ℝ} (hρ : 0 ≤ ρ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ l : ℂ, ‖l‖ ≤ ρ →
    ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → ‖besselJ l z‖ ≤ A * ‖z‖ ^ l.re := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_inv_Gamma_le_ball 0 ρ
  refine ⟨2 ^ ρ * Real.exp (π * ρ) * (B * Real.exp 1), by positivity, fun l hl z hz hz1 => ?_⟩
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hE := norm_besselE_le (hB l (_root_.mem_closedBall_zero_iff.2 hl)) z
  have hE2 : ‖besselE l z‖ ≤ B * Real.exp 1 :=
    hE.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hB0)
  have hre : |l.re| ≤ ρ := (abs_re_le_norm l).trans hl
  have him : |l.im| ≤ ρ := (abs_im_le_norm l).trans hl
  have h1 : ‖(1 / 2 * z) ^ l‖ ≤ 2 ^ ρ * ‖z‖ ^ l.re * Real.exp (π * ρ) := by
    refine (norm_cpow_le_exp_pi _ l).trans ?_
    have e : ‖1 / 2 * z‖ = 2⁻¹ * ‖z‖ := by rw [norm_mul]; norm_num
    rw [e, Real.mul_rpow (by norm_num) hn.le, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    have h2 : (2 : ℝ) ^ (-l.re) ≤ 2 ^ ρ :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [(abs_le.1 hre).1])
    gcongr
  rw [besselJ_eq_mul_besselE, norm_mul]
  calc _ ≤ 2 ^ ρ * ‖z‖ ^ l.re * Real.exp (π * ρ) * (B * Real.exp 1) := by gcongr
    _ = _ := by ring

/-- `‖Y_ν(z)‖ ≤ C‖z‖^{−|ℜν|−δ}` for `0 < ‖z‖ ≤ 1`, for every `ν` and `0 < δ < 1`. -/
theorem exists_norm_besselY_disk_le (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → ‖besselY ν z‖ ≤ C * ‖z‖ ^ (-(|ν.re| + δ)) := by
  by_cases hν : ∃ n : ℤ, ν = n
  · obtain ⟨n, rfl⟩ := hν
    obtain ⟨K, hK0, hK⟩ := exists_norm_besselY_le_of_circle n hδ hδ1
    obtain ⟨A, hA0, hA⟩ := exists_norm_besselJ_disk_le (ρ := |(n : ℝ)| + 1) (by positivity)
    refine ⟨K * A, by positivity, fun z hz hz1 => ?_⟩
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
    rw [mul_assoc]
    refine hK z hz _ (fun l hl hlr => (hA l hl z hz hz1).trans ?_) n (by simpa using hδ.le)
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hn hz1 ?_) hA0
    rw [intCast_re]; linarith [(abs_le.1 hlr).1]
  · push Not at hν
    obtain ⟨A, hA0, hA⟩ := exists_norm_besselJ_disk_le (ρ := ‖ν‖) (norm_nonneg _)
    refine ⟨(A * ‖cos (ν * π)‖ + A) / ‖sin (ν * π)‖, by positivity, fun z hz hz1 => ?_⟩
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
    have h1 := hA ν le_rfl z hz hz1
    have h2 := hA (-ν) (by rw [norm_neg]) z hz hz1
    have p1 : ‖z‖ ^ ν.re ≤ ‖z‖ ^ (-(|ν.re| + δ)) := Real.rpow_le_rpow_of_exponent_ge hn hz1
      (by linarith [neg_abs_le ν.re])
    have p2 : ‖z‖ ^ (-ν).re ≤ ‖z‖ ^ (-(|ν.re| + δ)) := Real.rpow_le_rpow_of_exponent_ge hn hz1
      (by rw [neg_re]; linarith [le_abs_self ν.re])
    rw [dlmf_10_2_3 hν, norm_div, div_mul_eq_mul_div]
    gcongr
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    calc _ ≤ A * ‖z‖ ^ (-(|ν.re| + δ)) * ‖cos (ν * π)‖ + A * ‖z‖ ^ (-(|ν.re| + δ)) := by
          gcongr
          · exact h1.trans (by gcongr)
          · exact h2.trans (by gcongr)
      _ = _ := by ring

theorem exists_norm_hankel_disk_le (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → ‖hankelH1 ν z‖ ≤ C * ‖z‖ ^ (-(|ν.re| + δ)) ∧
      ‖hankelH2 ν z‖ ≤ C * ‖z‖ ^ (-(|ν.re| + δ)) := by
  obtain ⟨A, hA0, hA⟩ := exists_norm_besselJ_disk_le (ρ := ‖ν‖) (norm_nonneg _)
  obtain ⟨C, hC0, hC⟩ := exists_norm_besselY_disk_le ν hδ hδ1
  refine ⟨A + C, by positivity, fun z hz hz1 => ?_⟩
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 := hA ν le_rfl z hz hz1
  have p1 : ‖z‖ ^ ν.re ≤ ‖z‖ ^ (-(|ν.re| + δ)) := Real.rpow_le_rpow_of_exponent_ge hn hz1
    (by linarith [neg_abs_le ν.re])
  have h2 := hC z hz hz1
  have h3 : ‖besselJ ν z‖ + ‖besselY ν z‖ ≤ (A + C) * ‖z‖ ^ (-(|ν.re| + δ)) := by
    rw [add_mul]; exact add_le_add (h1.trans (by gcongr)) h2
  constructor
  · rw [dlmf_10_4_3_H1]
    refine (norm_add_le _ _).trans ?_
    rwa [norm_mul, norm_I, one_mul]
  · rw [dlmf_10_4_3_H2]
    refine (norm_sub_le _ _).trans ?_
    rwa [norm_mul, norm_I, one_mul]

/-! ### Bounds at infinity on `0 ≤ ph z ≤ π` -/

theorem exists_norm_hankelH1L_top (ν : ℂ) : ∃ C R : ℝ, 0 ≤ C ∧ ∀ w : ℂ, 0 ≤ w.im → w.im ≤ π →
    R ≤ w.re → ‖hankelH1L ν w‖ ≤ C * Real.exp (-(w.re / 2)) * Real.exp (-(cexp w).im) := by
  obtain ⟨C, R, h⟩ := dlmf_10_17_5 ν (δ := π / 2) (by positivity) le_rfl 0
  have hπ := Real.pi_pos
  refine ⟨√(2 / π) * Real.exp (π / 2 * |ν.im|) * |C|, R, by positivity, fun w h0 h1 hR => ?_⟩
  obtain ⟨ρ, hρ1, hρ2⟩ := h w (by linarith) (by linarith) hR
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero, zero_mul, neg_zero,
    Real.exp_zero, mul_one] at hρ1 hρ2
  have b1 : ‖cexp (-(w / 2))‖ = Real.exp (-(w.re / 2)) := by
    rw [norm_exp]; congr 1
    rw [show -(w / 2) = ((-(1 / 2) : ℝ) : ℂ) * w by push_cast; ring, re_ofReal_mul]; ring
  have b2 : ‖cexp (I * hankelOmega ν (cexp w))‖ ≤
      Real.exp (-(cexp w).im) * Real.exp (π / 2 * |ν.im|) := by
    rw [norm_exp, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : (I * hankelOmega ν (cexp w)).re = -(cexp w).im + ν.im * π / 2 := by
      simp only [hankelOmega]
      generalize cexp w = u
      simp [mul_re]; ring
    rw [this]
    nlinarith [le_abs_self ν.im]
  rw [hρ2, norm_mul, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by positivity), b1]
  calc _ ≤ √(2 / π) * Real.exp (-(w.re / 2)) *
        (Real.exp (-(cexp w).im) * Real.exp (π / 2 * |ν.im|)) * |C| := by
        gcongr; exact hρ1.trans (le_abs_self C)
    _ = _ := by ring

theorem besselJL_strip {ν w : ℂ} (h1 : -π < w.im) (h2 : w.im ≤ π) :
    besselJL ν w = besselJ ν (cexp w) := by
  rw [← besselJL_log ν (Complex.exp_ne_zero w), log_exp h1 h2]

theorem exists_norm_besselJL_top (μ : ℂ) : ∃ C R : ℝ, 0 ≤ C ∧ ∀ w : ℂ, 0 ≤ w.im → w.im ≤ π →
    R ≤ w.re → ‖besselJL μ w‖ ≤ C * Real.exp ((cexp w).im) := by
  obtain ⟨K, R, hK0, hR1, hK⟩ := exists_norm_besselJ_le_exp_im μ
  have hπ := Real.pi_pos
  have hR0 : 0 < R := one_pos.trans_le hR1
  set E := ‖cexp (μ * π * I)‖
  refine ⟨K + E * K, Real.log R, by positivity, fun w h0 h1 hR => ?_⟩
  have hn : R ≤ ‖cexp w‖ := by rw [norm_exp]; exact (Real.log_le_iff_le_exp hR0).1 hR
  have him : 0 ≤ (cexp w).im := by
    rw [exp_im]; exact mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi h0 h1)
  have hEp := Real.exp_pos (cexp w).im
  rcases le_total w.im (π / 2) with h | h
  · have hre : 0 ≤ (cexp w).re := by
      rw [exp_re]; exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨by linarith, h⟩)
    have h2 := hK (cexp w) hre hn
    rw [abs_of_nonneg him] at h2
    rw [besselJL_strip (by linarith) h1]
    nlinarith [mul_nonneg (mul_nonneg (norm_nonneg (cexp (μ * π * I))) hK0) hEp.le]
  · set v := w - π * I with hv
    have hvi : v.im = w.im - π := by simp [hv]
    have hcv : cexp v = -cexp w := by
      rw [hv, Complex.exp_sub, exp_pi_mul_I]; ring
    have hw : besselJL μ w = cexp (μ * π * I) * besselJ μ (-cexp w) := by
      have h3 := dlmf_10_11_1 μ v 1
      push_cast at h3
      rw [one_mul, one_mul, show v + π * I = w by rw [hv]; ring,
        besselJL_strip (w := v) (by rw [hvi]; linarith) (by rw [hvi]; linarith), hcv] at h3
      exact h3
    have hre : 0 ≤ (-cexp w).re := by
      rw [neg_re, exp_re]
      have : Real.cos w.im ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith)
      nlinarith [Real.exp_pos w.re]
    have h2 := hK (-cexp w) hre (by rwa [norm_neg])
    rw [neg_im, abs_neg, abs_of_nonneg him] at h2
    rw [hw, norm_mul]
    calc _ ≤ E * (K * Real.exp (cexp w).im) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hK0 hEp.le]

/-! ### The contour integral -/

/-- `J_μ(be^w)H^{(1)}_ν(ae^w)e^{2w}/(e^{2w} − z²)`. -/
noncomputable def cauchyF (a b : ℝ) (μ ν z w : ℂ) : ℂ :=
  besselJL μ (w + Real.log b) * hankelH1L ν (w + Real.log a) * cexp (2 * w) /
    (cexp (2 * w) - z ^ 2)

/-- The real integrand. -/
noncomputable def cauchyJ (a b : ℝ) (μ ν z : ℂ) (t : ℝ) : ℂ :=
  besselJ μ (b * t) * (hankelH1 ν (a * t) + cexp ((μ - ν) * π * I) * hankelH2 ν (a * t)) *
    (t / ((t : ℂ) ^ 2 - z ^ 2))

/-- The zeros of `e^{2w} − z²` with `0 ≤ ℑw ≤ π`, for `ℑz > 0`: only `ln z`. -/
theorem exp_two_mul_eq_iff {z w : ℂ} (hz : 0 < z.im) (h0 : -((π - z.arg) / 2) < w.im)
    (h1 : w.im < π + z.arg / 2) : cexp (2 * w) - z ^ 2 = 0 ↔ w = log z := by
  have hz0 : z ≠ 0 := by intro e; rw [e, zero_im] at hz; exact lt_irrefl _ hz
  have ha := arg_mem_of_im_pos hz
  constructor
  · intro h
    have h2 : (cexp w - z) * (cexp w + z) = 0 := by
      rw [← h, two_mul, Complex.exp_add]; ring
    rcases mul_eq_zero.1 h2 with h3 | h3
    · have h4 : cexp w = cexp (log z) := by rw [Complex.exp_log hz0]; linear_combination h3
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4
      have h5 : w.im = z.arg + n * (2 * π) := by
        rw [hn, add_im, log_im]; simp
      have h6 : n = 0 := by
        have a1 : (n : ℝ) < 1 := by
          by_contra hc; push Not at hc
          nlinarith [Real.pi_pos, ha.1, ha.2]
        have a2 : (-1 : ℝ) < n := by
          by_contra hc; push Not at hc
          nlinarith [Real.pi_pos, ha.1, ha.2]
        have a3 : n < 1 := by exact_mod_cast a1
        have a4 : -1 < n := by exact_mod_cast a2
        omega
      rw [hn, h6]; simp
    · exfalso
      have h4 : cexp w = cexp (log z + π * I) := by
        rw [Complex.exp_add, Complex.exp_log hz0, exp_pi_mul_I]; linear_combination h3
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4
      have h5 : w.im = z.arg + π + n * (2 * π) := by
        rw [hn, add_im, add_im, log_im]; simp
      have a1 : (n : ℝ) < 0 := by
        by_contra hc; push Not at hc
        nlinarith [Real.pi_pos, ha.1, ha.2]
      have a2 : (-1 : ℝ) < n := by
        by_contra hc; push Not at hc
        nlinarith [Real.pi_pos, ha.1, ha.2]
      have a3 : n < 0 := by exact_mod_cast a1
      have a4 : -1 < n := by exact_mod_cast a2
      omega
  · intro h
    rw [h, two_mul, Complex.exp_add, Complex.exp_log hz0]; ring

theorem rect_cauchyF {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (μ ν : ℂ) {z : ℂ} (hz : 0 < z.im) {X : ℝ}
    (hX : |Real.log ‖z‖| < X) :
    rectBoundary (cauchyF a b μ ν z) ⟨-X, 0⟩ ⟨X, π⟩ =
      π * I * (besselJ μ (b * z) * hankelH1 ν (a * z)) := by
  have hz0 : z ≠ 0 := by intro e; rw [e, zero_im] at hz; exact lt_irrefl _ hz
  have harg := arg_mem_of_im_pos hz
  have hX' := abs_lt.1 hX
  have hπ := Real.pi_pos
  set θ := z.arg with hθ
  set U : Set ℂ := {w | -((π - θ) / 2) < w.im ∧ w.im < π + θ / 2}
  have hUo : IsOpen U := (isOpen_lt continuous_const continuous_im).inter
    (isOpen_lt continuous_im continuous_const)
  set N : ℂ → ℂ := fun w => besselJL μ (w + Real.log b) * hankelH1L ν (w + Real.log a) *
    cexp (2 * w)
  have hN : Differentiable ℂ N := by
    refine (((differentiable_besselJL μ).comp (by fun_prop)).mul
      ((differentiable_hankelH1L ν).comp (by fun_prop))).mul (by fun_prop)
  set ρ := min (θ / 2) ((π - θ) / 2)
  have hR0 : 0 < ρ := lt_min (by linarith [harg.1]) (by linarith [harg.2])
  have hR1 : ρ ≤ θ / 2 := min_le_left _ _
  have hR2 : ρ ≤ (π - θ) / 2 := min_le_right _ _
  have hball : Metric.ball (log z) ρ ⊆ U := fun w hw => by
    have h1 := (abs_im_le_norm (w - log z)).trans_lt (by rw [← dist_eq_norm]; exact Metric.mem_ball.1 hw)
    rw [abs_lt, sub_im, log_im] at h1
    exact ⟨by linarith [h1.1, harg.1], by linarith [h1.2, harg.2]⟩
  have hD0 : ∀ w ∈ U, w ≠ log z → cexp (2 * w) - z ^ 2 ≠ 0 := fun w hw hne h =>
    hne ((exp_two_mul_eq_iff hz hw.1 hw.2).1 h)
  rw [rectBoundary_eq_sum_residues (f := cauchyF a b μ ν z) (p := ⟨-X, 0⟩) (q := ⟨X, π⟩)
    (by simp; linarith [abs_nonneg (Real.log ‖z‖)]) (by simpa using hπ)
    (U := U) hUo (fun w hw => ⟨by have := hw.2.1; simp at this; linarith,
      by have := hw.2.2; simp at this; linarith⟩) (S := {log z})
    (fun s hs => by
      rw [Finset.mem_singleton] at hs; subst hs
      rw [log_re, log_im]
      exact ⟨by linarith [hX'.1], hX'.2, harg.1, harg.2⟩)
    (fun w hw => (DifferentiableAt.div (hN w) (by fun_prop : DifferentiableAt ℂ
      (fun w => cexp (2 * w) - z ^ 2) w) (hD0 w hw.1 (by simpa using hw.2)) :
        DifferentiableAt ℂ (cauchyF a b μ ν z) w).differentiableWithinAt)
    (fun _ => ρ) (fun s hs => by
      rw [Finset.mem_singleton] at hs; subst hs
      exact ⟨hR0, hball, fun t ht hne => by rw [Finset.mem_singleton] at ht; exact absurd ht hne⟩),
    Finset.sum_singleton]
  -- the residue, by the slope of `e^{2w}`
  set q : ℂ → ℂ := dslope (fun w => cexp (2 * w)) (log z)
  have hexp : cexp (2 * log z) = z ^ 2 := by
    rw [two_mul, Complex.exp_add, Complex.exp_log hz0]; ring
  have hqd : DifferentiableOn ℂ q (Metric.ball (log z) ρ) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR0))).2
      (by fun_prop : Differentiable ℂ fun w : ℂ => cexp (2 * w)).differentiableOn
  have hq0 : q (log z) = 2 * z ^ 2 := by
    simp only [q]
    rw [dslope_same]
    have : HasDerivAt (fun w : ℂ => cexp (2 * w)) (cexp (2 * log z) * 2) (log z) := by
      simpa using ((hasDerivAt_id (log z)).const_mul 2).cexp
    rw [this.deriv, hexp]; ring
  have hqs : ∀ w, w ≠ log z → cexp (2 * w) - z ^ 2 = (w - log z) * q w := fun w hw => by
    simp only [q]
    rw [dslope_of_ne _ hw, slope_def_field, hexp]
    have := sub_ne_zero.2 hw
    field_simp
  have hqne : ∀ w ∈ Metric.ball (log z) ρ, q w ≠ 0 := fun w hw => by
    by_cases h : w = log z
    · rw [h, hq0]; exact mul_ne_zero two_ne_zero (pow_ne_zero _ hz0)
    · intro h0
      refine hD0 w (hball hw) h ?_
      rw [hqs w h, h0, mul_zero]
  have hres : residue (cauchyF a b μ ν z) (log z) ρ = N (log z) / q (log z) := by
    refine residue_eq_of_eq_div_add (A := fun w => N w / q w) (g := fun _ => 0) hR0
      (hN.differentiableOn.div hqd hqne) (differentiableOn_const 0) fun w hw => ?_
    have hne : w ≠ log z := sub_ne_zero.1 (norm_pos_iff.1 hw.1)
    show N w / (cexp (2 * w) - z ^ 2) = _
    rw [hqs w hne, add_zero, div_div, mul_comm (q w)]
  have hlb : ∀ {c : ℝ}, 0 < c → log z + (Real.log c : ℂ) = log (c * z) := fun {c} hc => by
    rw [log_ofReal_mul hc hz0]; ring
  have hN0 : N (log z) = besselJ μ (b * z) * hankelH1 ν (a * z) * z ^ 2 := by
    simp only [N]
    rw [hexp, hlb hb, hlb ha, besselJL_log μ (mul_ne_zero (ofReal_ne_zero.2 hb.ne') hz0),
      hankelH1L_log ν (mul_ne_zero (ofReal_ne_zero.2 ha.ne') hz0)]
  rw [hres, hN0, hq0]
  field_simp

theorem cauchyF_real {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (μ ν z : ℂ) (x : ℝ) :
    cauchyF a b μ ν z x - cauchyF a b μ ν z (x + π * I) =
      Real.exp x * cauchyJ a b μ ν z (Real.exp x) := by
  have hE : ∀ {c : ℝ}, 0 < c → (x : ℂ) + Real.log c = ((Real.log (c * Real.exp x) : ℝ) : ℂ) :=
    fun {c} hc => by
      rw [Real.log_mul hc.ne' (Real.exp_pos x).ne', Real.log_exp]; push_cast; ring
  have hp : ∀ {c : ℝ}, 0 < c → 0 < c * Real.exp x := fun hc => mul_pos hc (Real.exp_pos x)
  have h2 : cexp (2 * (x + π * I)) = cexp (2 * x) := by
    rw [mul_add, Complex.exp_add, show 2 * ((π : ℂ) * I) = 2 * π * I by ring, exp_two_pi_mul_I,
      mul_one]
  have h3 : cexp (2 * (x : ℂ)) = ((Real.exp x : ℝ) : ℂ) ^ 2 := by
    rw [ofReal_exp, two_mul, Complex.exp_add]; ring
  have hH1 : hankelH1L ν (x + Real.log a) = hankelH1 ν (a * (Real.exp x : ℝ)) := by
    rw [hE ha, ← hankelH1L_log ν (by exact_mod_cast (hp ha).ne'), ← ofReal_mul, ofReal_log (hp ha).le]
  have hH2 : hankelH2L ν (x + Real.log a) = hankelH2 ν (a * (Real.exp x : ℝ)) := by
    rw [hE ha, ← hankelH2L_log ν (by exact_mod_cast (hp ha).ne'), ← ofReal_mul, ofReal_log (hp ha).le]
  have hJ : besselJL μ (x + Real.log b) = besselJ μ (b * (Real.exp x : ℝ)) := by
    rw [hE hb, besselJL_log_ofReal μ (hp hb), ofReal_mul]
  have hJ' : besselJL μ (x + π * I + Real.log b) = cexp (μ * π * I) * besselJL μ (x + Real.log b) := by
    have := dlmf_10_11_1 μ (x + Real.log b) 1
    push_cast at this
    rw [one_mul, one_mul] at this
    rw [← this]; congr 1; ring
  have hH' : hankelH1L ν (x + π * I + Real.log a) =
      -(cexp (-(ν * π * I)) * hankelH2L ν (x + Real.log a)) := by
    rw [← (dlmf_10_11_5 ν (x + Real.log a)).1]; congr 1; ring
  have hexp : cexp ((μ - ν) * π * I) = cexp (μ * π * I) * cexp (-(ν * π * I)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [cauchyF, cauchyF, cauchyJ, hJ', hH', hJ, hH1, hH2, h2, h3, hexp]
  simp only [div_eq_mul_inv]; ring

theorem exists_norm_cauchyJ_kernel {z : ℂ} (hz : 0 < z.im) : ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ,
    κ * (1 + t ^ 2) ≤ ‖(t : ℂ) ^ 2 - z ^ 2‖ := by
  obtain ⟨κ, K, hκ, -, h⟩ := lorentz_two_sided (c₀ := -I * z) (by simpa using hz)
  refine ⟨κ, hκ, fun t => ?_⟩
  have h1 := (h (-I * z) (Metric.mem_closedBall_self (by
    have : 0 < (-I * z).re := by simpa using hz
    positivity)) t).1
  rwa [mul_pow, neg_sq, I_sq, neg_one_mul, ← sub_eq_add_neg] at h1

theorem integrableOn_cauchyJ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {μ ν z : ℂ}
    (h : |ν.re| < μ.re + 2) (hz : 0 < z.im) : IntegrableOn (cauchyJ a b μ ν z) (Ioi 0) := by
  obtain ⟨κ, hκ, hκb⟩ := exists_norm_cauchyJ_kernel hz
  set E := ‖cexp ((μ - ν) * π * I)‖
  have hden : ∀ t : ℝ, (t : ℂ) ^ 2 - z ^ 2 ≠ 0 := fun t => by
    have : 0 < κ * (1 + t ^ 2) := by positivity
    exact norm_pos_iff.1 (this.trans_le (hκb t))
  have cJ := continuousOn_besselJ_scaled μ hb
  have cJ' := continuousOn_besselJ_scaled ν ha
  have cY := continuousOn_besselY_scaled ν ha
  have hc : ContinuousOn (cauchyJ a b μ ν z) (Ioi 0) := by
    unfold cauchyJ hankelH1 hankelH2
    refine (cJ.mul ((cJ'.add (continuousOn_const.mul cY)).add
      (continuousOn_const.mul (cJ'.sub (continuousOn_const.mul cY))))).mul ?_
    exact (by fun_prop : Continuous fun t : ℝ => (t : ℂ)).continuousOn.div (by fun_prop)
      fun t _ => hden t
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · -- near 0: bounded by a power on `(0, 1/(1+a+b)]`, continuous on the rest
    set δ := min (1 / 2) ((μ.re + 2 - |ν.re|) / 2) with hδ
    have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hδ2 : δ ≤ (μ.re + 2 - |ν.re|) / 2 := min_le_right _ _
    set r := min 1 (min (1 / a) (1 / b)) with hr
    have hr0 : 0 < r := by positivity
    have hr1 : r ≤ 1 := min_le_left _ _
    have hra : r ≤ 1 / a := (min_le_right _ _).trans (min_le_left _ _)
    have hrb : r ≤ 1 / b := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨A, hA0, hA⟩ := exists_norm_besselJ_disk_le (ρ := ‖μ‖) (norm_nonneg _)
    obtain ⟨C, hC0, hC⟩ := exists_norm_hankel_disk_le ν hδ0 hδ1
    rw [← Ioc_union_Ioc_eq_Ioc hr0.le hr1]
    refine IntegrableOn.union ?_ ((hc.mono fun t (ht : t ∈ Icc r 1) => hr0.trans_le ht.1).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self)
    refine Integrable.mono' (((intervalIntegrable_iff_integrableOn_Ioc_of_le hr0.le).1
      (intervalIntegral.intervalIntegrable_rpow'
        (by linarith : -1 < μ.re + (-(|ν.re| + δ)) + 1))).const_mul
      (A * b ^ μ.re * (C * a ^ (-(|ν.re| + δ)) * (1 + E)) * κ⁻¹))
      ((hc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 := ht.1
    have hn : ∀ {c : ℝ}, 0 < c → ‖(c : ℂ) * t‖ = c * t := fun {c} hc => by
      rw [← ofReal_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    have hle : ∀ {c : ℝ}, 0 < c → r ≤ 1 / c → ‖(c : ℂ) * t‖ ≤ 1 := fun {c} hc hrc => by
      rw [hn hc]
      have := ht.2.trans hrc
      rw [le_div_iff₀ hc] at this; linarith
    have hne : ∀ {c : ℝ}, 0 < c → (c : ℂ) * t ≠ 0 := fun hc =>
      mul_ne_zero (ofReal_ne_zero.2 hc.ne') (ofReal_ne_zero.2 ht0.ne')
    have h1 := hA μ le_rfl _ (hne hb) (hle hb hrb)
    obtain ⟨h2, h3⟩ := hC _ (hne ha) (hle ha hra)
    rw [hn hb, Real.mul_rpow hb.le ht0.le] at h1
    rw [hn ha, Real.mul_rpow ha.le ht0.le] at h2 h3
    have h4 : ‖(t : ℂ) / ((t : ℂ) ^ 2 - z ^ 2)‖ ≤ κ⁻¹ * t := by
      rw [norm_div, norm_real, Real.norm_of_nonneg ht0.le, div_le_iff₀ (norm_pos_iff.2 (hden t))]
      have := hκb t
      have h5 : κ ≤ ‖(t : ℂ) ^ 2 - z ^ 2‖ := by nlinarith [sq_nonneg t]
      calc t = κ⁻¹ * t * κ := by field_simp
        _ ≤ _ := by gcongr
    rw [cauchyJ, norm_mul, norm_mul, Real.rpow_add ht0, Real.rpow_add ht0, Real.rpow_one]
    calc _ ≤ (A * (b ^ μ.re * t ^ μ.re)) * (C * (a ^ (-(|ν.re| + δ)) * t ^ (-(|ν.re| + δ))) +
          E * (C * (a ^ (-(|ν.re| + δ)) * t ^ (-(|ν.re| + δ))))) * (κ⁻¹ * t) := by
          gcongr
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]; gcongr
      _ = _ := by ring
  · obtain ⟨A, hA0, hA⟩ := exists_norm_besselJ_uniform hb ‖μ‖
    obtain ⟨B, hB0, hB⟩ := exists_norm_besselJ_uniform ha ‖ν‖
    obtain ⟨C, hC0, hC⟩ := exists_norm_besselY_scaled_le ν ha
    refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
      one_pos).const_mul (A * ((B + C) * (1 + E)) * κ⁻¹))
      ((hc.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : 0 < t := one_pos.trans ht1
    set y := t ^ (-(1 / 2) : ℝ) with hy
    have hy0 : 0 < y := Real.rpow_pos_of_pos ht0 _
    have hyy : y * y = t⁻¹ := by
      rw [hy, ← Real.rpow_add ht0, ← Real.rpow_neg_one]; norm_num
    have h1 := hA μ le_rfl t ht1.le
    have h2 := hB ν le_rfl t ht1.le
    have h3 := hC t ht1.le
    have hH1 : ‖hankelH1 ν (a * t)‖ ≤ (B + C) * y := by
      rw [dlmf_10_4_3_H1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_I, one_mul, add_mul]; exact add_le_add h2 h3
    have hH2 : ‖hankelH2 ν (a * t)‖ ≤ (B + C) * y := by
      rw [dlmf_10_4_3_H2]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_I, one_mul, add_mul]; exact add_le_add h2 h3
    have h4 : ‖(t : ℂ) / ((t : ℂ) ^ 2 - z ^ 2)‖ ≤ κ⁻¹ * t⁻¹ := by
      rw [norm_div, norm_real, Real.norm_of_nonneg ht0.le, div_le_iff₀ (norm_pos_iff.2 (hden t))]
      have := hκb t
      have h5 : κ * t ^ 2 ≤ ‖(t : ℂ) ^ 2 - z ^ 2‖ := by nlinarith
      calc t = κ⁻¹ * t⁻¹ * (κ * t ^ 2) := by field_simp
        _ ≤ _ := by gcongr
    have e2 : t ^ (-2 : ℝ) = t⁻¹ * t⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]; norm_num
    rw [cauchyJ, norm_mul, norm_mul, e2]
    calc _ ≤ (A * y) * ((B + C) * y + E * ((B + C) * y)) * (κ⁻¹ * t⁻¹) := by
          gcongr
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]; gcongr
      _ = A * ((B + C) * (1 + E)) * κ⁻¹ * ((y * y) * t⁻¹) := by ring
      _ = _ := by rw [hyy]

/-- The vertical sides vanish. -/
theorem tendsto_cauchyF_sides {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) {μ ν z : ℂ}
    (h : |ν.re| < μ.re + 2) (hz : 0 < z.im) :
    Tendsto (fun X : ℝ => ∫ y in (0 : ℝ)..π, cauchyF a b μ ν z (X + y * I)) atTop (𝓝 0) ∧
    Tendsto (fun X : ℝ => ∫ y in (0 : ℝ)..π, cauchyF a b μ ν z ((-X : ℝ) + y * I)) atTop (𝓝 0) := by
  have ha : 0 < a := hb.trans_le hab
  have hz0 : z ≠ 0 := by intro e; rw [e, zero_im] at hz; exact lt_irrefl _ hz
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hn2 : ∀ X y : ℝ, ‖cexp (2 * (X + y * I))‖ = Real.exp X ^ 2 := fun X y => by
    rw [norm_exp, show (2 * ((X : ℂ) + y * I)).re = X + X by simp; ring, Real.exp_add]; ring
  have key : ∀ (G : ℝ → ℝ) (Z : ℝ → ℝ), Tendsto G atTop (𝓝 0) →
      (∀ᶠ X in atTop, ∀ y ∈ Icc (0 : ℝ) π, ‖cauchyF a b μ ν z (Z X + y * I)‖ ≤ G X) →
      Tendsto (fun X : ℝ => ∫ y in (0 : ℝ)..π, cauchyF a b μ ν z (Z X + y * I)) atTop (𝓝 0) := by
    intro G Z hG hb'
    refine squeeze_zero_norm' (a := fun X => G X * |π - 0|) ?_ (by simpa using hG.mul_const |π - 0|)
    filter_upwards [hb'] with X hX
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => hX y ?_
    rw [uIoc_of_le Real.pi_pos.le] at hy
    exact ⟨hy.1.le, hy.2⟩
  constructor
  · obtain ⟨C, R, hC0, hC⟩ := exists_norm_hankelH1L_top ν
    obtain ⟨A, R', hA0, hA⟩ := exists_norm_besselJL_top μ
    refine key (fun X => 2 * (A * (C * Real.exp (-(Real.log a / 2)))) * Real.exp (-(X / 2)))
      (fun X => X) ?_ ?_
    · have : Tendsto (fun X : ℝ => Real.exp (-(X / 2))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const two_pos)
      simpa using this.const_mul (2 * (A * (C * Real.exp (-(Real.log a / 2)))))
    · filter_upwards [eventually_ge_atTop (R - Real.log a), eventually_ge_atTop (R' - Real.log b),
        (Real.tendsto_exp_atTop.eventually_ge_atTop (2 * ‖z‖)), eventually_ge_atTop 0]
        with X h1 h2 h3 _ y hy
      have him : ∀ c : ℝ, ((X : ℂ) + y * I + Real.log c).im = y := fun c => by simp
      have hre : ∀ c : ℝ, ((X : ℂ) + y * I + Real.log c).re = X + Real.log c := fun c => by simp
      have hci : ∀ {c : ℝ}, 0 < c → (cexp ((X : ℂ) + y * I + Real.log c)).im =
          c * (Real.exp X * Real.sin y) := fun {c} hc => by
        rw [exp_im, him, hre, Real.exp_add, Real.exp_log hc]; ring
      have b1 := hC (X + y * I + Real.log a) (by rw [him]; exact hy.1) (by rw [him]; exact hy.2)
        (by rw [hre]; linarith)
      have b2 := hA (X + y * I + Real.log b) (by rw [him]; exact hy.1) (by rw [him]; exact hy.2)
        (by rw [hre]; linarith)
      rw [hci ha, hre] at b1
      rw [hci hb] at b2
      have hs : 0 ≤ Real.exp X * Real.sin y :=
        mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2)
      have b3 : Real.exp (b * (Real.exp X * Real.sin y)) *
          Real.exp (-(a * (Real.exp X * Real.sin y))) ≤ 1 := by
        rw [← Real.exp_add]
        exact Real.exp_le_one_iff.2 (by nlinarith)
      have b4 : ‖cexp (2 * (X + y * I)) / (cexp (2 * (X + y * I)) - z ^ 2)‖ ≤ 2 := by
        have h5 := norm_sub_norm_le (cexp (2 * (X + y * I))) (z ^ 2)
        rw [hn2, norm_pow] at h5
        have h6 : 4 * ‖z‖ ^ 2 ≤ Real.exp X ^ 2 := by nlinarith
        have h7 : 0 < ‖z‖ ^ 2 := by positivity
        rw [norm_div, hn2, div_le_iff₀ (by linarith)]
        linarith
      have e : Real.exp (-((X + Real.log a) / 2)) =
          Real.exp (-(Real.log a / 2)) * Real.exp (-(X / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [cauchyF, mul_div_assoc, norm_mul, norm_mul]
      rw [e] at b1
      calc _ ≤ (A * Real.exp (b * (Real.exp X * Real.sin y))) *
            (C * (Real.exp (-(Real.log a / 2)) * Real.exp (-(X / 2))) *
              Real.exp (-(a * (Real.exp X * Real.sin y)))) * 2 := by gcongr
        _ = 2 * (A * (C * Real.exp (-(Real.log a / 2)))) * Real.exp (-(X / 2)) *
            (Real.exp (b * (Real.exp X * Real.sin y)) *
              Real.exp (-(a * (Real.exp X * Real.sin y)))) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) b3
  · set δ := min (1 / 2) ((μ.re + 2 - |ν.re|) / 2) with hδ
    have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hδ2 : δ ≤ (μ.re + 2 - |ν.re|) / 2 := min_le_right _ _
    obtain ⟨A, hA0, hA⟩ := exists_norm_besselJ_disk_le (ρ := ‖μ‖) (norm_nonneg _)
    obtain ⟨C, hC0, hC⟩ := exists_norm_hankel_disk_le ν hδ0 hδ1
    set m := 2 + μ.re - (|ν.re| + δ) with hm
    have hm0 : 0 < m := by rw [hm]; linarith
    refine key (fun X => A * b ^ μ.re * (C * a ^ (-(|ν.re| + δ))) * (2 / ‖z‖ ^ 2) *
      Real.exp (-(m * X))) (fun X => -X) ?_ ?_
    · have : Tendsto (fun X : ℝ => Real.exp (-(m * X))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hm0)
      simpa using this.const_mul (A * b ^ μ.re * (C * a ^ (-(|ν.re| + δ))) * (2 / ‖z‖ ^ 2))
    · have hlim : ∀ c : ℝ, 0 < c → ∀ᶠ X : ℝ in atTop, Real.exp (-X) ≤ c := fun c hc =>
        (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hc)).mono fun _ h => le_of_lt h
      filter_upwards [hlim (1 / a) (by positivity), hlim (1 / b) (by positivity),
        hlim (‖z‖ / 2) (by positivity)] with X h1 h2 h3 y hy
      have him : ∀ c : ℝ, (((-X : ℝ) : ℂ) + y * I + Real.log c).im = y := fun c => by simp
      have hne : ∀ {c : ℝ}, ‖cexp (((-X : ℝ) : ℂ) + y * I + Real.log c)‖ = Real.exp (-X) *
          Real.exp (Real.log c) := fun {c} => by
        rw [norm_exp, ← Real.exp_add]; congr 1; simp
      have hle : ∀ {c : ℝ}, 0 < c → Real.exp (-X) ≤ 1 / c →
          ‖cexp (((-X : ℝ) : ℂ) + y * I + Real.log c)‖ ≤ 1 := fun {c} hc hX => by
        rw [hne, Real.exp_log hc]; rwa [le_div_iff₀ hc] at hX
      have hπ := Real.pi_pos
      have b1 := (hC _ (Complex.exp_ne_zero (((-X : ℝ) : ℂ) + y * I + Real.log a)) (hle ha h1)).1
      have b2 := hA μ le_rfl _ (Complex.exp_ne_zero (((-X : ℝ) : ℂ) + y * I + Real.log b)) (hle hb h2)
      rw [hne, Real.exp_log ha, Real.mul_rpow (Real.exp_pos _).le ha.le, ← hankelH1L_strip
        (by rw [him]; linarith [hy.1]) (by rw [him]; exact hy.2)] at b1
      rw [hne, Real.exp_log hb, Real.mul_rpow (Real.exp_pos _).le hb.le, ← besselJL_strip
        (by rw [him]; linarith [hy.1]) (by rw [him]; exact hy.2)] at b2
      have hE := Real.exp_pos (-X)
      have b4 : ‖cexp (2 * (((-X : ℝ) : ℂ) + y * I)) / (cexp (2 * (((-X : ℝ) : ℂ) + y * I)) - z ^ 2)‖ ≤
          2 / ‖z‖ ^ 2 * Real.exp (-X) ^ 2 := by
        have h5 := norm_sub_norm_le (z ^ 2) (cexp (2 * (((-X : ℝ) : ℂ) + y * I)))
        rw [hn2, norm_pow, norm_sub_rev] at h5
        have h7 : 0 < ‖z‖ ^ 2 := by positivity
        have h6 : 4 * Real.exp (-X) ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith
        have h8 : ‖z‖ ^ 2 / 2 ≤ ‖cexp (2 * (((-X : ℝ) : ℂ) + y * I)) - z ^ 2‖ := by linarith
        rw [norm_div, hn2, div_le_iff₀ (by linarith)]
        calc _ = 2 / ‖z‖ ^ 2 * Real.exp (-X) ^ 2 * (‖z‖ ^ 2 / 2) := by field_simp
          _ ≤ _ := by gcongr
      have e : Real.exp (-(m * X)) = Real.exp (-X) ^ μ.re * Real.exp (-X) ^ (-(|ν.re| + δ)) *
          Real.exp (-X) ^ 2 := by
        rw [← Real.rpow_natCast (Real.exp (-X)) 2, ← Real.rpow_add hE, ← Real.rpow_add hE,
          ← Real.exp_mul]
        congr 1; rw [hm]; push_cast; ring
      rw [cauchyF, mul_div_assoc, norm_mul, norm_mul]
      beta_reduce
      rw [e]
      calc _ ≤ (A * (Real.exp (-X) ^ μ.re * b ^ μ.re)) *
            (C * (Real.exp (-X) ^ (-(|ν.re| + δ)) * a ^ (-(|ν.re| + δ)))) *
              (2 / ‖z‖ ^ 2 * Real.exp (-X) ^ 2) := by gcongr
        _ = _ := by ring

theorem image_exp_univ : Real.exp '' univ = Ioi 0 := by rw [image_univ, Real.range_exp]

/-- `∫₀^∞ J_μ(bt)(H^{(1)}_ν(at) + e^{(μ−ν)πi}H^{(2)}_ν(at))·t/(t² − z²)dt = πiJ_μ(bz)H^{(1)}_ν(az)`. -/
theorem cauchy_JH {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) {μ ν z : ℂ} (h : |ν.re| < μ.re + 2)
    (hz : 0 < z.im) :
    ∫ t in Ioi (0 : ℝ), cauchyJ a b μ ν z t = π * I * (besselJ μ (b * z) * hankelH1 ν (a * z)) := by
  have ha : 0 < a := hb.trans_le hab
  have hI := integrableOn_cauchyJ ha hb h hz
  have hd : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt Real.exp (Real.exp x) univ x :=
    fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt
  have hinj : InjOn Real.exp univ := Real.exp_injective.injOn
  have e : ∀ x : ℝ, |Real.exp x| • cauchyJ a b μ ν z (Real.exp x) =
      Real.exp x * cauchyJ a b μ ν z (Real.exp x) := fun x => by
    rw [abs_of_pos (Real.exp_pos x), real_smul]
  have hI' : Integrable fun x : ℝ => (Real.exp x : ℂ) * cauchyJ a b μ ν z (Real.exp x) := by
    rw [← image_exp_univ] at hI
    have := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hd hinj _).1 hI
    simpa only [e, integrableOn_univ] using this
  have hv : ∫ t in Ioi (0 : ℝ), cauchyJ a b μ ν z t =
      ∫ x : ℝ, (Real.exp x : ℂ) * cauchyJ a b μ ν z (Real.exp x) := by
    rw [← image_exp_univ, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd hinj]
    simp only [e, Measure.restrict_univ]
  rw [hv]
  have hlim := intervalIntegral_tendsto_integral hI' tendsto_neg_atTop_atBot tendsto_id
  obtain ⟨s1, s2⟩ := tendsto_cauchyF_sides hb hab h hz
  have hR : Tendsto (fun X : ℝ => π * I * (besselJ μ (b * z) * hankelH1 ν (a * z)) -
      I * (∫ y in (0 : ℝ)..π, cauchyF a b μ ν z (X + y * I)) +
      I * ∫ y in (0 : ℝ)..π, cauchyF a b μ ν z ((-X : ℝ) + y * I)) atTop
      (𝓝 (π * I * (besselJ μ (b * z) * hankelH1 ν (a * z)))) := by
    simpa using ((s1.const_mul I).const_sub (π * I * (besselJ μ (b * z) * hankelH1 ν (a * z)))).add
      (s2.const_mul I)
  refine tendsto_nhds_unique hlim (hR.congr' ?_)
  filter_upwards [eventually_gt_atTop |Real.log ‖z‖|] with X hX
  have hr := rect_cauchyF ha hb μ ν hz hX
  have hden : ∀ w : ℂ, w.im = 0 ∨ w.im = π → cexp (2 * w) - z ^ 2 ≠ 0 := fun w hw h0 => by
    have harg := arg_mem_of_im_pos hz
    have hπ := Real.pi_pos
    have h1 := (exp_two_mul_eq_iff hz (by rcases hw with h | h <;> rw [h] <;> linarith [harg.1])
      (by rcases hw with h | h <;> rw [h] <;> linarith [harg.1])).1 h0
    rw [h1, log_im] at hw
    rcases hw with h | h <;> linarith [harg.1, harg.2]
  have hcont : ∀ v : ℂ, (v.im = 0 ∨ v.im = π) → Continuous fun x : ℝ => cauchyF a b μ ν z (x + v) :=
    fun v hv => by
      unfold cauchyF
      have c1 := (differentiable_besselJL μ).continuous
      have c2 := (differentiable_hankelH1L ν).continuous
      exact Continuous.div (by fun_prop) (by fun_prop) fun x => hden _ (by simpa using hv)
  have h1 := (hcont 0 (Or.inl rfl)).intervalIntegrable (μ := volume) (-X) X
  have h2 := (hcont (π * I) (Or.inr (by simp))).intervalIntegrable (μ := volume) (-X) X
  simp only [add_zero] at h1
  have h3 : ∫ x in (-X)..X, (Real.exp x : ℂ) * cauchyJ a b μ ν z (Real.exp x) =
      (∫ x in (-X)..X, cauchyF a b μ ν z x) - ∫ x in (-X)..X, cauchyF a b μ ν z (x + π * I) := by
    rw [← intervalIntegral.integral_sub h1 h2]
    exact intervalIntegral.integral_congr fun x _ => (cauchyF_real ha hb μ ν z x).symm
  simp only [rectBoundary, smul_eq_mul, ofReal_zero, zero_mul, add_zero] at hr
  simp only [id]
  rw [h3, ← hr]; ring

/-- **DLMF 10.22.69** (`ℜν > −1`, `ℑz > 0`), `a > b` (and `a = b`):
`∫₀^∞ J_ν(at)J_ν(bt)·t/(t² − z²)dt = ½πiJ_ν(bz)H^{(1)}_ν(az)`. -/
theorem dlmf_10_22_69 {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) {ν z : ℂ} (hν : -1 < ν.re)
    (hz : 0 < z.im) :
    ∫ t in Ioi (0 : ℝ), besselJ ν (a * t) * besselJ ν (b * t) * (t / ((t : ℂ) ^ 2 - z ^ 2)) =
      1 / 2 * π * I * besselJ ν (b * z) * hankelH1 ν (a * z) := by
  have h := cauchy_JH hb hab (μ := ν) (ν := ν) (z := z)
    (by rw [abs_lt]; constructor <;> linarith) hz
  have e : ∀ t : ℝ, cauchyJ a b ν ν z t =
      2 * (besselJ ν (a * t) * besselJ ν (b * t) * (t / ((t : ℂ) ^ 2 - z ^ 2))) := fun t => by
    rw [cauchyJ, sub_self, zero_mul, zero_mul, Complex.exp_zero, dlmf_10_4_4_J ν (a * t)]; ring
  simp only [e] at h
  rw [integral_const_mul] at h
  linear_combination (1 / 2 : ℂ) * h

/-- **DLMF 10.22.69**, `b > a`. -/
theorem dlmf_10_22_69' {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {ν z : ℂ} (hν : -1 < ν.re)
    (hz : 0 < z.im) :
    ∫ t in Ioi (0 : ℝ), besselJ ν (a * t) * besselJ ν (b * t) * (t / ((t : ℂ) ^ 2 - z ^ 2)) =
      1 / 2 * π * I * besselJ ν (a * z) * hankelH1 ν (b * z) := by
  rw [← dlmf_10_22_69 ha hab hν hz]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring

/-- The extension stated after 10.22.70: for `n = 1, 2, …`, `ℜν > −n + ½`, `a ≥ b > 0`, `ℑz > 0`,
`∫₀^∞ Y_ν(at)J_{ν+2n−3}(bt)·t/(t² − z²)dt = ½πJ_{ν+2n−3}(bz)H^{(1)}_ν(az)`. -/
theorem dlmf_10_22_70_ext {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) {ν z : ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hν : -(n : ℝ) + 1 / 2 < ν.re) (hz : 0 < z.im) :
    ∫ t in Ioi (0 : ℝ), besselY ν (a * t) * besselJ (ν + 2 * n - 3) (b * t) *
        (t / ((t : ℂ) ^ 2 - z ^ 2)) =
      1 / 2 * π * besselJ (ν + 2 * n - 3) (b * z) * hankelH1 ν (a * z) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := cauchy_JH hb hab (μ := ν + 2 * n - 3) (ν := ν) (z := z) (by
    have : (ν + 2 * n - 3).re = ν.re + 2 * n - 3 := by simp
    rw [this, abs_lt]; constructor <;> linarith) hz
  have hexp : cexp ((ν + 2 * n - 3 - ν) * π * I) = -1 := by
    rw [show (ν + 2 * n - 3 - ν) * π * I = ((2 * (n : ℤ) - 3 : ℤ) : ℂ) * π * I by push_cast; ring,
      cexp_int_mul_pi_I]
    exact Odd.neg_one_zpow ⟨(n : ℤ) - 2, by ring⟩
  have e : ∀ t : ℝ, cauchyJ a b (ν + 2 * n - 3) ν z t =
      2 * I * (besselY ν (a * t) * besselJ (ν + 2 * n - 3) (b * t) *
        (t / ((t : ℂ) ^ 2 - z ^ 2))) := fun t => by
    rw [cauchyJ, hexp, dlmf_10_4_3_H1, dlmf_10_4_3_H2]; ring
  simp only [e] at h
  rw [integral_const_mul] at h
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero) (h.trans ?_)
  ring

/-- **DLMF 10.22.70** (`a ≥ b > 0`, `ℜν > −3/2`, `ℑz > 0`):
`∫₀^∞ Y_ν(at)J_{ν+1}(bt)·t/(t² − z²)dt = ½πJ_{ν+1}(bz)H^{(1)}_ν(az)`. -/
theorem dlmf_10_22_70 {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) {ν z : ℂ} (hν : -(3 / 2) < ν.re)
    (hz : 0 < z.im) :
    ∫ t in Ioi (0 : ℝ), besselY ν (a * t) * besselJ (ν + 1) (b * t) *
        (t / ((t : ℂ) ^ 2 - z ^ 2)) =
      1 / 2 * π * besselJ (ν + 1) (b * z) * hankelH1 ν (a * z) := by
  have h := dlmf_10_22_70_ext hb hab (n := 2) one_le_two (by push_cast; linarith) hz (ν := ν)
  rwa [show ν + 2 * ((2 : ℕ) : ℂ) - 3 = ν + 1 by push_cast; ring] at h

end Azurite.DLMF
