/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22WS

@[expose] public section

/-!
# DLMF 10.22.58, by a quadratic transformation

`𝐅(A, A − C + 1; C; z) = (1 + z)^{−A}𝐅(½A, ½A + ½; C; 4z/(1 + z)²)` for `|z| < 1` (15.8.16):
near `0` by comparing coefficients (Chu–Vandermonde), then by holomorphy, since
`1 − 4z/(1 + z)² = ((1 − z)/(1 + z))²` avoids the cut. With `z = a²/b²` it turns 10.22.56 for
`μ = ν` into the symmetric form **10.22.58**.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Near `0` -/

theorem factorial_two_mul_add_le (k j : ℕ) :
    ((2 * k + j)! : ℝ) ≤ 4 ^ (2 * k + j) * (k ! * k ! * j !) := by
  have h1 := Nat.add_choose_mul_factorial_mul_factorial (2 * k) j
  have h2 := Nat.add_choose_mul_factorial_mul_factorial k k
  have h3 : (2 * k + j).choose j ≤ 2 ^ (2 * k + j) := Nat.choose_le_two_pow _ _
  have h4 : (k + k).choose k ≤ 2 ^ (k + k) := Nat.choose_le_two_pow _ _
  rw [← two_mul] at h2 h4
  have h5 : (2 * k + j)! ≤ 4 ^ (2 * k + j) * (k ! * k ! * j !) := by
    calc (2 * k + j)! = (2 * k + j).choose j * (2 * k)! * j ! := h1.symm
      _ = (2 * k + j).choose j * ((2 * k).choose k * k ! * k !) * j ! := by rw [h2]
      _ ≤ 2 ^ (2 * k + j) * (2 ^ (2 * k) * k ! * k !) * j ! := by gcongr
      _ ≤ 2 ^ (2 * k + j) * (2 ^ (2 * k + j) * k ! * k !) * j ! := by
          gcongr
          omega
      _ = _ := by rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]; ring
  exact_mod_cast h5

theorem quadratic_near_zero (A C : ℂ) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 16 ∧ ∀ z : ℂ, ‖z‖ < ρ →
    hypRegSeries A (A - C + 1) C z =
      (1 + z) ^ (-A) * hypRegSeries (A / 2) ((A + 1) / 2) C (4 * z / (1 + z) ^ 2) := by
  set M := max 1 ‖A‖ with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := by positivity
  -- `k!/Γ(C + k)` grows at most geometrically
  obtain ⟨D, hD⟩ : ∃ D : ℝ, ∀ k : ℕ, ‖(k ! : ℂ) / Gamma (C + k)‖ ≤ D * 2 ^ k := by
    have hs := summable_norm_hypReg 1 1 C (z := ((1 / 2 : ℝ) : ℂ))
      (by rw [norm_real]; norm_num)
    set T := ∑' k, ‖hypRegCoeff 1 1 C k * ((1 / 2 : ℝ) : ℂ) ^ k‖
    refine ⟨T, fun k => ?_⟩
    have h1 : ‖hypRegCoeff 1 1 C k * ((1 / 2 : ℝ) : ℂ) ^ k‖ ≤ T :=
      hs.le_tsum k (fun _ _ => norm_nonneg _)
    have hk : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have e : hypRegCoeff 1 1 C k = (k ! : ℂ) / Gamma (C + k) := by
      rw [hypRegCoeff, riseProd_one, mul_div_mul_left _ _ hk]
    rw [e, norm_mul, norm_pow, norm_real, show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num, one_div, inv_pow,
      ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at h1
    exact h1
  have hD0 : 0 ≤ D := by have := (norm_nonneg _).trans (hD 0); simpa using this
  refine ⟨1 / (64 * M ^ 2), by positivity, by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith, fun z hz => ?_⟩
  have hzM : 64 * M ^ 2 * ‖z‖ < 1 := by rw [lt_div_iff₀ (by positivity)] at hz; linarith
  have hz0 := norm_nonneg z
  have hMM : M ≤ M ^ 2 := by nlinarith
  have hz64 : 64 * ‖z‖ < 1 := by nlinarith [mul_nonneg (sub_nonneg.2 (hM1.trans hMM)) hz0]
  have hz1 : ‖-z‖ < 1 := by rw [norm_neg]; linarith
  have h1z : 1 + z ≠ 0 := by
    intro h; have : z = -1 := by linear_combination h
    rw [this, norm_neg, norm_neg, norm_one] at hz1; exact lt_irrefl _ hz1
  set G : ℕ × ℕ → ℂ := fun p => riseProd A (2 * p.1) / (p.1 ! * Gamma (C + p.1)) * z ^ p.1 *
    (riseProd (A + (2 * p.1 : ℕ)) p.2 / p.2 ! * (-z) ^ p.2) with hG
  have hGs : Summable G := by
    have s1 : Summable fun k : ℕ => (32 * M ^ 2 * ‖z‖) ^ k :=
      summable_geometric_of_lt_one (by positivity) (by nlinarith)
    have s2 : Summable fun k : ℕ => (4 * M * ‖z‖) ^ k :=
      summable_geometric_of_lt_one (by positivity) (by nlinarith [mul_le_mul_of_nonneg_right hMM hz0])
    refine Summable.of_norm_bounded ((s1.mul_of_nonneg s2 (fun _ => by positivity)
      (fun _ => by positivity)).mul_left D) fun p => ?_
    obtain ⟨k, j⟩ := p
    have hkf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
    have hjf : (0 : ℝ) < j ! := by exact_mod_cast Nat.factorial_pos j
    have hkc : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have e' : ∀ x y w : ℂ, x / (y * w) = x * (y⁻¹ * w⁻¹) := fun x y w => by
      rw [div_eq_mul_inv, mul_inv]
    have e : G (k, j) = riseProd A (2 * k + j) / (k ! * k ! * j !) *
        ((k ! : ℂ) / Gamma (C + k)) * (z ^ k * (-z) ^ j) := by
      simp only [hG]
      rw [riseProd_add, e', div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
      field_simp
    have h2 : ‖riseProd A (2 * k + j) / (k ! * k ! * j ! : ℂ)‖ ≤ (4 * M) ^ (2 * k + j) := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
        div_le_iff₀ (by positivity)]
      calc _ ≤ M ^ (2 * k + j) * (2 * k + j)! := norm_riseProd_le A _
        _ ≤ M ^ (2 * k + j) * (4 ^ (2 * k + j) * (k ! * k ! * j !)) := by
            gcongr; exact factorial_two_mul_add_le k j
        _ = _ := by rw [mul_pow]; ring
    rw [e, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg]
    calc _ ≤ (4 * M) ^ (2 * k + j) * (D * 2 ^ k) * (‖z‖ ^ k * ‖z‖ ^ j) := by gcongr; exact hD k
      _ = _ := by
        simp only
        rw [pow_add, pow_mul, show 32 * M ^ 2 * ‖z‖ = (4 * M) ^ 2 * 2 * ‖z‖ by ring,
          mul_pow ((4 * M) ^ 2 * 2), mul_pow ((4 * M) ^ 2) 2, mul_pow (4 * M) ‖z‖]; ring
  have hR : (1 + z) ^ (-A) * hypRegSeries (A / 2) ((A + 1) / 2) C (4 * z / (1 + z) ^ 2) =
      ∑' k, ∑' j, G (k, j) := by
    rw [hypRegSeries, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    simp only [hG]
    rw [tsum_mul_left, (hasSum_one_sub_cpow (A + (2 * k : ℕ)) hz1).tsum_eq, sub_neg_eq_add,
      show -(A + ((2 * k : ℕ) : ℂ)) = -A - ((2 * k : ℕ) : ℂ) by ring, cpow_sub _ _ h1z,
      cpow_natCast, riseProd_two_mul, hypRegCoeff, div_pow, mul_pow, ← pow_mul]
    ring
  rw [hR, tsum_tsum_eq_tsum_antidiagonal hGs, hypRegSeries]
  refine tsum_congr fun n => ?_
  have hcv := chu_vandermonde (A + n) C n
  -- `(C − A − n)_n = (−1)^n(A − C + 1)_n`
  have hrefl : riseProd (C - (A + n)) n = (-1) ^ n * riseProd (A - C + 1) n := by
    have h1 := fallProdC_neg (A - C + 1) n
    have h2 := fallProdC_eq_riseProd (C - (A + n)) n
    rw [show C - (A + (n : ℂ)) + n - 1 = -(A - C + 1) by ring, h1] at h2
    exact h2.symm
  rw [hrefl] at hcv
  have hs2 : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hcv' : riseProd (A - C + 1) n = ∑ k ∈ Finset.range (n + 1), (-1) ^ n *
      ((n.choose k : ℂ) * ((-1) ^ k * riseProd (A + n) k * riseProd (C + k) (n - k))) := by
    rw [← Finset.mul_sum, hcv, ← mul_assoc, hs2, one_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hypRegCoeff, hcv', Finset.mul_sum,
    Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkn
  have hGi := inv_Gamma_eq_riseProd (C + k) j
  rw [show C + (k : ℂ) + (j : ℂ) = C + ((k + j : ℕ) : ℂ) by push_cast; ring] at hGi
  have hch : ((k + j).choose k : ℂ) = (k + j)! / (k ! * j !) := by
    rw [Nat.cast_choose ℂ hkn, Nat.add_sub_cancel_left]
  have hn : ((k + j)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k + j)
  have hk0 : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hj0 : (j ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have e' : ∀ x y w : ℂ, x / (y * w) = x * (y⁻¹ * w⁻¹) := fun x y w => by
    rw [div_eq_mul_inv, mul_inv]
  have hAA : riseProd A (2 * k) * riseProd (A + (2 * k : ℕ)) j =
      riseProd A (k + j) * riseProd (A + (k + j : ℕ)) k := by
    rw [← riseProd_add, ← riseProd_add]; congr 1; ring
  have hsgn : (-1 : ℂ) ^ (k + j) * (-1) ^ k = (-1) ^ j := by
    rw [pow_add, mul_right_comm, ← mul_pow]; norm_num
  simp only [hG, Nat.add_sub_cancel_left]
  rw [hch, e' _ _ (Gamma _), e' _ _ (Gamma _), hGi, neg_pow z j]
  generalize (Gamma (C + ((k + j : ℕ) : ℂ)))⁻¹ = g
  calc _ = riseProd A (k + j) * riseProd (A + (k + j : ℕ)) k * ((-1 : ℂ) ^ (k + j) * (-1) ^ k) *
      riseProd (C + k) j * g * (k ! : ℂ)⁻¹ * (j ! : ℂ)⁻¹ * z ^ (k + j) := by field_simp
    _ = _ := by rw [← hAA, hsgn, pow_add]; ring

/-! ### On the unit disc -/

theorem quadratic_arg_mem {z : ℂ} (hz : ‖z‖ < 1) : 4 * z / (1 + z) ^ 2 ∈ cutOne := by
  have h1z : 1 + z ≠ 0 := by
    intro h; have : z = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hz; exact lt_irrefl _ hz
  change 1 - 4 * z / (1 + z) ^ 2 ∈ slitPlane
  have e : 1 - 4 * z / (1 + z) ^ 2 = ((1 - z) / (1 + z)) * ((1 - z) / (1 + z)) := by
    field_simp; ring
  have hre : 0 < ((1 - z) / (1 + z)).re := by
    have hn : 0 < normSq (1 + z) := normSq_pos.2 h1z
    have e2 : ((1 - z) / (1 + z)).re = (1 - ‖z‖ ^ 2) / normSq (1 + z) := by
      rw [div_re, ← add_div]
      congr 1
      rw [← normSq_eq_norm_sq, normSq_apply]; simp; ring
    rw [e2]
    have : ‖z‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg z) hz two_ne_zero
    exact div_pos (by linarith) hn
  rw [e]; exact mul_mem_slitPlane_of_re_pos hre hre

/-- **DLMF 15.8.16** (regularized): for `|z| < 1`,
`𝐅(A, A − C + 1; C; z) = (1 + z)^{−A}𝐅(½A, ½A + ½; C; 4z/(1 + z)²)`. -/
theorem quadratic_transformation (A C : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    hypRegSeries A (A - C + 1) C z =
      (1 + z) ^ (-A) * hyp2F1Reg (A / 2) ((A + 1) / 2) C (4 * z / (1 + z) ^ 2) := by
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + z ≠ 0 := fun z hz h => by
    have h2 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    have : z = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at h2; exact lt_irrefl _ h2
  have hL : DifferentiableOn ℂ (hypRegSeries A (A - C + 1) C) (Metric.ball 0 1) := fun z hz =>
    (hasDerivAt_hypRegSeries _ _ _
      (mem_ball_zero_iff.1 hz)).differentiableAt.differentiableWithinAt
  have hR : DifferentiableOn ℂ (fun z => (1 + z) ^ (-A) *
      hyp2F1Reg (A / 2) ((A + 1) / 2) C (4 * z / (1 + z) ^ 2)) (Metric.ball 0 1) := by
    refine DifferentiableOn.mul (fun z hz => ?_) ((differentiableOn_hyp2F1Reg _ _ _).comp
      (fun z hz => ?_) fun z hz => quadratic_arg_mem (mem_ball_zero_iff.1 hz))
    · have hs : 1 + z ∈ slitPlane := by
        rw [mem_slitPlane_iff]; left
        have := (abs_le.1 (abs_re_le_norm z)).1
        rw [add_re, one_re]; linarith [mem_ball_zero_iff.1 hz]
      exact ((by fun_prop : DifferentiableAt ℂ (fun z : ℂ => 1 + z) z).cpow_const
        hs).differentiableWithinAt
    · have h1 : DifferentiableAt ℂ (fun z : ℂ => 4 * z) z := by fun_prop
      have h2 : DifferentiableAt ℂ (fun z : ℂ => (1 + z) ^ 2) z := by fun_prop
      exact (h1.div h2 (pow_ne_zero 2 (hne z hz))).differentiableWithinAt
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := quadratic_near_zero A C
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hL.analyticOnNhd Metric.isOpen_ball)
    (hR.analyticOnNhd Metric.isOpen_ball) (convex_ball _ _).isPreconnected
    (Metric.mem_ball_self one_pos) ?_ (mem_ball_zero_iff.2 hz)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ0] with w hw
  have hw' : ‖w‖ < ρ := mem_ball_zero_iff.1 hw
  have hq : ‖4 * w / (1 + w) ^ 2‖ < 1 := by
    have h1 : 1 - ‖w‖ ≤ ‖1 + w‖ := by
      have := norm_sub_norm_le 1 (-w)
      rwa [norm_one, norm_neg, sub_neg_eq_add] at this
    have h0 := norm_nonneg w
    have h2 : (15 / 16 : ℝ) ≤ ‖1 + w‖ := by linarith
    have h4 : ‖(4 : ℂ)‖ = 4 := by simp
    rw [norm_div, norm_mul, norm_pow, h4, div_lt_one (by positivity)]
    nlinarith
  rw [hρ w hw', hyp2F1Reg_eq_series _ _ _ hq]

/-! ### DLMF 10.22.58 -/

theorem dlmf_10_22_58_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) {l ν : ℂ} (h0 : -1 < l.re)
    (h1 : l.re < (2 * ν + 1).re) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, besselJ ν (a * t) * besselJ ν (b * t) / (t : ℂ) ^ l)
      atTop (𝓝 (((a : ℂ) * b) ^ ν * Gamma (ν - 1 / 2 * l + 1 / 2) /
        (2 ^ l * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) ^ (ν - 1 / 2 * l + 1 / 2) *
          Gamma (1 / 2 * l + 1 / 2)) *
        hyp2F1Reg ((2 * ν + 1 - l) / 4) ((2 * ν + 3 - l) / 4) (ν + 1)
          (4 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 / ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) ^ 2))) := by
  have hb : 0 < b := ha.trans hab
  have hac : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have hbc : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  have h1' : l.re < (ν + ν + 1).re := by rwa [← two_mul]
  have h := tendsto_integral_ws ha hb hab.ne h0 h1'
  rw [wsValue_eq ha hab h0 h1'] at h
  set A := ν - 1 / 2 * l + 1 / 2 with hA
  have hs0 : 0 < a ^ 2 + b ^ 2 := by positivity
  have hsc : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 ≠ 0 := by
    have := ofReal_ne_zero.2 hs0.ne'; push_cast at this; exact this
  have hval : wsRhs a b l ν ν = ((a : ℂ) * b) ^ ν * Gamma A /
        (2 ^ l * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) ^ A * Gamma (1 / 2 * l + 1 / 2)) *
        hyp2F1Reg ((2 * ν + 1 - l) / 4) ((2 * ν + 3 - l) / 4) (ν + 1)
          (4 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 / ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) ^ 2) := by
    have hq := quadratic_transformation A (ν + 1) (ws_ratio_lt ha hab)
    have harg : 4 * ((a ^ 2 / b ^ 2 : ℝ) : ℂ) / (1 + ((a ^ 2 / b ^ 2 : ℝ) : ℂ)) ^ 2 =
        4 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 / ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) ^ 2 := by
      have : 1 + ((a ^ 2 / b ^ 2 : ℝ) : ℂ) = ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) / (b : ℂ) ^ 2 := by
        push_cast; field_simp; ring
      rw [this]; push_cast; field_simp
    have h1x : (1 + ((a ^ 2 / b ^ 2 : ℝ) : ℂ)) ^ (-A) =
        ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) ^ (-A) * (b : ℂ) ^ (2 * A) := by
      have e : 1 + ((a ^ 2 / b ^ 2 : ℝ) : ℂ) = ((a ^ 2 + b ^ 2 : ℝ) : ℂ) * ((b⁻¹ : ℝ) : ℂ) ^ 2 := by
        push_cast; field_simp; ring
      rw [e, ofReal_pos_mul_cpow hs0, sq_cpow (by rw [ofReal_re]; positivity), ofReal_inv,
        inv_cpow _ _ (arg_ofReal_pos_ne_pi hb), ← cpow_neg]
      push_cast; congr 2; ring
    rw [wsRhs, show 1 / 2 * (ν + ν - l + 1) = A by rw [hA]; ring,
      show 1 / 2 * (ν - ν - l + 1) = A - (ν + 1) + 1 by rw [hA]; ring, hq, harg, h1x,
      show A / 2 = (2 * ν + 1 - l) / 4 by rw [hA]; ring,
      show (A + 1) / 2 = (2 * ν + 3 - l) / 4 by rw [hA]; ring,
      show 1 / 2 * ν + 1 / 2 * ν - 1 / 2 * l + 1 / 2 = A by rw [hA]; ring,
      show 1 / 2 * ν - 1 / 2 * ν + 1 / 2 * l + 1 / 2 = 1 / 2 * l + 1 / 2 by ring,
      ofReal_pos_mul_cpow ha, cpow_neg ((a : ℂ) ^ 2 + (b : ℂ) ^ 2)]
    have hbp : (b : ℂ) ^ (2 * A) = (b : ℂ) ^ ν * (b : ℂ) ^ (ν - l + 1) := by
      rw [← cpow_add _ _ hbc]; congr 1; rw [hA]; ring
    have hbn : (b : ℂ) ^ (ν - l + 1) ≠ 0 := by simp [cpow_eq_zero_iff, hbc]
    rw [hbp]
    simp only [div_eq_mul_inv, mul_inv]
    field_simp
  rw [hval] at h
  refine h.congr fun R => intervalIntegral.integral_congr fun t _ => ?_
  simp only [wsIntegrand]; rw [cpow_neg]; ring

/-- **DLMF 10.22.58**: for `a, b > 0`, `a ≠ b`, `ℜ(2ν + 1) > ℜλ > −1`,
`∫₀^∞ J_ν(at)J_ν(bt)/t^λ dt = (ab)^νΓ(ν − ½λ + ½)/(2^λ(a² + b²)^{ν−λ/2+1/2}Γ(½λ + ½))
  ·𝐅(¼(2ν + 1 − λ), ¼(2ν + 3 − λ); ν + 1; 4a²b²/(a² + b²)²)` (the limit of `∫₀^R`). -/
theorem dlmf_10_22_58 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) {l ν : ℂ}
    (h0 : -1 < l.re) (h1 : l.re < (2 * ν + 1).re) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, besselJ ν (a * t) * besselJ ν (b * t) / (t : ℂ) ^ l)
      atTop (𝓝 (((a : ℂ) * b) ^ ν * Gamma (ν - 1 / 2 * l + 1 / 2) /
        (2 ^ l * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) ^ (ν - 1 / 2 * l + 1 / 2) *
          Gamma (1 / 2 * l + 1 / 2)) *
        hyp2F1Reg ((2 * ν + 1 - l) / 4) ((2 * ν + 3 - l) / 4) (ν + 1)
          (4 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 / ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) ^ 2))) := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact dlmf_10_22_58_lt ha h h0 h1
  · have h2 := dlmf_10_22_58_lt hb h h0 h1
    rw [mul_comm (b : ℂ), add_comm ((b : ℂ) ^ 2),
      show 4 * (b : ℂ) ^ 2 * (a : ℂ) ^ 2 = 4 * (a : ℂ) ^ 2 * (b : ℂ) ^ 2 by ring] at h2
    refine h2.congr fun R => intervalIntegral.integral_congr fun t _ => ?_
    ring

end Azurite.DLMF
