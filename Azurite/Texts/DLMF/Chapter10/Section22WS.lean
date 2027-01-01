/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22WSK

@[expose] public section

/-!
# DLMF 10.22.56 and its special cases for `a ≠ b`

**10.22.56** holds in the base region of `integral_ws_base`; both sides are holomorphic in `λ`, then
in `μ`, which gives all parameters with `ν ∉ ℤ`; integer `ν` follows by continuity. The special cases
**10.22.62** (`λ = ν − μ − 1`, where `𝐅` is a binomial series) and **10.22.63**, **10.22.64** (`λ = 0`,
where `𝐅` terminates) are proved here for `a ≠ b`; the cases `a = b` are in `Section22WSEq`.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Holomorphy of the right-hand side -/

theorem differentiableOn_wsRhs {a b : ℝ} (ha : 0 < a) (hab : a < b) {L M N : ℂ → ℂ}
    (hL : Differentiable ℂ L) (hM : Differentiable ℂ M) (hN : Differentiable ℂ N) :
    DifferentiableOn ℂ (fun z => wsRhs a b (L z) (M z) (N z))
      {z | (L z).re < (M z + N z + 1).re} := by
  have hb : 0 < b := ha.trans hab
  have hac : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have hbc : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  have e : (fun z => wsRhs a b (L z) (M z) (N z)) = fun z =>
      (a : ℂ) ^ M z * Gamma (1 / 2 * N z + 1 / 2 * M z - 1 / 2 * L z + 1 / 2) *
        ((2 : ℂ) ^ (-L z) * (b : ℂ) ^ (-(M z - L z + 1)) *
          (Gamma (1 / 2 * N z - 1 / 2 * M z + 1 / 2 * L z + 1 / 2))⁻¹) *
        hypRegSeries (1 / 2 * (M z + N z - L z + 1)) (1 / 2 * (M z - N z - L z + 1)) (M z + 1)
          ((a ^ 2 / b ^ 2 : ℝ) : ℂ) := by
    funext z
    rw [wsRhs, div_eq_mul_inv, mul_inv, mul_inv, cpow_neg, cpow_neg]
  rw [e]
  refine DifferentiableOn.mul (DifferentiableOn.mul (DifferentiableOn.mul
    (hM.const_cpow (Or.inl hac)).differentiableOn fun z hz => ?_) ?_) ?_
  · have h1 : DifferentiableAt ℂ Gamma (1 / 2 * N z + 1 / 2 * M z - 1 / 2 * L z + 1 / 2) := by
      refine Complex.differentiableAt_Gamma _ fun m h => ?_
      have hz' : (L z).re < (M z + N z + 1).re := hz
      have h2 := congrArg re h
      rw [show 1 / 2 * N z + 1 / 2 * M z - 1 / 2 * L z + 1 / 2 =
        ((1 / 2 : ℝ) : ℂ) * ((M z + N z + 1) - L z) by push_cast; ring, re_ofReal_mul, sub_re,
        neg_re, natCast_re] at h2
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    exact (h1.comp z ((((hN.const_mul (1 / 2)).add (hM.const_mul (1 / 2))).sub
      (hL.const_mul (1 / 2))).add_const (1 / 2) z)).differentiableWithinAt
  · exact (((hL.neg.const_cpow (Or.inl two_ne_zero)).mul
      (((hM.sub hL).add_const 1).neg.const_cpow (Or.inl hbc))).mul
        (Complex.differentiable_one_div_Gamma.comp ((((hN.const_mul (1 / 2)).sub
          (hM.const_mul (1 / 2))).add (hL.const_mul (1 / 2))).add_const (1 / 2)))).differentiableOn
  · exact (differentiable_hypRegSeries_param ((((hM.add hN).sub hL).add_const 1).const_mul (1 / 2))
      ((((hM.sub hN).sub hL).add_const 1).const_mul (1 / 2)) (hM.add_const 1)
      (ws_ratio_lt ha hab)).differentiableOn

/-! ### All parameters -/

theorem wsValue_eq_of_not_int {a b : ℝ} (ha : 0 < a) (hab : a < b) {l μ ν : ℂ}
    (hν : ∀ n : ℤ, ν ≠ n) (h0 : -1 < l.re) (h1 : l.re < (μ + ν + 1).re) :
    wsValue a b l μ ν = wsRhs a b l μ ν := by
  have hb : 0 < b := ha.trans hab
  have re1 : ∀ μ : ℂ, (μ + ν + 1).re = μ.re + ν.re + 1 := fun μ => by simp
  -- all `λ`, for `ℜμ > |ℜν|`
  have s1 : ∀ μ : ℂ, |ν.re| < μ.re → ∀ l : ℂ, -1 < l.re → l.re < (μ + ν + 1).re →
      wsValue a b l μ ν = wsRhs a b l μ ν := fun μ hμ l h0 h1 => by
    have hμ' := abs_lt.1 hμ
    set S : Set ℂ := {l | -1 < l.re ∧ l.re < (μ + ν + 1).re} with hS
    have hSo : IsOpen S := (isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_re continuous_const)
    have hSc : IsPreconnected S :=
      ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).isPreconnected
    have hr : DifferentiableOn ℂ (fun l => wsRhs a b l μ ν) S :=
      (differentiableOn_wsRhs ha hab differentiable_id (differentiable_const μ)
        (differentiable_const ν)).mono fun l hl => hl.2
    have e4 : ((1 / 4 : ℝ) : ℂ).re = 1 / 4 := ofReal_re _
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      ((differentiableOn_wsValue_lam ha hb μ ν).analyticOnNhd hSo) (hr.analyticOnNhd hSo) hSc
      (z₀ := ((1 / 4 : ℝ) : ℂ)) ⟨by rw [e4]; norm_num, by rw [e4, re1]; linarith⟩ ?_ ⟨h0, h1⟩
    have hU : IsOpen {l : ℂ | 0 < l.re ∧ l.re < μ.re + 1 - |ν.re|} :=
      (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
    filter_upwards [hU.mem_nhds (⟨by rw [e4]; norm_num, by rw [e4]; linarith⟩ :
      ((1 / 4 : ℝ) : ℂ) ∈ {l : ℂ | 0 < l.re ∧ l.re < μ.re + 1 - |ν.re|})] with l hl
    refine integral_ws_base ha hab hν hl.1 ((abs_nonneg _).trans hμ.le) ?_
    have := hl.2
    simp only [sub_re, add_re, one_re]; linarith
  -- all `μ`
  set S : Set ℂ := {μ | l.re < (μ + ν + 1).re} with hS
  have hSo : IsOpen S := isOpen_lt continuous_const (by fun_prop)
  have hSc : IsPreconnected S := by
    have : S = {μ : ℂ | l.re - ν.re - 1 < μ.re} := by
      ext μ; simp only [hS, mem_ofPred_eq, re1]; constructor <;> intro h <;> linarith
    rw [this]; exact (convex_halfSpace_re_gt _).isPreconnected
  have hr : DifferentiableOn ℂ (fun μ => wsRhs a b l μ ν) S :=
    differentiableOn_wsRhs ha hab (differentiable_const l) differentiable_id (differentiable_const ν)
  set μ₀ : ℂ := ((|ν.re| + |l.re| + 1 : ℝ) : ℂ) with hμ₀
  have e5 : μ₀.re = |ν.re| + |l.re| + 1 := ofReal_re _
  have h2 := neg_abs_le ν.re
  have h3 := le_abs_self l.re
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    ((differentiableOn_wsValue_mu ha hb ν h0).analyticOnNhd hSo) (hr.analyticOnNhd hSo) hSc
    (z₀ := μ₀) (by change l.re < (μ₀ + ν + 1).re; rw [re1, e5]; linarith) ?_ h1
  have hU : IsOpen {μ : ℂ | |ν.re| < μ.re ∧ l.re < (μ + ν + 1).re} :=
    (isOpen_lt continuous_const continuous_re).inter hSo
  filter_upwards [hU.mem_nhds (⟨by rw [e5]; linarith [abs_nonneg l.re], by
    rw [re1, e5]; linarith⟩ : μ₀ ∈ {μ : ℂ | |ν.re| < μ.re ∧ l.re < (μ + ν + 1).re})] with μ hμ
  exact s1 μ hμ.1 l h0 hμ.2

theorem eventually_punctured_not_int (n : ℤ) : ∀ᶠ ν : ℂ in 𝓝[≠] (n : ℂ), ∀ m : ℤ, ν ≠ m := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (n : ℂ) one_pos)] with ν hν hb m e
  rw [mem_ball_iff_norm, e, ← Int.cast_sub, Complex.norm_intCast] at hb
  have h2 : |m - n| < 1 := by exact_mod_cast hb
  have h3 : m = n := by have := abs_lt.1 h2; omega
  exact hν (by rw [e, h3]; rfl)

/-- 10.22.56 for the regularized value. -/
theorem wsValue_eq {a b : ℝ} (ha : 0 < a) (hab : a < b) {l μ ν : ℂ} (h0 : -1 < l.re)
    (h1 : l.re < (μ + ν + 1).re) : wsValue a b l μ ν = wsRhs a b l μ ν := by
  have hb : 0 < b := ha.trans hab
  by_cases hν : ∃ n : ℤ, ν = n
  swap
  · push Not at hν; exact wsValue_eq_of_not_int ha hab hν h0 h1
  obtain ⟨n, rfl⟩ := hν
  have hS : IsOpen {ν : ℂ | l.re < (μ + ν + 1).re} := isOpen_lt continuous_const (by fun_prop)
  have hm : {ν : ℂ | l.re < (μ + ν + 1).re} ∈ 𝓝 (n : ℂ) := hS.mem_nhds h1
  have c1 : ContinuousAt (fun ν => wsRhs a b l μ ν) (n : ℂ) :=
    ((differentiableOn_wsRhs ha hab (differentiable_const l) (differentiable_const μ)
      differentiable_id).differentiableAt hm).continuousAt
  have hm' : {ν : ℂ | l.re < (ν + μ + 1).re} ∈ 𝓝 (n : ℂ) := by
    simpa only [add_comm μ] using hm
  have c2 : ContinuousAt (fun ν => wsValue b a l ν μ) (n : ℂ) :=
    ((differentiableOn_wsValue_mu hb ha μ h0).differentiableAt hm').continuousAt
  rw [wsValue_swap ha hb hab.ne h0 h1]
  refine tendsto_nhds_unique (c2.tendsto.mono_left (nhdsWithin_le_nhds (s := {(n : ℂ)}ᶜ)))
    ((c1.tendsto.mono_left (nhdsWithin_le_nhds (s := {(n : ℂ)}ᶜ))).congr' ?_)
  filter_upwards [eventually_punctured_not_int n, mem_nhdsWithin_of_mem_nhds hm] with ν h2 h3
  rw [← wsValue_eq_of_not_int ha hab h2 h0 h3, wsValue_swap ha hb hab.ne h0 h3]

/-- **DLMF 10.22.56**: for `0 < a < b` and `ℜ(μ + ν + 1) > ℜλ > −1`,
`∫₀^∞ J_μ(at)J_ν(bt)/t^λ dt = a^μΓ(½ν + ½μ − ½λ + ½)/(2^λb^{μ−λ+1}Γ(½ν − ½μ + ½λ + ½))
  ·𝐅(½(μ + ν − λ + 1), ½(μ − ν − λ + 1); μ + 1; a²/b²)` (the limit of `∫₀^R`; for `0 < b < a`
interchange `a` and `b`, `μ` and `ν`, see `dlmf_10_22_56_gt`). -/
theorem dlmf_10_22_56 {a b : ℝ} (ha : 0 < a) (hab : a < b) {l μ ν : ℂ} (h0 : -1 < l.re)
    (h1 : l.re < (μ + ν + 1).re) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, besselJ μ (a * t) * besselJ ν (b * t) / (t : ℂ) ^ l)
      atTop (𝓝 ((a : ℂ) ^ μ * Gamma (1 / 2 * ν + 1 / 2 * μ - 1 / 2 * l + 1 / 2) /
        (2 ^ l * (b : ℂ) ^ (μ - l + 1) * Gamma (1 / 2 * ν - 1 / 2 * μ + 1 / 2 * l + 1 / 2)) *
        hyp2F1Reg (1 / 2 * (μ + ν - l + 1)) (1 / 2 * (μ - ν - l + 1)) (μ + 1)
          ((a : ℂ) ^ 2 / (b : ℂ) ^ 2))) := by
  have hb : 0 < b := ha.trans hab
  have h := tendsto_integral_ws ha hb hab.ne h0 h1
  rw [wsValue_eq ha hab h0 h1, wsRhs, ← hyp2F1Reg_eq_series _ _ _ (ws_ratio_lt ha hab)] at h
  rw [show ((a ^ 2 / b ^ 2 : ℝ) : ℂ) = (a : ℂ) ^ 2 / (b : ℂ) ^ 2 by push_cast; rfl] at h
  refine h.congr fun R => intervalIntegral.integral_congr fun t _ => ?_
  simp only [wsIntegrand]
  rw [cpow_neg]; ring

/-- **DLMF 10.22.56** for `0 < b < a`. -/
theorem dlmf_10_22_56_gt {a b : ℝ} (hb : 0 < b) (hab : b < a) {l μ ν : ℂ} (h0 : -1 < l.re)
    (h1 : l.re < (μ + ν + 1).re) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, besselJ μ (a * t) * besselJ ν (b * t) / (t : ℂ) ^ l)
      atTop (𝓝 ((b : ℂ) ^ ν * Gamma (1 / 2 * μ + 1 / 2 * ν - 1 / 2 * l + 1 / 2) /
        (2 ^ l * (a : ℂ) ^ (ν - l + 1) * Gamma (1 / 2 * μ - 1 / 2 * ν + 1 / 2 * l + 1 / 2)) *
        hyp2F1Reg (1 / 2 * (ν + μ - l + 1)) (1 / 2 * (ν - μ - l + 1)) (ν + 1)
          ((b : ℂ) ^ 2 / (a : ℂ) ^ 2))) := by
  refine (dlmf_10_22_56 hb hab h0 (by rwa [add_comm ν μ])).congr fun R =>
    intervalIntegral.integral_congr fun t _ => ?_
  ring

/-! ### DLMF 10.22.62, `a ≠ b` -/

/-- `𝐅(c, β; c; x) = (1 − x)^{−β}/Γ(c)`, `ℜc > 0`. -/
theorem hypRegSeries_cancel {c : ℂ} (hc : 0 < c.re) (β : ℂ) {x : ℂ} (hx : ‖x‖ < 1) :
    hypRegSeries c β c x = (1 - x) ^ (-β) / Gamma c := by
  rw [div_eq_inv_mul, ← (hasSum_one_sub_cpow β hx).tsum_eq, ← tsum_mul_left, hypRegSeries]
  refine tsum_congr fun n => ?_
  have h1 := riseProd_ne_zero hc n
  have h2 := Gamma_ne_zero_of_re_pos hc
  have hn : (n ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [hypRegCoeff, Gamma_add_nat_eq_riseProd hc]
  field_simp

theorem hypRegSeries_comm (a b c x : ℂ) : hypRegSeries a b c x = hypRegSeries b a c x := by
  unfold hypRegSeries hypRegCoeff
  exact tsum_congr fun n => by rw [mul_comm (riseProd a n)]

/-- **DLMF 10.22.62**, `0 < a < b`, `ℜν > ℜμ > −1`. -/
theorem dlmf_10_22_62_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) {μ ν : ℂ} (hμ : -1 < μ.re)
    (hν : μ.re < ν.re) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, (t : ℂ) ^ (μ - ν + 1) * besselJ μ (a * t) *
        besselJ ν (b * t)) atTop
      (𝓝 (2 ^ (μ - ν + 1) * (a : ℂ) ^ μ * ((b : ℂ) ^ 2 - (a : ℂ) ^ 2) ^ (ν - μ - 1) /
        ((b : ℂ) ^ ν * Gamma (ν - μ)))) := by
  have hb : 0 < b := ha.trans hab
  have hbc : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  have hμ1 : 0 < (μ + 1).re := by simp; linarith
  have h0 : -1 < (ν - μ - 1).re := by simp; linarith
  have h1 : (ν - μ - 1).re < (μ + ν + 1).re := by simp; linarith
  have h := tendsto_integral_ws ha hb hab.ne h0 h1
  rw [wsValue_eq ha hab h0 h1] at h
  have hval : wsRhs a b (ν - μ - 1) μ ν =
      2 ^ (μ - ν + 1) * (a : ℂ) ^ μ * ((b : ℂ) ^ 2 - (a : ℂ) ^ 2) ^ (ν - μ - 1) /
        ((b : ℂ) ^ ν * Gamma (ν - μ)) := by
    have hG := Gamma_ne_zero_of_re_pos hμ1
    have hba : 0 < b ^ 2 - a ^ 2 := by nlinarith
    have hx : (1 : ℂ) - ((a ^ 2 / b ^ 2 : ℝ) : ℂ) = (((b ^ 2 - a ^ 2 : ℝ)) : ℂ) *
        ((b : ℂ) ^ 2)⁻¹ := by push_cast; field_simp
    have hbp : (((b : ℂ) ^ 2)⁻¹) ^ (ν - μ - 1) = (b : ℂ) ^ (-(2 * (ν - μ - 1))) := by
      rw [show ((b : ℂ) ^ 2)⁻¹ = ((b : ℂ)⁻¹) ^ 2 by rw [inv_pow], ← ofReal_inv,
        sq_cpow (by rw [ofReal_re]; positivity), ofReal_inv,
        inv_cpow _ _ (arg_ofReal_pos_ne_pi hb), cpow_neg]
    rw [wsRhs, show 1 / 2 * (μ + ν - (ν - μ - 1) + 1) = μ + 1 by ring,
      show 1 / 2 * (μ - ν - (ν - μ - 1) + 1) = -(ν - μ - 1) by ring,
      hypRegSeries_cancel hμ1 _ (ws_ratio_lt ha hab), neg_neg, hx, ofReal_pos_mul_cpow hba, hbp,
      show 1 / 2 * ν + 1 / 2 * μ - 1 / 2 * (ν - μ - 1) + 1 / 2 = μ + 1 by ring,
      show 1 / 2 * ν - 1 / 2 * μ + 1 / 2 * (ν - μ - 1) + 1 / 2 = ν - μ by ring,
      show μ - ν + 1 = -(ν - μ - 1) by ring, cpow_neg (2 : ℂ),
      show ((b ^ 2 - a ^ 2 : ℝ) : ℂ) = (b : ℂ) ^ 2 - (a : ℂ) ^ 2 by push_cast; rfl]
    have hbe : (b : ℂ) ^ (-(2 * (ν - μ - 1))) =
        (b : ℂ) ^ (μ - (ν - μ - 1) + 1) * ((b : ℂ) ^ ν)⁻¹ := by
      rw [← cpow_neg, ← cpow_add _ _ hbc]; congr 1; ring
    have hbn : (b : ℂ) ^ (μ - (ν - μ - 1) + 1) ≠ 0 := by simp [cpow_eq_zero_iff, hbc]
    rw [hbe, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv, mul_inv]
    field_simp
  rw [hval] at h
  refine h.congr fun R => intervalIntegral.integral_congr fun t _ => ?_
  simp only [wsIntegrand]
  rw [show -(ν - μ - 1) = μ - ν + 1 by ring]; ring

/-- **DLMF 10.22.62**, `0 < b < a`, `ℜν > ℜμ > −1`. -/
theorem dlmf_10_22_62_gt {a b : ℝ} (hb : 0 < b) (hab : b < a) {μ ν : ℂ} (hμ : -1 < μ.re)
    (hν : μ.re < ν.re) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, (t : ℂ) ^ (μ - ν + 1) * besselJ μ (a * t) *
        besselJ ν (b * t)) atTop (𝓝 0) := by
  have h0 : -1 < (ν - μ - 1).re := by simp; linarith
  have h1 : (ν - μ - 1).re < (ν + μ + 1).re := by simp; linarith
  have h := tendsto_integral_ws hb (hb.trans hab) hab.ne h0 h1
  rw [wsValue_eq hb hab h0 h1] at h
  have hval : wsRhs b a (ν - μ - 1) ν μ = 0 := by
    rw [wsRhs, show 1 / 2 * μ - 1 / 2 * ν + 1 / 2 * (ν - μ - 1) + 1 / 2 = 0 by ring, Gamma_zero,
      mul_zero, div_zero, zero_mul]
  rw [hval] at h
  refine h.congr fun R => intervalIntegral.integral_congr fun t _ => ?_
  simp only [wsIntegrand]
  rw [show -(ν - μ - 1) = μ - ν + 1 by ring]; ring

/-! ### DLMF 10.22.64, `a ≠ b` -/

/-- **DLMF 10.22.64**, `0 < b < a`. -/
theorem dlmf_10_22_64_gt {a b : ℝ} (hb : 0 < b) (hab : b < a) (n : ℕ) {μ : ℂ}
    (hμ : -(n : ℝ) - 1 < μ.re) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, besselJ (μ + 2 * n + 1) (a * t) * besselJ μ (b * t))
      atTop (𝓝 ((b : ℂ) ^ μ * Gamma (μ + n + 1) / ((a : ℂ) ^ (μ + 1) * (n ! : ℂ)) *
        hyp2F1Reg (-n) (μ + n + 1) (μ + 1) ((b : ℂ) ^ 2 / (a : ℂ) ^ 2))) := by
  have h0 : -1 < (0 : ℂ).re := by simp
  have h1 : (0 : ℂ).re < (μ + (μ + 2 * n + 1) + 1).re := by simp; linarith
  have h := tendsto_integral_ws hb (hb.trans hab) hab.ne h0 h1
  have hval : wsRhs b a 0 μ (μ + 2 * n + 1) = (b : ℂ) ^ μ * Gamma (μ + n + 1) /
      ((a : ℂ) ^ (μ + 1) * (n ! : ℂ)) *
        hyp2F1Reg (-n) (μ + n + 1) (μ + 1) ((b : ℂ) ^ 2 / (a : ℂ) ^ 2) := by
    rw [show (b : ℂ) ^ 2 / (a : ℂ) ^ 2 = ((b ^ 2 / a ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      hyp2F1Reg_eq_series _ _ _ (ws_ratio_lt hb hab), hypRegSeries_comm, wsRhs, cpow_zero, one_mul,
      show 1 / 2 * (μ + 2 * (n : ℂ) + 1) + 1 / 2 * μ - 1 / 2 * 0 + 1 / 2 = μ + n + 1 by ring,
      show 1 / 2 * (μ + 2 * (n : ℂ) + 1) - 1 / 2 * μ + 1 / 2 * 0 + 1 / 2 = n + 1 by ring,
      Complex.Gamma_nat_eq_factorial, show μ - 0 + 1 = μ + 1 by ring,
      show 1 / 2 * (μ + (μ + 2 * (n : ℂ) + 1) - 0 + 1) = μ + n + 1 by ring,
      show 1 / 2 * (μ - (μ + 2 * (n : ℂ) + 1) - 0 + 1) = -n by ring]
  rw [wsValue_eq hb hab h0 h1, hval] at h
  refine h.congr fun R => intervalIntegral.integral_congr fun t _ => ?_
  simp only [wsIntegrand, neg_zero, cpow_zero]; ring

/-- **DLMF 10.22.64**, `0 < a < b`. -/
theorem dlmf_10_22_64_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) (n : ℕ) {μ : ℂ}
    (hμ : -(n : ℝ) - 1 < μ.re) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, besselJ (μ + 2 * n + 1) (a * t) * besselJ μ (b * t))
      atTop (𝓝 0) := by
  have h0 : -1 < (0 : ℂ).re := by simp
  have h1 : (0 : ℂ).re < ((μ + 2 * n + 1) + μ + 1).re := by simp; linarith
  have h := tendsto_integral_ws ha (ha.trans hab) hab.ne h0 h1
  have hval : wsRhs a b 0 (μ + 2 * n + 1) μ = 0 := by
    rw [wsRhs, show 1 / 2 * μ - 1 / 2 * (μ + 2 * (n : ℂ) + 1) + 1 / 2 * 0 + 1 / 2 = -(n : ℂ) by ring,
      Complex.Gamma_neg_nat_eq_zero]
    simp
  rw [wsValue_eq ha hab h0 h1, hval] at h
  refine h.congr fun R => intervalIntegral.integral_congr fun t _ => ?_
  simp only [wsIntegrand, neg_zero, cpow_zero]; ring

/-! ### DLMF 10.22.63, `a ≠ b` -/

/-- **DLMF 10.22.63**, `0 < b < a`, `ℜμ > 0`. -/
theorem dlmf_10_22_63_gt {a b : ℝ} (hb : 0 < b) (hab : b < a) {μ : ℂ} (hμ : 0 < μ.re) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, besselJ μ (a * t) * besselJ (μ - 1) (b * t))
      atTop (𝓝 ((b : ℂ) ^ (μ - 1) * (a : ℂ) ^ (-μ))) := by
  have h := dlmf_10_22_64_gt hb hab 0 (μ := μ - 1) (by simp; linarith)
  have hG := Gamma_ne_zero_of_re_pos hμ
  have hF : hyp2F1Reg (-((0 : ℕ) : ℂ)) (μ - 1 + ((0 : ℕ) : ℂ) + 1) (μ - 1 + 1)
      ((b : ℂ) ^ 2 / (a : ℂ) ^ 2) = 1 / Gamma μ := by
    rw [show (b : ℂ) ^ 2 / (a : ℂ) ^ 2 = ((b ^ 2 / a ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      hyp2F1Reg_eq_series _ _ _ (ws_ratio_lt hb hab), hypRegSeries_comm,
      show μ - 1 + ((0 : ℕ) : ℂ) + 1 = μ by push_cast; ring, sub_add_cancel,
      hypRegSeries_cancel hμ _ (ws_ratio_lt hb hab)]
    simp
  rw [hF] at h
  have hval : (b : ℂ) ^ (μ - 1) * Gamma (μ - 1 + ((0 : ℕ) : ℂ) + 1) /
      ((a : ℂ) ^ (μ - 1 + 1) * ((0 ! : ℕ) : ℂ)) * (1 / Gamma μ) =
      (b : ℂ) ^ (μ - 1) * (a : ℂ) ^ (-μ) := by
    rw [show μ - 1 + ((0 : ℕ) : ℂ) + 1 = μ by push_cast; ring, sub_add_cancel, cpow_neg]
    simp; field_simp
  rw [hval] at h
  simpa using h

/-- **DLMF 10.22.63**, `0 < a < b`, `ℜμ > 0`. -/
theorem dlmf_10_22_63_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) {μ : ℂ} (hμ : 0 < μ.re) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, besselJ μ (a * t) * besselJ (μ - 1) (b * t))
      atTop (𝓝 0) := by
  have h := dlmf_10_22_64_lt ha hab 0 (μ := μ - 1) (by simp; linarith)
  simpa using h

end Azurite.DLMF
