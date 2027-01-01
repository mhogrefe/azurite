/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22TripConv
public import Azurite.Texts.DLMF.Chapter10.Section22TripLap

@[expose] public section

/-!
# DLMF §10.22(iv): triple products, 10.22.71 and 10.22.72

`tripL` and a multiple of `tripW` have the same Laplace transform, hence are equal (`tripL_eq`):
this evaluates `∫₀^∞ J_μ(at)J_ν(bt)J_ν(ct)t^{1−μ}dt` for `1 < ℜμ`, `½ < ℜν < ℜμ < ℜν + 1`. The
regularized value `tripJ` is holomorphic, so the result extends to `ℜμ > −½`, `ℜν > −1`
(`tripJ_continue`). With `u = (a² − b² − c²)/(2bc)`: `0` for `u < −1`, **10.22.71** for `|u| < 1`,
**10.22.72** for `u > 1`.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The base region -/

/-- `u = (a² − b² − c²)/(2bc)` (`= −cos φ` in 10.22.71, `cosh χ` in 10.22.72). -/
noncomputable def tripU (a b c : ℝ) : ℝ := (a ^ 2 - b ^ 2 - c ^ 2) / (2 * b * c)

noncomputable def tripC (b c : ℝ) (μ ν : ℂ) : ℂ :=
  ((b * c : ℝ) : ℂ) ^ (μ - 1) / (Gamma (μ - ν) * ((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2) * 2 ^ ν)

theorem ofReal_cpow_exp {x : ℝ} (hx : 0 < x) (e : ℂ) :
    (x : ℂ) ^ e = cexp ((Real.log x : ℝ) * e) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 hx.ne'), ← ofReal_log hx.le]

theorem ofReal_cpow_ne {x : ℝ} (hx : 0 < x) (e : ℂ) : (x : ℂ) ^ e ≠ 0 := by
  rw [ofReal_cpow_exp hx]; exact Complex.exp_ne_zero _

theorem tripL_eq {b c : ℝ} (hb : 0 < b) (hc : 0 < c) {μ ν : ℂ} (h1 : 1 < μ.re) (h2 : 1 / 2 < ν.re)
    (h3 : ν.re < μ.re) (h4 : μ.re < ν.re + 1) :
    tripL b c μ ν = fun x => tripC b c μ ν * tripW ν (μ - ν) ((x - (b ^ 2 + c ^ 2)) / (2 * b * c)) := by
  have hbc : 0 < b * c := mul_pos hb hc
  set K : ℝ := 2 * b * c with hK
  have hK0 : 0 < K := by positivity
  set B : ℝ := b ^ 2 + c ^ 2 with hB
  have hd : 0 < (μ - ν).re := by rw [sub_re]; linarith
  have hG1 := Gamma_ne_zero_of_re_pos hd
  have hG2 : Gamma (ν + 1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    rw [show (ν + 1 / 2 : ℂ) = ν + ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, add_re, ofReal_re]; linarith)
  have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hs : ∀ y : ℝ, 0 < (1 + y * I : ℂ).re := fun y => by simp
  -- the right side
  have hR : ∀ s : ℂ, 0 < s.re →
      Integrable (fun x : ℝ => cexp (-(s * x)) * (tripC b c μ ν * tripW ν (μ - ν) ((x - B) / K))) ∧
      ∫ x : ℝ, cexp (-(s * x)) * (tripC b c μ ν * tripW ν (μ - ν) ((x - B) / K)) =
        2 / (2 * s) ^ μ * cexp (-((b ^ 2 + c ^ 2) * s)) * besselI ν (2 * b * c * s) := fun s hsr => by
    have hs0 : s ≠ 0 := by intro e; rw [e, zero_re] at hsr; exact lt_irrefl _ hsr
    have hKs : 0 < ((K : ℂ) * s).re := by rw [re_ofReal_mul]; positivity
    obtain ⟨i1, i2⟩ := laplace_tripW h2 hd hKs
    set f0 : ℝ → ℂ := fun u => cexp (-(s * B)) * tripC b c μ ν *
      (cexp (-((K : ℂ) * s * u)) * tripW ν (μ - ν) u) with hf0
    have hfi : Integrable f0 := i1.const_mul _
    have e : ∀ x : ℝ, cexp (-(s * x)) * (tripC b c μ ν * tripW ν (μ - ν) ((x - B) / K)) =
        f0 ((x - B) / K) := fun x => by
      simp only [hf0]
      have : -(s * (x : ℂ)) = -(s * B) + -((K : ℂ) * s * (((x - B) / K : ℝ) : ℂ)) := by
        push_cast
        have : (K : ℂ) ≠ 0 := ofReal_ne_zero.2 hK0.ne'
        field_simp; ring
      rw [this, Complex.exp_add]; ring
    simp only [e]
    refine ⟨(hfi.comp_div hK0.ne').comp_sub_right B, ?_⟩
    rw [integral_sub_right_eq_self (fun x => f0 (x / K)) B, Measure.integral_comp_div f0 K,
      abs_of_pos hK0, real_smul]
    simp only [hf0]
    rw [integral_const_mul, i2]
    have h2s : (2 * s) ≠ 0 := mul_ne_zero two_ne_zero hs0
    have e1 : (1 / 2 * ((K : ℂ) * s)) ^ ν = ((b * c : ℝ) : ℂ) ^ ν * ((2 * s) ^ ν * (2 ^ ν)⁻¹) := by
      rw [show (1 / 2 : ℂ) * ((K : ℂ) * s) = ((b * c : ℝ) : ℂ) * (((2⁻¹ : ℝ) : ℂ) * (2 * s)) by
        rw [hK]; push_cast; ring, ofReal_pos_mul_cpow hbc, ofReal_pos_mul_cpow (by norm_num),
        ofReal_inv, inv_cpow _ _ (arg_ofReal_pos_ne_pi two_pos)]
      push_cast; ring
    have e2 : ((K : ℂ) * s) ^ (-(μ - ν)) =
        ((b * c : ℝ) : ℂ) ^ (-(μ - ν)) * ((2 * s) ^ ν * ((2 * s) ^ μ)⁻¹) := by
      rw [show (K : ℂ) * s = ((b * c : ℝ) : ℂ) * (2 * s) by rw [hK]; push_cast; ring,
        ofReal_pos_mul_cpow hbc, show -(μ - ν) = ν - μ by ring, cpow_sub ν μ h2s, div_eq_mul_inv]
    have hbcn : ((b * c : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hbc.ne'
    have e3 : ((b * c : ℝ) : ℂ) ^ (μ - 1) * ((b * c : ℝ) : ℂ) ^ (-(μ - ν)) * ((b * c : ℝ) : ℂ) =
        ((b * c : ℝ) : ℂ) ^ ν := by
      rw [← cpow_add _ _ hbcn]
      nth_rewrite 2 [← cpow_one ((b * c : ℝ) : ℂ)]
      rw [← cpow_add _ _ hbcn]; congr 1; ring
    have n1 : (2 * s) ^ ν ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]; push Not; intro h; exact absurd h h2s
    have n2 : (2 * s) ^ μ ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]; push Not; intro h; exact absurd h h2s
    have n3 := ofReal_cpow_ne hbc ν
    have n4 : (2 : ℂ) ^ ν ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]; push Not; intro h; exact absurd h two_ne_zero
    rw [e1, e2, tripC, show s * (B : ℂ) = (b ^ 2 + c ^ 2) * s by rw [hB]; push_cast; ring,
      show (K : ℂ) * s = 2 * b * c * s by rw [hK]; push_cast; ring,
      show (K : ℂ) = 2 * ((b * c : ℝ) : ℂ) by rw [hK]; push_cast; ring]
    generalize besselI ν (2 * b * c * s) = J
    generalize Gamma (ν + 1 / 2) = G at *
    generalize ((b * c : ℝ) : ℂ) ^ (-(μ - ν)) = X at *
    generalize ((b * c : ℝ) : ℂ) ^ (μ - 1) = Y at *
    generalize ((b * c : ℝ) : ℂ) ^ ν = Z at *
    generalize ((b * c : ℝ) : ℂ) = W at *
    field_simp
    linear_combination J * e3
  refine eq_of_laplace_line (continuous_tripL hb hc h1 (by linarith)) (continuous_const.mul
    ((continuous_tripW h2 hd).comp (by fun_prop))) ?_ ?_ fun y => ?_
  · exact (laplace_tripL hb hc h1 (by linarith) (s := 1) (by simp)).1
  · exact (hR 1 (by simp)).1
  · rw [(laplace_tripL hb hc h1 (by linarith) (hs y)).2, (hR _ (hs y)).2]

theorem tripL_sq {a b c : ℝ} (ha : 0 < a) (μ ν : ℂ) :
    tripL b c μ ν (a ^ 2) = (a : ℂ) ^ μ * ∫ t in Ioi (0 : ℝ), tripJf a b c μ ν t := by
  have e1 : ((a ^ 2 : ℝ) : ℂ) ^ (μ / 2) = (a : ℂ) ^ μ := by
    rw [ofReal_pow, sq_cpow (by rwa [ofReal_re])]; congr 1; ring
  rw [tripL, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  beta_reduce
  rw [tripKer, tripWt, tripJf, max_eq_left (by positivity), Real.sqrt_sq ha.le, e1]; ring

theorem integrableOn_tripJf {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {μ ν : ℂ}
    (h1 : 1 < μ.re) (h2 : μ.re < 2 * ν.re + 2) : IntegrableOn (tripJf a b c μ ν) (Ioi 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_besselJ_bounded (μ := μ) (by linarith)
  refine ((integrableOn_tripWt hb hc h1 h2).norm.const_mul C).mono'
    ((continuousOn_tripJf ha hb hc μ ν).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : (0 : ℝ) < t := ht
  have h3 := hC (a * t) (by positivity)
  rw [ofReal_mul] at h3
  rw [show tripJf a b c μ ν t = besselJ μ (a * t) * tripWt b c μ ν t by rw [tripJf, tripWt]; ring,
    norm_mul]
  gcongr

theorem tripJ_eq_integral {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h1 : a ≠ b + c)
    (h2 : a ≠ |b - c|) {μ ν : ℂ} (hμ : -(1 / 2) < μ.re) (hν : -1 < ν.re)
    (hi : IntegrableOn (tripJf a b c μ ν) (Ioi 0)) :
    tripJ a b c μ ν = ∫ t in Ioi (0 : ℝ), tripJf a b c μ ν t :=
  tendsto_nhds_unique (tendsto_tripJ ha hb hc h1 h2 hμ hν)
    (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id)

theorem tripJ_base {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ha1 : a ≠ b + c)
    (ha2 : a ≠ |b - c|) {μ ν : ℂ} (h1 : 1 < μ.re) (h2 : 1 / 2 < ν.re)
    (h3 : ν.re < μ.re) (h4 : μ.re < ν.re + 1) :
    tripJ a b c μ ν = (a : ℂ) ^ (-μ) * (tripC b c μ ν * tripW ν (μ - ν) (tripU a b c)) := by
  have hi := integrableOn_tripJf ha hb hc h1 (ν := ν) (by linarith)
  rw [tripJ_eq_integral ha hb hc ha1 ha2 (by linarith) (by linarith) hi]
  have h := tripL_sq (b := b) (c := c) ha μ ν
  rw [tripL_eq hb hc h1 h2 h3 h4] at h
  have e : (a ^ 2 - (b ^ 2 + c ^ 2)) / (2 * b * c) = tripU a b c := by rw [tripU]; congr 1; ring
  beta_reduce at h
  rw [e] at h
  rw [h, cpow_neg, inv_mul_cancel_left₀ (ofReal_cpow_ne ha μ)]

/-! ### Continuation -/

theorem tripJ_continue {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {R : ℂ → ℂ → ℂ} (h1 : ∀ ν, Differentiable ℂ fun μ => R μ ν) (h2 : ∀ μ, Differentiable ℂ (R μ))
    (hR : ∀ μ ν : ℂ, 1 < μ.re → 1 / 2 < ν.re → ν.re < μ.re → μ.re < ν.re + 1 →
      tripJ a b c μ ν = R μ ν) {μ ν : ℂ} (hμ : -(1 / 2) < μ.re) (hν : -1 < ν.re) :
    tripJ a b c μ ν = R μ ν := by
  have o1 : IsOpen {μ : ℂ | -(1 / 2) < μ.re} := isOpen_lt continuous_const continuous_re
  have o2 : IsOpen {ν : ℂ | -1 < ν.re} := isOpen_lt continuous_const continuous_re
  have s1 : ∀ ν : ℂ, 1 / 2 < ν.re → ∀ μ : ℂ, -(1 / 2) < μ.re → tripJ a b c μ ν = R μ ν :=
    fun ν hν μ hμ => by
      set m₀ : ℝ := ν.re + 3 / 4 with hm
      have hz : ((m₀ : ℝ) : ℂ).re = m₀ := ofReal_re _
      refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
        ((differentiableOn_tripJ_mu ha hb hc (by linarith : -1 < ν.re)).analyticOnNhd o1)
        ((h1 ν).differentiableOn.analyticOnNhd o1) (convex_halfSpace_re_gt _).isPreconnected
        (z₀ := (m₀ : ℂ)) (by change _ < _; rw [hz]; linarith) ?_ hμ
      have hU : IsOpen {μ : ℂ | (1 < μ.re ∧ ν.re < μ.re) ∧ μ.re < ν.re + 1} :=
        ((isOpen_lt continuous_const continuous_re).inter
          (isOpen_lt continuous_const continuous_re)).inter (isOpen_lt continuous_re continuous_const)
      filter_upwards [hU.mem_nhds (⟨⟨by rw [hz]; linarith, by rw [hz]; linarith⟩, by
        rw [hz]; linarith⟩ : (m₀ : ℂ) ∈ {μ : ℂ | (1 < μ.re ∧ ν.re < μ.re) ∧ μ.re < ν.re + 1})]
        with μ hμ using hR μ ν hμ.1.1 hν hμ.1.2 hμ.2
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    ((differentiableOn_tripJ_nu ha hb hc hμ).analyticOnNhd o2)
    ((h2 μ).differentiableOn.analyticOnNhd o2) (convex_halfSpace_re_gt _).isPreconnected
    (z₀ := 1) (by change (-1 : ℝ) < (1 : ℂ).re; rw [one_re]; norm_num) ?_ hν
  have hU : IsOpen {ν : ℂ | 1 / 2 < ν.re} := isOpen_lt continuous_const continuous_re
  filter_upwards [hU.mem_nhds (by change (1 / 2 : ℝ) < (1 : ℂ).re; rw [one_re]; norm_num)] with ν hν
    using s1 ν hν μ hμ

/-- `0 < a < |b − c|`. -/
theorem tripJ_low {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a < |b - c|) {μ ν : ℂ}
    (hμ : -(1 / 2) < μ.re) (hν : -1 < ν.re) : tripJ a b c μ ν = 0 := by
  have hbc : |b - c| < b + c := by rw [abs_lt]; constructor <;> linarith
  refine tripJ_continue ha hb hc (R := fun _ _ => 0) (fun _ => differentiable_const _)
    (fun _ => differentiable_const _) (fun μ ν h1 h2 h3 h4 => ?_) hμ hν
  have hu : tripU a b c ≤ -1 := by
    rw [tripU, div_le_iff₀ (by positivity)]
    have := sq_lt_sq' (by linarith) h
    rw [sq_abs] at this; nlinarith
  rw [tripJ_base ha hb hc (by linarith) h.ne h1 h2 h3 h4, tripW_low h2 _ hu, mul_zero, mul_zero]

/-- The value for `|b − c| < a < b + c`. -/
noncomputable def tripMid (a b c : ℝ) (μ ν : ℂ) : ℂ :=
  (a : ℂ) ^ (-μ) * ((b * c : ℝ) : ℂ) ^ (μ - 1) * ((√(2 * π) : ℝ) : ℂ)⁻¹ *
    ((1 + tripU a b c : ℝ) : ℂ) ^ (μ - 1 / 2) *
      hypRegSeries (1 / 2 - ν) (ν + 1 / 2) (μ + 1 / 2) (((1 + tripU a b c) / 2 : ℝ) : ℂ)

/-- The value for `a > b + c`. -/
noncomputable def tripBig (a b c : ℝ) (μ ν : ℂ) : ℂ :=
  (a : ℂ) ^ (-μ) * ((b * c : ℝ) : ℂ) ^ (μ - 1) * ((2 : ℝ) : ℂ) ^ (-ν) *
    ((tripU a b c : ℝ) : ℂ) ^ (μ - ν - 1) * (Gamma (μ - ν))⁻¹ *
      hypRegSeries ((1 - (μ - ν)) / 2) ((2 - (μ - ν)) / 2) (ν + 1) ((1 / tripU a b c ^ 2 : ℝ) : ℂ)

theorem tripU_mid {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) (h1 : |b - c| < a)
    (h2 : a < b + c) : -1 < tripU a b c ∧ tripU a b c < 1 := by
  have ha : 0 < a := (abs_nonneg _).trans_lt h1
  rw [tripU, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  have h3 := sq_lt_sq' (by linarith [abs_nonneg (b - c)]) h1
  rw [sq_abs] at h3
  constructor <;> nlinarith

theorem tripU_big {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) (h : b + c < a) : 1 < tripU a b c := by
  rw [tripU, lt_div_iff₀ (by positivity)]; nlinarith

theorem tripJ_mid {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) (h1 : |b - c| < a)
    (h2 : a < b + c) {μ ν : ℂ} (hμ : -(1 / 2) < μ.re) (hν : -1 < ν.re) :
    tripJ a b c μ ν = tripMid a b c μ ν := by
  have ha : 0 < a := (abs_nonneg _).trans_lt h1
  obtain ⟨u1, u2⟩ := tripU_mid hb hc h1 h2
  have hu : 0 < 1 + tripU a b c := by linarith
  have hx : ‖(((1 + tripU a b c) / 2 : ℝ) : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  refine tripJ_continue ha hb hc (R := tripMid a b c) (fun ν => ?_) (fun μ => ?_)
    (fun μ ν h3 h4 h5 h6 => ?_) hμ hν
  · unfold tripMid
    exact ((((differentiable_cpow_exp ha (by fun_prop)).mul (differentiable_cpow_exp
      (mul_pos hb hc) (by fun_prop))).mul_const _).mul (differentiable_cpow_exp hu
        (by fun_prop))).mul (differentiable_hypRegSeries_param (by fun_prop) (by fun_prop)
          (by fun_prop) hx)
  · exact (differentiable_hypRegSeries_param (by fun_prop) (by fun_prop) (by fun_prop) hx).const_mul _
  · have hd : 0 < (μ - ν).re := by rw [sub_re]; linarith
    have hG1 := Gamma_ne_zero_of_re_pos hd
    have hG2 : Gamma (ν + 1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by
      rw [show (ν + 1 / 2 : ℂ) = ν + ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, add_re, ofReal_re]
      linarith)
    have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
    have hs2 : ((√2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 two_pos).ne'
    have n4 : (2 : ℂ) ^ ν ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]; push Not; intro h; exact absurd h two_ne_zero
    rw [tripJ_base ha hb hc h2.ne h1.ne' h3 h4 h5 h6, tripW_mid h4 hd u1 u2, tripMid, tripC,
      two_cpow_sub_half, Real.sqrt_mul two_pos.le, ofReal_mul √2,
      show ν + (μ - ν) - 1 / 2 = μ - 1 / 2 by ring, show ν + 1 / 2 + (μ - ν) = μ + 1 / 2 by ring]
    generalize hypRegSeries _ _ _ _ = F
    generalize Gamma (ν + 1 / 2) = G at *
    field_simp

theorem tripJ_big {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) (h : b + c < a) {μ ν : ℂ}
    (hμ : -(1 / 2) < μ.re) (hν : -1 < ν.re) : tripJ a b c μ ν = tripBig a b c μ ν := by
  have ha : 0 < a := by linarith
  have hbc : |b - c| < b + c := by rw [abs_lt]; constructor <;> linarith
  have u1 := tripU_big hb hc h
  have hu : 0 < tripU a b c := by linarith
  have hx : ‖((1 / tripU a b c ^ 2 : ℝ) : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_of_nonneg (by positivity), div_lt_one (by positivity)]
    exact one_lt_pow₀ u1 two_ne_zero
  refine tripJ_continue ha hb hc (R := tripBig a b c) (fun ν => ?_) (fun μ => ?_)
    (fun μ ν h3 h4 h5 h6 => ?_) hμ hν
  · unfold tripBig
    exact ((((((differentiable_cpow_exp ha (by fun_prop)).mul (differentiable_cpow_exp
      (mul_pos hb hc) (by fun_prop))).mul_const _).mul (differentiable_cpow_exp hu
        (by fun_prop)))).mul (Complex.differentiable_one_div_Gamma.comp
          (by fun_prop : Differentiable ℂ fun μ : ℂ => μ - ν))).mul
          (differentiable_hypRegSeries_param (by fun_prop) (by fun_prop) (by fun_prop) hx)
  · unfold tripBig
    exact (((((differentiable_cpow_exp two_pos (by fun_prop)).const_mul _).mul
      (differentiable_cpow_exp hu (by fun_prop)))).mul (Complex.differentiable_one_div_Gamma.comp
          (by fun_prop : Differentiable ℂ fun ν : ℂ => μ - ν))).mul
          (differentiable_hypRegSeries_param (by fun_prop) (by fun_prop) (by fun_prop) hx)
  · have hd : 0 < (μ - ν).re := by rw [sub_re]; linarith
    have hG2 : Gamma (ν + 1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by
      rw [show (ν + 1 / 2 : ℂ) = ν + ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, add_re, ofReal_re]
      linarith)
    have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
    rw [tripJ_base ha hb hc h.ne' (by linarith) h3 h4 h5 h6,
      tripW_big h4 (by rw [sub_re]; linarith) u1, tripBig, tripC, cpow_neg ((2 : ℝ) : ℂ)]
    push_cast
    generalize hypRegSeries _ _ _ _ = F
    generalize Gamma (ν + 1 / 2) = G at *
    field_simp

/-! ### DLMF 10.22.71 and 10.22.72 -/

/-- **DLMF 14.3.1** (definition): the Ferrers function of the first kind,
`𝖯^μ_ν(x) = ((1+x)/(1−x))^{μ/2}𝐅(ν+1, −ν; 1−μ; ½ − ½x)`, `−1 < x < 1`. -/
noncomputable def ferrersP (μ ν : ℂ) (x : ℝ) : ℂ :=
  (((1 + x) / (1 - x) : ℝ) : ℂ) ^ (μ / 2) *
    hypRegSeries (ν + 1) (-ν) (1 - μ) ((1 / 2 - 1 / 2 * x : ℝ) : ℂ)

/-- **DLMF 10.22.71** (`ℜμ > −½`, `ℜν > −1`, `|b − c| < a < b + c`,
`cos θ = (b² + c² − a²)/(2bc)`): `∫₀^∞ J_μ(at)J_ν(bt)J_ν(ct)t^{1−μ}dt =
(bc)^{μ−1}(sin θ)^{μ−½}/((2π)^{½}a^μ)·𝖯^{½−μ}_{ν−½}(cos θ)` (limit of `∫₀^R`). -/
theorem dlmf_10_22_71 {a b c θ : ℝ} (hb : 0 < b) (hc : 0 < c) (h1 : |b - c| < a) (h2 : a < b + c)
    (hθ : θ ∈ Ioo 0 π) (hcos : Real.cos θ = (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c)) {μ ν : ℂ}
    (hμ : -(1 / 2) < μ.re) (hν : -1 < ν.re) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R,
        besselJ μ (a * t) * besselJ ν (b * t) * besselJ ν (c * t) * (t : ℂ) ^ (1 - μ)) atTop
      (𝓝 (((b * c : ℝ) : ℂ) ^ (μ - 1) * ((Real.sin θ : ℝ) : ℂ) ^ (μ - 1 / 2) /
        ((√(2 * π) : ℝ) * (a : ℂ) ^ μ) * ferrersP (1 / 2 - μ) (ν - 1 / 2) (Real.cos θ))) := by
  have ha : 0 < a := (abs_nonneg _).trans_lt h1
  have h := tendsto_tripJ ha hb hc h2.ne h1.ne' hμ hν
  rw [tripJ_mid hb hc h1 h2 hμ hν] at h
  have hu : tripU a b c = -Real.cos θ := by
    rw [hcos, tripU, ← neg_div]; congr 1; ring
  obtain ⟨u1, u2⟩ := tripU_mid hb hc h1 h2
  rw [hu] at u1 u2
  have hs := Real.sin_pos_of_mem_Ioo hθ
  have p1 : 0 < 1 + Real.cos θ := by linarith
  have p2 : 0 < 1 - Real.cos θ := by linarith
  have hlog : Real.log (1 + Real.cos θ) + Real.log (1 - Real.cos θ) = 2 * Real.log (Real.sin θ) := by
    rw [← Real.log_mul p1.ne' p2.ne', show (1 + Real.cos θ) * (1 - Real.cos θ) = Real.sin θ ^ 2 by
      rw [Real.sin_sq]; ring, Real.log_pow]; norm_num
  have key : ((Real.sin θ : ℝ) : ℂ) ^ (μ - 1 / 2) *
      (((1 + Real.cos θ) / (1 - Real.cos θ) : ℝ) : ℂ) ^ ((1 / 2 - μ) / 2) =
      ((1 + -Real.cos θ : ℝ) : ℂ) ^ (μ - 1 / 2) := by
    rw [← sub_eq_add_neg, ofReal_cpow_exp hs, ofReal_cpow_exp (div_pos p1 p2), ofReal_cpow_exp p2,
      ← Complex.exp_add, Real.log_div p1.ne' p2.ne']
    congr 1
    have h3 : (Real.log (1 + Real.cos θ) : ℂ) + (Real.log (1 - Real.cos θ) : ℂ) =
        2 * (Real.log (Real.sin θ) : ℂ) := by exact_mod_cast congrArg ofReal hlog
    push_cast at h3 ⊢
    linear_combination (-(μ - 1 / 2) / 2) * h3
  have h' := h.congr fun R => (intervalIntegral.integral_congr (g := fun t : ℝ =>
    besselJ μ (a * t) * besselJ ν (b * t) * besselJ ν (c * t) * (t : ℂ) ^ (1 - μ))
      fun t _ => by simp only [tripJf]; ring)
  convert h' using 2
  · rw [tripMid, hu, ← key, ferrersP, cpow_neg, hypRegSeries_comm,
      show ν - 1 / 2 + 1 = ν + 1 / 2 by ring, show -(ν - 1 / 2) = 1 / 2 - ν by ring,
      show 1 - (1 / 2 - μ) = μ + 1 / 2 by ring,
      show 1 / 2 - 1 / 2 * Real.cos θ = (1 + -Real.cos θ) / 2 by ring,
      hypRegSeries_comm (1 / 2 - ν)]
    simp only [div_eq_mul_inv, mul_inv]; ring

/-- The value in 10.22.72 without the reflection formula (valid for all `ℜμ > −½`, `ℜν > −1`):
`∫₀^∞ J_μ(at)J_ν(bt)J_ν(ct)t^{1−μ}dt = (bc)^{μ−1}x^{μ−ν−1}/(a^μ2^νΓ(μ−ν))·
𝐅(½(1−μ+ν), ½(2−μ+ν); ν+1; 1/x²)`, `x = (a² − b² − c²)/(2bc)`, `a > b + c`. -/
theorem dlmf_10_22_72_reg {a b c : ℝ} (hb : 0 < b) (hc : 0 < c) (h : b + c < a) {μ ν : ℂ}
    (hμ : -(1 / 2) < μ.re) (hν : -1 < ν.re) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R,
        besselJ μ (a * t) * besselJ ν (b * t) * besselJ ν (c * t) * (t : ℂ) ^ (1 - μ)) atTop
      (𝓝 (tripBig a b c μ ν)) := by
  have ha : 0 < a := by linarith
  have hbc : |b - c| < b + c := by rw [abs_lt]; constructor <;> linarith
  have h3 := tendsto_tripJ ha hb hc h.ne' (by linarith) hμ hν
  rw [tripJ_big hb hc h hμ hν] at h3
  refine h3.congr fun R => ?_
  exact intervalIntegral.integral_congr fun t _ => by simp only [tripJf]; ring

/-- **DLMF 10.22.72** (`ℜμ > −½`, `ℜν > −1`, `a > b + c`, `cosh χ = (a² − b² − c²)/(2bc)`):
`∫₀^∞ J_μ(at)J_ν(bt)J_ν(ct)t^{1−μ}dt = (bc)^{μ−1}sin((μ−ν)π)(sinh χ)^{μ−½}/((½π³)^{½}a^μ)·
e^{(μ−½)iπ}Q^{½−μ}_{ν−½}(cosh χ)` (limit of `∫₀^R`). For `μ − ν = 1, 2, …` the function `Q` is not
defined (`Γ(ν − μ + 1) = ∞`); see `dlmf_10_22_72_reg`. -/
theorem dlmf_10_22_72 {a b c χ : ℝ} (hb : 0 < b) (hc : 0 < c) (h : b + c < a) (hχ : 0 < χ)
    (hcosh : Real.cosh χ = (a ^ 2 - b ^ 2 - c ^ 2) / (2 * b * c)) {μ ν : ℂ}
    (hμ : -(1 / 2) < μ.re) (hν : -1 < ν.re) (hn : ∀ n : ℕ, μ - ν ≠ n + 1) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R,
        besselJ μ (a * t) * besselJ ν (b * t) * besselJ ν (c * t) * (t : ℂ) ^ (1 - μ)) atTop
      (𝓝 (((b * c : ℝ) : ℂ) ^ (μ - 1) * sin ((μ - ν) * π) * ((Real.sinh χ : ℝ) : ℂ) ^ (μ - 1 / 2) /
        ((√(1 / 2 * π ^ 3) : ℝ) * (a : ℂ) ^ μ) * cexp ((μ - 1 / 2) * I * π) *
          assocLegendreQ (1 / 2 - μ) (ν - 1 / 2) (Real.cosh χ))) := by
  have h3 := dlmf_10_22_72_reg hb hc h hμ hν
  have hs : 0 < Real.sinh χ := Real.sinh_pos_iff.2 hχ
  have hC := Real.cosh_pos χ
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hs2 : ((√2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 two_pos).ne'
  -- reflection
  have hrefl : sin ((μ - ν) * π) * Gamma (1 - (μ - ν)) = π * (Gamma (μ - ν))⁻¹ := by
    have h4 := Complex.Gamma_mul_Gamma_one_sub (μ - ν)
    rw [mul_comm (π : ℂ) (μ - ν)] at h4
    by_cases h0 : sin ((μ - ν) * π) = 0
    · obtain ⟨m, hm⟩ := not_forall_not.1 (mt (sin_mul_pi_ne_zero_iff (μ - ν)).2 (not_not.2 h0))
      have hm0 : m ≤ 0 := by
        by_contra hc
        push Not at hc
        obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m - 1)
        refine hn k ?_
        rw [hm, show m = (k : ℤ) + 1 by omega]; push_cast; rfl
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -m)
      have : Gamma (μ - ν) = 0 := by
        rw [Complex.Gamma_eq_zero_iff]
        exact ⟨k, by rw [hm, show m = -(k : ℤ) by omega]; push_cast; rfl⟩
      rw [h0, this]; simp
    · have hG : Gamma (μ - ν) ≠ 0 := by
        intro e; rw [e, zero_mul] at h4
        exact div_ne_zero hπ h0 h4.symm
      field_simp at h4 ⊢
      linear_combination h4
  have key : ((Real.sinh χ : ℝ) : ℂ) ^ (μ - 1 / 2) *
      ((Real.cosh χ ^ 2 - 1 : ℝ) : ℂ) ^ ((1 / 2 - μ) / 2) = 1 := by
    have e : Real.cosh χ ^ 2 - 1 = Real.sinh χ ^ 2 := by rw [Real.cosh_sq]; ring
    rw [e, ofReal_cpow_exp hs, ofReal_cpow_exp (by positivity), ← Complex.exp_add, Real.log_pow,
      ← Complex.exp_zero]
    congr 1; push_cast; ring
  have hexp : cexp ((μ - 1 / 2) * I * π) * cexp ((1 / 2 - μ) * π * I) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring
  have hsq : ((√(1 / 2 * π ^ 3) : ℝ) : ℂ) = π * ((√π : ℝ) : ℂ) / ((√2 : ℝ) : ℂ) := by
    have e : √(1 / 2 * π ^ 3) = π * √π / √2 := by
      rw [show 1 / 2 * π ^ 3 = π ^ 2 * π / 2 by ring, Real.sqrt_div (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_sq Real.pi_pos.le]
    rw [e]; push_cast; rfl
  have h2ν : (2 : ℂ) ^ (ν - 1 / 2 + 1) = 2 ^ ν * ((√2 : ℝ) : ℂ) := by
    have e := two_cpow_sub_half (ν + 1)
    rw [show ν + 1 - 1 / 2 = ν - 1 / 2 + 1 by ring, cpow_add ν 1 two_ne_zero, cpow_one] at e
    have e2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
      rw [← ofReal_mul, Real.mul_self_sqrt two_pos.le]; norm_num
    rw [e]; field_simp; linear_combination (-1 : ℂ) * e2
  have hu : tripU a b c = Real.cosh χ := by rw [hcosh, tripU]
  have n4 : (2 : ℂ) ^ ν ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; push Not; intro h; exact absurd h two_ne_zero
  convert h3 using 2
  rw [tripBig, hu, assocLegendreQ, hsq, h2ν,
    show ν - 1 / 2 + (1 / 2 - μ) + 1 = 1 - (μ - ν) by ring,
    show (ν - 1 / 2) / 2 + (1 / 2 - μ) / 2 + 1 = (2 - (μ - ν)) / 2 by ring,
    show (ν - 1 / 2) / 2 + (1 / 2 - μ) / 2 + 1 / 2 = (1 - (μ - ν)) / 2 by ring,
    show ν - 1 / 2 + 3 / 2 = ν + 1 by ring, hypRegSeries_comm ((2 - (μ - ν)) / 2),
    show μ - ν - 1 = -(1 - (μ - ν)) by ring, cpow_neg _ (1 - (μ - ν)), cpow_neg (a : ℂ),
    cpow_neg ((2 : ℝ) : ℂ)]
  have n5 := ofReal_cpow_ne hC (1 - (μ - ν))
  have n6 := ofReal_cpow_ne (by linarith : 0 < a) μ
  generalize hypRegSeries _ _ _ _ = F
  generalize ((Real.cosh χ : ℝ) : ℂ) ^ (1 - (μ - ν)) = X at *
  generalize ((Real.cosh χ ^ 2 - 1 : ℝ) : ℂ) ^ ((1 / 2 - μ) / 2) = Y at *
  generalize ((Real.sinh χ : ℝ) : ℂ) ^ (μ - 1 / 2) = Z at *
  generalize cexp ((μ - 1 / 2) * I * π) = E1 at *
  generalize cexp ((1 / 2 - μ) * π * I) = E2 at *
  generalize Gamma (1 - (μ - ν)) = G1 at *
  generalize (Gamma (μ - ν))⁻¹ = G2 at *
  generalize sin ((μ - ν) * π) = s at *
  generalize ((b * c : ℝ) : ℂ) ^ (μ - 1) = B at *
  push_cast
  field_simp
  calc _ = B * F * ((s * G1) * (Z * Y) * (E1 * E2)) := by ring
    _ = _ := by rw [hrefl, key, hexp]; ring

end Azurite.DLMF
