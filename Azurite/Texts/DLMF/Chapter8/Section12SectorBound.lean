/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12Sector

@[expose] public section

/-!
# DLMF §8.12: 8.12.7 and 8.12.15 for complex `a` in `|ph a| ≤ π/2 − δ`

* `tendsto_cRem_zero`, `tendsto_cRem_atTop`: for `ℜa > 0` the remainder `R_K(λ)` tends to `0` as
  `λ → 0+` and as `λ → ∞` (`Q(a, aλ) → 1, 0` along the ray `ph z = ph a`, by 8.11.2–8.11.3 and
  `γ(a, z) = z^a ∫₀¹ t^{a−1} e^{−zt} dt`; `|erfc z| ≤ |e^{−z²}|` for `ℜz ≥ 0`);
* `cRho_bound`: `ρ_K = O(a^{−K−1})` (Stirling's expansion of `1/Γ*` in the sector);
* `cRem_bound`: `|R_K(λ)| ≤ C |a|^{−K} e^{−ℜa η²/2}` for `ℜa ≥ s|a|`, uniformly in `λ > 0`, by
  comparison of `dR_K/dλ` with the real function `½ erfc(±η (ℜa/2)^{1/2}) + e^{−ℜa η²/2}/(2πℜa)^{1/2}`;
* **8.12.7** (`dlmf_8_12_7_sector`): as `a → ∞` in `|ph a| ≤ π/2 − δ`, uniformly for `λ > 0`;
* **8.12.15** (`dlmf_8_12_15_sector`): `Q(a, a)` in `|ph a| ≤ π/2 − δ`.

The remaining part of DLMF's claim (`π/2 ≤ |ph a| ≤ π − δ` and complex `λ` with
`|ph λ| ≤ 2π − δ`) needs integration paths in the complex `λ`-plane.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### Limits of `Q(a, aλ)` along the ray -/

theorem mul_ofReal_mem_slitPlane {a : ℂ} (ha : 0 < a.re) {t : ℝ} (ht : 0 < t) :
    a * (t : ℂ) ∈ slitPlane := by
  left; rw [re_mul_ofReal]; positivity

theorem arg_mul_ofReal_pos (a : ℂ) {t : ℝ} (ht : 0 < t) : arg (a * (t : ℂ)) = arg a := by
  rw [mul_comm]; exact arg_ofReal_mul ht a

/-- `Γ(a, aλ) → 0` as `λ → +∞`, `ℜa > 0`. -/
theorem tendsto_incGammaUpper_ray {a : ℂ} (ha : 0 < a.re) :
    Tendsto (fun t : ℝ => incGammaUpper a (a * t)) atTop (𝓝 0) := by
  have ha0 : a ≠ 0 := fun h => by rw [h] at ha; simp at ha
  have hn : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  obtain ⟨C, hC⟩ := dlmf_8_11_3 a 0 (δ := π) Real.pi_pos le_rfl
  set c₁ := ‖a‖ ^ (a.re - 1) / Real.exp (arg a * (a - 1).im) with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hb : ∀ᶠ t : ℝ in atTop, ‖incGammaUpper a (a * t)‖ ≤
      |C| * c₁ * (t ^ (a.re - 1) * Real.exp (-a.re * t)) := by
    filter_upwards [eventually_ge_atTop (max 1 (1 / ‖a‖))] with t ht
    have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
    have ht0 : 0 < t := by linarith
    have htn : 1 ≤ ‖a‖ * t := by
      have := le_trans (le_max_right _ _) ht
      rw [div_le_iff₀ hn] at this; linarith
    have hz := mul_ofReal_mem_slitPlane ha ht0
    have hz0 := slitPlane_ne_zero hz
    have harg := arg_mul_ofReal_pos a ht0
    have hnz : ‖a * (t : ℂ)‖ = ‖a‖ * t := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    have hw : |(Complex.log (a * t)).im| ≤ 3 * π / 2 - π := by
      rw [log_im, harg]
      have := abs_arg_le_pi_div_two_iff.mpr ha.le
      linarith
    have hre : 0 ≤ (Complex.log (a * t)).re := by
      rw [log_re, hnz]; exact Real.log_nonneg htn
    have h := hC (Complex.log (a * t)) hw hre
    rw [pow_zero, div_one, incGammaRemW_log a 0 hz] at h
    have heq := dlmf_8_11_2 a 0 hz0
    rw [Finset.sum_range_zero, zero_add] at heq
    rw [heq, norm_mul, norm_mul, norm_cpow_of_ne_zero hz0, Complex.norm_exp, harg, hnz,
      Real.mul_rpow hn.le ht0.le, neg_re, re_mul_ofReal, sub_re, one_re]
    have he : 0 < Real.exp (arg a * (a - 1).im) := Real.exp_pos _
    calc ‖a‖ ^ (a.re - 1) * t ^ (a.re - 1) / Real.exp (arg a * (a - 1).im) *
          Real.exp (-(a.re * t)) * ‖incGammaRem a 0 (a * t)‖
        ≤ ‖a‖ ^ (a.re - 1) * t ^ (a.re - 1) / Real.exp (arg a * (a - 1).im) *
          Real.exp (-(a.re * t)) * |C| := by
          gcongr; exact h.trans (le_abs_self C)
      _ = |C| * c₁ * (t ^ (a.re - 1) * Real.exp (-a.re * t)) := by
          rw [hc₁, neg_mul]; field_simp
  refine squeeze_zero_norm' hb ?_
  have := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a.re - 1) a.re ha).const_mul (|C| * c₁)
  rwa [mul_zero] at this

/-- `γ(a, aλ) → 0` as `λ → 0+`, `ℜa > 0`. -/
theorem tendsto_incGammaLower_ray {a : ℂ} (ha : 0 < a.re) :
    Tendsto (fun t : ℝ => incGammaLower a (a * t)) (𝓝[>] 0) (𝓝 0) := by
  have ha0 : a ≠ 0 := fun h => by rw [h] at ha; simp at ha
  have hn : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  have hJ : Tendsto (fun t : ℝ => incGammaJ (a - 1) (a * t)) (𝓝[>] 0)
      (𝓝 (incGammaJ (a - 1) (a * ((0 : ℝ) : ℂ)))) := by
    have hc : Continuous fun t : ℝ => incGammaJ (a - 1) (a * t) :=
      (differentiable_incGammaJ (by simp; linarith)).continuous.comp (by fun_prop)
    exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hP : Tendsto (fun t : ℝ => (a * (t : ℂ)) ^ a) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun t : ℝ => ‖a‖ ^ a.re / Real.exp (arg a * a.im) * t ^ a.re) (𝓝[>] 0)
        (𝓝 (‖a‖ ^ a.re / Real.exp (arg a * a.im) * 0)) := by
      have h2 : Tendsto (fun t : ℝ => t ^ a.re) (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuous_rpow_const ha.le).tendsto 0
        rw [Real.zero_rpow ha.ne'] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact h2.const_mul _
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0 : ℝ) < t := ht
    have hz0 := slitPlane_ne_zero (mul_ofReal_mem_slitPlane ha ht0)
    rw [norm_cpow_of_ne_zero hz0, arg_mul_ofReal_pos a ht0, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht0, Real.mul_rpow hn.le ht0.le]
    ring
  have h := hP.mul hJ
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (0 : ℝ) < t := ht
  exact (incGammaLower_eq_cpow_mul (slitPlane_ne_zero (mul_ofReal_mem_slitPlane ha ht0))).symm

theorem tendsto_incGammaQ_ray_atTop {a : ℂ} (ha : 0 < a.re) :
    Tendsto (fun t : ℝ => incGammaQ a (a * t)) atTop (𝓝 0) := by
  have := (tendsto_incGammaUpper_ray ha).div_const (Gamma a)
  rwa [zero_div] at this

theorem tendsto_incGammaQ_ray_zero {a : ℂ} (ha : 0 < a.re) :
    Tendsto (fun t : ℝ => incGammaQ a (a * t)) (𝓝[>] 0) (𝓝 1) := by
  have h := ((tendsto_incGammaLower_ray ha).div_const (Gamma a)).const_sub 1
  rw [zero_div, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (0 : ℝ) < t := ht
  have := dlmf_8_2_5 ha (mul_ofReal_mem_slitPlane ha ht0)
  rw [incGammaP] at this
  linear_combination -this

/-! ### Limits of the error function term -/

theorem re_eta_mul_halfSqrt_sq (a : ℂ) {t : ℝ} (ht : 0 < t) :
    Real.exp (-(((etaR t : ℂ) * halfSqrt a) ^ 2).re) = gaussR a.re t := by
  rw [gaussR_eq ht, mul_pow, halfSqrt_sq, ← ofReal_pow, re_ofReal_mul]
  congr 1
  simp only [div_ofNat_re]
  ring

theorem norm_erfc_eta_le {a : ℂ} {t : ℝ} (ht : 1 ≤ t) :
    ‖erfc ((etaR t : ℂ) * halfSqrt a)‖ ≤ gaussR a.re t := by
  have ht0 : 0 < t := by linarith
  rw [← re_eta_mul_halfSqrt_sq a ht0]
  refine norm_erfc_le_exp ?_
  rw [re_ofReal_mul]
  exact mul_nonneg (etaR_nonneg ht0 ht) (halfSqrt_re_nonneg a)

theorem norm_erfc_neg_eta_le {a : ℂ} {t : ℝ} (ht0 : 0 < t) (ht : t ≤ 1) :
    ‖erfc (-((etaR t : ℂ) * halfSqrt a))‖ ≤ gaussR a.re t := by
  rw [← re_eta_mul_halfSqrt_sq a ht0, show ((etaR t : ℂ) * halfSqrt a) ^ 2 =
    (-((etaR t : ℂ) * halfSqrt a)) ^ 2 by ring]
  refine norm_erfc_le_exp ?_
  rw [neg_re, re_ofReal_mul]
  nlinarith [etaR_nonpos ht0 ht, halfSqrt_re_nonneg a]

theorem tendsto_erfc_eta_complex_atTop {a : ℂ} (ha : 0 < a.re) :
    Tendsto (fun t : ℝ => erfc (etaFun (t : ℂ) * halfSqrt a)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_gaussR_atTop ha)
  filter_upwards [eventually_ge_atTop 1] with t ht
  rw [etaFun_ofReal_eq (by linarith)]
  exact norm_erfc_eta_le ht

theorem tendsto_erfc_eta_complex_zero {a : ℂ} (ha : 0 < a.re) :
    Tendsto (fun t : ℝ => erfc (etaFun (t : ℂ) * halfSqrt a)) (𝓝[>] 0) (𝓝 2) := by
  have h0 : Tendsto (fun t : ℝ => erfc (-((etaR t : ℂ) * halfSqrt a))) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_gaussR_zero ha)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    exact norm_erfc_neg_eta_le ht.1 ht.2.le
  have h := h0.const_sub 2
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (0 : ℝ) < t := ht
  rw [etaFun_ofReal_eq ht0]
  have := dlmf_7_4_2 (-((etaR t : ℂ) * halfSqrt a))
  rw [neg_neg] at this
  rw [this]

/-! ### Limits of the remainder -/

theorem tendsto_prefactor_sum_complex (a : ℂ) (K : ℕ) {F : Filter ℝ}
    (hF : ∀ᶠ t in F, 0 < t) (hG : Tendsto (gaussR a.re) F (𝓝 0)) :
    Tendsto (fun t : ℝ => gaussCx a t / (2 * (Real.sqrt π : ℂ) * halfSqrt a) *
      ∑ k ∈ Finset.range K, etaC k t * a⁻¹ ^ k) F (𝓝 0) := by
  choose M hM0 hM using etaC_bounded
  set B := ∑ k ∈ Finset.range K, M k * ‖a⁻¹‖ ^ k with hB
  have hb : ∀ᶠ t in F, ‖gaussCx a t / (2 * (Real.sqrt π : ℂ) * halfSqrt a) *
      ∑ k ∈ Finset.range K, etaC k t * a⁻¹ ^ k‖ ≤
      gaussR a.re t * (‖(2 * (Real.sqrt π : ℂ) * halfSqrt a)‖⁻¹ * B) := by
    filter_upwards [hF] with t ht
    rw [norm_mul, norm_div, norm_gaussCx, div_eq_mul_inv, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (gaussR_pos _ _).le
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hM k t ht) (by positivity)
  refine squeeze_zero_norm' hb ?_
  have := hG.mul_const (‖(2 * (Real.sqrt π : ℂ) * halfSqrt a)‖⁻¹ * B)
  rwa [zero_mul] at this

theorem tendsto_cRem_atTop {a : ℂ} (ha : 0 < a.re) (K : ℕ) :
    Tendsto (cRem a K) atTop (𝓝 0) := by
  have h1 := (tendsto_incGammaQ_ray_atTop ha).sub ((tendsto_erfc_eta_complex_atTop ha).div_const 2)
  have h2 := tendsto_prefactor_sum_complex a K (eventually_gt_atTop 0) (tendsto_gaussR_atTop ha)
  have h := h1.sub h2
  simp only [zero_div, sub_zero] at h
  exact h

theorem tendsto_cRem_zero {a : ℂ} (ha : 0 < a.re) (K : ℕ) :
    Tendsto (cRem a K) (𝓝[>] 0) (𝓝 0) := by
  have h1 := (tendsto_incGammaQ_ray_zero ha).sub ((tendsto_erfc_eta_complex_zero ha).div_const 2)
  have h2 := tendsto_prefactor_sum_complex a K self_mem_nhdsWithin (tendsto_gaussR_zero ha)
  have h := h1.sub h2
  rw [show (1 : ℂ) - 2 / 2 - 0 = 0 by norm_num] at h
  exact h

/-! ### `ρ_K` -/

theorem etaEps_eq_invStirlingC (k : ℕ) : etaEps k = invStirlingC k := by
  rw [etaEps_eq, invStirlingC_eq_alt]

/-- `ρ_K = O(a^{−K−1})` in the right half-plane. -/
theorem cRho_bound (K : ℕ) :
    ∃ C R : ℝ, 0 ≤ C ∧ ∀ a : ℂ, 0 < a.re → R ≤ ‖a‖ → ‖cRho a K‖ ≤ C * ‖a‖⁻¹ ^ (K + 1) := by
  obtain ⟨C, R, h⟩ := inv_scaledGamma_expansion (δ := π / 2) (by positivity)
    (by linarith [Real.pi_pos]) (K + 1)
  refine ⟨|C|, R, abs_nonneg _, fun a ha hR => ?_⟩
  have h1 := h a (by have := abs_arg_le_pi_div_two_iff.mpr ha.le; linarith) hR
  rw [cRho]
  simp_rw [etaEps_eq_invStirlingC]
  exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))

/-! ### The remainder bound -/

/-- **The remainder estimate for complex `a`**: for `ℜa ≥ s|a|` (`s > 0`) and `|a| ≥ A`,
`|R_K(λ)| ≤ C |a|^{−K} e^{−ℜa η²/2}` uniformly in `λ > 0`. -/
theorem cRem_bound (K : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ C A : ℝ, 0 ≤ C ∧ 0 < A ∧ ∀ a : ℂ, s * ‖a‖ ≤ a.re → A ≤ ‖a‖ → ∀ t : ℝ, 0 < t →
      ‖cRem a K t‖ ≤ C * ‖a‖⁻¹ ^ K * gaussR a.re t := by
  obtain ⟨M, hM0, hM⟩ := etaC_bounded K
  obtain ⟨Ch, hCh0, hCh⟩ := h0R_bound
  obtain ⟨Cρ, R, hCρ0, hρ⟩ := cRho_bound K
  set L' := Ch * Cρ + M with hL'
  have hL'0 : 0 ≤ L' := by positivity
  refine ⟨2 * L' / Real.sqrt s, max R (max 1 (1 / s)), by positivity, by positivity,
    fun a has haA t ht => ?_⟩
  set n := ‖a‖ with hn
  set p := a.re with hp
  have hnR : R ≤ n := le_trans (le_max_left _ _) haA
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) haA
  have hn0 : 0 < n := by linarith
  have hp1 : 1 ≤ p := by
    have h1 : 1 / s ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) haA
    rw [div_le_iff₀ hs] at h1
    linarith
  have hp0 : 0 < p := by linarith
  have hsq1 : 1 ≤ Real.sqrt (2 * π * p) := by
    rw [Real.one_le_sqrt]; nlinarith [Real.pi_gt_three]
  have hinv1 : n⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
  have hpow : 0 ≤ n⁻¹ ^ K := by positivity
  set c := Real.sqrt (p / 2) with hc
  have hρa : ‖cRho a K‖ ≤ Cρ * n⁻¹ ^ K := by
    refine (hρ a hp0 hnR).trans ?_
    rw [pow_succ]
    have : n⁻¹ ^ K * n⁻¹ ≤ n⁻¹ ^ K * 1 := mul_le_mul_of_nonneg_left hinv1 hpow
    nlinarith
  have hκ : ‖halfSqrt a / (Real.sqrt π : ℂ)‖ = Real.sqrt (n / p) * Real.sqrt (p / (2 * π)) := by
    rw [norm_div, norm_halfSqrt, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), sqrt_half_div_sqrt_pi n hn0.le,
      ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp
  set B := L' * n⁻¹ ^ K * Real.sqrt (n / p) with hB
  have hB0 : 0 ≤ B := by positivity
  -- the derivative bound
  have hderiv : ∀ u, 0 < u →
      ‖-(halfSqrt a / (Real.sqrt π : ℂ) * gaussCx a u * etaDR u) *
        (h0R u * cRho a K + etaR u * etaC K u * a⁻¹ ^ K)‖ ≤
        B * (Real.sqrt (p / (2 * π)) * gaussR p u * etaDR u * (1 + |etaR u|)) := by
    intro u hu
    have hd := etaDR_pos hu
    have hg := gaussR_pos p u
    rw [norm_mul, norm_neg, norm_mul, norm_mul, hκ, norm_gaussCx, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hd]
    have hb : ‖(h0R u : ℂ) * cRho a K + etaR u * etaC K u * a⁻¹ ^ K‖ ≤
        L' * n⁻¹ ^ K * (1 + |etaR u|) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_pow, norm_inv,
        Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 := hCh u hu
      have h2 := hM u hu
      have he : |etaR u| ≤ 1 + |etaR u| := by linarith
      calc |h0R u| * ‖cRho a K‖ + |etaR u| * ‖etaC K u‖ * n⁻¹ ^ K
          ≤ (Ch * (1 + |etaR u|)) * (Cρ * n⁻¹ ^ K) + (1 + |etaR u|) * M * n⁻¹ ^ K := by
            gcongr
        _ = L' * n⁻¹ ^ K * (1 + |etaR u|) := by rw [hL']; ring
    calc Real.sqrt (n / p) * Real.sqrt (p / (2 * π)) * gaussR p u * etaDR u *
          ‖(h0R u : ℂ) * cRho a K + etaR u * etaC K u * a⁻¹ ^ K‖
        ≤ Real.sqrt (n / p) * Real.sqrt (p / (2 * π)) * gaussR p u * etaDR u *
          (L' * n⁻¹ ^ K * (1 + |etaR u|)) := by gcongr
      _ = B * (Real.sqrt (p / (2 * π)) * gaussR p u * etaDR u * (1 + |etaR u|)) := by
          rw [hB]; ring
  have hsqs : Real.sqrt (n / p) ≤ 1 / Real.sqrt s := by
    have h1s : 1 / Real.sqrt s = Real.sqrt (1 / s) := by
      rw [Real.sqrt_div' _ hs.le, Real.sqrt_one]
    rw [h1s]
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff₀ hp0 hs]
    linarith
  have hcomp : ∀ σ : ℝ, σ ^ 2 = 1 → 0 ≤ σ * etaR t →
      B * (BZ.erfc (σ * etaR t * c) / 2 + gaussR p t / Real.sqrt (2 * π * p)) ≤
        2 * L' / Real.sqrt s * n⁻¹ ^ K * gaussR p t := by
    intro σ hσ hσe
    have hc0 : 0 ≤ c := Real.sqrt_nonneg _
    have he := BZerfc_le_exp (mul_nonneg hσe hc0)
    have hexp : Real.exp (-(σ * etaR t * c) ^ 2) = gaussR p t := by
      rw [gaussR_eq ht, mul_pow, mul_pow, hσ, hc, Real.sq_sqrt (by positivity)]; ring_nf
    rw [hexp] at he
    have hg := gaussR_pos p t
    have hd : gaussR p t / Real.sqrt (2 * π * p) ≤ gaussR p t := div_le_self hg.le hsq1
    have h1 : BZ.erfc (σ * etaR t * c) / 2 + gaussR p t / Real.sqrt (2 * π * p) ≤
        2 * gaussR p t := by linarith
    have hss : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
    calc B * (BZ.erfc (σ * etaR t * c) / 2 + gaussR p t / Real.sqrt (2 * π * p))
        ≤ B * (2 * gaussR p t) := by gcongr
      _ = L' * n⁻¹ ^ K * Real.sqrt (n / p) * (2 * gaussR p t) := by rw [hB]
      _ ≤ L' * n⁻¹ ^ K * (1 / Real.sqrt s) * (2 * gaussR p t) := by gcongr
      _ = 2 * L' / Real.sqrt s * n⁻¹ ^ K * gaussR p t := by ring
  rcases le_or_gt t 1 with h1 | h1
  · -- `λ ≤ 1`: comparison from `0+`
    refine le_trans ?_ (hcomp (-1) (by norm_num) (by nlinarith [etaR_nonpos ht h1]))
    refine norm_le_of_deriv_le_zero ht (fun u hu => hasDerivAt_cRem hp0 K hu)
      (fun u hu => ((hasDerivAt_etaJ hp0 (-1) (by norm_num) hu).const_mul B))
      (fun u hu hut => ?_) (tendsto_cRem_zero hp0 K) ?_
    · refine (hderiv u hu).trans (le_of_eq ?_)
      rw [abs_of_nonpos (etaR_nonpos hu (hut.trans h1))]
      ring
    · have h1 : Tendsto (fun u => BZ.erfc (-1 * etaR u * c)) (𝓝[>] 0) (𝓝 0) := by
        refine dlmf_7_3_F1_top.comp ?_
        have := (tendsto_neg_atBot_atTop.comp tendsto_etaR_zero).atTop_mul_const
          (show 0 < c by positivity)
        refine this.congr fun u => ?_
        simp
      have h2 := ((h1.div_const 2).add ((tendsto_gaussR_zero hp0).div_const
        (Real.sqrt (2 * π * p)))).const_mul B
      rw [zero_div, zero_div, add_zero, mul_zero] at h2
      exact h2
  · -- `λ ≥ 1`: comparison from `∞`
    refine le_trans ?_ (hcomp 1 (by norm_num) (by nlinarith [etaR_nonneg ht h1.le]))
    refine norm_le_of_deriv_le_atTop (fun u hu => hasDerivAt_cRem hp0 K (by linarith))
      (fun u hu => ((hasDerivAt_etaJ hp0 1 (by norm_num) (by linarith)).const_mul B))
      (fun u hu => ?_) (tendsto_cRem_atTop hp0 K) ?_
    · have hu0 : 0 < u := by linarith
      refine (hderiv u hu0).trans (le_of_eq ?_)
      rw [abs_of_nonneg (etaR_nonneg hu0 (by linarith))]
      ring
    · have h1 : Tendsto (fun u => BZ.erfc (1 * etaR u * c)) atTop (𝓝 0) :=
        (tendsto_erfc_eta_atTop hp0).congr fun u => by rw [one_mul]
      have h2 := ((h1.div_const 2).add ((tendsto_gaussR_atTop hp0).div_const
        (Real.sqrt (2 * π * p)))).const_mul B
      rw [zero_div, zero_div, add_zero, mul_zero] at h2
      exact h2

/-! ### DLMF 8.12.7 and 8.12.15 in `|ph a| ≤ π/2 − δ` -/

theorem sin_mul_norm_le_re {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) {a : ℂ}
    (ha : |arg a| ≤ π / 2 - δ) : Real.sin δ * ‖a‖ ≤ a.re := by
  have h1 : Real.sin δ ≤ Real.cos (arg a) := by
    rw [← Real.cos_abs (arg a), ← Real.cos_pi_div_two_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ha
  rw [← Complex.norm_mul_cos_arg a, mul_comm]
  exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

/-- **DLMF 8.12.7** for complex `a → ∞` in `|ph a| ≤ π/2 − δ`, uniformly for `λ > 0`:
`S(a, η) = e^{−aη²/2}/(2πa)^{1/2} (∑_{k<K} c_k(η) a^{−k} + O(a^{−K}))`. -/
theorem dlmf_8_12_7_sector {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (K : ℕ) :
    ∃ C A : ℝ, 0 < A ∧ ∀ a : ℂ, |arg a| ≤ π / 2 - δ → A ≤ ‖a‖ → ∀ t : ℝ, 0 < t →
      ‖etaS a t - cexp (-a * etaFun t ^ 2 / 2) / (2 * π * a) ^ (1 / 2 : ℂ) *
          ∑ k ∈ Finset.range K, etaC k t * a⁻¹ ^ k‖ ≤
        C * ‖cexp (-a * etaFun t ^ 2 / 2) / (2 * π * a) ^ (1 / 2 : ℂ)‖ * ‖a‖⁻¹ ^ K := by
  have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  obtain ⟨L, A, hL0, hA, hL⟩ := cRem_bound (K + 1) hs
  obtain ⟨M, hM0, hM⟩ := etaC_bounded K
  refine ⟨L * Real.sqrt (2 * π) + M, max A 1, by positivity, fun a harg ha t ht => ?_⟩
  have hn1 : 1 ≤ ‖a‖ := le_trans (le_max_right _ _) ha
  have hn0 : 0 < ‖a‖ := by linarith
  have ha0 : a ≠ 0 := norm_pos_iff.mp hn0
  have has := sin_mul_norm_le_re hδ hδ' harg
  rw [← gaussCx_eq_cexp_eta a ht, two_pi_mul_cpow_half ha0]
  set W := gaussCx a t / (2 * (Real.sqrt π : ℂ) * halfSqrt a) with hW
  have hG := gaussR_pos a.re t
  have hπ0 : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have hWn : ‖W‖ = gaussR a.re t / (Real.sqrt (2 * π) * Real.sqrt ‖a‖) := by
    rw [hW, norm_div, norm_gaussCx, norm_mul, norm_mul, norm_halfSqrt, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hπ0, Complex.norm_ofNat]
    congr 1
    rw [Real.sqrt_div' _ (by norm_num), Real.sqrt_mul (by norm_num)]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h20 : 0 < Real.sqrt 2 := by positivity
    field_simp
    linarith
  have hsplit : etaS a t - W * ∑ k ∈ Finset.range K, etaC k t * a⁻¹ ^ k =
      cRem a (K + 1) t + W * (etaC K t * a⁻¹ ^ K) := by
    rw [cRem, Finset.sum_range_succ, ← hW]; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have h1 := hL a has (le_trans (le_max_left _ _) ha) t ht
  have h2 : ‖W * (etaC K t * a⁻¹ ^ K)‖ ≤ ‖W‖ * (M * ‖a‖⁻¹ ^ K) := by
    rw [norm_mul, norm_mul, norm_pow, norm_inv]
    gcongr
    exact hM t ht
  have hsn : 0 < Real.sqrt ‖a‖ := Real.sqrt_pos.mpr hn0
  have hsn1 : 1 ≤ Real.sqrt ‖a‖ := by rw [Real.one_le_sqrt]; exact hn1
  have h2π : 0 < Real.sqrt (2 * π) := by positivity
  have h3 : L * ‖a‖⁻¹ ^ (K + 1) * gaussR a.re t ≤ L * Real.sqrt (2 * π) * ‖W‖ * ‖a‖⁻¹ ^ K := by
    have key : ‖a‖⁻¹ ≤ (Real.sqrt ‖a‖)⁻¹ := by
      rw [inv_le_inv₀ hn0 hsn]
      calc Real.sqrt ‖a‖ ≤ Real.sqrt ‖a‖ * Real.sqrt ‖a‖ := le_mul_of_one_le_left hsn.le hsn1
        _ = ‖a‖ := Real.mul_self_sqrt hn0.le
    calc L * ‖a‖⁻¹ ^ (K + 1) * gaussR a.re t = L * ‖a‖⁻¹ ^ K * ‖a‖⁻¹ * gaussR a.re t := by ring
      _ ≤ L * ‖a‖⁻¹ ^ K * (Real.sqrt ‖a‖)⁻¹ * gaussR a.re t := by gcongr
      _ = L * Real.sqrt (2 * π) * ‖W‖ * ‖a‖⁻¹ ^ K := by rw [hWn]; field_simp
  calc ‖cRem a (K + 1) t‖ + ‖W * (etaC K t * a⁻¹ ^ K)‖
      ≤ L * ‖a‖⁻¹ ^ (K + 1) * gaussR a.re t + ‖W‖ * (M * ‖a‖⁻¹ ^ K) := add_le_add h1 h2
    _ ≤ L * Real.sqrt (2 * π) * ‖W‖ * ‖a‖⁻¹ ^ K + ‖W‖ * (M * ‖a‖⁻¹ ^ K) := by linarith
    _ = (L * Real.sqrt (2 * π) + M) * ‖W‖ * ‖a‖⁻¹ ^ K := by ring

/-- **DLMF 8.12.15** for complex `a → ∞` in `|ph a| ≤ π/2 − δ`:
`Q(a, a) = ½ + (2πa)^{−1/2} (∑_{k<K} c_k(0) a^{−k} + O(a^{−K}))`. -/
theorem dlmf_8_12_15_sector {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (K : ℕ) :
    ∃ C A : ℝ, 0 < A ∧ ∀ a : ℂ, |arg a| ≤ π / 2 - δ → A ≤ ‖a‖ →
      ‖incGammaQ a a - 1 / 2 - 1 / (2 * π * a) ^ (1 / 2 : ℂ) *
          ∑ k ∈ Finset.range K, etaC k 1 * a⁻¹ ^ k‖ ≤
        C * ‖1 / (2 * π * a) ^ (1 / 2 : ℂ)‖ * ‖a‖⁻¹ ^ K := by
  obtain ⟨C, A, hA, h⟩ := dlmf_8_12_7_sector hδ hδ' K
  refine ⟨C, A, hA, fun a harg ha => ?_⟩
  have h1 := h a harg ha 1 one_pos
  have hS : etaS a ((1 : ℝ) : ℂ) = incGammaQ a a - 1 / 2 := by
    rw [etaS, ofReal_one, mul_one, etaFun_one, zero_mul]
    rw [show erfc 0 = 1 by rw [dlmf_7_2_2, show erf 0 = 0 by simp [erf]]; ring]
  rw [hS, ofReal_one, etaFun_one] at h1
  simpa using h1

end Azurite.DLMF
