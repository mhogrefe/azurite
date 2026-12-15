/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12WLimQ

@[expose] public section

/-!
# DLMF §8.12: the limits of the remainder along the final rays

`R_K = Q − ½ erfc(η(a/2)^{1/2}) − e^{−aφ}/(2π^{1/2}(a/2)^{1/2}) ∑_{k<K} c_k a^{−k}` along

* a ray to the right with `|ph z| < π/2`: `Q → 0`, `erfc → 0`, so `R_K → 0` (`lim_right`);
* the ray to the right with `ph z = 2π`: `Q → 1 − e^{2πia}`, `erfc → 2`, so
  `R_K → −e^{2πia}` (`lim_right_two_pi`);
* a ray to the left (`ℜa > 0`): `Q → 1`, `erfc → 2`, `R_K → 0` (`lim_left`);
* an upward ray in `ℜw ≤ −2` (`ℑa > 0`): `Q → 1`, `erfc → 2`, `R_K → 0` (`lim_up`).

The error function terms are controlled by `|erfc ζ| ≤ |e^{−ζ²}|` (`ℜζ ≥ 0`) and
`e^{−ζ²} = e^{−aφ}`, with the sign of `ℜζ` from `Section12WBranch.lean`.
-/

open Complex Filter Topology Set Metric
open scoped Real Nat

namespace Azurite.DLMF

variable {a : ℂ} {K : ℕ}

/-! ### The sum of the coefficients -/

theorem sumCW_bound_strip (K : ℕ) {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a w : ℂ, 1 ≤ ‖a‖ → |w.im| ≤ 2 * π - δ₁ →
      ‖∑ k ∈ Finset.range K, etaCW k w * a⁻¹ ^ k‖ ≤ C := by
  choose C hC0 hC using fun k => etaCW_bound_strip k hδ₁
  refine ⟨∑ k ∈ Finset.range K, C k, Finset.sum_nonneg fun k _ => hC0 k, fun a w ha hw => ?_⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_pow, norm_inv]
  have h1 : ‖a‖⁻¹ ^ k ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ha)
  calc ‖etaCW k w‖ * ‖a‖⁻¹ ^ k ≤ C k * 1 :=
        mul_le_mul (hC k w hw).1 h1 (by positivity) (hC0 k)
    _ = C k := mul_one _

theorem sumCW_bound_left (K : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ a w : ℂ, 1 ≤ ‖a‖ → w.re ≤ -2 →
      ‖∑ k ∈ Finset.range K, etaCW k w * a⁻¹ ^ k‖ ≤ C * (1 + |w.im|) ^ N := by
  choose C N hC0 hC using fun k => etaCW_bound_left k
  refine ⟨∑ k ∈ Finset.range K, C k, (Finset.range K).sup N,
    Finset.sum_nonneg fun k _ => hC0 k, fun a w ha hw => ?_⟩
  have hw1 : 1 ≤ 1 + |w.im| := by linarith [abs_nonneg w.im]
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [norm_mul, norm_pow, norm_inv]
  have h1 : ‖a‖⁻¹ ^ k ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ha)
  calc ‖etaCW k w‖ * ‖a‖⁻¹ ^ k ≤ C k * (1 + |w.im|) ^ N k * 1 :=
        mul_le_mul (hC k w hw) h1 (by positivity) (by have := hC0 k; positivity)
    _ ≤ C k * (1 + |w.im|) ^ (Finset.range K).sup N := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw1 (Finset.le_sup hk)) (hC0 k)

/-! ### The error function term -/

theorem norm_gaussEW_eq_exp_sq {w : ℂ} (hw : w ∈ etaOm) :
    ‖gaussEW a w‖ = Real.exp (-((etaW w * halfSqrt a) ^ 2).re) := by
  rw [gaussEW_eq_exp_etaW hw, Complex.norm_exp, neg_re]

theorem norm_erfc_le_gaussEW {w : ℂ} (hw : w ∈ etaOm) (hre : 0 ≤ (etaW w * halfSqrt a).re) :
    ‖erfc (etaW w * halfSqrt a)‖ ≤ ‖gaussEW a w‖ := by
  rw [norm_gaussEW_eq_exp_sq hw]
  exact norm_erfc_le_exp hre

theorem norm_erfc_sub_two_le_gaussEW {w : ℂ} (hw : w ∈ etaOm)
    (hre : (etaW w * halfSqrt a).re ≤ 0) :
    ‖erfc (etaW w * halfSqrt a) - 2‖ ≤ ‖gaussEW a w‖ := by
  have h1 := dlmf_7_4_2 (-(etaW w * halfSqrt a))
  rw [neg_neg] at h1
  rw [h1, show (2 : ℂ) - erfc (-(etaW w * halfSqrt a)) - 2 = -erfc (-(etaW w * halfSqrt a)) by ring,
    norm_neg, norm_gaussEW_eq_exp_sq hw]
  have := norm_erfc_le_exp (z := -(etaW w * halfSqrt a)) (by rw [neg_re]; linarith)
  rwa [neg_sq] at this

/-! ### Decay of the Gaussian factor against polynomial growth -/

theorem tendsto_exp_neg_mul_pow {κ : ℝ} (hκ : 0 < κ) (c₀ c₁ : ℝ) (N : ℕ) :
    Tendsto (fun t : ℝ => Real.exp (-(κ * t - c₀)) * (c₁ + t) ^ N) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => (κ * t) ^ N * Real.exp (-(κ * t))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp (tendsto_id.const_mul_atTop hκ)
  have h2 : Tendsto (fun t : ℝ => Real.exp c₀ * (2 / κ) ^ N *
      ((κ * t) ^ N * Real.exp (-(κ * t)))) atTop (𝓝 0) := by
    simpa using h1.const_mul (Real.exp c₀ * (2 / κ) ^ N)
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [eventually_ge_atTop (-c₁)] with t ht
    have : 0 ≤ c₁ + t := by linarith
    positivity
  · filter_upwards [eventually_ge_atTop (max 0 |c₁|), eventually_ge_atTop (-c₁)] with t ht ht'
    have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
    have htc : |c₁| ≤ t := le_trans (le_max_right _ _) ht
    have h0 : 0 ≤ c₁ + t := by linarith
    have hle : c₁ + t ≤ 2 * t := by linarith [le_abs_self c₁]
    have he : Real.exp (-(κ * t - c₀)) = Real.exp c₀ * Real.exp (-(κ * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpow : (2 * t) ^ N = (2 / κ) ^ N * (κ * t) ^ N := by
      rw [← mul_pow]; congr 1; field_simp
    rw [he]
    calc Real.exp c₀ * Real.exp (-(κ * t)) * (c₁ + t) ^ N
        ≤ Real.exp c₀ * Real.exp (-(κ * t)) * (2 * t) ^ N := by gcongr
      _ = _ := by rw [hpow]; ring

/-- If `Fr ≥ κt − c₀` along the path and the coefficient sum grows at most polynomially, then
`e^{−aφ} ∑ c_k a^{−k} → 0`. -/
theorem tendsto_gauss_sum (ha : a ≠ 0) (hA : 1 ≤ ‖a‖) {u ψ : ℝ → ℝ} {S : ℝ → ℂ}
    {κ c₀ c₁ C : ℝ} {N : ℕ} (hκ : 0 < κ)
    (hF : ∀ t : ℝ, 0 ≤ t → κ * t - c₀ ≤ Fr (arg a) (u t) (ψ t))
    (hS : ∀ t : ℝ, 0 ≤ t → ‖S t‖ ≤ C * (c₁ + t) ^ N) :
    Tendsto (fun t : ℝ => gaussEW a (wOf (arg a) (u t) (ψ t)) * S t) atTop (𝓝 0) := by
  have h1 := (tendsto_exp_neg_mul_pow hκ c₀ c₁ N).const_mul C
  rw [mul_zero] at h1
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_ge_atTop (max 0 (c₀ / κ))] with t ht
  have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
  have htκ : c₀ / κ ≤ t := le_trans (le_max_right _ _) ht
  rw [div_le_iff₀ hκ] at htκ
  have hF' := hF t ht0
  have hF0 : 0 ≤ κ * t - c₀ := by linarith
  rw [norm_mul, norm_gaussEW_wOf ha]
  have he : Real.exp (-(‖a‖ * Fr (arg a) (u t) (ψ t))) ≤ Real.exp (-(κ * t - c₀)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc Real.exp (-(‖a‖ * Fr (arg a) (u t) (ψ t))) * ‖S t‖
      ≤ Real.exp (-(κ * t - c₀)) * (C * (c₁ + t) ^ N) :=
        mul_le_mul he (hS t ht0) (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by ring

theorem tendsto_gaussEW_zero (ha : a ≠ 0) (hA : 1 ≤ ‖a‖) {u ψ : ℝ → ℝ} {κ c₀ : ℝ} (hκ : 0 < κ)
    (hF : ∀ t : ℝ, 0 ≤ t → κ * t - c₀ ≤ Fr (arg a) (u t) (ψ t)) :
    Tendsto (fun t : ℝ => ‖gaussEW a (wOf (arg a) (u t) (ψ t))‖) atTop (𝓝 0) := by
  have h := tendsto_gauss_sum ha hA (S := fun _ => 1) (C := 1) (c₁ := 0) (N := 0) hκ hF
    (fun t _ => by simp)
  have := h.norm
  simpa using this

/-! ### Assembling the limit -/

theorem tendsto_etaRW_of {γ : ℝ → ℂ} {Q₀ E₀ : ℂ}
    (hQ : Tendsto (fun t => etaQU a (γ t)) atTop (𝓝 Q₀))
    (hE : Tendsto (fun t => erfc (etaW (γ t) * halfSqrt a)) atTop (𝓝 E₀))
    (hG : Tendsto (fun t => gaussEW a (γ t) * ∑ k ∈ Finset.range K, etaCW k (γ t) * a⁻¹ ^ k)
      atTop (𝓝 0)) :
    Tendsto (fun t => etaRW a K (γ t)) atTop (𝓝 (Q₀ - E₀ / 2)) := by
  have h := (hQ.sub (hE.div_const 2)).sub (hG.div_const (2 * (Real.sqrt π : ℂ) * halfSqrt a))
  rw [zero_div, sub_zero] at h
  refine h.congr fun t => ?_
  rw [etaRW, etaSW]; ring

theorem tendsto_erfc_zero {γ : ℝ → ℂ} (hΩ : ∀ᶠ t in atTop, γ t ∈ etaOm)
    (hre : ∀ᶠ t in atTop, 0 ≤ (etaW (γ t) * halfSqrt a).re)
    (hg : Tendsto (fun t => ‖gaussEW a (γ t)‖) atTop (𝓝 0)) :
    Tendsto (fun t => erfc (etaW (γ t) * halfSqrt a)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ hg
  filter_upwards [hΩ, hre] with t h1 h2 using norm_erfc_le_gaussEW h1 h2

theorem tendsto_erfc_two {γ : ℝ → ℂ} (hΩ : ∀ᶠ t in atTop, γ t ∈ etaOm)
    (hre : ∀ᶠ t in atTop, (etaW (γ t) * halfSqrt a).re ≤ 0)
    (hg : Tendsto (fun t => ‖gaussEW a (γ t)‖) atTop (𝓝 0)) :
    Tendsto (fun t => erfc (etaW (γ t) * halfSqrt a)) atTop (𝓝 2) := by
  have h0 : Tendsto (fun t => erfc (etaW (γ t) * halfSqrt a) - 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [hΩ, hre] with t h1 h2 using norm_erfc_sub_two_le_gaussEW h1 h2
  have := h0.add_const 2
  simpa using this

end Azurite.DLMF
