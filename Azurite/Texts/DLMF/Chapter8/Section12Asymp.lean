/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12Main

@[expose] public section

/-!
# DLMF §8.12: the remainder estimate for real `a`

* Limits: `R_K → 0` as `λ → 0+` and as `λ → ∞` (`tendsto_etaRem_zero`, `tendsto_etaRem_atTop`).
* `ρ_K = O(a^{−K−1/2})` (`etaRho_bound`): with `P(a, aλ)`, `V = R_K + ρ_K Γ*(a) P` has
  `|dV/dλ| ≤ M a^{−K} (a/2π)^{1/2} e^{−aη²/2} η′ |η|`, which integrates to `2M a^{−K}/(2πa)^{1/2}`
  over `(0, ∞)`, while `V(0+) = 0`, `V(∞) = ρ_K Γ*(a)`.
* `|R_K(λ)| ≤ L a^{−K} e^{−aη²/2}` (`etaRem_bound`): comparison with
  `L a^{−K} (½ erfc(|η| (a/2)^{1/2}) + e^{−aη²/2}/(2πa)^{1/2})` on each side of `λ = 1`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### The real incomplete gamma functions -/

theorem incGammaLowerR_add_upperR {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    incGammaLowerR a x + incGammaUpperR a x = Real.Gamma a := by
  have h := dlmf_8_2_3 (a := (a : ℂ)) (by simpa using ha) (z := (x : ℂ)) (ofReal_mem_slitPlane.mpr hx)
  rw [incGammaLower_ofReal a hx, incGammaUpper_ofReal a hx.le, Complex.Gamma_ofReal] at h
  exact_mod_cast h

theorem incGammaLowerR_le {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    |incGammaLowerR a x| ≤ x ^ a / a := by
  have hint : IntervalIntegrable (fun t : ℝ => t ^ (a - 1)) volume 0 x :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hval : ∫ t in (0 : ℝ)..x, t ^ (a - 1) = x ^ a / a := by
    rw [integral_rpow (Or.inl (by linarith))]
    simp [Real.zero_rpow ha.ne']
  rw [incGammaLowerR, ← hval]
  refine (intervalIntegral.abs_integral_le_integral_abs hx.le).trans ?_
  refine intervalIntegral.integral_mono_on hx.le ?_ hint fun t ht => ?_
  · refine (hint.mul_continuousOn (Real.continuous_exp.comp continuous_neg).continuousOn).abs
  · have ht0 : 0 ≤ t := ht.1
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht0 _), abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht0 _)
      (Real.exp_le_one_iff.mpr (by linarith))

theorem tendsto_incGammaLowerR_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (incGammaLowerR a) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun x : ℝ => x ^ a / a) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto.div_const a)
    simpa [Real.zero_rpow ha.ne'] using this.mono_left nhdsWithin_le_nhds
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun x => abs_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with x hx using incGammaLowerR_le ha hx

theorem tendsto_incGammaUpperR_atTop (a : ℝ) : Tendsto (incGammaUpperR a) atTop (𝓝 0) := by
  have h := (Complex.continuous_re.tendsto 0).comp (tendsto_incGammaUpper_atTop (a : ℂ))
  simp only [Complex.zero_re] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp [incGammaUpper_ofReal a hx.le]

/-- `P(a, aλ)` in real form. -/
noncomputable def etaPR (a t : ℝ) : ℝ := incGammaLowerR a (a * t) / Real.Gamma a

theorem etaSR_eq {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    etaSR a t = 1 - etaPR a t - BZ.erfc (etaR t * Real.sqrt (a / 2)) / 2 := by
  have h := incGammaLowerR_add_upperR ha (mul_pos ha ht)
  have hG := (Real.Gamma_pos_of_pos ha).ne'
  rw [etaSR, etaPR]
  field_simp
  linarith

theorem hasDerivAt_etaPR {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (etaPR a)
      (Real.sqrt (a / (2 * π)) * gaussR a t * etaDR t * h0R t / gammaStarR a) t := by
  have hQ : HasDerivAt (fun s => incGammaUpperR a (a * s))
      (-((a * t) ^ (a - 1) * Real.exp (-(a * t))) * a) t :=
    (hasDerivAt_incGammaUpperR a (mul_pos ha ht)).comp t
      ((hasDerivAt_id' t).const_mul a |>.congr_deriv (by ring))
  have h := (hQ.const_sub (Real.Gamma a)).div_const (Real.Gamma a)
  have hev : (fun s => (Real.Gamma a - incGammaUpperR a (a * s)) / Real.Gamma a) =ᶠ[𝓝 t]
      etaPR a := by
    filter_upwards [lt_mem_nhds ht] with s hs
    rw [etaPR, ← incGammaLowerR_add_upperR ha (mul_pos ha hs)]; ring
  refine (h.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hd := density_eq ha ht
  rw [← etaDR_mul_h0R ht] at hd
  rw [neg_mul, neg_neg, hd]
  ring

theorem tendsto_etaPR_zero {a : ℝ} (ha : 0 < a) : Tendsto (etaPR a) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => a * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun t : ℝ => a * t) (𝓝 0) (𝓝 0) := by
        have := (tendsto_const_nhds (x := a)).mul (tendsto_id (x := 𝓝 (0 : ℝ)))
        simpa using this
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos ha ht
  have := ((tendsto_incGammaLowerR_zero ha).comp h1).div_const (Real.Gamma a)
  rw [zero_div] at this
  exact this

theorem tendsto_etaPR_atTop {a : ℝ} (ha : 0 < a) : Tendsto (etaPR a) atTop (𝓝 1) := by
  have h1 := (tendsto_incGammaUpperR_atTop a).comp (tendsto_id.const_mul_atTop ha)
  have hG := (Real.Gamma_pos_of_pos ha).ne'
  have h2 := (h1.const_sub (Real.Gamma a)).div_const (Real.Gamma a)
  rw [sub_zero, div_self hG] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [Function.comp, id]
  rw [etaPR, ← incGammaLowerR_add_upperR ha (mul_pos ha ht)]; ring

theorem tendsto_erfc_eta_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => BZ.erfc (etaR t * Real.sqrt (a / 2))) (𝓝[>] 0) (𝓝 2) :=
  dlmf_7_3_F1_bot.comp (tendsto_etaR_zero.atBot_mul_const (by positivity))

theorem tendsto_erfc_eta_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => BZ.erfc (etaR t * Real.sqrt (a / 2))) atTop (𝓝 0) :=
  dlmf_7_3_F1_top.comp (tendsto_etaR_atTop.atTop_mul_const (by positivity))

theorem tendsto_etaSR_zero {a : ℝ} (ha : 0 < a) : Tendsto (etaSR a) (𝓝[>] 0) (𝓝 0) := by
  have h := ((tendsto_etaPR_zero ha).const_sub 1).sub ((tendsto_erfc_eta_zero ha).div_const 2)
  rw [show (1 : ℝ) - 0 - 2 / 2 = 0 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [etaSR_eq ha ht]

theorem tendsto_etaSR_atTop {a : ℝ} (ha : 0 < a) : Tendsto (etaSR a) atTop (𝓝 0) := by
  have h := ((tendsto_etaPR_atTop ha).const_sub 1).sub ((tendsto_erfc_eta_atTop ha).div_const 2)
  rw [show (1 : ℝ) - 1 - 0 / 2 = 0 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [etaSR_eq ha ht]

/-- `c_k` is bounded on `λ > 0`. -/
theorem etaC_bounded (k : ℕ) : ∃ M, 0 ≤ M ∧ ∀ t : ℝ, 0 < t → ‖etaC k t‖ ≤ M := by
  choose M hM using fun j => etaQ_bounded j
  refine ⟨∑ j ∈ Finset.range (k + 1), ‖etaEps (k - j)‖ * |M j|, by positivity, fun t ht => ?_⟩
  unfold etaC
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM j t ht).trans (le_abs_self _)) (norm_nonneg _)

theorem tendsto_prefactor_sum {a : ℝ} (_ha : 0 < a) (K : ℕ) {F : Filter ℝ}
    (hF : ∀ᶠ t in F, 0 < t) (hG : Tendsto (gaussR a) F (𝓝 0)) :
    Tendsto (fun t => ((gaussR a t / Real.sqrt (2 * π * a) : ℝ) : ℂ) *
      ∑ k ∈ Finset.range K, etaC k t * (a : ℂ)⁻¹ ^ k) F (𝓝 0) := by
  choose M hM0 hM using fun k => etaC_bounded k
  set B := ∑ k ∈ Finset.range K, M k * ‖(a : ℂ)⁻¹‖ ^ k
  have hlim : Tendsto (fun t => gaussR a t / Real.sqrt (2 * π * a) * B) F (𝓝 0) := by
    simpa using (hG.div_const _).mul_const B
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hF] with t ht
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (gaussR_pos a t).le (Real.sqrt_nonneg _))]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (gaussR_pos a t).le (Real.sqrt_nonneg _))
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hM k t ht) (by positivity)

theorem tendsto_etaRem_zero {a : ℝ} (ha : 0 < a) (K : ℕ) :
    Tendsto (etaRem a K) (𝓝[>] 0) (𝓝 0) := by
  have h1 := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_etaSR_zero ha)
  have h2 := tendsto_prefactor_sum ha K self_mem_nhdsWithin (tendsto_gaussR_zero ha)
  rw [ofReal_zero] at h1
  have h := h1.sub h2
  rw [sub_zero] at h
  exact h

theorem tendsto_etaRem_atTop {a : ℝ} (ha : 0 < a) (K : ℕ) :
    Tendsto (etaRem a K) atTop (𝓝 0) := by
  have h1 := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_etaSR_atTop ha)
  have h2 := tendsto_prefactor_sum ha K (eventually_gt_atTop 0) (tendsto_gaussR_atTop ha)
  rw [ofReal_zero] at h1
  have h := h1.sub h2
  rw [sub_zero] at h
  exact h

/-! ### Comparison lemmas -/

theorem norm_le_of_deriv_le_zero {f fd : ℝ → ℂ} {J J' : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : ∀ s, 0 < s → HasDerivAt f (fd s) s) (hJ : ∀ s, 0 < s → HasDerivAt J (J' s) s)
    (hb : ∀ s, 0 < s → s ≤ t → ‖fd s‖ ≤ J' s) (hf0 : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hJ0 : Tendsto J (𝓝[>] 0) (𝓝 0)) : ‖f t‖ ≤ J t := by
  have key : ∀ᶠ u in 𝓝[>] (0 : ℝ), ‖f t‖ ≤ ‖f u‖ + (J t - J u) := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT ht] with u hu hut
    exact norm_le_of_deriv_le hut.2.le (fun s hs => hf s (lt_of_lt_of_le hu hs.1))
      (fun s hs => hJ s (lt_of_lt_of_le hu hs.1))
      (fun s hs => hb s (lt_of_lt_of_le hu hs.1) hs.2)
  have h0n : Tendsto (fun u => ‖f u‖) (𝓝[>] 0) (𝓝 0) := by simpa using hf0.norm
  have hlim : Tendsto (fun u => ‖f u‖ + (J t - J u)) (𝓝[>] 0) (𝓝 (0 + (J t - 0))) :=
    h0n.add (hJ0.const_sub (J t))
  simpa using ge_of_tendsto hlim key

theorem norm_le_of_deriv_le_atTop {f fd : ℝ → ℂ} {J J' : ℝ → ℝ} {t : ℝ}
    (hf : ∀ s, t ≤ s → HasDerivAt f (fd s) s) (hJ : ∀ s, t ≤ s → HasDerivAt J (J' s) s)
    (hb : ∀ s, t ≤ s → ‖fd s‖ ≤ -J' s) (hf0 : Tendsto f atTop (𝓝 0))
    (hJ0 : Tendsto J atTop (𝓝 0)) : ‖f t‖ ≤ J t := by
  have key : ∀ᶠ v in atTop, ‖f t‖ ≤ ‖f v‖ + (J t - J v) := by
    filter_upwards [eventually_ge_atTop t] with v hv
    exact norm_le_of_deriv_le_rev hv (fun s hs => hf s hs.1) (fun s hs => hJ s hs.1)
      (fun s hs => hb s hs.1)
  have h0n : Tendsto (fun v => ‖f v‖) atTop (𝓝 0) := by simpa using hf0.norm
  have hlim : Tendsto (fun v => ‖f v‖ + (J t - J v)) atTop (𝓝 (0 + (J t - 0))) :=
    h0n.add (hJ0.const_sub (J t))
  simpa using ge_of_tendsto hlim key

/-! ### `ρ_K` -/

/-- `V = R_K + ρ_K Γ*(a) P(a, aλ)`. -/
noncomputable def etaV (a : ℝ) (K : ℕ) (t : ℝ) : ℂ :=
  etaRem a K t + etaRho a K * gammaStarR a * etaPR a t

theorem hasDerivAt_etaV {a : ℝ} (ha : 0 < a) (K : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (etaV a K)
      (-((Real.sqrt (a / (2 * π)) * gaussR a t * etaDR t : ℝ) : ℂ) *
        (etaR t * etaC K t * (a : ℂ)⁻¹ ^ K)) t := by
  have h := (hasDerivAt_etaRem ha K ht).add
    ((hasDerivAt_etaPR ha ht).ofReal_comp.const_mul (etaRho a K * gammaStarR a))
  refine h.congr_deriv ?_
  have hgs : ((gammaStarR a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (gammaStarR_pos ha).ne'
  push_cast
  field_simp
  ring

/-- The weight `(a/2π)^{1/2} e^{−aη²/2} η′ |η|` integrated against `e^{−aη²/2}/a`. -/
theorem hasDerivAt_gauss_div (a : ℝ) {t : ℝ} (ht : 0 < t) (C : ℝ) :
    HasDerivAt (fun s => C * gaussR a s / a)
      (C * (-a * (etaR t * etaDR t) * gaussR a t) / a) t :=
  ((hasDerivAt_gaussR a ht).const_mul C).div_const a

/-- **`ρ_K` is small**: `‖ρ_K‖ Γ*(a) ≤ 2 M a^{−K}/(2πa)^{1/2}` with `M = sup |c_K|`. -/
theorem etaRho_bound {a : ℝ} (ha : 0 < a) (K : ℕ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t : ℝ, 0 < t → ‖etaC K t‖ ≤ M) :
    ‖etaRho a K‖ * gammaStarR a ≤ 2 * M * a⁻¹ ^ K / Real.sqrt (2 * π * a) := by
  set r := Real.sqrt (a / (2 * π)) with hr
  set B := M * a⁻¹ ^ K * r with hB
  have hB0 : 0 ≤ B := by positivity
  have hderiv_bound : ∀ s, 0 < s →
      ‖-((r * gaussR a s * etaDR s : ℝ) : ℂ) * (etaR s * etaC K s * (a : ℂ)⁻¹ ^ K)‖ ≤
        B * |etaR s| * etaDR s * gaussR a s := by
    intro s hs
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by have := etaDR_pos hs; have := gaussR_pos a s; positivity),
      norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
    have := hM s hs
    have hd := (etaDR_pos hs).le
    have hg := (gaussR_pos a s).le
    calc r * gaussR a s * etaDR s * (|etaR s| * ‖etaC K s‖ * a⁻¹ ^ K)
        ≤ r * gaussR a s * etaDR s * (|etaR s| * M * a⁻¹ ^ K) := by gcongr
      _ = B * |etaR s| * etaDR s * gaussR a s := by rw [hB]; ring
  -- `(0, 1]`
  have hV1 : ‖etaV a K 1‖ ≤ B * gaussR a 1 / a := by
    refine norm_le_of_deriv_le_zero one_pos (fun s hs => hasDerivAt_etaV ha K hs)
      (fun s hs => hasDerivAt_gauss_div a hs B) (fun s hs hs1 => ?_) ?_ ?_
    · refine (hderiv_bound s hs).trans (le_of_eq ?_)
      rw [abs_of_nonpos (etaR_nonpos hs hs1)]
      field_simp
    · have h1 := tendsto_etaRem_zero ha K
      have h2 := ((Complex.continuous_ofReal.tendsto 0).comp (tendsto_etaPR_zero ha)).const_mul
        (etaRho a K * gammaStarR a)
      rw [ofReal_zero, mul_zero] at h2
      have h := h1.add h2
      rw [add_zero] at h
      exact h
    · simpa using ((tendsto_gaussR_zero ha).const_mul B).div_const a
  -- `[1, T]`
  have hVT : ∀ T, 1 ≤ T → ‖etaV a K T‖ ≤ ‖etaV a K 1‖ + B * (gaussR a 1 - gaussR a T) / a := by
    intro T hT
    have h := norm_le_of_deriv_le (f := etaV a K) (J := fun s => -(B * gaussR a s / a))
      (J' := fun s => -(B * (-a * (etaR s * etaDR s) * gaussR a s) / a)) hT
      (fun s hs => hasDerivAt_etaV ha K (by linarith [hs.1]))
      (fun s hs => (hasDerivAt_gauss_div a (by linarith [hs.1]) B).neg)
      (fun s hs => by
        have hs0 : 0 < s := by linarith [hs.1]
        refine (hderiv_bound s hs0).trans (le_of_eq ?_)
        rw [abs_of_nonneg (etaR_nonneg hs0 hs.1)]
        field_simp)
    refine h.trans (le_of_eq ?_)
    ring
  have hlim : Tendsto (etaV a K) atTop (𝓝 (etaRho a K * gammaStarR a)) := by
    have h1 := tendsto_etaRem_atTop ha K
    have h2 := ((Complex.continuous_ofReal.tendsto 1).comp (tendsto_etaPR_atTop ha)).const_mul
      (etaRho a K * gammaStarR a)
    rw [ofReal_one, mul_one] at h2
    have h := h1.add h2
    rw [zero_add] at h
    exact h
  have hbound : ∀ᶠ T in atTop, ‖etaV a K T‖ ≤ 2 * (B / a) := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    refine (hVT T hT).trans ?_
    rw [gaussR_one] at hV1 ⊢
    have := gaussR_pos a T
    have : B * (1 - gaussR a T) / a ≤ B / a := by
      apply div_le_div_of_nonneg_right _ ha.le
      nlinarith
    rw [mul_one] at hV1
    linarith
  have := le_of_tendsto hlim.norm hbound
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (gammaStarR_pos ha)] at this
  refine this.trans (le_of_eq ?_)
  have hsq := sqrt_two_pi_mul_mul_sqrt ha
  have hs0 : 0 < Real.sqrt (2 * π * a) := by positivity
  have hra : r / a = 1 / Real.sqrt (2 * π * a) := by
    rw [div_eq_div_iff ha.ne' hs0.ne', hr]; linarith [hsq]
  calc 2 * (B / a) = 2 * M * a⁻¹ ^ K * (r / a) := by rw [hB]; ring
    _ = 2 * M * a⁻¹ ^ K / Real.sqrt (2 * π * a) := by rw [hra]; ring

/-! ### `Γ*(a) ≥ 1/2` for large `a` -/

theorem invStirlingC_zero : invStirlingC 0 = 1 := by
  rw [invStirlingC, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, BZ.stirlingCoeff_zero]
  simp

/-- The real form of the expansion of `1/Γ*(a)`. -/
theorem inv_gammaStarR_expansion (M : ℕ) :
    ∃ C R : ℝ, 0 < R ∧ ∀ a : ℝ, R ≤ a →
      ‖((gammaStarR a)⁻¹ : ℂ) - ∑ j ∈ Finset.range M, invStirlingC j * (a : ℂ)⁻¹ ^ j‖ ≤
        C * a⁻¹ ^ M := by
  obtain ⟨C, R, hCR⟩ := inv_scaledGamma_expansion (δ := π) Real.pi_pos le_rfl M
  refine ⟨C, max R 1, by positivity, fun a ha => ?_⟩
  have ha0 : 0 < a := by linarith [le_max_right R 1]
  have h := hCR a (by simp [Complex.arg_ofReal_of_nonneg ha0.le])
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]; linarith [le_max_left R 1])
  rw [scaledGamma_ofReal ha0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0] at h
  exact h

theorem gammaStarR_ge_half : ∃ A : ℝ, 0 < A ∧ ∀ a : ℝ, A ≤ a → 1 / 2 ≤ gammaStarR a := by
  obtain ⟨C, R, hR, h⟩ := inv_gammaStarR_expansion 1
  refine ⟨max R (max C 1), by positivity, fun a ha => ?_⟩
  have ha0 : 0 < a := by linarith [le_max_right R (max C 1), le_max_right C 1]
  have h1 := h a (le_trans (le_max_left _ _) ha)
  rw [Finset.sum_range_one, invStirlingC_zero, pow_zero, mul_one, pow_one] at h1
  have hC : C * a⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one ha0]
    linarith [le_max_left C 1, le_max_right R (max C 1)]
  have hgs := gammaStarR_pos ha0
  have h2 : (gammaStarR a)⁻¹ ≤ 2 := by
    have := (norm_sub_norm_le _ _).trans (h1.trans hC)
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hgs, norm_one] at this
    linarith
  rw [inv_le_comm₀ hgs (by norm_num)] at h2
  linarith

/-! ### The remainder bound -/

theorem BZerfc_le_exp {x : ℝ} (hx : 0 ≤ x) : BZ.erfc x ≤ Real.exp (-x ^ 2) := by
  have h := norm_erfc_le_exp (z := (x : ℂ)) (by simpa using hx)
  rw [erfc_ofReal, Complex.norm_real, Real.norm_eq_abs] at h
  refine (le_abs_self _).trans (h.trans (le_of_eq ?_))
  congr 1
  rw [← ofReal_pow, ofReal_re]

/-- The comparison function `½ erfc(σ η (a/2)^{1/2}) + e^{−aη²/2}/(2πa)^{1/2}` and its
derivative. -/
theorem hasDerivAt_etaJ {a : ℝ} (ha : 0 < a) (σ : ℝ) (hσ : σ ^ 2 = 1) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => BZ.erfc (σ * etaR s * Real.sqrt (a / 2)) / 2 +
        gaussR a s / Real.sqrt (2 * π * a))
      (-(Real.sqrt (a / (2 * π)) * gaussR a t * etaDR t * (σ + etaR t))) t := by
  set c := Real.sqrt (a / 2) with hc
  have hE : HasDerivAt (fun s => BZ.erfc (σ * etaR s * c))
      (-(2 / Real.sqrt π * Real.exp (-(σ * etaR t * c) ^ 2)) * (σ * etaDR t * c)) t :=
    (hasDerivAt_BZ_erfc _).comp t (((hasDerivAt_etaR ht).const_mul σ).mul_const c)
  have h := (hE.div_const 2).add ((hasDerivAt_gaussR a ht).div_const (Real.sqrt (2 * π * a)))
  refine h.congr_deriv ?_
  have hc2 : c ^ 2 = a / 2 := Real.sq_sqrt (by positivity)
  have hexp : Real.exp (-(σ * etaR t * c) ^ 2) = gaussR a t := by
    rw [gaussR_eq ht, mul_pow, mul_pow, hσ, hc2]; ring_nf
  have hsq : c / Real.sqrt π = Real.sqrt (a / (2 * π)) := sqrt_half_div_sqrt_pi a ha.le
  have hpi : 0 < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have hs0 : 0 < Real.sqrt (2 * π * a) := by positivity
  have hra : a / Real.sqrt (2 * π * a) = Real.sqrt (a / (2 * π)) := by
    rw [div_eq_iff hs0.ne', mul_comm]; exact (sqrt_two_pi_mul_mul_sqrt ha).symm
  have hq : a / Real.sqrt (2 * π * a) = c / Real.sqrt π := hra.trans hsq.symm
  rw [hexp, ← hsq, show -a * (etaR t * etaDR t) * gaussR a t / Real.sqrt (2 * π * a) =
    -(a / Real.sqrt (2 * π * a)) * (etaR t * etaDR t) * gaussR a t by ring, hq]
  field_simp
  ring

/-- **The remainder estimate**: `|R_K(λ)| ≤ L a^{−K} e^{−aη²/2}` uniformly in `λ > 0`, for
`a ≥ A`. -/
theorem etaRem_bound (K : ℕ) :
    ∃ L A : ℝ, 0 < A ∧ ∀ a : ℝ, A ≤ a → ∀ t : ℝ, 0 < t →
      ‖etaRem a K t‖ ≤ L * a⁻¹ ^ K * gaussR a t := by
  obtain ⟨M, hM0, hM⟩ := etaC_bounded K
  obtain ⟨Ch, hCh0, hCh⟩ := h0R_bound
  obtain ⟨A1, hA1, hgs⟩ := gammaStarR_ge_half
  set L' := 4 * Ch * M + M with hL'
  refine ⟨2 * L', max A1 1, by positivity, fun a ha t ht => ?_⟩
  have ha1 : 1 ≤ a := le_trans (le_max_right _ _) ha
  have ha0 : 0 < a := by linarith
  have hgsa := hgs a (le_trans (le_max_left _ _) ha)
  have hgs0 := gammaStarR_pos ha0
  have hsq1 : 1 ≤ Real.sqrt (2 * π * a) := by
    rw [Real.one_le_sqrt]; nlinarith [Real.pi_gt_three]
  set c := Real.sqrt (a / 2) with hc
  set r := Real.sqrt (a / (2 * π)) with hr
  -- `‖ρ_K‖ ≤ 4 M a^{−K}`
  have hρ : ‖etaRho a K‖ ≤ 4 * M * a⁻¹ ^ K := by
    have h := etaRho_bound ha0 K hM0 hM
    have hpow : 0 ≤ a⁻¹ ^ K := by positivity
    have h2 : 2 * M * a⁻¹ ^ K / Real.sqrt (2 * π * a) ≤ 2 * M * a⁻¹ ^ K :=
      div_le_self (by positivity) hsq1
    have : ‖etaRho a K‖ * (1 / 2) ≤ 2 * M * a⁻¹ ^ K :=
      le_trans (mul_le_mul_of_nonneg_left hgsa (norm_nonneg _)) (h.trans h2)
    linarith
  -- the derivative bound
  have hderiv : ∀ s, 0 < s →
      ‖-((r * gaussR a s * etaDR s : ℝ) : ℂ) *
        (h0R s * etaRho a K + etaR s * etaC K s * (a : ℂ)⁻¹ ^ K)‖ ≤
        L' * a⁻¹ ^ K * (r * gaussR a s * etaDR s * (1 + |etaR s|)) := by
    intro s hs
    have hw : 0 ≤ r * gaussR a s * etaDR s := by
      have := etaDR_pos hs; have := gaussR_pos a s; positivity
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
    have hb : ‖(h0R s : ℂ) * etaRho a K + etaR s * etaC K s * (a : ℂ)⁻¹ ^ K‖ ≤
        L' * a⁻¹ ^ K * (1 + |etaR s|) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_pow, norm_inv,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha0]
      have h1 := hCh s hs
      have h2 := hM s hs
      have hpow : 0 ≤ a⁻¹ ^ K := by positivity
      have he : |etaR s| ≤ 1 + |etaR s| := by linarith
      calc |h0R s| * ‖etaRho a K‖ + |etaR s| * ‖etaC K s‖ * a⁻¹ ^ K
          ≤ (Ch * (1 + |etaR s|)) * (4 * M * a⁻¹ ^ K) + (1 + |etaR s|) * M * a⁻¹ ^ K := by
            gcongr
        _ = L' * a⁻¹ ^ K * (1 + |etaR s|) := by rw [hL']; ring
    calc r * gaussR a s * etaDR s * ‖(h0R s : ℂ) * etaRho a K + etaR s * etaC K s * (a : ℂ)⁻¹ ^ K‖
        ≤ r * gaussR a s * etaDR s * (L' * a⁻¹ ^ K * (1 + |etaR s|)) := by gcongr
      _ = L' * a⁻¹ ^ K * (r * gaussR a s * etaDR s * (1 + |etaR s|)) := by ring
  have hL'0 : 0 ≤ L' := by positivity
  have hpow : 0 ≤ a⁻¹ ^ K := by positivity
  have hcomp : ∀ σ : ℝ, σ ^ 2 = 1 → 0 ≤ σ * etaR t →
      L' * a⁻¹ ^ K * (BZ.erfc (σ * etaR t * c) / 2 + gaussR a t / Real.sqrt (2 * π * a)) ≤
        2 * L' * a⁻¹ ^ K * gaussR a t := by
    intro σ hσ hσe
    have hc0 : 0 ≤ c := Real.sqrt_nonneg _
    have he := BZerfc_le_exp (mul_nonneg hσe hc0)
    have hexp : Real.exp (-(σ * etaR t * c) ^ 2) = gaussR a t := by
      rw [gaussR_eq ht, mul_pow, mul_pow, hσ, hc, Real.sq_sqrt (by positivity)]; ring_nf
    rw [hexp] at he
    have hg := gaussR_pos a t
    have hd : gaussR a t / Real.sqrt (2 * π * a) ≤ gaussR a t := div_le_self hg.le hsq1
    have : BZ.erfc (σ * etaR t * c) / 2 + gaussR a t / Real.sqrt (2 * π * a) ≤ 2 * gaussR a t := by
      linarith
    calc L' * a⁻¹ ^ K * (BZ.erfc (σ * etaR t * c) / 2 + gaussR a t / Real.sqrt (2 * π * a))
        ≤ L' * a⁻¹ ^ K * (2 * gaussR a t) := by gcongr
      _ = 2 * L' * a⁻¹ ^ K * gaussR a t := by ring
  rcases le_or_gt t 1 with h1 | h1
  · -- `λ ≤ 1`: comparison from `0+`
    refine le_trans ?_ (hcomp (-1) (by norm_num) (by nlinarith [etaR_nonpos ht h1]))
    refine norm_le_of_deriv_le_zero ht (fun s hs => hasDerivAt_etaRem ha0 K hs)
      (fun s hs => ((hasDerivAt_etaJ ha0 (-1) (by norm_num) hs).const_mul (L' * a⁻¹ ^ K)))
      (fun s hs hst => ?_) (tendsto_etaRem_zero ha0 K) ?_
    · refine (hderiv s hs).trans (le_of_eq ?_)
      rw [abs_of_nonpos (etaR_nonpos hs (hst.trans h1))]
      ring
    · have h1 : Tendsto (fun s => BZ.erfc (-1 * etaR s * c)) (𝓝[>] 0) (𝓝 0) := by
        refine dlmf_7_3_F1_top.comp ?_
        have := (tendsto_neg_atBot_atTop.comp tendsto_etaR_zero).atTop_mul_const
          (show 0 < c by positivity)
        refine this.congr fun s => ?_
        simp
      have h2 := ((h1.div_const 2).add ((tendsto_gaussR_zero ha0).div_const
        (Real.sqrt (2 * π * a)))).const_mul (L' * a⁻¹ ^ K)
      rw [zero_div, zero_div, add_zero, mul_zero] at h2
      exact h2
  · -- `λ ≥ 1`: comparison from `∞`
    refine le_trans ?_ (hcomp 1 (by norm_num) (by nlinarith [etaR_nonneg ht h1.le]))
    refine norm_le_of_deriv_le_atTop (fun s hs => hasDerivAt_etaRem ha0 K (by linarith))
      (fun s hs => ((hasDerivAt_etaJ ha0 1 (by norm_num) (by linarith)).const_mul
        (L' * a⁻¹ ^ K))) (fun s hs => ?_) (tendsto_etaRem_atTop ha0 K) ?_
    · have hs0 : 0 < s := by linarith
      refine (hderiv s hs0).trans (le_of_eq ?_)
      rw [abs_of_nonneg (etaR_nonneg hs0 (by linarith))]
      ring
    · have h1 : Tendsto (fun s => BZ.erfc (1 * etaR s * c)) atTop (𝓝 0) :=
        (tendsto_erfc_eta_atTop ha0).congr fun s => by rw [one_mul]
      have h2 := ((h1.div_const 2).add ((tendsto_gaussR_atTop ha0).div_const
        (Real.sqrt (2 * π * a)))).const_mul (L' * a⁻¹ ^ K)
      rw [zero_div, zero_div, add_zero, mul_zero] at h2
      exact h2

end Azurite.DLMF
