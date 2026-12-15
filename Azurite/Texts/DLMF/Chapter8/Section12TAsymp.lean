/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12T

@[expose] public section

/-!
# DLMF §8.12: the remainder of the expansion of `T`

For real `a > 0`, `λ > 0`: `R^T_K = T − e^{aη²/2}/(2πa)^{1/2} ∑_{k<K} c_k (−a)^{−k}` (`etaTRem`) has
`dR^T_K/dλ = (a/2π)^{1/2} e^{aη²/2} η′ (h₀ ρ^T_K + η c_K (−a)^{−K})` with
`ρ^T_K = Γ*(a) − ∑_{k≤K} g_k a^{−k} = O(a^{−K−1})` (`hasDerivAt_etaTRem`, `etaTRho_bound`): the
telescoping identity at `A = −a`. Integrating outward from `λ = 1` against
`(2 ± 2η/(1 + aη²)) e^{aη²/2}` gives
`|R^T_K(λ)| ≤ |R^T_K(1)| + 3B a^{−K} e^{aη²/2}/(2πa)^{1/2}` (`etaTRem_le`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- `R^T_K = T − e^{aη²/2}/(2πa)^{1/2} ∑_{k<K} c_k (−a)^{−k}`. -/
noncomputable def etaTRem (a : ℝ) (K : ℕ) (t : ℝ) : ℂ :=
  etaT a t - ((1 / (gaussR a t * Real.sqrt (2 * π * a)) : ℝ) : ℂ) *
    ∑ k ∈ Finset.range K, etaC k t * (-(a : ℂ))⁻¹ ^ k

/-- `ρ^T_K = Γ*(a) − ∑_{k ≤ K} ε_k (−a)^{−k}`. -/
noncomputable def etaTRho (a : ℝ) (K : ℕ) : ℂ :=
  (gammaStarR a : ℂ) - ∑ k ∈ Finset.range (K + 1), etaEps k * (-(a : ℂ))⁻¹ ^ k

theorem hasDerivAt_inv_gaussR (a : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => 1 / gaussR a s) (a * (etaR t * etaDR t) / gaussR a t) t := by
  have hg := (gaussR_pos a t).ne'
  have h := (hasDerivAt_gaussR a ht).inv hg
  simp only [one_div]
  refine h.congr_deriv ?_
  field_simp

/-- **The derivative of the remainder**:
`dR^T_K/dλ = (a/2π)^{1/2} e^{aη²/2} η′ (h₀ ρ^T_K + η c_K (−a)^{−K})`. -/
theorem hasDerivAt_etaTRem {a : ℝ} (ha : 0 < a) (K : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (etaTRem a K)
      (((Real.sqrt (a / (2 * π)) / gaussR a t * etaDR t : ℝ) : ℂ) *
        (h0R t * etaTRho a K + etaR t * etaC K t * (-(a : ℂ))⁻¹ ^ K)) t := by
  have hT := hasDerivAt_etaT ha ht
  have hW := ((hasDerivAt_inv_gaussR a ht).div_const (Real.sqrt (2 * π * a))).ofReal_comp
  have hsum : HasDerivAt (fun s : ℝ => ∑ k ∈ Finset.range K, etaC k s * (-(a : ℂ))⁻¹ ^ k)
      (∑ k ∈ Finset.range K, etaDR t * etaD (etaC k) t * (-(a : ℂ))⁻¹ ^ k) t :=
    HasDerivAt.fun_sum fun k _ => (hasDerivAt_etaC_ofReal k ht).mul_const _
  have h := hT.sub (hW.mul hsum)
  have hfun : etaTRem a K = fun s => etaT a s -
      ((1 / gaussR a s / Real.sqrt (2 * π * a) : ℝ) : ℂ) *
        ∑ k ∈ Finset.range K, etaC k s * (-(a : ℂ))⁻¹ ^ k := by
    funext s; rw [etaTRem, div_div]
  rw [hfun]
  refine h.congr_deriv ?_
  have hA : -(a : ℂ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast ha.ne')
  have htel := teleL_eq_teleR hA K (ofReal_mem_etaDom' ht)
  rw [teleL, teleR, etaFun_ofReal_eq ht, etaH0_ofReal ht] at htel
  rw [Finset.sum_sub_distrib] at htel
  have e1 : ∑ k ∈ Finset.range K, (etaR t : ℂ) * etaC k t * -(a : ℂ) * (-(a : ℂ))⁻¹ ^ k =
      (etaR t : ℂ) * -(a : ℂ) * ∑ k ∈ Finset.range K, etaC k t * (-(a : ℂ))⁻¹ ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  have e2 : ∑ k ∈ Finset.range K, etaDR t * etaD (etaC k) t * (-(a : ℂ))⁻¹ ^ k =
      etaDR t * ∑ k ∈ Finset.range K, etaD (etaC k) t * (-(a : ℂ))⁻¹ ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [e1] at htel
  rw [e2, etaTRho]
  have hsq := sqrt_two_pi_mul_mul_sqrt ha
  have hs0 : ((Real.sqrt (2 * π * a) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt (2 * π * a) := by positivity
    exact_mod_cast this.ne'
  have hsq' : ((Real.sqrt (2 * π * a) : ℝ) : ℂ) * (Real.sqrt (a / (2 * π)) : ℝ) = a := by
    exact_mod_cast hsq
  have hr : ((Real.sqrt (a / (2 * π)) : ℝ) : ℂ) = a / ((Real.sqrt (2 * π * a) : ℝ) : ℂ) := by
    rw [eq_div_iff hs0, mul_comm]; exact hsq'
  have hg : ((gaussR a t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (gaussR_pos a t).ne'
  push_cast
  rw [hr]
  generalize ∑ k ∈ Finset.range K, etaC k t * (-(a : ℂ))⁻¹ ^ k = S1 at *
  generalize ∑ k ∈ Finset.range K, etaD (etaC k) t * (-(a : ℂ))⁻¹ ^ k = S2 at *
  generalize ∑ k ∈ Finset.range (K + 1), etaEps k * (-(a : ℂ))⁻¹ ^ k = S3 at *
  generalize ((Real.sqrt (2 * π * a) : ℝ) : ℂ) = q at *
  field_simp
  linear_combination (-(etaDR t : ℂ)) * htel

/-! ### `ρ^T_K` -/

/-- The real form of Stirling's expansion 5.11.3. -/
theorem gammaStarR_expansion (M : ℕ) :
    ∃ C R : ℝ, 0 < R ∧ ∀ a : ℝ, R ≤ a →
      ‖(gammaStarR a : ℂ) - ∑ j ∈ Finset.range M, (BZ.stirlingCoeff j : ℂ) * (a : ℂ)⁻¹ ^ j‖ ≤
        C * a⁻¹ ^ M := by
  have h := isAsympExpansionDLMF_iff.mp (dlmf_5_11_3 (δ := π) Real.pi_pos le_rfl)
  obtain ⟨C, hC⟩ := (h M).bound
  rw [Filter.eventually_inf_principal,
    (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff] at hC
  obtain ⟨R₀, -, hR₀⟩ := hC
  refine ⟨C, max R₀ 0 + 1, by positivity, fun a ha => ?_⟩
  have ha0 : 0 < a := by linarith [le_max_right R₀ 0]
  have hζ : (a : ℂ) ∈ (Metric.closedBall (0 : ℂ) R₀)ᶜ := by
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ha0]
    linarith [le_max_left R₀ 0]
  have hX : (a : ℂ) ∈ closedSectorDLMF 0 (π - π) := by
    refine ⟨by exact_mod_cast ha0.ne', ?_⟩
    simp [Complex.arg_ofReal_of_nonneg ha0.le]
  have := hR₀ hζ hX
  rw [eval_trunc_eq_sum, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ha0, scaledGamma_ofReal ha0] at this
  simpa using this

theorem etaTRho_eq (a : ℝ) (K : ℕ) :
    etaTRho a K = (gammaStarR a : ℂ) -
      ∑ k ∈ Finset.range (K + 1), (BZ.stirlingCoeff k : ℂ) * (a : ℂ)⁻¹ ^ k := by
  rw [etaTRho]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [etaEps_eq, ← neg_inv, neg_pow]
  have : ((-1 : ℂ) ^ k) * ((-1 : ℂ) ^ k) = 1 := by rw [← mul_pow]; simp
  linear_combination ((BZ.stirlingCoeff k : ℂ) * (a : ℂ)⁻¹ ^ k) * this

theorem etaTRho_bound (K : ℕ) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ a : ℝ, R ≤ a → ‖etaTRho a K‖ ≤ C * a⁻¹ ^ (K + 1) := by
  obtain ⟨C, R, hR, h⟩ := gammaStarR_expansion (K + 1)
  refine ⟨|C|, R, abs_nonneg _, hR, fun a ha => ?_⟩
  rw [etaTRho_eq]
  have ha0 : 0 < a := lt_of_lt_of_le hR ha
  exact (h a ha).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))

/-! ### The comparison function -/

/-- `J_σ = (2 + 2ση/(1 + aη²)) e^{aη²/2}`. -/
noncomputable def etaTJ (σ a t : ℝ) : ℝ :=
  (2 + 2 * σ * etaR t / (1 + a * etaR t ^ 2)) / gaussR a t

theorem hasDerivAt_etaTJ (σ : ℝ) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (etaTJ σ a)
      (etaDR t / gaussR a t * (2 * a * etaR t +
        σ * (2 * (1 + a ^ 2 * etaR t ^ 4) / (1 + a * etaR t ^ 2) ^ 2))) t := by
  have hη := hasDerivAt_etaR ht
  have hden : (1 + a * etaR t ^ 2) ≠ 0 := by positivity
  have hg := (gaussR_pos a t).ne'
  have h1 : HasDerivAt (fun s => 1 + a * etaR s ^ 2) (a * (2 * etaR t * etaDR t)) t := by
    have := ((hη.pow 2).const_mul a).const_add 1
    refine this.congr_deriv ?_
    simp
  have h2 := ((hη.const_mul (2 * σ)).div h1 hden).const_add 2
  have h3 := h2.div (hasDerivAt_gaussR a ht) hg
  refine h3.congr_deriv ?_
  simp only [Pi.div_apply]
  field_simp
  ring

theorem two_mul_le_sq (x : ℝ) : (1 + x) ^ 2 ≤ 2 * (1 + x ^ 2) := by nlinarith [sq_nonneg (1 - x)]

/-- `σ J_σ′ ≥ η′ e^{aη²/2} (2a|η| + 1)` on the side `ση ≥ 0`. -/
theorem etaTJ_deriv_ge {σ : ℝ} (hσ : σ ^ 2 = 1) {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hs : 0 ≤ σ * etaR t) :
    etaDR t / gaussR a t * (2 * a * |etaR t| + 1) ≤
      σ * (etaDR t / gaussR a t * (2 * a * etaR t +
        σ * (2 * (1 + a ^ 2 * etaR t ^ 4) / (1 + a * etaR t ^ 2) ^ 2))) := by
  have habs : |etaR t| = σ * etaR t := by
    have h1 : |σ| = 1 := by
      have : |σ| ^ 2 = 1 := by rw [sq_abs]; exact hσ
      nlinarith [abs_nonneg σ]
    rw [← abs_of_nonneg hs, abs_mul, h1, one_mul]
  have hw : 0 ≤ etaDR t / gaussR a t := div_nonneg (etaDR_pos ht).le (gaussR_pos a t).le
  have hden : 0 < (1 + a * etaR t ^ 2) ^ 2 := by positivity
  have hfrac : 1 ≤ 2 * (1 + a ^ 2 * etaR t ^ 4) / (1 + a * etaR t ^ 2) ^ 2 := by
    rw [le_div_iff₀ hden, one_mul]
    have := two_mul_le_sq (a * etaR t ^ 2)
    nlinarith
  rw [habs]
  have : σ * (etaDR t / gaussR a t * (2 * a * etaR t +
      σ * (2 * (1 + a ^ 2 * etaR t ^ 4) / (1 + a * etaR t ^ 2) ^ 2))) =
      etaDR t / gaussR a t * (2 * a * (σ * etaR t) +
        σ ^ 2 * (2 * (1 + a ^ 2 * etaR t ^ 4) / (1 + a * etaR t ^ 2) ^ 2)) := by ring
  rw [this, hσ, one_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) hw

theorem etaTJ_le {σ : ℝ} (hσ : σ ^ 2 = 1) {a t : ℝ} (ha : 1 ≤ a) :
    etaTJ σ a t ≤ 3 / gaussR a t := by
  have hg := gaussR_pos a t
  rw [etaTJ, div_le_div_iff_of_pos_right hg]
  have hden : 0 < 1 + a * etaR t ^ 2 := by positivity
  have : 2 * σ * etaR t / (1 + a * etaR t ^ 2) ≤ 1 := by
    rw [div_le_one hden]
    nlinarith [sq_nonneg (σ * etaR t - 1), sq_nonneg (etaR t)]
  linarith

theorem etaTJ_one (σ a : ℝ) : etaTJ σ a 1 = 2 := by
  have h0 : etaR 1 = 0 := by rw [etaR_eq one_pos]; ring
  rw [etaTJ, h0, gaussR_one]; simp

/-- **Integrating outward from `λ = 1`**:
`|R^T_K(λ)| ≤ |R^T_K(1)| + 3B a^{−K} e^{aη²/2}/(2πa)^{1/2}`. -/
theorem etaTRem_le (K : ℕ) :
    ∃ B A : ℝ, 0 ≤ B ∧ 1 ≤ A ∧ ∀ a : ℝ, A ≤ a → ∀ t : ℝ, 0 < t →
      ‖etaTRem a K t‖ ≤ ‖etaTRem a K 1‖ +
        3 * B * a⁻¹ ^ K / (gaussR a t * Real.sqrt (2 * π * a)) := by
  obtain ⟨M, hM0, hM⟩ := etaC_bounded K
  obtain ⟨Ch, hCh0, hCh⟩ := h0R_bound
  obtain ⟨Cρ, Rρ, hCρ0, hRρ, hCρ⟩ := etaTRho_bound K
  refine ⟨Ch * Cρ + M, max Rρ 1, by positivity, le_max_right _ _, fun a ha t ht => ?_⟩
  set B := Ch * Cρ + M with hB
  have ha1 : 1 ≤ a := le_trans (le_max_right _ _) ha
  have ha0 : 0 < a := by linarith
  have hρ := hCρ a (le_trans (le_max_left _ _) ha)
  set r := Real.sqrt (a / (2 * π)) with hr
  have hr0 : 0 < r := by positivity
  have hpow : 0 ≤ a⁻¹ ^ K := by positivity
  have hainv : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha1
  set c0 := B * a⁻¹ ^ K * (r / a) with hc0
  have hc00 : 0 ≤ c0 := by positivity
  -- the derivative bound
  have hderiv : ∀ s, 0 < s →
      ‖((r / gaussR a s * etaDR s : ℝ) : ℂ) *
        (h0R s * etaTRho a K + etaR s * etaC K s * (-(a : ℂ))⁻¹ ^ K)‖ ≤
        c0 * (etaDR s / gaussR a s * (2 * a * |etaR s| + 1)) := by
    intro s hs
    have hw : 0 ≤ r / gaussR a s * etaDR s := by
      have := etaDR_pos hs; have := gaussR_pos a s; positivity
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
    have hb : ‖(h0R s : ℂ) * etaTRho a K + etaR s * etaC K s * (-(a : ℂ))⁻¹ ^ K‖ ≤
        B * a⁻¹ ^ K * (a⁻¹ + 2 * |etaR s|) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_pow, norm_inv,
        norm_neg, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos ha0]
      have h1 := hCh s hs
      have h2 := hM s hs
      have he := abs_nonneg (etaR s)
      calc |h0R s| * ‖etaTRho a K‖ + |etaR s| * ‖etaC K s‖ * a⁻¹ ^ K
          ≤ (Ch * (1 + |etaR s|)) * (Cρ * a⁻¹ ^ (K + 1)) + |etaR s| * M * a⁻¹ ^ K := by
            gcongr
        _ = a⁻¹ ^ K * (Ch * Cρ * (a⁻¹ * (1 + |etaR s|)) + M * |etaR s|) := by
            rw [pow_succ]; ring
        _ ≤ a⁻¹ ^ K * ((Ch * Cρ + M) * (a⁻¹ + 2 * |etaR s|)) := by
            apply mul_le_mul_of_nonneg_left _ hpow
            have hcc : 0 ≤ Ch * Cρ := mul_nonneg hCh0 hCρ0
            have hai : 0 ≤ a⁻¹ := by positivity
            nlinarith [mul_nonneg hcc he, mul_nonneg hM0 he, mul_nonneg hcc hai,
              mul_nonneg hM0 hai, mul_nonneg (mul_nonneg hcc he) (sub_nonneg.mpr hainv)]
        _ = B * a⁻¹ ^ K * (a⁻¹ + 2 * |etaR s|) := by rw [hB]; ring
    calc r / gaussR a s * etaDR s *
          ‖(h0R s : ℂ) * etaTRho a K + etaR s * etaC K s * (-(a : ℂ))⁻¹ ^ K‖
        ≤ r / gaussR a s * etaDR s * (B * a⁻¹ ^ K * (a⁻¹ + 2 * |etaR s|)) :=
          mul_le_mul_of_nonneg_left hb hw
      _ = c0 * (etaDR s / gaussR a s * (2 * a * |etaR s| + 1)) := by
          rw [hc0]; field_simp; ring
  have hq : r / a = 1 / Real.sqrt (2 * π * a) := by
    have hs0 : 0 < Real.sqrt (2 * π * a) := by positivity
    rw [div_eq_div_iff ha0.ne' hs0.ne', one_mul, mul_comm]
    exact sqrt_two_pi_mul_mul_sqrt ha0
  have hfin : ∀ σ : ℝ, σ ^ 2 = 1 →
      c0 * etaTJ σ a t - c0 * etaTJ σ a 1 ≤
        3 * B * a⁻¹ ^ K / (gaussR a t * Real.sqrt (2 * π * a)) := by
    intro σ hσ
    have h1 := etaTJ_le (t := t) hσ ha1
    rw [etaTJ_one]
    have hg := gaussR_pos a t
    calc c0 * etaTJ σ a t - c0 * 2 ≤ c0 * (3 / gaussR a t) := by nlinarith
      _ = 3 * B * a⁻¹ ^ K / (gaussR a t * Real.sqrt (2 * π * a)) := by
          rw [hc0, hq]; field_simp
  rcases le_total 1 t with h1 | h1
  · have h := norm_le_of_deriv_le (f := etaTRem a K) (J := fun s => c0 * etaTJ 1 a s) h1
      (fun s hs => hasDerivAt_etaTRem ha0 K (by linarith [hs.1]))
      (fun s hs => (hasDerivAt_etaTJ 1 ha0 (by linarith [hs.1])).const_mul c0)
      (fun s hs => by
        have hs0 : 0 < s := by linarith [hs.1]
        refine (hderiv s hs0).trans (mul_le_mul_of_nonneg_left ?_ hc00)
        have := etaTJ_deriv_ge (σ := 1) (by norm_num) ha0 hs0
          (by rw [one_mul]; exact etaR_nonneg hs0 hs.1)
        rwa [one_mul] at this)
    exact h.trans (by linarith [hfin 1 (by norm_num)])
  · have h := norm_le_of_deriv_le_rev (f := etaTRem a K) (J := fun s => c0 * etaTJ (-1) a s) h1
      (fun s hs => hasDerivAt_etaTRem ha0 K (lt_of_lt_of_le ht hs.1))
      (fun s hs => (hasDerivAt_etaTJ (-1) ha0 (lt_of_lt_of_le ht hs.1)).const_mul c0)
      (fun s hs => by
        have hs0 : 0 < s := lt_of_lt_of_le ht hs.1
        have := etaTJ_deriv_ge (σ := -1) (by norm_num) ha0 hs0
          (by nlinarith [etaR_nonpos hs0 hs.2])
        refine (hderiv s hs0).trans ?_
        have h2 := mul_le_mul_of_nonneg_left this hc00
        linarith)
    exact h.trans (by linarith [hfin (-1) (by norm_num)])

end Azurite.DLMF
