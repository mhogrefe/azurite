/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxHFar

@[expose] public section

/-!
# Variation integrals along `arcUp`

`|z′| ≤ ρ′ + ρ|Θ′|` with `ρ′ ≥ 0`; `t ↦ (3/2)G(log ρ(t))` (`G` = `gAnti`) is an antiderivative of
`majF(ρ)ρ′` tending to `3/2`, and `majF(ρ)ρ ≤ 1`, `∫|Θ′| = |π/2 − θ₀|`. Hence
`∫₀^∞ majF(|z|)|z′| ≤ 3 + π` (`integral_le_majF_arcUp`).
-/

open Filter Topology Set Complex MeasureTheory
open scoped Real

namespace Azurite.DLMF

theorem norm_arcUp (r₀ θ₀ t : ℝ) (hr : 0 < r₀) : ‖arcUp r₀ θ₀ t‖ = upRho r₀ t := by
  rw [arcUp, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (upRho_pos hr t).le]

theorem norm_deriv_arcUp_le {r₀ θ₀ : ℝ} (hr : 0 < r₀) (t : ℝ) :
    ‖deriv (arcUp r₀ θ₀) t‖ ≤ upRhoD r₀ t + upRho r₀ t * |upThetaD θ₀ t| := by
  rw [(hasDerivAt_arcUp r₀ θ₀ t).deriv, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (upRhoD_nonneg hr t), norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (upRho_pos hr t).le, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

theorem continuous_upRho (r₀ : ℝ) : Continuous (upRho r₀) := by
  unfold upRho; have := Real.smoothTransition.continuous; fun_prop

theorem continuous_upRhoD (r₀ : ℝ) : Continuous (upRhoD r₀) := by
  unfold upRhoD; have := Real.smoothTransition.continuous; have := continuous_st_deriv; fun_prop

theorem continuous_upThetaD (θ₀ : ℝ) : Continuous (upThetaD θ₀) := by
  unfold upThetaD; have := continuous_st_deriv; fun_prop

theorem tendsto_gAnti_atTop : Tendsto gAnti atTop (𝓝 1) := by
  have h : Tendsto (fun ℓ : ℝ => 1 - (1 + ℓ) ^ (-(2 / 3 : ℝ))) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub ((tendsto_rpow_neg_atTop (by norm_num)).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_id))
  rw [sub_zero] at h
  refine h.congr' (eventually_atTop.2 ⟨0, fun ℓ hℓ => ?_⟩)
  simp [gAnti, hℓ]

theorem tendsto_upRho {r₀ : ℝ} (hr : 0 < r₀) : Tendsto (upRho r₀) atTop atTop := by
  have : Tendsto (fun t : ℝ => r₀ * t) atTop atTop := (tendsto_id.const_mul_atTop hr)
  refine this.congr' (eventually_atTop.2 ⟨2, fun t ht => ?_⟩)
  simp [upRho, Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ t - 1)]

/-- **Variation integrals along `arcUp`.** -/
theorem integral_le_majF_arcUp {r₀ θ₀ K : ℝ} (hr : 0 < r₀) (hθ : |π / 2 - θ₀| ≤ π) (hK : 0 ≤ K)
    {Φ : ℝ → ℝ}
    (hΦ : ∀ σ, 0 < σ → Φ σ ≤ K * (majF (upRho r₀ σ) * ‖deriv (arcUp r₀ θ₀) σ‖)) :
    ∫ σ in Ioi 0, Φ σ ≤ K * (3 + π) := by
  have hρ : ∀ t, 0 < upRho r₀ t := upRho_pos hr
  set g1 : ℝ → ℝ := fun t => majF (upRho r₀ t) * upRhoD r₀ t
  set g2 : ℝ → ℝ := fun t => |upThetaD θ₀ t|
  -- the radial part
  have hd1 : ∀ t, HasDerivAt (fun t => 3 / 2 * gAnti (Real.log (upRho r₀ t))) (g1 t) t := by
    intro t
    have := ((hasDerivAt_gAnti _).comp t ((hasDerivAt_upRho r₀ t).log (hρ t).ne')).const_mul
      (3 / 2 : ℝ)
    refine this.congr_deriv ?_
    have := (hρ t).ne'
    simp only [g1, majF]; field_simp
  have hg1 : ∀ t, 0 ≤ g1 t := fun t => mul_nonneg (majF_pos (hρ t)).le (upRhoD_nonneg hr t)
  have hlim : Tendsto (fun t => 3 / 2 * gAnti (Real.log (upRho r₀ t))) atTop (𝓝 (3 / 2 * 1)) :=
    (tendsto_gAnti_atTop.comp (Real.tendsto_log_atTop.comp (tendsto_upRho hr))).const_mul _
  have hi1 : IntegrableOn g1 (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun t _ => hd1 t) (fun t _ => hg1 t) hlim
  have hI1 : ∫ t in Ioi 0, g1 t ≤ 3 := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun t _ => hd1 t) (fun t _ => hg1 t) hlim]
    have := abs_le.1 (abs_gAnti_le (Real.log (upRho r₀ 0)))
    linarith [this.1]
  -- the arc part
  have hg2c : Continuous g2 := (continuous_upThetaD θ₀).abs
  have hg20 : ∀ t, 1 < t → g2 t = 0 := fun t ht => by
    simp [g2, upThetaD, st_deriv_of_one_lt ht]
  have hi2 : IntegrableOn g2 (Ioi 0) :=
    integrableOn_Ioi_of_zero_after' hg2c.continuousOn hg20
  have hI2 : ∫ t in Ioi 0, g2 t ≤ π := by
    have e1 : ∫ t in Ioi 0, g2 t = ∫ t in (0 : ℝ)..1, g2 t := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
        fun t ⟨ht, hn⟩ => hg20 t (by simp only [mem_Ioc, not_and, not_le] at hn; exact hn ht)
    have e2 : ∀ t, g2 t = |π / 2 - θ₀| * deriv Real.smoothTransition t := fun t => by
      simp only [g2, upThetaD, abs_mul, abs_of_nonneg (st_deriv_nonneg t)]
    have hd : ∀ t, HasDerivAt (fun t => |π / 2 - θ₀| * Real.smoothTransition t) (g2 t) t :=
      fun t => by rw [e2]; exact (hasDerivAt_st t).const_mul _
    rw [e1, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hg2c.intervalIntegrable _ _), Real.smoothTransition.one_of_one_le le_rfl,
      Real.smoothTransition.zero]
    linarith
  -- the pointwise bound
  set g : ℝ → ℝ := fun t => K * (g1 t + g2 t)
  have hgi : IntegrableOn g (Ioi 0) := (hi1.add hi2).const_mul K
  have hgnn : ∀ t, 0 ≤ g t := fun t => mul_nonneg hK (add_nonneg (hg1 t) (abs_nonneg _))
  have hΦg : ∀ σ, 0 < σ → Φ σ ≤ g σ := by
    intro σ hσ
    refine (hΦ σ hσ).trans (mul_le_mul_of_nonneg_left ?_ hK)
    have hm := majF_pos (hρ σ)
    have hmr : majF (upRho r₀ σ) * upRho r₀ σ ≤ 1 := by
      unfold majF; rw [div_mul_cancel₀ _ (hρ σ).ne']
      have := abs_nonneg (Real.log (upRho r₀ σ))
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    calc majF (upRho r₀ σ) * ‖deriv (arcUp r₀ θ₀) σ‖
        ≤ majF (upRho r₀ σ) * (upRhoD r₀ σ + upRho r₀ σ * |upThetaD θ₀ σ|) :=
          mul_le_mul_of_nonneg_left (norm_deriv_arcUp_le hr σ) hm.le
      _ = g1 σ + (majF (upRho r₀ σ) * upRho r₀ σ) * g2 σ := by simp only [g1, g2]; ring
      _ ≤ g1 σ + 1 * g2 σ := by gcongr
      _ = g1 σ + g2 σ := by ring
  calc ∫ σ in Ioi 0, Φ σ ≤ ∫ σ in Ioi 0, g σ := by
        by_cases hi : IntegrableOn Φ (Ioi 0)
        · exact setIntegral_mono_on hi hgi measurableSet_Ioi fun σ hσ => hΦg σ hσ
        · rw [integral_undef hi]; exact setIntegral_nonneg measurableSet_Ioi fun t _ => hgnn t
    _ = K * ((∫ t in Ioi 0, g1 t) + ∫ t in Ioi 0, g2 t) := by
        rw [integral_const_mul, integral_add hi1 hi2]
    _ ≤ K * (3 + π) := by gcongr

theorem integrableOn_arcUp_dom {r₀ : ℝ} (hr : 0 < r₀) (θ₀ : ℝ) :
    IntegrableOn (fun t => majF (upRho r₀ t) * upRhoD r₀ t + |upThetaD θ₀ t|) (Ioi 0) := by
  have hρ : ∀ t, 0 < upRho r₀ t := upRho_pos hr
  have hd1 : ∀ t, HasDerivAt (fun t => 3 / 2 * gAnti (Real.log (upRho r₀ t)))
      (majF (upRho r₀ t) * upRhoD r₀ t) t := by
    intro t
    have := ((hasDerivAt_gAnti _).comp t ((hasDerivAt_upRho r₀ t).log (hρ t).ne')).const_mul
      (3 / 2 : ℝ)
    refine this.congr_deriv ?_
    have := (hρ t).ne'
    simp only [majF]; field_simp
  have hlim : Tendsto (fun t => 3 / 2 * gAnti (Real.log (upRho r₀ t))) atTop (𝓝 (3 / 2 * 1)) :=
    (tendsto_gAnti_atTop.comp (Real.tendsto_log_atTop.comp (tendsto_upRho hr))).const_mul _
  have hi1 : IntegrableOn (fun t => majF (upRho r₀ t) * upRhoD r₀ t) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (a := 0) (fun t _ => hd1 t)
      (fun t _ => mul_nonneg (majF_pos (hρ t)).le (upRhoD_nonneg hr t)) hlim
  have hi2 : IntegrableOn (fun t => |upThetaD θ₀ t|) (Ioi 0) :=
    integrableOn_Ioi_of_zero_after' (T := 1) (continuous_upThetaD θ₀).abs.continuousOn
      fun t (ht : 1 < t) => by simp [upThetaD, st_deriv_of_one_lt ht]
  exact hi1.add hi2

/-- Continuous functions under the majorant are integrable along `arcUp`. -/
theorem integrableOn_of_le_majF_arcUp {r₀ θ₀ K : ℝ} (hr : 0 < r₀) {Φ : ℝ → ℝ}
    (hΦc : ContinuousOn Φ (Ici 0))
    (hΦ : ∀ σ, 0 ≤ σ → ‖Φ σ‖ ≤ K * (majF (upRho r₀ σ) * ‖deriv (arcUp r₀ θ₀) σ‖)) :
    IntegrableOn Φ (Ioi 0) := by
  refine ((integrableOn_arcUp_dom hr θ₀).const_mul |K|).mono' ?_ ?_
  · exact (hΦc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun σ hσ => ?_)
    have hρ := upRho_pos hr σ
    have hm := majF_pos hρ
    have hmr : majF (upRho r₀ σ) * upRho r₀ σ ≤ 1 := by
      unfold majF; rw [div_mul_cancel₀ _ hρ.ne']
      have := abs_nonneg (Real.log (upRho r₀ σ))
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have hb := norm_deriv_arcUp_le (θ₀ := θ₀) hr σ
    have h0 : 0 ≤ majF (upRho r₀ σ) * ‖deriv (arcUp r₀ θ₀) σ‖ := by positivity
    calc ‖Φ σ‖ ≤ K * (majF (upRho r₀ σ) * ‖deriv (arcUp r₀ θ₀) σ‖) := hΦ σ (le_of_lt hσ)
      _ ≤ |K| * (majF (upRho r₀ σ) * ‖deriv (arcUp r₀ θ₀) σ‖) :=
          mul_le_mul_of_nonneg_right (le_abs_self K) h0
      _ ≤ |K| * (majF (upRho r₀ σ) * upRhoD r₀ σ + |upThetaD θ₀ σ|) := by
          gcongr
          calc majF (upRho r₀ σ) * ‖deriv (arcUp r₀ θ₀) σ‖
              ≤ majF (upRho r₀ σ) * (upRhoD r₀ σ + upRho r₀ σ * |upThetaD θ₀ σ|) :=
                mul_le_mul_of_nonneg_left hb hm.le
            _ = majF (upRho r₀ σ) * upRhoD r₀ σ +
                (majF (upRho r₀ σ) * upRho r₀ σ) * |upThetaD θ₀ σ| := by ring
            _ ≤ majF (upRho r₀ σ) * upRhoD r₀ σ + 1 * |upThetaD θ₀ σ| := by gcongr
            _ = _ := by ring

end Azurite.DLMF
