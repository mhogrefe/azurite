/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxMaj

@[expose] public section

/-!
# Variation integrals along `radArc`

`G(ℓ) = sign(ℓ)(1 − (1 + |ℓ|)^{−2/3})` (`gAnti`) is `C¹` with `G′ = (2/3)(1 + |ℓ|)^{−5/3}` and
`|G| ≤ 1`, so `t ↦ −(3/2)G(log ρ(t))` is an antiderivative of `majF(ρ)(−ρ′)` along the radial part
of `radArc`; on the arc `majF(ρ)ρ ≤ 1`. Hence `∫₀^∞ majF(|z|)|z′| dt ≤ 3 + θ₀`
(`integral_majF_radArc_le`), and any integrand with the majorant of `Section20CxMaj` has a
variation integral `≤ K(3 + π)` uniformly in `r₀`, `r₁`, `θ₀` (`variation_radArc_le`).
-/

open Filter Topology Set Complex MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- `G(ℓ) = sign(ℓ)(1 − (1 + |ℓ|)^{−2/3})`. -/
noncomputable def gAnti (ℓ : ℝ) : ℝ :=
  if 0 ≤ ℓ then 1 - (1 + ℓ) ^ (-(2 / 3 : ℝ)) else (1 - ℓ) ^ (-(2 / 3 : ℝ)) - 1

theorem abs_gAnti_le (ℓ : ℝ) : |gAnti ℓ| ≤ 1 := by
  unfold gAnti
  split_ifs with h
  · have h1 : (1 + ℓ) ^ (-(2 / 3 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have h0 : 0 ≤ (1 + ℓ) ^ (-(2 / 3 : ℝ)) := by positivity
    rw [abs_le]; constructor <;> linarith
  · have h1 : (1 - ℓ) ^ (-(2 / 3 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have h0 : 0 ≤ (1 - ℓ) ^ (-(2 / 3 : ℝ)) := by
      exact Real.rpow_nonneg (by linarith) _
    rw [abs_le]; constructor <;> linarith

theorem hasDerivAt_g1 {ℓ : ℝ} (h : -1 < ℓ) :
    HasDerivAt (fun ℓ : ℝ => 1 - (1 + ℓ) ^ (-(2 / 3 : ℝ))) (2 / 3 * (1 + ℓ) ^ (-(5 / 3 : ℝ))) ℓ := by
  have := ((hasDerivAt_id ℓ).const_add 1).rpow_const (p := -(2 / 3 : ℝ)) (Or.inl (by
    simp; linarith))
  convert this.const_sub 1 using 1
  simp only [id]; norm_num

theorem hasDerivAt_g2 {ℓ : ℝ} (h : ℓ < 1) :
    HasDerivAt (fun ℓ : ℝ => (1 - ℓ) ^ (-(2 / 3 : ℝ)) - 1) (2 / 3 * (1 - ℓ) ^ (-(5 / 3 : ℝ))) ℓ := by
  have := ((hasDerivAt_id ℓ).const_sub 1).rpow_const (p := -(2 / 3 : ℝ)) (Or.inl (by
    simp; linarith))
  convert this.sub_const 1 using 1
  simp only [id]; norm_num

/-- **`G′(ℓ) = (2/3)(1 + |ℓ|)^{−5/3}`.** -/
theorem hasDerivAt_gAnti (ℓ : ℝ) :
    HasDerivAt gAnti (2 / 3 * (1 + |ℓ|) ^ (-(5 / 3 : ℝ))) ℓ := by
  rcases lt_trichotomy ℓ 0 with h | h | h
  · rw [abs_of_neg h, show 1 + -ℓ = 1 - ℓ by ring]
    refine (hasDerivAt_g2 (by linarith)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds h] with x hx
    simp [gAnti, not_le.2 hx]
  · subst h
    have h1 : HasDerivWithinAt gAnti (2 / 3 * (1 + |(0 : ℝ)|) ^ (-(5 / 3 : ℝ))) (Ici 0) 0 := by
      have := (hasDerivAt_g1 (ℓ := 0) (by norm_num)).hasDerivWithinAt (s := Ici 0)
      rw [abs_zero, show (1 : ℝ) + 0 = 1 + 0 by rfl]
      exact this.congr (fun x hx => by simp [gAnti, show (0 : ℝ) ≤ x from hx])
        (by simp [gAnti])
    have h2 : HasDerivWithinAt gAnti (2 / 3 * (1 + |(0 : ℝ)|) ^ (-(5 / 3 : ℝ))) (Iic 0) 0 := by
      have := (hasDerivAt_g2 (ℓ := 0) (by norm_num)).hasDerivWithinAt (s := Iic 0)
      rw [abs_zero, show (1 : ℝ) + 0 = 1 - 0 by ring]
      refine this.congr (fun x (hx : x ≤ 0) => ?_) (by simp [gAnti])
      rcases hx.lt_or_eq with hx | hx
      · simp [gAnti, not_le.2 hx]
      · subst hx; simp [gAnti]
    have := h2.union h1
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
  · rw [abs_of_pos h]
    refine (hasDerivAt_g1 (by linarith)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds h] with x hx
    simp [gAnti, hx.le]

theorem continuous_gAnti_deriv : Continuous fun ℓ : ℝ => 2 / 3 * (1 + |ℓ|) ^ (-(5 / 3 : ℝ)) :=
  continuous_const.mul ((continuous_const.add continuous_abs).rpow_const fun ℓ =>
    Or.inl (by have := abs_nonneg ℓ; linarith : (1 : ℝ) + |ℓ| ≠ 0))


/-! ### Derivatives along the path -/

theorem st_deriv_nonneg (t : ℝ) : 0 ≤ deriv Real.smoothTransition t :=
  Real.smoothTransition.monotone.deriv_nonneg

theorem hasDerivAt_st (t : ℝ) : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
  ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero t).hasDerivAt

theorem continuous_st_deriv : Continuous (deriv Real.smoothTransition) :=
  (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl

/-- `ρ′`. -/
noncomputable def pathRhoD (r₀ r₁ t : ℝ) : ℝ := (r₁ - r₀) * deriv Real.smoothTransition t
/-- `Θ′`. -/
noncomputable def pathThetaD (θ₀ t : ℝ) : ℝ := -(θ₀ * deriv Real.smoothTransition (t - 1))

theorem hasDerivAt_pathRho (r₀ r₁ t : ℝ) : HasDerivAt (pathRho r₀ r₁) (pathRhoD r₀ r₁ t) t := by
  unfold pathRho pathRhoD
  simpa using ((hasDerivAt_st t).const_mul (r₁ - r₀)).const_add r₀

theorem hasDerivAt_pathTheta (θ₀ t : ℝ) : HasDerivAt (pathTheta θ₀) (pathThetaD θ₀ t) t := by
  unfold pathTheta pathThetaD
  have := (((hasDerivAt_st (t - 1)).comp t ((hasDerivAt_id t).sub_const 1)).const_sub 1).const_mul θ₀
  exact this.congr_deriv (by ring)

theorem pathRhoD_nonpos {r₀ r₁ : ℝ} (h : r₁ ≤ r₀) (t : ℝ) : pathRhoD r₀ r₁ t ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (by linarith) (st_deriv_nonneg t)

theorem pathThetaD_nonpos {θ₀ : ℝ} (hθ : 0 ≤ θ₀) (t : ℝ) : pathThetaD θ₀ t ≤ 0 :=
  neg_nonpos.2 (mul_nonneg hθ (st_deriv_nonneg _))

theorem deriv_radArc_eq (r₀ r₁ θ₀ t : ℝ) :
    deriv (radArc r₀ r₁ θ₀) t = (pathRhoD r₀ r₁ t : ℂ) * cexp (pathTheta θ₀ t * I) +
      (pathRho r₀ r₁ t : ℂ) * ((pathThetaD θ₀ t : ℂ) * I * cexp (pathTheta θ₀ t * I)) := by
  have h1 := (hasDerivAt_pathRho r₀ r₁ t).ofReal_comp
  have h2 := (((hasDerivAt_pathTheta θ₀ t).ofReal_comp).mul_const I).cexp
  have := h1.mul h2
  rw [show radArc r₀ r₁ θ₀ = (fun y => ((pathRho r₀ r₁ y : ℝ) : ℂ)) *
    fun x => cexp (((pathTheta θ₀ x : ℝ) : ℂ) * I) from rfl, this.deriv]; ring

theorem norm_deriv_radArc_le {r₀ r₁ θ₀ : ℝ} (h0 : 0 < r₁) (h : r₁ ≤ r₀) (hθ : 0 ≤ θ₀) (t : ℝ) :
    ‖deriv (radArc r₀ r₁ θ₀) t‖ ≤ -pathRhoD r₀ r₁ t + pathRho r₀ r₁ t * -pathThetaD θ₀ t := by
  rw [deriv_radArc_eq]
  refine (norm_add_le _ _).trans ?_
  have hρ := (pathRho_mem h t).1
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_I, mul_one, abs_of_nonpos (pathRhoD_nonpos h t),
    abs_of_nonpos (pathThetaD_nonpos hθ t), abs_of_pos (show 0 < pathRho r₀ r₁ t by linarith)]
  rfl

theorem arg_radArc {r₀ r₁ θ₀ : ℝ} (h0 : 0 < r₁) (h : r₁ ≤ r₀) (hθ : 0 ≤ θ₀) (hθπ : θ₀ < π)
    (t : ℝ) : arg (radArc r₀ r₁ θ₀ t) = pathTheta θ₀ t := by
  obtain ⟨a, b⟩ := pathTheta_mem hθ t
  have hρ := (pathRho_mem h t).1
  rw [radArc, Complex.arg_ofReal_mul (by linarith) _, Complex.exp_mul_I,
    Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith⟩]

theorem st_deriv_of_one_lt {t : ℝ} (ht : 1 < t) : deriv Real.smoothTransition t = 0 := by
  have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
    filter_upwards [eventually_gt_nhds ht] with x hx
    exact Real.smoothTransition.one_of_one_le hx.le
  rw [this.deriv_eq, deriv_const]

theorem continuous_pathRho (r₀ r₁ : ℝ) : Continuous (pathRho r₀ r₁) := by
  unfold pathRho; have := Real.smoothTransition.continuous; fun_prop

theorem continuous_majF_pathRho {r₀ r₁ : ℝ} (h0 : 0 < r₁) (h : r₁ ≤ r₀) :
    Continuous fun t => majF (pathRho r₀ r₁ t) := by
  have hρ : ∀ t, 0 < pathRho r₀ r₁ t := fun t => lt_of_lt_of_le h0 (pathRho_mem h t).1
  have hc := continuous_pathRho r₀ r₁
  unfold majF
  refine Continuous.div ?_ hc fun t => (hρ t).ne'
  exact (continuous_const.add (hc.log fun t => (hρ t).ne').abs).rpow_const fun t =>
    Or.inl (add_pos_of_pos_of_nonneg one_pos (abs_nonneg _)).ne'

/-- The radial majorant `majF(ρ)(−ρ′)`. -/
noncomputable def radG1 (r₀ r₁ t : ℝ) : ℝ := majF (pathRho r₀ r₁ t) * -pathRhoD r₀ r₁ t

theorem integral_radG1_le {r₀ r₁ : ℝ} (h0 : 0 < r₁) (h : r₁ ≤ r₀) :
    ∫ t in (0 : ℝ)..2, radG1 r₀ r₁ t ≤ 3 := by
  have hρ : ∀ t, 0 < pathRho r₀ r₁ t := fun t => lt_of_lt_of_le h0 (pathRho_mem h t).1
  have hd : ∀ t, HasDerivAt (fun t => -(3 / 2) * gAnti (Real.log (pathRho r₀ r₁ t)))
      (radG1 r₀ r₁ t) t := by
    intro t
    have := ((hasDerivAt_gAnti _).comp t ((hasDerivAt_pathRho r₀ r₁ t).log (hρ t).ne')).const_mul
      (-(3 / 2 : ℝ))
    refine this.congr_deriv ?_
    have := (hρ t).ne'
    simp only [radG1, majF]; field_simp
  have hcont : Continuous (radG1 r₀ r₁) := by
    unfold radG1 pathRhoD
    exact (continuous_majF_pathRho h0 h).mul (continuous_const.mul continuous_st_deriv).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hcont.intervalIntegrable _ _)]
  have a := abs_le.1 (abs_gAnti_le (Real.log (pathRho r₀ r₁ 2)))
  have b := abs_le.1 (abs_gAnti_le (Real.log (pathRho r₀ r₁ 0)))
  linarith [a.1, a.2, b.1, b.2]

theorem integral_neg_pathThetaD {θ₀ : ℝ} :
    ∫ t in (0 : ℝ)..2, -pathThetaD θ₀ t = θ₀ := by
  have hd : ∀ t, HasDerivAt (fun t => -pathTheta θ₀ t) (-pathThetaD θ₀ t) t :=
    fun t => (hasDerivAt_pathTheta θ₀ t).neg
  have hcont : Continuous fun t => -pathThetaD θ₀ t := by
    unfold pathThetaD
    exact (continuous_const.mul (continuous_st_deriv.comp (continuous_id.sub continuous_const))).neg.neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hcont.intervalIntegrable _ _), pathTheta_of_le_one (by norm_num : (0 : ℝ) ≤ 1)]
  simp [pathTheta, Real.smoothTransition.one_of_one_le (le_refl (1 : ℝ)),
    show (2 : ℝ) - 1 = 1 by norm_num]

/-- **Variation integrals along `radArc`**: an integrand bounded by `K majF(ρ)|z′|` integrates
to at most `K(3 + θ₀)`. -/
theorem integral_le_majF_radArc {r₀ r₁ θ₀ K : ℝ} (h0 : 0 < r₁) (h : r₁ ≤ r₀) (hθ : 0 ≤ θ₀)
    (hK : 0 ≤ K) {Φ : ℝ → ℝ}
    (hΦ : ∀ σ, 0 < σ → Φ σ ≤ K * (majF (pathRho r₀ r₁ σ) * ‖deriv (radArc r₀ r₁ θ₀) σ‖)) :
    ∫ σ in Ioi 0, Φ σ ≤ K * (3 + θ₀) := by
  have hρ : ∀ t, 0 < pathRho r₀ r₁ t := fun t => lt_of_lt_of_le h0 (pathRho_mem h t).1
  set g : ℝ → ℝ := fun t => K * (radG1 r₀ r₁ t + -pathThetaD θ₀ t)
  have hgc : Continuous g := by
    have c1 : Continuous (radG1 r₀ r₁) := by
      unfold radG1 pathRhoD
      exact (continuous_majF_pathRho h0 h).mul (continuous_const.mul continuous_st_deriv).neg
    have c2 : Continuous fun t => -pathThetaD θ₀ t := by
      unfold pathThetaD
      exact (continuous_const.mul (continuous_st_deriv.comp
        (continuous_id.sub continuous_const))).neg.neg
    exact continuous_const.mul (c1.add c2)
  have hg0 : ∀ t, 2 < t → g t = 0 := by
    intro t ht
    simp [g, radG1, pathRhoD, pathThetaD, st_deriv_of_one_lt (by linarith : (1 : ℝ) < t),
      st_deriv_of_one_lt (by linarith : (1 : ℝ) < t - 1)]
  have hΦg : ∀ σ, 0 < σ → Φ σ ≤ g σ := by
    intro σ hσ
    refine (hΦ σ hσ).trans (mul_le_mul_of_nonneg_left ?_ hK)
    have hm := majF_pos (hρ σ)
    have hb := norm_deriv_radArc_le h0 h hθ σ
    have hmr : majF (pathRho r₀ r₁ σ) * pathRho r₀ r₁ σ ≤ 1 := by
      unfold majF; rw [div_mul_cancel₀ _ (hρ σ).ne']
      have := abs_nonneg (Real.log (pathRho r₀ r₁ σ))
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have hθd := pathThetaD_nonpos hθ σ
    calc majF (pathRho r₀ r₁ σ) * ‖deriv (radArc r₀ r₁ θ₀) σ‖
        ≤ majF (pathRho r₀ r₁ σ) * (-pathRhoD r₀ r₁ σ + pathRho r₀ r₁ σ * -pathThetaD θ₀ σ) :=
          mul_le_mul_of_nonneg_left hb hm.le
      _ = radG1 r₀ r₁ σ + (majF (pathRho r₀ r₁ σ) * pathRho r₀ r₁ σ) * -pathThetaD θ₀ σ := by
          unfold radG1; ring
      _ ≤ radG1 r₀ r₁ σ + 1 * -pathThetaD θ₀ σ := by gcongr; linarith
      _ = _ := by ring
  have hgi : IntegrableOn g (Ioi 0) :=
    integrableOn_Ioi_of_zero_after' hgc.continuousOn hg0
  have hgnn : ∀ t, 0 ≤ g t := by
    intro t
    have h1 : 0 ≤ radG1 r₀ r₁ t :=
      mul_nonneg (majF_pos (hρ t)).le (neg_nonneg.2 (pathRhoD_nonpos h t))
    have h2 := pathThetaD_nonpos hθ t
    exact mul_nonneg hK (by linarith)
  calc ∫ σ in Ioi 0, Φ σ ≤ ∫ σ in Ioi 0, g σ := by
        by_cases hi : IntegrableOn Φ (Ioi 0)
        · exact setIntegral_mono_on hi hgi measurableSet_Ioi fun σ hσ => hΦg σ hσ
        · rw [integral_undef hi]; exact setIntegral_nonneg measurableSet_Ioi fun t _ => hgnn t
    _ = ∫ t in (0 : ℝ)..2, g t := by
        rw [intervalIntegral.integral_of_le (by norm_num)]
        exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
          fun t ⟨ht, hn⟩ => hg0 t (by simp only [mem_Ioc, not_and, not_le] at hn; exact hn ht)
    _ = K * ((∫ t in (0 : ℝ)..2, radG1 r₀ r₁ t) + ∫ t in (0 : ℝ)..2, -pathThetaD θ₀ t) := by
        have c1 : Continuous (radG1 r₀ r₁) := by
          unfold radG1 pathRhoD
          exact (continuous_majF_pathRho h0 h).mul (continuous_const.mul continuous_st_deriv).neg
        have c2 : Continuous fun t => -pathThetaD θ₀ t := by
          unfold pathThetaD
          exact (continuous_const.mul (continuous_st_deriv.comp
            (continuous_id.sub continuous_const))).neg.neg
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
          (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
    _ ≤ K * (3 + θ₀) := by
        rw [integral_neg_pathThetaD]; gcongr; exact integral_radG1_le h0 h

/-- **Variation integrals of majorized integrands**: if `|H||ζ′| ≤ K majF(|z|)` on the sector
`0 ≤ ph z ≤ π − δ` and `0 ≤ W ≤ B`, then `∫ W|H(z)||γ′| ≤ BK(3 + π)` along every `radArc` in the
sector. -/
theorem variation_radArc_le {H : ℂ → ℂ} {δ K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hmaj : ∀ z, UpPt z → arg z ≤ π - δ → ‖H z‖ * ‖deriv zetaCut z‖ ≤ K * majF ‖z‖)
    {r₀ r₁ θ₀ : ℝ} (h0 : 0 < r₁) (h : r₁ ≤ r₀) (h1 : r₁ < 1) (hθ0 : 0 < θ₀) (hθδ : θ₀ ≤ π - δ)
    (hδ : 0 < δ) {W : ℝ → ℝ} (hW0 : ∀ σ, 0 ≤ W σ) (hW : ∀ σ, 0 < σ → W σ ≤ B) :
    ∫ σ in Ioi 0, W σ * ‖H (radArc r₀ r₁ θ₀ σ)‖ *
      ‖cxγ' (radArc r₀ r₁ θ₀) (deriv (radArc r₀ r₁ θ₀)) σ‖ ≤ B * K * (3 + π) := by
  have hθπ : θ₀ < π := by linarith
  calc _ ≤ B * K * (3 + θ₀) := by
        refine integral_le_majF_radArc h0 h hθ0.le (mul_nonneg hB hK) fun σ hσ => ?_
        have hz := UpPt.radArc h0 h h1 hθ0 hθπ σ
        have ha : arg (radArc r₀ r₁ θ₀ σ) ≤ π - δ := by
          rw [arg_radArc h0 h hθ0.le hθπ]; linarith [(pathTheta_mem hθ0.le σ).2]
        have hm := hmaj _ hz ha
        rw [norm_radArc h0 h] at hm
        simp only [cxγ', norm_mul]
        calc W σ * ‖H (radArc r₀ r₁ θ₀ σ)‖ *
              (‖deriv zetaCut (radArc r₀ r₁ θ₀ σ)‖ * ‖deriv (radArc r₀ r₁ θ₀) σ‖)
            = W σ * (‖H (radArc r₀ r₁ θ₀ σ)‖ * ‖deriv zetaCut (radArc r₀ r₁ θ₀ σ)‖) *
              ‖deriv (radArc r₀ r₁ θ₀) σ‖ := by ring
          _ ≤ B * (K * majF (pathRho r₀ r₁ σ)) * ‖deriv (radArc r₀ r₁ θ₀) σ‖ := by
              have := hW0 σ
              gcongr
              exact hW σ hσ
          _ = B * K * (majF (pathRho r₀ r₁ σ) * ‖deriv (radArc r₀ r₁ θ₀) σ‖) := by ring
    _ ≤ B * K * (3 + π) := by gcongr

end Azurite.DLMF
