/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxHRep

@[expose] public section

/-!
# The error bound for `E_H` along `arcUp`

With the majorants of `ψ` and `ψA_{n−1} − A″_{n−1}` on the sector, every integrand is dominated
along `arcUp` (`arcUp_dom_psi`, `arcUp_dom_g`). The Wronskian with `Y₁ = Ai(u)` has an integrable
derivative, hence a limit, which is `bH` (`vopB_cxEH_tendsto`; all paths share the final leg).
Then `e = E_H − bH·Ai(uω)` has both boundary Wronskians `→ 0`, `e(s) = ∫_s^∞ K g γ′`, and
`path_vop_bound` with `P = envPH`, `Q = (1+|u|)^{−1/4}F^ν`, `M = 1` (`kapF_arcUp_mono`) gives
`|E_H(z₀) − bH Ai(uω)| ≤ P(z₀)κ(|bH|C_aK_ψ + C_aK_G/ν^{2n−2})(3 + π)e^{κK_ψ(3+π)}`
(`errEH_arcUp_bound`).
-/

open Filter Topology Set Complex MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- `Q_H|Ai(uω)| ≤ C`. -/
theorem pathP_mul_cxY₂_le : ∃ C, 0 < C ∧ ∀ {ν : ℝ}, 1 ≤ ν → ∀ {z : ℝ → ℂ} {t : ℝ}, UpPt (z t) →
    pathP ν z t * ‖cxY₂ ν z t‖ ≤ C := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hA⟩ := aiW_envPH_bound
  refine ⟨C₁, hC₁, fun {ν} hν {z t} h => ?_⟩
  have h1 := (hA ν hν (z t) h).1
  have hpq := pathP_mul_pathQ_le (ν := ν) (z := fun _ => z t) (fun _ => h) 0
  have hP0 : 0 ≤ pathP ν z t := by
    have := kapF_rpow_pos (ν := ν) h; unfold pathP; positivity
  calc pathP ν z t * ‖cxY₂ ν z t‖ ≤ pathP ν z t * (C₁ * envPH ν (z t)) := by
        rw [cxY₂_eq_aiW]; gcongr
    _ = C₁ * (pathP ν (fun _ => z t) 0 * pathQ ν (fun _ => z t) 0) := by
        simp only [pathP, pathQ, envPH]; ring
    _ ≤ C₁ * 1 := by gcongr
    _ = C₁ := mul_one _

/-- `|Ai(u)| ≤ C Q_H`. -/
theorem cxY₁_le_pathP : ∃ C, 0 < C ∧ ∀ {ν : ℝ}, 0 < ν → ∀ {z : ℝ → ℂ} {t : ℝ}, UpPt (z t) →
    ‖cxY₁ ν z t‖ ≤ C * pathP ν z t := by
  obtain ⟨C, hC, hA⟩ := airyAi_weighted
  refine ⟨C, hC, fun {ν} hν {z t} h => ?_⟩
  have := hA (cN ν * zetaCut (z t))
  rw [show Real.exp (-(airyZeta (cN ν * zetaCut (z t))).re) = kapF (z t) ^ ν from
    exp_neg_re_airyZeta_scaled hν h] at this
  simp only [cxY₁, pathP]
  calc _ ≤ _ := this
    _ = _ := by ring

section ArcUpBd

variable {r₀ θ₀ δ : ℝ}

/-- The dominating function along `arcUp`. -/
noncomputable def arcUpDom (r₀ θ₀ t : ℝ) : ℝ := majF (upRho r₀ t) * upRhoD r₀ t + |upThetaD θ₀ t|

theorem continuous_arcUpDom (hr : 0 < r₀) (θ₀ : ℝ) : Continuous (arcUpDom r₀ θ₀) := by
  have hρ : ∀ t, 0 < upRho r₀ t := upRho_pos hr
  have hc := continuous_upRho r₀
  have hm : Continuous fun t => majF (upRho r₀ t) := by
    unfold majF
    refine Continuous.div ?_ hc fun t => (hρ t).ne'
    exact (continuous_const.add (hc.log fun t => (hρ t).ne').abs).rpow_const fun t =>
      Or.inl (add_pos_of_pos_of_nonneg one_pos (abs_nonneg _)).ne'
  exact (hm.mul (continuous_upRhoD r₀)).add (continuous_upThetaD θ₀).abs

theorem arcUp_maj {H : ℂ → ℂ} {K : ℝ}
    (hmaj : ∀ z, UpPt z → arg z ≤ π - δ → ‖H z‖ * ‖deriv zetaCut z‖ ≤ K * majF ‖z‖)
    (hδ : 0 < δ) (hδ2 : δ ≤ π / 2) (hr : 0 < r₀) (h0 : 0 < θ₀) (hθδ : θ₀ ≤ π - δ) (t : ℝ) :
    ‖H (arcUp r₀ θ₀ t)‖ * ‖cxγ' (arcUp r₀ θ₀) (deriv (arcUp r₀ θ₀)) t‖ ≤
      K * (majF (upRho r₀ t) * ‖deriv (arcUp r₀ θ₀) t‖) := by
  have hm := hmaj _ (arcUp_upPt hr h0 (by linarith) t) (arg_arcUp_le hδ hδ2 hr h0 hθδ t)
  rw [norm_arcUp r₀ θ₀ t hr] at hm
  simp only [cxγ', norm_mul]
  calc ‖H (arcUp r₀ θ₀ t)‖ * (‖deriv zetaCut (arcUp r₀ θ₀ t)‖ * ‖deriv (arcUp r₀ θ₀) t‖)
      = ‖H (arcUp r₀ θ₀ t)‖ * ‖deriv zetaCut (arcUp r₀ θ₀ t)‖ * ‖deriv (arcUp r₀ θ₀) t‖ := by ring
    _ ≤ K * majF (upRho r₀ t) * ‖deriv (arcUp r₀ θ₀) t‖ := by gcongr
    _ = _ := by ring

theorem arcUp_dom {H : ℂ → ℂ} {K : ℝ}
    (hmaj : ∀ z, UpPt z → arg z ≤ π - δ → ‖H z‖ * ‖deriv zetaCut z‖ ≤ K * majF ‖z‖)
    (hK : 0 ≤ K) (hδ : 0 < δ) (hδ2 : δ ≤ π / 2) (hr : 0 < r₀) (h0 : 0 < θ₀) (hθδ : θ₀ ≤ π - δ)
    (t : ℝ) :
    ‖H (arcUp r₀ θ₀ t)‖ * ‖cxγ' (arcUp r₀ θ₀) (deriv (arcUp r₀ θ₀)) t‖ ≤ K * arcUpDom r₀ θ₀ t := by
  have hm := hmaj _ (arcUp_upPt hr h0 (by linarith) t) (arg_arcUp_le hδ hδ2 hr h0 hθδ t)
  rw [norm_arcUp r₀ θ₀ t hr] at hm
  simp only [cxγ', norm_mul]
  calc ‖H (arcUp r₀ θ₀ t)‖ * (‖deriv zetaCut (arcUp r₀ θ₀ t)‖ * ‖deriv (arcUp r₀ θ₀) t‖)
      = ‖H (arcUp r₀ θ₀ t)‖ * ‖deriv zetaCut (arcUp r₀ θ₀ t)‖ * ‖deriv (arcUp r₀ θ₀) t‖ := by ring
    _ ≤ K * majF (upRho r₀ t) * ‖deriv (arcUp r₀ θ₀) t‖ := by gcongr
    _ = K * (majF (upRho r₀ t) * ‖deriv (arcUp r₀ θ₀) t‖) := by ring
    _ ≤ K * arcUpDom r₀ θ₀ t := by gcongr; exact majF_norm_deriv_arcUp_le hr t

/-- **The error bound for `E_H` along `arcUp`.** -/
theorem errEH_arcUp_bound {n : ℕ} (hn : 1 ≤ n) (hδ : 0 < δ) (hδ2 : δ ≤ π / 2) :
    ∃ K₀ Ca Kψ KG : ℝ, 0 < K₀ ∧ 0 < Ca ∧ 0 ≤ Kψ ∧ 0 ≤ KG ∧ ∀ ν : ℝ, 1 ≤ ν → ∀ Λ : ℂ, Λ ≠ 0 →
      ∀ r₀ θ₀ : ℝ, 0 < r₀ → 0 < θ₀ → θ₀ ≤ π - δ →
      ‖errEH ν n Λ (arcUp r₀ θ₀ 0) - bH ν n Λ * aiW (cN ν * zetaCut (arcUp r₀ θ₀ 0))‖ ≤
        pathQ ν (arcUp r₀ θ₀) 0 * (2 * K₀ / ‖cxW ν‖ *
          ((‖bH ν n Λ‖ * Ca * Kψ + Ca * KG / ν ^ (2 * (n - 1))) * (3 + π))) *
        Real.exp (2 * K₀ / ‖cxW ν‖ * (Kψ * (3 + π))) := by
  obtain ⟨K₀, hK₀, hker⟩ := airy_kernel_bound
  obtain ⟨Ca, hCa, hYa⟩ := pathP_mul_cxY₂_le
  obtain ⟨Kψ, hKψ, hψm⟩ := psi_majorant hδ
  obtain ⟨KG, hKG, hGm⟩ := gFun_majorant (n - 1) hδ
  obtain ⟨C₀, hC₀, hY₁b⟩ := cxY₁_le_pathP
  obtain ⟨C₁, C₂, hC₁, hC₂, hAW⟩ := aiW_envPH_bound
  refine ⟨K₀, Ca, Kψ, KG, hK₀, hCa, hKψ, hKG, fun ν hν Λ hΛ r₀ θ₀ hr h0 hθδ => ?_⟩
  have hνp : 0 < ν := by linarith
  have hθπ : θ₀ < π := by linarith
  set z := arcUp r₀ θ₀
  set z' := deriv (arcUp r₀ θ₀)
  have hz : ∀ t, HasDerivAt z (z' t) t := fun t =>
    (hasDerivAt_arcUp r₀ θ₀ t).differentiableAt.hasDerivAt
  have hz'c : Continuous z' := continuous_deriv_arcUp r₀ θ₀
  have hzc : Continuous z := continuous_arcUp r₀ θ₀
  have hup : ∀ t, UpPt (z t) := arcUp_upPt hr h0 hθπ
  have hs : ∀ t, z t ∈ slitPlane := fun t => (hup t).mem_slitPlane
  have cO : ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f slitPlane → Continuous fun t => f (z t) :=
    fun hf => hf.continuousOn.comp_continuous hzc hs
  obtain ⟨B, hB0, hBb⟩ := cxEH_bdd hν hn hΛ hr h0 hθπ
  set W := cxW ν
  have hW0 : W ≠ 0 := pW_ne_zero hνp
  have hWn : 0 < ‖W‖ := norm_pos_iff.2 hW0
  set D := arcUpDom r₀ θ₀
  have hDi : IntegrableOn D (Ioi 0) := integrableOn_arcUp_dom hr θ₀
  have hDc : Continuous D := continuous_arcUpDom hr θ₀
  have hD0 : ∀ t, 0 ≤ D t := fun t =>
    add_nonneg (mul_nonneg (majF_pos (upRho_pos hr t)).le (upRhoD_nonneg hr t)) (abs_nonneg _)
  -- majorants along the path
  have hψD : ∀ t, ‖psiC (z t)‖ * ‖cxγ' z z' t‖ ≤ Kψ * D t := fun t =>
    arcUp_dom hψm hKψ hδ hδ2 hr h0 hθδ t
  have hGD : ∀ t, ‖gFun (n - 1) (z t)‖ * ‖cxγ' z z' t‖ ≤ KG * D t := fun t =>
    arcUp_dom hGm hKG hδ hδ2 hr h0 hθδ t
  have hνpow : 1 ≤ ν ^ (2 * (n - 1)) := one_le_pow₀ hν
  have hRle : ∀ t, ‖remR ν n (z t)‖ ≤ ‖gFun (n - 1) (z t)‖ := fun t => by
    rw [norm_remR hνp]; exact div_le_self (norm_nonneg _) hνpow
  have hRD : ∀ t, ‖remR ν n (z t)‖ * ‖cxγ' z z' t‖ ≤ KG * D t := fun t =>
    (mul_le_mul_of_nonneg_right (hRle t) (norm_nonneg _)).trans (hGD t)
  -- envelopes
  have hF0 : ∀ t, 0 < kapF (z t) ^ ν := fun t => kapF_rpow_pos (hup t)
  have hcF : Continuous fun t => kapF (z t) ^ ν :=
    (continuous_kapF.comp hzc).rpow_const fun t => Or.inl (kapF_pos (hup t).ne_zero).ne'
  set u : ℝ → ℂ := fun t => cN ν * zetaCut (z t)
  have cu : Continuous u := continuous_const.mul (cO differentiableOn_zetaCut)
  have hc4 : Continuous fun t => (1 + ‖u t‖) ^ (-(1 / 4 : ℝ)) :=
    (continuous_const.add cu.norm).rpow_const fun t =>
      Or.inl (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)).ne'
  have cP : Continuous (pathQ ν z) := hc4.mul (hcF.inv₀ fun t => (hF0 t).ne')
  have cQ : Continuous (pathP ν z) := hc4.mul hcF
  have hP0 : ∀ t, 0 < pathQ ν z t := fun t => mul_pos (by positivity) (inv_pos.2 (hF0 t))
  have hQ0 : ∀ t, 0 ≤ pathP ν z t := fun t => (mul_pos (by positivity) (hF0 t)).le
  have hPQ : ∀ t, pathQ ν z t * pathP ν z t ≤ 1 := fun t => by
    rw [mul_comm]; exact pathP_mul_pathQ_le hup t
  have hY₁ : ∀ t, ‖cxY₁ ν z t‖ ≤ C₀ * pathP ν z t := fun t => hY₁b hνp (hup t)
  have hY₂ : ∀ t, ‖cxY₂ ν z t‖ ≤ C₁ * pathQ ν z t := fun t => by
    rw [cxY₂_eq_aiW]; exact (hAW ν hν (z t) (hup t)).1
  -- monotonicity of `F`
  have hmono := kapF_arcUp_mono hr h0 hθπ
  set f₀ := (kapF (z 0) ^ ν)⁻¹
  have hPf : ∀ t, 0 ≤ t → pathQ ν z t ≤ f₀ := by
    intro t ht
    have h1 : (1 + ‖u t‖) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (u t)]) (by norm_num)
    have h2 : (kapF (z t) ^ ν)⁻¹ ≤ f₀ := by
      refine inv_anti₀ (hF0 0) (Real.rpow_le_rpow (kapF_nonneg _) (hmono ht) hνp.le)
    calc pathQ ν z t = (1 + ‖u t‖) ^ (-(1 / 4 : ℝ)) * (kapF (z t) ^ ν)⁻¹ := rfl
      _ ≤ 1 * f₀ := by gcongr; exact (inv_pos.2 (hF0 t)).le
      _ = f₀ := one_mul _
  -- continuity
  have cE : Continuous (cxEH ν n Λ z) := cO (differentiableOn_errEH hνp hn Λ)
  have cY₁ : Continuous (cxY₁ ν z) := differentiable_airyAi.continuous.comp cu
  have cY₂ : Continuous (cxY₂ ν z) :=
    differentiable_airyAi.continuous.comp (cu.mul continuous_const)
  have cγ' : Continuous (cxγ' z z') :=
    ((differentiableOn_zetaCut.deriv isOpen_slitPlane).continuousOn.comp_continuous hzc hs).mul hz'c
  have cψ : Continuous fun t => psiC (z t) := cO differentiableOn_psiC
  have cR : Continuous fun t => remR ν n (z t) := cO (differentiableOn_remR ν n)
  have cG : Continuous (cxGH ν n Λ z) := (cψ.mul cE).sub (cR.mul cY₂)
  -- the forcing
  have hGb : ∀ t, ‖cxGH ν n Λ z t‖ ≤
      (B * ‖psiC (z t)‖ + C₁ * ‖remR ν n (z t)‖) * pathQ ν z t := fun t => by
    simp only [cxGH]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have := hBb t; have := hY₂ t
    calc ‖psiC (z t)‖ * ‖cxEH ν n Λ z t‖ + ‖remR ν n (z t)‖ * ‖cxY₂ ν z t‖
        ≤ ‖psiC (z t)‖ * (B * pathQ ν z t) + ‖remR ν n (z t)‖ * (C₁ * pathQ ν z t) := by gcongr
      _ = _ := by ring
  -- integrability of the Wronskian derivatives
  have hi₁ : IntegrableOn (fun σ => cxGH ν n Λ z σ * cxY₁ ν z σ * cxγ' z z' σ) (Ioi 0) := by
    refine (hDi.const_mul (C₀ * (B * Kψ + C₁ * KG))).mono'
      (((cG.mul cY₁).mul cγ').continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t _ => ?_)
    rw [norm_mul, norm_mul]
    have h1 := hGb t; have h2 := hY₁ t; have h3 := hPQ t; have h4 := hψD t; have h5 := hRD t
    have hp := hP0 t; have hq := hQ0 t
    calc ‖cxGH ν n Λ z t‖ * ‖cxY₁ ν z t‖ * ‖cxγ' z z' t‖
        ≤ (B * ‖psiC (z t)‖ + C₁ * ‖remR ν n (z t)‖) * pathQ ν z t * (C₀ * pathP ν z t) *
          ‖cxγ' z z' t‖ := by gcongr
      _ = C₀ * (pathQ ν z t * pathP ν z t) * (B * (‖psiC (z t)‖ * ‖cxγ' z z' t‖) +
          C₁ * (‖remR ν n (z t)‖ * ‖cxγ' z z' t‖)) := by ring
      _ ≤ C₀ * 1 * (B * (Kψ * D t) + C₁ * (KG * D t)) := by gcongr
      _ = C₀ * (B * Kψ + C₁ * KG) * D t := by ring
  have hi₂ : IntegrableOn (fun σ => cxGH ν n Λ z σ * cxY₂ ν z σ * cxγ' z z' σ) (Ioi 0) := by
    refine (hDi.const_mul (C₁ * f₀ ^ 2 * (B * Kψ + C₁ * KG))).mono'
      (((cG.mul cY₂).mul cγ').continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    rw [norm_mul, norm_mul]
    have h1 := hGb t; have h2 := hY₂ t; have h4 := hψD t; have h5 := hRD t
    have hp := hP0 t; have hpf := hPf t (le_of_lt ht)
    have hf0 : 0 ≤ f₀ := (inv_pos.2 (hF0 0)).le
    calc ‖cxGH ν n Λ z t‖ * ‖cxY₂ ν z t‖ * ‖cxγ' z z' t‖
        ≤ (B * ‖psiC (z t)‖ + C₁ * ‖remR ν n (z t)‖) * pathQ ν z t * (C₁ * pathQ ν z t) *
          ‖cxγ' z z' t‖ := by gcongr
      _ = C₁ * (pathQ ν z t * pathQ ν z t) * (B * (‖psiC (z t)‖ * ‖cxγ' z z' t‖) +
          C₁ * (‖remR ν n (z t)‖ * ‖cxγ' z z' t‖)) := by ring
      _ ≤ C₁ * (f₀ * f₀) * (B * (Kψ * D t) + C₁ * (KG * D t)) := by gcongr
      _ = C₁ * f₀ ^ 2 * (B * Kψ + C₁ * KG) * D t := by ring
  -- derivatives
  have hEd := cxEH_derivs hνp hn Λ hz hs
  have hYd := cxY_derivs hνp hz hs
  set c : ℝ → ℂ := fun t => (ν : ℂ) ^ 2 * zetaCut (z t)
  -- the Wronskian with `Y₁` tends to `bH`
  set Fb := vopB (cxEH ν n Λ z) (cxEH₁ ν n Λ z) (cxY₁ ν z) (cxY₁d ν z) W
  have hFb : ∀ t, HasDerivAt Fb (cxGH ν n Λ z t * cxY₁ ν z t * cxγ' z z' t / W) t :=
    hasDerivAt_vopB (c := c) (fun t => (hEd t).1) (fun t => (hEd t).2) (fun t => (hYd t).1)
      (fun t => (hYd t).2.1)
  have hi₁W : IntegrableOn (fun σ => cxGH ν n Λ z σ * cxY₁ ν z σ * cxγ' z z' σ / W) (Ioi 0) :=
    hi₁.div_const W
  set L := Fb 0 + ∫ σ in Ioi 0, cxGH ν n Λ z σ * cxY₁ ν z σ * cxγ' z z' σ / W
  have hFL : Tendsto Fb atTop (𝓝 L) := by
    have h1 := (intervalIntegral_tendsto_integral_Ioi 0 hi₁W tendsto_id).const_add (Fb 0)
    refine h1.congr' (eventually_atTop.2 ⟨0, fun t ht => ?_⟩)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hFb x)
      ((((cG.mul cY₁).mul cγ').div_const W).intervalIntegrable _ _)]
    simp
  have hbL : bH ν n Λ = L := by
    have h2 : Tendsto (fun y : ℝ => vopBH ν n Λ ((y : ℂ) * I)) atTop (𝓝 L) := by
      refine (hFL.comp (tendsto_id.atTop_div_const hr)).congr'
        (eventually_atTop.2 ⟨2 * r₀, fun y hy => ?_⟩)
      have ht : 2 ≤ y / r₀ := by rw [le_div_iff₀ hr]; linarith
      have hzt : z (y / r₀) = ((y : ℝ) : ℂ) * I := by
        rw [show z (y / r₀) = arcUp r₀ θ₀ (y / r₀) from rfl, arcUp_ray ht]
        congr 2; field_simp
      simp only [Function.comp_apply, id, Fb, vopB, vopBH, cxEH, cxEH₁, cxY₁, cxY₁d, hzt, W]
    exact h2.limUnder_eq
  rw [← hbL] at hFL
  set b := bH ν n Λ
  -- the representation of `e = E_H − bY₂`
  set e : ℝ → ℂ := fun t => cxEH ν n Λ z t - b * cxY₂ ν z t
  set e₁ : ℝ → ℂ := fun t => cxEH₁ ν n Λ z t - b * cxY₂d ν z t
  have he : ∀ t, HasDerivAt e (e₁ t * cxγ' z z' t) t := fun t =>
    ((hEd t).1.sub ((hYd t).2.2.1.const_mul b)).congr_deriv (by simp only [e₁]; ring)
  have he₁ : ∀ t, HasDerivAt e₁ ((c t * e t + cxGH ν n Λ z t) * cxγ' z z' t) t := fun t =>
    ((hEd t).2.sub ((hYd t).2.2.2.const_mul b)).congr_deriv (by simp only [e, c]; ring)
  have hA0 : Tendsto (vopA e e₁ (cxY₂ ν z) (cxY₂d ν z) W) atTop (𝓝 0) := by
    refine (vopA_cxEH_tendsto hν hn hΛ hr (θ₀ := θ₀)).congr fun t => ?_
    simp only [vopA, e, e₁]; ring
  have hB0 : Tendsto (vopB e e₁ (cxY₁ ν z) (cxY₁d ν z) W) atTop (𝓝 0) := by
    have := hFL.sub_const b
    rw [sub_self] at this
    refine this.congr fun t => ?_
    have hw : cxY₁ ν z t * cxY₂d ν z t - cxY₁d ν z t * cxY₂ ν z t = W := pW_wronskian ν z t
    simp only [Fb, vopB, e, e₁]
    field_simp
    linear_combination b * hw
  have hrep : ∀ s, 0 ≤ s → e s = ∫ σ in Ioi s, vopK (cxY₁ ν z) (cxY₂ ν z) W s σ *
      (cxGH ν n Λ z σ * cxγ' z z' σ) := by
    intro s hs0
    have hsub : Ioi s ⊆ Ioi (0 : ℝ) := fun σ hσ => lt_of_le_of_lt hs0 hσ
    have := path_vop_lim hW0 (pW_wronskian ν z) he he₁ (fun t => (hYd t).1) (fun t => (hYd t).2.1)
      (fun t => (hYd t).2.2.1) (fun t => (hYd t).2.2.2) cG cγ' hA0 hB0 (s := s)
      (hi₁.mono_set hsub) (hi₂.mono_set hsub)
    simpa using this
  -- Gronwall
  set κ := 2 * K₀ / ‖W‖
  have hκ : 0 ≤ κ := by positivity
  have hfe : ∀ t, Real.exp (-(airyZeta (u t)).re) = kapF (z t) ^ ν := fun t =>
    exp_neg_re_airyZeta_scaled hνp (hup t)
  have hfi : ∀ t, Real.exp (airyZeta (u t)).re = (kapF (z t) ^ ν)⁻¹ := fun t => by
    rw [← hfe t, ← Real.exp_neg, neg_neg]
  have harg : ∀ t, arg (u t) ≤ 0 := fun t => arg_scaled_zeta_nonpos hνp (hup t)
  have ce : Continuous e := cE.sub (continuous_const.mul cY₂)
  have hFn : ∀ t, ‖cxGH ν n Λ z t‖ ≤ ‖psiC (z t)‖ * ‖e t‖ +
      ‖psiC (z t) * b - remR ν n (z t)‖ * ‖cxY₂ ν z t‖ := fun t => by
    have : cxGH ν n Λ z t = psiC (z t) * e t + (psiC (z t) * b - remR ν n (z t)) * cxY₂ ν z t := by
      simp only [cxGH, e]; ring
    rw [this]; refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
  have hQF : ∀ t, pathP ν z t * (‖psiC (z t) * b - remR ν n (z t)‖ * ‖cxY₂ ν z t‖) *
      ‖cxγ' z z' t‖ ≤ Ca * (‖b‖ * (‖psiC (z t)‖ * ‖cxγ' z z' t‖) +
        ‖remR ν n (z t)‖ * ‖cxγ' z z' t‖) := fun t => by
    have h1 := hYa hν (z := z) (t := t) (hup t)
    have h2 : ‖psiC (z t) * b - remR ν n (z t)‖ ≤ ‖psiC (z t)‖ * ‖b‖ + ‖remR ν n (z t)‖ := by
      refine (norm_sub_le _ _).trans ?_; rw [norm_mul]
    calc pathP ν z t * (‖psiC (z t) * b - remR ν n (z t)‖ * ‖cxY₂ ν z t‖) * ‖cxγ' z z' t‖
        = ‖psiC (z t) * b - remR ν n (z t)‖ * (pathP ν z t * ‖cxY₂ ν z t‖) * ‖cxγ' z z' t‖ := by
          ring
      _ ≤ (‖psiC (z t)‖ * ‖b‖ + ‖remR ν n (z t)‖) * Ca * ‖cxγ' z z' t‖ := by
          have := hQ0 t
          gcongr
      _ = _ := by ring
  have hPQψ : ∀ t, pathQ ν z t * pathP ν z t * ‖psiC (z t)‖ * ‖cxγ' z z' t‖ ≤
      ‖psiC (z t)‖ * ‖cxγ' z z' t‖ := fun t => by
    have := hPQ t
    calc pathQ ν z t * pathP ν z t * ‖psiC (z t)‖ * ‖cxγ' z z' t‖
        = (pathQ ν z t * pathP ν z t) * (‖psiC (z t)‖ * ‖cxγ' z z' t‖) := by ring
      _ ≤ 1 * (‖psiC (z t)‖ * ‖cxγ' z z' t‖) := by gcongr
      _ = _ := one_mul _
  have cF : Continuous fun t => pathP ν z t *
      (‖psiC (z t) * b - remR ν n (z t)‖ * ‖cxY₂ ν z t‖) * ‖cxγ' z z' t‖ :=
    (cQ.mul (((cψ.mul continuous_const).sub cR).norm.mul cY₂.norm)).mul cγ'.norm
  have cPQψ : Continuous fun t => pathQ ν z t * pathP ν z t * ‖psiC (z t)‖ * ‖cxγ' z z' t‖ :=
    ((cP.mul cQ).mul cψ.norm).mul cγ'.norm
  have hiF : IntegrableOn (fun t => pathP ν z t *
      (‖psiC (z t) * b - remR ν n (z t)‖ * ‖cxY₂ ν z t‖) * ‖cxγ' z z' t‖) (Ioi 0) := by
    refine (hDi.const_mul (Ca * (‖b‖ * Kψ + KG))).mono'
      (cF.continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t _ => ?_)
    have h0 : 0 ≤ pathP ν z t * (‖psiC (z t) * b - remR ν n (z t)‖ * ‖cxY₂ ν z t‖) *
        ‖cxγ' z z' t‖ := by have := hQ0 t; positivity
    rw [Real.norm_of_nonneg h0]
    have := hψD t; have := hRD t
    calc _ ≤ Ca * (‖b‖ * (‖psiC (z t)‖ * ‖cxγ' z z' t‖) + ‖remR ν n (z t)‖ * ‖cxγ' z z' t‖) :=
          hQF t
      _ ≤ Ca * (‖b‖ * (Kψ * D t) + KG * D t) := by gcongr
      _ = _ := by ring
  have hiψ : IntegrableOn (fun t => pathQ ν z t * pathP ν z t * ‖psiC (z t)‖ * ‖cxγ' z z' t‖)
      (Ioi 0) := by
    refine (hDi.const_mul Kψ).mono' (cPQψ.continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t _ => ?_)
    have h0 : 0 ≤ pathQ ν z t * pathP ν z t * ‖psiC (z t)‖ * ‖cxγ' z z' t‖ := by
      have := hP0 t; have := hQ0 t; positivity
    rw [Real.norm_of_nonneg h0]
    exact (hPQψ t).trans (hψD t)
  have hres := path_vop_bound (e := e) (g := cxGH ν n Λ z) (γ' := cxγ' z z')
    (K := vopK (cxY₁ ν z) (cxY₂ ν z) W) (P := pathQ ν z) (Q := pathP ν z)
    (ψ := fun t => ‖psiC (z t)‖)
    (F := fun t => ‖psiC (z t) * b - remR ν n (z t)‖ * ‖cxY₂ ν z t‖)
    (B := B + ‖b‖ * C₁) (β := 0) hκ (fun s _ => hP0 s) (fun s _ => hQ0 s)
    (fun s _ => norm_nonneg _) (fun s _ => by positivity)
    (fun s hs => by rw [← hrep s hs, sub_self, norm_zero, zero_mul])
    (fun s hs σ hsσ => by
      have hm : kapF (z s) ^ ν ≤ kapF (z σ) ^ ν :=
        Real.rpow_le_rpow (kapF_nonneg _) (hmono hsσ) hνp.le
      have hk := hker (u := u σ) (v := u s) (M := 1) (harg σ) (harg s) le_rfl
        (by rw [hfe, hfe, one_mul]; exact hm)
      rw [hfe σ, hfi s] at hk
      simp only [vopK, norm_div]
      rw [div_le_iff₀ hWn]
      have hneg : cxY₁ ν z s * cxY₂ ν z σ - cxY₂ ν z s * cxY₁ ν z σ =
          -(airyAi (u σ) * airyAi (u s * omegaA) - airyAi (u σ * omegaA) * airyAi (u s)) := by
        simp only [cxY₁, cxY₂, u]; ring
      rw [hneg, norm_neg]
      calc _ ≤ _ := hk
        _ = κ * pathQ ν z s * pathP ν z σ * ‖W‖ := by
            simp only [κ, pathQ, pathP, u]; field_simp; ring)
    (fun σ _ => hFn σ) ((ce.norm.div cP fun t => (hP0 t).ne').continuousOn)
    (fun s _ => by
      rw [div_le_iff₀ (hP0 s)]
      have := hBb s; have := hY₂ s
      calc ‖e s‖ ≤ ‖cxEH ν n Λ z s‖ + ‖b‖ * ‖cxY₂ ν z s‖ := by
            refine (norm_sub_le _ _).trans ?_; rw [norm_mul]
        _ ≤ B * pathQ ν z s + ‖b‖ * (C₁ * pathQ ν z s) := by gcongr
        _ = _ := by ring)
    ((continuous_const.mul cPQψ).continuousOn) hiF hiψ
  -- the integrals
  have hθ : |π / 2 - θ₀| ≤ π := by rw [abs_le]; constructor <;> linarith [Real.pi_pos]
  set X := ‖b‖ * Ca * Kψ + Ca * KG / ν ^ (2 * (n - 1))
  have hX : 0 ≤ X := by positivity
  have hIF : ∫ σ in Ioi 0, pathP ν z σ * (‖psiC (z σ) * b - remR ν n (z σ)‖ * ‖cxY₂ ν z σ‖) *
      ‖cxγ' z z' σ‖ ≤ X * (3 + π) := by
    refine integral_le_majF_arcUp hr hθ hX fun σ _ => ?_
    have h1 := arcUp_maj hψm hδ hδ2 hr h0 hθδ σ
    have h2 := arcUp_maj hGm hδ hδ2 hr h0 hθδ σ
    have hR : ‖remR ν n (z σ)‖ * ‖cxγ' z z' σ‖ ≤
        KG / ν ^ (2 * (n - 1)) * (majF (upRho r₀ σ) * ‖deriv (arcUp r₀ θ₀) σ‖) := by
      rw [norm_remR hνp, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right
        (by positivity)]
      exact h2
    calc _ ≤ Ca * (‖b‖ * (‖psiC (z σ)‖ * ‖cxγ' z z' σ‖) + ‖remR ν n (z σ)‖ * ‖cxγ' z z' σ‖) :=
          hQF σ
      _ ≤ Ca * (‖b‖ * (Kψ * (majF (upRho r₀ σ) * ‖deriv (arcUp r₀ θ₀) σ‖)) +
          KG / ν ^ (2 * (n - 1)) * (majF (upRho r₀ σ) * ‖deriv (arcUp r₀ θ₀) σ‖)) := by gcongr
      _ = _ := by simp only [X]; ring
  have hIψ : ∫ σ in Ioi 0, pathQ ν z σ * pathP ν z σ * ‖psiC (z σ)‖ * ‖cxγ' z z' σ‖ ≤
      Kψ * (3 + π) :=
    integral_le_majF_arcUp hr hθ hKψ fun σ _ =>
      (hPQψ σ).trans (arcUp_maj hψm hδ hδ2 hr h0 hθδ σ)
  have he0 : e 0 = errEH ν n Λ (arcUp r₀ θ₀ 0) - b * aiW (cN ν * zetaCut (arcUp r₀ θ₀ 0)) := rfl
  rw [← he0]
  calc ‖e 0‖ ≤ _ := hres
    _ ≤ pathQ ν z 0 * (0 + κ * (X * (3 + π))) * Real.exp (κ * (Kψ * (3 + π))) := by
        have := (hP0 0).le
        gcongr
    _ = _ := by simp only [κ, X, W]; ring

end ArcUpBd

end Azurite.DLMF
