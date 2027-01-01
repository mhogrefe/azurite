/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxDFinal

@[expose] public section

/-!
# The `H` representation package along `arcUp`

`errEH_arcUp_vop`: for `e = E_H − bH·Ai(uω)`, `e₁ = DE_H − bH·(Ai(uω))′`: the derivative identities,
both boundary Wronskians `→ 0`, and the integrability needed by `path_vop_deriv_bound`.
-/

open Filter Topology Set Complex MeasureTheory
open scoped Real

namespace Azurite.DLMF

variable {δ : ℝ}

theorem errEH_arcUp_vop {n : ℕ} (hn : 1 ≤ n) (hδ : 0 < δ) (hδ2 : δ ≤ π / 2) {ν : ℝ} (hν : 1 ≤ ν)
    {Λ : ℂ} (hΛ : Λ ≠ 0) {r₀ θ₀ : ℝ} (hr : 0 < r₀) (h0 : 0 < θ₀) (hθδ : θ₀ ≤ π - δ) :
    (∀ t, HasDerivAt (fun t => cxEH ν n Λ (arcUp r₀ θ₀) t - bH ν n Λ * cxY₂ ν (arcUp r₀ θ₀) t)
      ((cxEH₁ ν n Λ (arcUp r₀ θ₀) t - bH ν n Λ * cxY₂d ν (arcUp r₀ θ₀) t) *
        cxγ' (arcUp r₀ θ₀) (deriv (arcUp r₀ θ₀)) t) t) ∧
    (∀ t, HasDerivAt (fun t => cxEH₁ ν n Λ (arcUp r₀ θ₀) t - bH ν n Λ * cxY₂d ν (arcUp r₀ θ₀) t)
      (((ν : ℂ) ^ 2 * zetaCut (arcUp r₀ θ₀ t) *
        (cxEH ν n Λ (arcUp r₀ θ₀) t - bH ν n Λ * cxY₂ ν (arcUp r₀ θ₀) t) +
        cxGH ν n Λ (arcUp r₀ θ₀) t) * cxγ' (arcUp r₀ θ₀) (deriv (arcUp r₀ θ₀)) t) t) ∧
    Tendsto (vopA (fun t => cxEH ν n Λ (arcUp r₀ θ₀) t - bH ν n Λ * cxY₂ ν (arcUp r₀ θ₀) t)
      (fun t => cxEH₁ ν n Λ (arcUp r₀ θ₀) t - bH ν n Λ * cxY₂d ν (arcUp r₀ θ₀) t)
      (cxY₂ ν (arcUp r₀ θ₀)) (cxY₂d ν (arcUp r₀ θ₀)) (cxW ν)) atTop (𝓝 0) ∧
    Tendsto (vopB (fun t => cxEH ν n Λ (arcUp r₀ θ₀) t - bH ν n Λ * cxY₂ ν (arcUp r₀ θ₀) t)
      (fun t => cxEH₁ ν n Λ (arcUp r₀ θ₀) t - bH ν n Λ * cxY₂d ν (arcUp r₀ θ₀) t)
      (cxY₁ ν (arcUp r₀ θ₀)) (cxY₁d ν (arcUp r₀ θ₀)) (cxW ν)) atTop (𝓝 0) ∧
    IntegrableOn (fun σ => cxGH ν n Λ (arcUp r₀ θ₀) σ * cxY₁ ν (arcUp r₀ θ₀) σ *
      cxγ' (arcUp r₀ θ₀) (deriv (arcUp r₀ θ₀)) σ) (Ioi 0) ∧
    IntegrableOn (fun σ => cxGH ν n Λ (arcUp r₀ θ₀) σ * cxY₂ ν (arcUp r₀ θ₀) σ *
      cxγ' (arcUp r₀ θ₀) (deriv (arcUp r₀ θ₀)) σ) (Ioi 0) ∧
    Continuous (cxGH ν n Λ (arcUp r₀ θ₀)) ∧
    Continuous (cxγ' (arcUp r₀ θ₀) (deriv (arcUp r₀ θ₀))) := by
  obtain ⟨Ca, hCa, hYa⟩ := pathP_mul_cxY₂_le
  obtain ⟨Kψ, hKψ, hψm⟩ := psi_majorant hδ
  obtain ⟨KG, hKG, hGm⟩ := gFun_majorant (n - 1) hδ
  obtain ⟨C₀, hC₀, hY₁b⟩ := cxY₁_le_pathP
  obtain ⟨C₁, C₂, hC₁, hC₂, hAW⟩ := aiW_envPH_bound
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
  exact ⟨he, he₁, hA0, hB0, hi₁, hi₂, cG, cγ'⟩

/-- The `H` derivative envelope `(1 + |u|)^{1/4}F^{−ν}` along a path. -/
noncomputable def pathQ1 (ν : ℝ) (z : ℝ → ℂ) (t : ℝ) : ℝ :=
  (1 + ‖cN ν * zetaCut (z t)‖) ^ (1 / 4 : ℝ) * (kapF (z t) ^ ν)⁻¹

/-- **`DE_H` at the start of `arcUp`**, given `|E_H| ≤ εP_H` along the path. -/
theorem errE1H_arcUp_bound {n : ℕ} (hn : 1 ≤ n) (hδ : 0 < δ) (hδ2 : δ ≤ π / 2) :
    ∃ CD C' C₀ C₁ : ℝ, 0 < CD ∧ 0 < C' ∧ 0 < C₀ ∧ 0 < C₁ ∧ ∀ {ν : ℝ}, 1 ≤ ν → ∀ {Λ : ℂ},
      Λ ≠ 0 → ∀ {r₀ θ₀ : ℝ}, 0 < r₀ → 0 < θ₀ → θ₀ ≤ π - δ → ∀ {ε : ℝ}, 0 ≤ ε →
      (∀ σ, 0 ≤ σ → ‖errEH ν n Λ (arcUp r₀ θ₀ σ)‖ ≤ ε * pathQ ν (arcUp r₀ θ₀) σ) →
      ‖errE1H ν n Λ (arcUp r₀ θ₀ 0)‖ ≤ ‖cN ν‖ * C' * ‖bH ν n Λ‖ * pathQ1 ν (arcUp r₀ θ₀) 0 +
        2 * π * pathQ1 ν (arcUp r₀ θ₀) 0 * (CD * C₁ + C' * C₀) *
          (ε * (∫ σ in Ioi 0, ‖psiC (arcUp r₀ θ₀ σ)‖ *
            ‖cxγ' (arcUp r₀ θ₀) (deriv (arcUp r₀ θ₀)) σ‖) +
            C₁ * ∫ σ in Ioi 0, ‖remR ν n (arcUp r₀ θ₀ σ)‖ *
              ‖cxγ' (arcUp r₀ θ₀) (deriv (arcUp r₀ θ₀)) σ‖) := by
  obtain ⟨CD, hCD, hD⟩ := airyAiD_weighted
  obtain ⟨C', hC', hP⟩ := airy_partner_weighted
  obtain ⟨C₀, hC₀, hY₁b⟩ := cxY₁_le_pathP
  obtain ⟨C₁, C₂, hC₁, hC₂, hAW⟩ := aiW_envPH_bound
  obtain ⟨Kψ, hKψ, hψm⟩ := psi_majorant hδ
  obtain ⟨KG, hKG, hGm⟩ := gFun_majorant (n - 1) hδ
  refine ⟨CD, C', C₀, C₁, hCD, hC', hC₀, hC₁, fun {ν} hν {Λ} hΛ {r₀ θ₀} hr h0 hθδ {ε} hε hpt => ?_⟩
  have hνp : 0 < ν := by linarith
  have hθπ : θ₀ < π := by linarith
  obtain ⟨he, he₁, hA0, hB0, hi₁, hi₂, cG, cγ'⟩ := errEH_arcUp_vop hn hδ hδ2 hν hΛ hr h0 hθδ
  set z := arcUp r₀ θ₀
  set b := bH ν n Λ
  have hup : ∀ t, UpPt (z t) := arcUp_upPt hr h0 hθπ
  have hs : ∀ t, z t ∈ slitPlane := fun t => (hup t).mem_slitPlane
  have hz : ∀ t, HasDerivAt z (deriv z t) t := fun t =>
    (hasDerivAt_arcUp r₀ θ₀ t).differentiableAt.hasDerivAt
  have hYd := cxY_derivs hνp hz hs
  have hW0 := pW_ne_zero hνp
  have hbound := path_vop_deriv_bound (W := cxW ν) hW0 (pW_wronskian ν z) he he₁
    (fun t => (hYd t).1) (fun t => (hYd t).2.1) (fun t => (hYd t).2.2.1) (fun t => (hYd t).2.2.2)
    cG cγ' hA0 hB0 (s := 0) hi₁ hi₂
  simp only [norm_zero, zero_add] at hbound
  set u : ℝ → ℂ := fun t => cN ν * zetaCut (z t)
  have hf : ∀ t, Real.exp (-(airyZeta (u t)).re) = kapF (z t) ^ ν := fun t =>
    exp_neg_re_airyZeta_scaled hνp (hup t)
  have hfi : ∀ t, Real.exp (airyZeta (u t)).re = (kapF (z t) ^ ν)⁻¹ := fun t => by
    rw [← hf t, ← Real.exp_neg, neg_neg]
  have harg : ∀ t, arg (u t) ≤ 0 := fun t => arg_scaled_zeta_nonpos hνp (hup t)
  have hF0 : ∀ t, 0 < kapF (z t) ^ ν := fun t => kapF_rpow_pos (hup t)
  have hωn : ‖cexp (2 * π * I / 3)‖ = 1 := by
    rw [show (2 * π * I / 3 : ℂ) = ((2 * π / 3 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  set f₀ := kapF (z 0) ^ ν
  set p4 := (1 + ‖u 0‖) ^ (1 / 4 : ℝ)
  have hQ1 : pathQ1 ν z 0 = p4 * f₀⁻¹ := rfl
  have hY₁d : ‖cxY₁d ν z 0‖ ≤ ‖cN ν‖ * (CD * (p4 * f₀)) := by
    simp only [cxY₁d, norm_mul]
    have := hD (u 0); rw [hf 0] at this
    gcongr
    calc _ ≤ _ := this
      _ = _ := by ring
  have hY₂d : ‖cxY₂d ν z 0‖ ≤ ‖cN ν‖ * (C' * pathQ1 ν z 0) := by
    simp only [cxY₂d, norm_mul, omegaA, hωn, mul_one]
    have := ((hP (u 0)).1 (harg 0)).2; rw [hfi 0] at this
    gcongr
    calc _ ≤ _ := this
      _ = _ := by rw [hQ1]; ring
  -- pointwise bounds
  set Pt := pathQ ν z
  have hPt0 : ∀ t, 0 ≤ Pt t := fun t => (mul_pos (by positivity) (inv_pos.2 (hF0 t))).le
  have hY₂ : ∀ t, ‖cxY₂ ν z t‖ ≤ C₁ * Pt t := fun t => by
    rw [cxY₂_eq_aiW]; exact (hAW ν hν (z t) (hup t)).1
  have hY₁ : ∀ t, ‖cxY₁ ν z t‖ ≤ C₀ * pathP ν z t := fun t => hY₁b hνp (hup t)
  have hPQ : ∀ t, Pt t * pathP ν z t ≤ 1 := fun t => by
    rw [mul_comm]; exact pathP_mul_pathQ_le hup t
  have hG : ∀ σ, 0 ≤ σ → ‖cxGH ν n Λ z σ‖ ≤ (ε * ‖psiC (z σ)‖ + C₁ * ‖remR ν n (z σ)‖) * Pt σ := by
    intro σ hσ
    simp only [cxGH]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 : ‖cxEH ν n Λ z σ‖ ≤ ε * Pt σ := hpt σ hσ
    have := hY₂ σ
    calc ‖psiC (z σ)‖ * ‖cxEH ν n Λ z σ‖ + ‖remR ν n (z σ)‖ * ‖cxY₂ ν z σ‖
        ≤ ‖psiC (z σ)‖ * (ε * Pt σ) + ‖remR ν n (z σ)‖ * (C₁ * Pt σ) := by gcongr
      _ = _ := by ring
  have hmono := kapF_arcUp_mono hr h0 hθπ
  have hPf : ∀ σ, 0 ≤ σ → Pt σ ≤ f₀⁻¹ := fun σ hσ => by
    have h1 : (1 + ‖u σ‖) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (u σ)]) (by norm_num)
    have h2 : (kapF (z σ) ^ ν)⁻¹ ≤ f₀⁻¹ :=
      inv_anti₀ (hF0 0) (Real.rpow_le_rpow (kapF_nonneg _) (hmono hσ) hνp.le)
    calc Pt σ = (1 + ‖u σ‖) ^ (-(1 / 4 : ℝ)) * (kapF (z σ) ^ ν)⁻¹ := rfl
      _ ≤ 1 * f₀⁻¹ := mul_le_mul h1 h2 (inv_pos.2 (hF0 σ)).le zero_le_one
      _ = f₀⁻¹ := one_mul _
  -- the integrals
  set Jψ := ∫ σ in Ioi 0, ‖psiC (z σ)‖ * ‖cxγ' z (deriv z) σ‖
  set JR := ∫ σ in Ioi 0, ‖remR ν n (z σ)‖ * ‖cxγ' z (deriv z) σ‖
  have cψ : Continuous fun t => psiC (z t) :=
    differentiableOn_psiC.continuousOn.comp_continuous (continuous_arcUp r₀ θ₀) hs
  have cR : Continuous fun t => remR ν n (z t) :=
    (differentiableOn_remR ν n).continuousOn.comp_continuous (continuous_arcUp r₀ θ₀) hs
  have iψ : IntegrableOn (fun σ => ‖psiC (z σ)‖ * ‖cxγ' z (deriv z) σ‖) (Ioi 0) :=
    integrableOn_of_le_majF_arcUp (K := Kψ) hr (cψ.norm.mul cγ'.norm).continuousOn fun σ _ => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact arcUp_maj hψm hδ hδ2 hr h0 hθδ σ
  have iR : IntegrableOn (fun σ => ‖remR ν n (z σ)‖ * ‖cxγ' z (deriv z) σ‖) (Ioi 0) :=
    integrableOn_of_le_majF_arcUp (K := KG) hr (cR.norm.mul cγ'.norm).continuousOn fun σ _ => by
      rw [Real.norm_of_nonneg (by positivity)]
      refine le_trans ?_ (arcUp_maj hGm hδ hδ2 hr h0 hθδ σ)
      rw [norm_remR hνp]
      gcongr
      exact div_le_self (norm_nonneg _) (one_le_pow₀ hν)
  have hcomb : IntegrableOn (fun σ => ε * (‖psiC (z σ)‖ * ‖cxγ' z (deriv z) σ‖) +
      C₁ * (‖remR ν n (z σ)‖ * ‖cxγ' z (deriv z) σ‖)) (Ioi 0) :=
    (iψ.const_mul ε).add (iR.const_mul C₁)
  have hcombI : ∫ σ in Ioi 0, (ε * (‖psiC (z σ)‖ * ‖cxγ' z (deriv z) σ‖) +
      C₁ * (‖remR ν n (z σ)‖ * ‖cxγ' z (deriv z) σ‖)) = ε * Jψ + C₁ * JR := by
    rw [integral_add (iψ.const_mul ε) (iR.const_mul C₁), integral_const_mul, integral_const_mul]
  have cY₁ : Continuous (cxY₁ ν z) := continuous_iff_continuousAt.2 fun t => ((hYd t).1).continuousAt
  have cY₂ : Continuous (cxY₂ ν z) := continuous_iff_continuousAt.2 fun t => ((hYd t).2.2.1).continuousAt
  have hI₂ : ∫ σ in Ioi 0, ‖cxGH ν n Λ z σ * cxY₂ ν z σ * cxγ' z (deriv z) σ‖ ≤
      C₁ * f₀⁻¹ ^ 2 * (ε * Jψ + C₁ * JR) := by
    rw [← hcombI, ← integral_const_mul]
    refine setIntegral_mono_on hi₂.norm (hcomb.const_mul _) measurableSet_Ioi fun σ hσ => ?_
    have h0' := le_of_lt (mem_Ioi.1 hσ)
    rw [norm_mul, norm_mul]
    have := hG σ h0'; have := hY₂ σ; have hp := hPf σ h0'; have := hPt0 σ
    have hp2 : Pt σ * Pt σ ≤ f₀⁻¹ ^ 2 := by nlinarith
    calc ‖cxGH ν n Λ z σ‖ * ‖cxY₂ ν z σ‖ * ‖cxγ' z (deriv z) σ‖
        ≤ (ε * ‖psiC (z σ)‖ + C₁ * ‖remR ν n (z σ)‖) * Pt σ * (C₁ * Pt σ) *
          ‖cxγ' z (deriv z) σ‖ := by gcongr
      _ = C₁ * (Pt σ * Pt σ) * (ε * (‖psiC (z σ)‖ * ‖cxγ' z (deriv z) σ‖) +
          C₁ * (‖remR ν n (z σ)‖ * ‖cxγ' z (deriv z) σ‖)) := by ring
      _ ≤ C₁ * f₀⁻¹ ^ 2 * (ε * (‖psiC (z σ)‖ * ‖cxγ' z (deriv z) σ‖) +
          C₁ * (‖remR ν n (z σ)‖ * ‖cxγ' z (deriv z) σ‖)) := by gcongr
  have hI₁ : ∫ σ in Ioi 0, ‖cxGH ν n Λ z σ * cxY₁ ν z σ * cxγ' z (deriv z) σ‖ ≤
      C₀ * (ε * Jψ + C₁ * JR) := by
    rw [← hcombI, ← integral_const_mul]
    refine setIntegral_mono_on hi₁.norm (hcomb.const_mul _) measurableSet_Ioi fun σ hσ => ?_
    have h0' := le_of_lt (mem_Ioi.1 hσ)
    rw [norm_mul, norm_mul]
    have := hG σ h0'; have := hY₁ σ; have := hPQ σ; have := hPt0 σ
    have := pathP_nonneg' ν z σ
    calc ‖cxGH ν n Λ z σ‖ * ‖cxY₁ ν z σ‖ * ‖cxγ' z (deriv z) σ‖
        ≤ (ε * ‖psiC (z σ)‖ + C₁ * ‖remR ν n (z σ)‖) * Pt σ * (C₀ * pathP ν z σ) *
          ‖cxγ' z (deriv z) σ‖ := by gcongr
      _ = C₀ * (Pt σ * pathP ν z σ) * (ε * (‖psiC (z σ)‖ * ‖cxγ' z (deriv z) σ‖) +
          C₁ * (‖remR ν n (z σ)‖ * ‖cxγ' z (deriv z) σ‖)) := by ring
      _ ≤ C₀ * 1 * (ε * (‖psiC (z σ)‖ * ‖cxγ' z (deriv z) σ‖) +
          C₁ * (‖remR ν n (z σ)‖ * ‖cxγ' z (deriv z) σ‖)) := by gcongr
      _ = _ := by ring
  -- assemble
  have hJ0 : 0 ≤ ε * Jψ + C₁ * JR := by
    have : 0 ≤ Jψ := setIntegral_nonneg measurableSet_Ioi fun _ _ => by positivity
    have : 0 ≤ JR := setIntegral_nonneg measurableSet_Ioi fun _ _ => by positivity
    positivity
  have hcW := cN_div_cxW hνp
  have hWn : 0 < ‖cxW ν‖ := norm_pos_iff.2 hW0
  have he1 : errE1H ν n Λ (z 0) = (cxEH₁ ν n Λ z 0 - b * cxY₂d ν z 0) + b * cxY₂d ν z 0 := by
    simp only [cxEH₁]; ring
  have hp4 : 0 ≤ p4 := by positivity
  have hf0 : 0 < f₀ := hF0 0
  rw [he1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  calc _ ≤ (C₁ * f₀⁻¹ ^ 2 * (ε * Jψ + C₁ * JR) / ‖cxW ν‖) * (‖cN ν‖ * (CD * (p4 * f₀))) +
        (C₀ * (ε * Jψ + C₁ * JR) / ‖cxW ν‖) * (‖cN ν‖ * (C' * pathQ1 ν z 0)) +
        ‖b‖ * (‖cN ν‖ * (C' * pathQ1 ν z 0)) := by
        refine add_le_add (hbound.trans ?_) (by gcongr)
        gcongr
    _ = ‖cN ν‖ * C' * ‖b‖ * pathQ1 ν z 0 +
        ‖cN ν‖ / ‖cxW ν‖ * pathQ1 ν z 0 * (CD * C₁ + C' * C₀) * (ε * Jψ + C₁ * JR) := by
        rw [hQ1]; field_simp; ring
    _ = _ := by rw [hcW]

end Azurite.DLMF
