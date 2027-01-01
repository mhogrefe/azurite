/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxHFinal

@[expose] public section

/-!
# Variation of parameters for the derivative

Under the hypotheses of `path_vop_lim`, `e₁ = A(s)Y₁′ + B(s)Y₂′` with the running Wronskians
`A(s) = a + W⁻¹∫_s^∞ gY₂γ′`, `B(s) = b − W⁻¹∫_s^∞ gY₁γ′` (`path_vop_deriv`), hence
`|e₁(s)| ≤ (|a| + |W|⁻¹∫|gY₂γ′|)|Y₁′(s)| + (|b| + |W|⁻¹∫|gY₁γ′|)|Y₂′(s)|`
(`path_vop_deriv_bound`).
-/

open Filter Topology Set Complex MeasureTheory
open scoped Real

namespace Azurite.DLMF

section VOPD

variable {γ' e e₁ g c Y₁ Y₂ Y₁d Y₂d : ℝ → ℂ} {W : ℂ}

theorem vop_decomp_deriv (hW0 : W ≠ 0) (hW : ∀ s, Y₁ s * Y₂d s - Y₁d s * Y₂ s = W) (s : ℝ) :
    e₁ s = vopA e e₁ Y₂ Y₂d W s * Y₁d s + vopB e e₁ Y₁ Y₁d W s * Y₂d s := by
  simp only [vopA, vopB]
  field_simp
  linear_combination (-e₁ s) * hW s

/-- **The derivative representation.** -/
theorem path_vop_deriv (hW0 : W ≠ 0) (hW : ∀ s, Y₁ s * Y₂d s - Y₁d s * Y₂ s = W)
    (he : ∀ s, HasDerivAt e (e₁ s * γ' s) s) (he₁ : ∀ s, HasDerivAt e₁ ((c s * e s + g s) * γ' s) s)
    (hY₁ : ∀ s, HasDerivAt Y₁ (Y₁d s * γ' s) s) (hY₁d : ∀ s, HasDerivAt Y₁d (c s * Y₁ s * γ' s) s)
    (hY₂ : ∀ s, HasDerivAt Y₂ (Y₂d s * γ' s) s) (hY₂d : ∀ s, HasDerivAt Y₂d (c s * Y₂ s * γ' s) s)
    (hg : Continuous g) (hγ' : Continuous γ') {a b : ℂ}
    (hA0 : Tendsto (vopA e e₁ Y₂ Y₂d W) atTop (𝓝 a)) (hB0 : Tendsto (vopB e e₁ Y₁ Y₁d W) atTop (𝓝 b))
    {s : ℝ} (hi₁ : IntegrableOn (fun σ => g σ * Y₁ σ * γ' σ) (Ioi s))
    (hi₂ : IntegrableOn (fun σ => g σ * Y₂ σ * γ' σ) (Ioi s)) :
    e₁ s = (a + (∫ σ in Ioi s, g σ * Y₂ σ * γ' σ) / W) * Y₁d s +
      (b - (∫ σ in Ioi s, g σ * Y₁ σ * γ' σ) / W) * Y₂d s := by
  have hY₁c : Continuous Y₁ := continuous_iff_continuousAt.2 fun s => (hY₁ s).continuousAt
  have hY₂c : Continuous Y₂ := continuous_iff_continuousAt.2 fun s => (hY₂ s).continuousAt
  have hA := eq_neg_integral_Ioi_of_tendsto (F := fun s => vopA e e₁ Y₂ Y₂d W s - a)
    (fun s => (hasDerivAt_vopA he he₁ hY₂ hY₂d s).sub_const a)
    (((hg.mul hY₂c).mul hγ').neg.div_const W) (by simpa using hA0.sub_const a) (s := s)
    (by simpa [neg_div] using
      (show IntegrableOn (fun σ => g σ * Y₂ σ * γ' σ / W) (Ioi s) volume from hi₂.div_const W))
  have hB := eq_neg_integral_Ioi_of_tendsto (F := fun s => vopB e e₁ Y₁ Y₁d W s - b)
    (fun s => (hasDerivAt_vopB he he₁ hY₁ hY₁d s).sub_const b)
    (((hg.mul hY₁c).mul hγ').div_const W) (by simpa using hB0.sub_const b) (s := s)
    (hi₁.div_const W)
  set I₁ := ∫ σ in Ioi s, g σ * Y₁ σ * γ' σ
  set I₂ := ∫ σ in Ioi s, g σ * Y₂ σ * γ' σ
  have hA' : vopA e e₁ Y₂ Y₂d W s = a + I₂ / W := by
    have := hA
    simp_rw [neg_div] at this; rw [integral_neg, neg_neg, integral_div] at this
    linear_combination this
  have hB' : vopB e e₁ Y₁ Y₁d W s = b - I₁ / W := by
    have := hB
    rw [integral_div] at this
    linear_combination this
  rw [vop_decomp_deriv (e := e) (e₁ := e₁) hW0 hW s, hA', hB']

/-- **The derivative bound.** -/
theorem path_vop_deriv_bound (hW0 : W ≠ 0) (hW : ∀ s, Y₁ s * Y₂d s - Y₁d s * Y₂ s = W)
    (he : ∀ s, HasDerivAt e (e₁ s * γ' s) s) (he₁ : ∀ s, HasDerivAt e₁ ((c s * e s + g s) * γ' s) s)
    (hY₁ : ∀ s, HasDerivAt Y₁ (Y₁d s * γ' s) s) (hY₁d : ∀ s, HasDerivAt Y₁d (c s * Y₁ s * γ' s) s)
    (hY₂ : ∀ s, HasDerivAt Y₂ (Y₂d s * γ' s) s) (hY₂d : ∀ s, HasDerivAt Y₂d (c s * Y₂ s * γ' s) s)
    (hg : Continuous g) (hγ' : Continuous γ') {a b : ℂ}
    (hA0 : Tendsto (vopA e e₁ Y₂ Y₂d W) atTop (𝓝 a)) (hB0 : Tendsto (vopB e e₁ Y₁ Y₁d W) atTop (𝓝 b))
    {s : ℝ} (hi₁ : IntegrableOn (fun σ => g σ * Y₁ σ * γ' σ) (Ioi s))
    (hi₂ : IntegrableOn (fun σ => g σ * Y₂ σ * γ' σ) (Ioi s)) :
    ‖e₁ s‖ ≤ (‖a‖ + (∫ σ in Ioi s, ‖g σ * Y₂ σ * γ' σ‖) / ‖W‖) * ‖Y₁d s‖ +
      (‖b‖ + (∫ σ in Ioi s, ‖g σ * Y₁ σ * γ' σ‖) / ‖W‖) * ‖Y₂d s‖ := by
  rw [path_vop_deriv hW0 hW he he₁ hY₁ hY₁d hY₂ hY₂d hg hγ' hA0 hB0 hi₁ hi₂]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have hWn : 0 < ‖W‖ := norm_pos_iff.2 hW0
  gcongr
  · refine (norm_add_le _ _).trans ?_
    rw [norm_div]; gcongr; exact norm_integral_le_integral_norm _
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_div]; gcongr; exact norm_integral_le_integral_norm _

end VOPD

/-- The derivative envelope `(1 + |u|)^{1/4}F^ν` along a path. -/
noncomputable def pathP1 (ν : ℝ) (z : ℝ → ℂ) (t : ℝ) : ℝ :=
  (1 + ‖cN ν * zetaCut (z t)‖) ^ (1 / 4 : ℝ) * kapF (z t) ^ ν

theorem norm_cN {ν : ℝ} (hν : 0 < ν) : ‖cN ν‖ = ν ^ (2 / 3 : ℝ) := by
  rw [cN, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

theorem cN_div_cxW {ν : ℝ} (hν : 0 < ν) : ‖cN ν‖ / ‖cxW ν‖ = 2 * π := by
  rw [norm_cN hν, norm_cxW hν]; field_simp

/-- **The derivative of `E` along a path constant after `T`**, given a pointwise bound
`|E| ≤ εP` along the path. -/
theorem errE1_path_bound : ∃ CD C' C₁ : ℝ, 0 < CD ∧ 0 < C' ∧ 0 < C₁ ∧
    ∀ {ν : ℝ} (_ : 0 < ν) {n : ℕ} (_ : 1 ≤ n) (Λ : ℂ) {z z' : ℝ → ℂ}
    (_ : ∀ t, HasDerivAt z (z' t) t) (_ : Continuous z') (_ : ∀ t, UpPt (z t))
    {T : ℝ} (_ : 0 ≤ T) (_ : ∀ t, T ≤ t → z t = z T) {M : ℝ} (_ : 1 ≤ M)
    (_ : ∀ s σ, 0 ≤ s → s ≤ σ → kapF (z σ) ^ ν ≤ M * kapF (z s) ^ ν) {ε : ℝ} (_ : 0 ≤ ε)
    (_ : ∀ σ, 0 ≤ σ → ‖cxE ν n Λ z σ‖ ≤ ε * pathP ν z σ),
      ‖cxE₁ ν n Λ z 0‖ ≤ ‖cN ν‖ * pathP1 ν z 0 *
          (CD * ‖vopA (cxE ν n Λ z) (cxE₁ ν n Λ z) (cxY₂ ν z) (cxY₂d ν z) (cxW ν) T‖ +
            C' * M ^ 2 * ‖vopB (cxE ν n Λ z) (cxE₁ ν n Λ z) (cxY₁ ν z) (cxY₁d ν z) (cxW ν) T‖ *
              ((kapF (z T) ^ ν)⁻¹) ^ 2) +
        2 * π * pathP1 ν z 0 * (CD * C' + C' * C₁ * M ^ 2) *
          (ε * (∫ σ in Ioi 0, ‖psiC (z σ)‖ * ‖cxγ' z z' σ‖) +
            C₁ * ∫ σ in Ioi 0, ‖remR ν n (z σ)‖ * ‖cxγ' z z' σ‖) := by
  obtain ⟨C₁, hC₁, h₁⟩ := airyAi_weighted
  obtain ⟨CD, hCD, hD⟩ := airyAiD_weighted
  obtain ⟨C', hC', hP⟩ := airy_partner_weighted
  refine ⟨CD, C', C₁, hCD, hC', hC₁, fun {ν} hν {n} hn Λ {z z'} hz hz'c hup {T} hT hend {M} hM hmon
    {ε} hε hpt => ?_⟩
  have hs : ∀ t, z t ∈ slitPlane := fun t => (hup t).mem_slitPlane
  have hzc : Continuous z := continuous_iff_continuousAt.2 fun t => (hz t).continuousAt
  have cO : ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f slitPlane → Continuous fun t => f (z t) :=
    fun hf => hf.continuousOn.comp_continuous hzc hs
  set u : ℝ → ℂ := fun t => cN ν * zetaCut (z t)
  have cu : Continuous u := continuous_const.mul (cO differentiableOn_zetaCut)
  have hf : ∀ t, Real.exp (-(airyZeta (u t)).re) = kapF (z t) ^ ν := fun t =>
    exp_neg_re_airyZeta_scaled hν (hup t)
  have hfi : ∀ t, Real.exp (airyZeta (u t)).re = (kapF (z t) ^ ν)⁻¹ := fun t => by
    rw [← hf t, ← Real.exp_neg, neg_neg]
  have harg : ∀ t, arg (u t) ≤ 0 := fun t => arg_scaled_zeta_nonpos hν (hup t)
  have hF0 : ∀ t, 0 < kapF (z t) ^ ν := fun t => kapF_rpow_pos (hup t)
  have hW0 := pW_ne_zero hν
  have hWn : 0 < ‖cxW ν‖ := norm_pos_iff.2 hW0
  -- derivatives
  have hζ : ∀ t, HasDerivAt zetaCut (deriv zetaCut (z t)) (z t) := fun t => hasDerivAt_zetaCut (hs t)
  have hYd := cxY_derivs hν hz hs
  have he : ∀ t, HasDerivAt (cxE ν n Λ z) (cxE₁ ν n Λ z t * cxγ' z z' t) t := fun t =>
    ((hasDerivAt_errE hν hn Λ (hs t)).comp t (hz t)).congr_deriv
      (by simp only [cxE₁, cxγ']; ring)
  have he₁ : ∀ t, HasDerivAt (cxE₁ ν n Λ z)
      (((ν : ℂ) ^ 2 * zetaCut (z t) * cxE ν n Λ z t + cxG ν n Λ z t) * cxγ' z z' t) t := fun t => by
    have := (hasDerivAt_errE1 hν hn Λ (hs t)).comp t (hz t)
    refine this.congr_deriv ?_
    simp only [cxE, cxG, cxγ', cxY₁]; ring
  have hγ'c : Continuous (cxγ' z z') :=
    (((differentiableOn_zetaCut.deriv isOpen_slitPlane).continuousOn.comp_continuous hzc hs)).mul
      hz'c
  have cY₁ : Continuous (cxY₁ ν z) := differentiable_airyAi.continuous.comp cu
  have cY₂ : Continuous (cxY₂ ν z) :=
    differentiable_airyAi.continuous.comp (cu.mul continuous_const)
  have cψ : Continuous fun t => psiC (z t) := cO differentiableOn_psiC
  have cR : Continuous fun t => remR ν n (z t) := cO (differentiableOn_remR ν n)
  have hg : Continuous (cxG ν n Λ z) := by
    unfold cxG cxE
    exact (cψ.mul (cO (differentiableOn_errE hν hn Λ))).sub (cR.mul cY₁)
  have hγ0 : ∀ t, T < t → cxγ' z z' t = 0 := fun t ht => by
    simp [cxγ', deriv_zero_of_const hz hend ht]
  have hconst : ∀ {F : ℝ → ℂ}, (∀ t, T ≤ t → F t = F T) → Tendsto F atTop (𝓝 (F T)) :=
    fun hF => tendsto_const_nhds.congr' (eventually_atTop.2 ⟨T, fun t ht => (hF t ht).symm⟩)
  set a := vopA (cxE ν n Λ z) (cxE₁ ν n Λ z) (cxY₂ ν z) (cxY₂d ν z) (cxW ν) T
  set b := vopB (cxE ν n Λ z) (cxE₁ ν n Λ z) (cxY₁ ν z) (cxY₁d ν z) (cxW ν) T
  have hbound := path_vop_deriv_bound (e := cxE ν n Λ z) (e₁ := cxE₁ ν n Λ z)
    (g := cxG ν n Λ z) (γ' := cxγ' z z') (c := fun t => (ν : ℂ) ^ 2 * zetaCut (z t)) hW0
    (pW_wronskian ν z) he he₁ (fun t => (hYd t).1) (fun t => (hYd t).2.1) (fun t => (hYd t).2.2.1)
    (fun t => (hYd t).2.2.2) hg hγ'c (a := a) (b := b)
    (hconst fun t ht => by simp only [vopA, cxE, cxE₁, cxY₂, cxY₂d, hend t ht])
    (hconst fun t ht => by simp only [vopB, cxE, cxE₁, cxY₁, cxY₁d, hend t ht]) (s := 0)
    (integrableOn_Ioi_of_zero_after ((hg.mul cY₁).mul hγ'c) (T := T)
      (fun t ht => by simp [hγ0 t ht]) 0)
    (integrableOn_Ioi_of_zero_after ((hg.mul cY₂).mul hγ'c) (T := T)
      (fun t ht => by simp [hγ0 t ht]) 0)
  -- pointwise bounds
  set Pt := pathP ν z
  set Qt := pathQ ν z
  have hP0 : ∀ t, 0 ≤ Pt t := fun t => (mul_pos (by positivity) (hF0 t)).le
  have hQ0 : ∀ t, 0 ≤ Qt t := fun t => (mul_pos (by positivity) (inv_pos.2 (hF0 t))).le
  have hPQ : ∀ t, Pt t * Qt t ≤ 1 := fun t => pathP_mul_pathQ_le hup t
  have hY₁ : ∀ t, ‖cxY₁ ν z t‖ ≤ C₁ * Pt t := fun t => by
    have := h₁ (u t); rw [hf t] at this
    calc _ ≤ _ := this
      _ = C₁ * Pt t := by simp only [Pt, pathP, u]; ring
  have hY₂ : ∀ t, ‖cxY₂ ν z t‖ ≤ C' * Qt t := fun t => by
    have := ((hP (u t)).1 (harg t)).1; rw [hfi t] at this
    calc _ ≤ _ := this
      _ = C' * Qt t := by simp only [Qt, pathQ, u]; ring
  have hωn : ‖cexp (2 * π * I / 3)‖ = 1 := by
    rw [show (2 * π * I / 3 : ℂ) = ((2 * π / 3 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hY₁d : ‖cxY₁d ν z 0‖ ≤ ‖cN ν‖ * (CD * pathP1 ν z 0) := by
    simp only [cxY₁d, norm_mul]
    have := hD (u 0); rw [hf 0] at this
    gcongr
    calc _ ≤ _ := this
      _ = CD * pathP1 ν z 0 := by simp only [pathP1, u]; ring
  have hY₂d : ‖cxY₂d ν z 0‖ ≤ ‖cN ν‖ * (C' * ((1 + ‖u 0‖) ^ (1 / 4 : ℝ) *
      (kapF (z 0) ^ ν)⁻¹)) := by
    simp only [cxY₂d, norm_mul, omegaA, hωn, mul_one]
    have := ((hP (u 0)).1 (harg 0)).2; rw [hfi 0] at this
    gcongr
    calc _ ≤ _ := this
      _ = _ := by ring
  have hG : ∀ σ, 0 ≤ σ → ‖cxG ν n Λ z σ‖ ≤ (ε * ‖psiC (z σ)‖ + C₁ * ‖remR ν n (z σ)‖) * Pt σ := by
    intro σ hσ
    simp only [cxG]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have := hpt σ hσ; have := hY₁ σ
    calc ‖psiC (z σ)‖ * ‖cxE ν n Λ z σ‖ + ‖remR ν n (z σ)‖ * ‖cxY₁ ν z σ‖
        ≤ ‖psiC (z σ)‖ * (ε * Pt σ) + ‖remR ν n (z σ)‖ * (C₁ * Pt σ) := by gcongr
      _ = _ := by ring
  -- the integrals
  set Jψ := ∫ σ in Ioi 0, ‖psiC (z σ)‖ * ‖cxγ' z z' σ‖
  set JR := ∫ σ in Ioi 0, ‖remR ν n (z σ)‖ * ‖cxγ' z z' σ‖
  have iψ : IntegrableOn (fun σ => ‖psiC (z σ)‖ * ‖cxγ' z z' σ‖) (Ioi 0) :=
    integrableOn_Ioi_of_zero_after' ((cψ.norm.mul hγ'c.norm).continuousOn) (T := T)
      (fun t ht => by simp [hγ0 t ht])
  have iR : IntegrableOn (fun σ => ‖remR ν n (z σ)‖ * ‖cxγ' z z' σ‖) (Ioi 0) :=
    integrableOn_Ioi_of_zero_after' ((cR.norm.mul hγ'c.norm).continuousOn) (T := T)
      (fun t ht => by simp [hγ0 t ht])
  have hcomb : IntegrableOn (fun σ => ε * (‖psiC (z σ)‖ * ‖cxγ' z z' σ‖) +
      C₁ * (‖remR ν n (z σ)‖ * ‖cxγ' z z' σ‖)) (Ioi 0) :=
    (iψ.const_mul ε).add (iR.const_mul C₁)
  have hcombI : ∫ σ in Ioi 0, (ε * (‖psiC (z σ)‖ * ‖cxγ' z z' σ‖) +
      C₁ * (‖remR ν n (z σ)‖ * ‖cxγ' z z' σ‖)) = ε * Jψ + C₁ * JR := by
    rw [integral_add (iψ.const_mul ε) (iR.const_mul C₁), integral_const_mul, integral_const_mul]
  have hI₂ : ∫ σ in Ioi 0, ‖cxG ν n Λ z σ * cxY₂ ν z σ * cxγ' z z' σ‖ ≤
      C' * (ε * Jψ + C₁ * JR) := by
    rw [← hcombI, ← integral_const_mul]
    refine setIntegral_mono_on ?_ (hcomb.const_mul C') measurableSet_Ioi fun σ hσ => ?_
    · exact integrableOn_Ioi_of_zero_after' (((hg.mul cY₂).mul hγ'c).norm.continuousOn) (T := T)
        (fun t ht => by simp [hγ0 t ht])
    · have h0 := le_of_lt (mem_Ioi.1 hσ)
      rw [norm_mul, norm_mul]
      have := hG σ h0; have := hY₂ σ; have := hPQ σ; have := hP0 σ; have := hQ0 σ
      calc ‖cxG ν n Λ z σ‖ * ‖cxY₂ ν z σ‖ * ‖cxγ' z z' σ‖
          ≤ (ε * ‖psiC (z σ)‖ + C₁ * ‖remR ν n (z σ)‖) * Pt σ * (C' * Qt σ) * ‖cxγ' z z' σ‖ := by
            gcongr
        _ = C' * (Pt σ * Qt σ) * (ε * (‖psiC (z σ)‖ * ‖cxγ' z z' σ‖) +
            C₁ * (‖remR ν n (z σ)‖ * ‖cxγ' z z' σ‖)) := by ring
        _ ≤ C' * 1 * (ε * (‖psiC (z σ)‖ * ‖cxγ' z z' σ‖) +
            C₁ * (‖remR ν n (z σ)‖ * ‖cxγ' z z' σ‖)) := by gcongr
        _ = _ := by ring
  set f₀ := kapF (z 0) ^ ν
  have hf₀ : 0 < f₀ := hF0 0
  have hPf : ∀ σ, 0 ≤ σ → Pt σ ≤ M * f₀ := fun σ hσ => by
    have h1 : (1 + ‖u σ‖) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (u σ)]) (by norm_num)
    calc Pt σ = (1 + ‖u σ‖) ^ (-(1 / 4 : ℝ)) * kapF (z σ) ^ ν := rfl
      _ ≤ 1 * (M * f₀) := mul_le_mul h1 (hmon 0 σ le_rfl hσ) (hF0 σ).le zero_le_one
      _ = M * f₀ := one_mul _
  have hI₁ : ∫ σ in Ioi 0, ‖cxG ν n Λ z σ * cxY₁ ν z σ * cxγ' z z' σ‖ ≤
      C₁ * (M * f₀) ^ 2 * (ε * Jψ + C₁ * JR) := by
    rw [← hcombI, ← integral_const_mul]
    refine setIntegral_mono_on ?_ (hcomb.const_mul _) measurableSet_Ioi fun σ hσ => ?_
    · exact integrableOn_Ioi_of_zero_after' (((hg.mul cY₁).mul hγ'c).norm.continuousOn) (T := T)
        (fun t ht => by simp [hγ0 t ht])
    · have h0 := le_of_lt (mem_Ioi.1 hσ)
      rw [norm_mul, norm_mul]
      have := hG σ h0; have := hY₁ σ; have hp := hPf σ h0; have := hP0 σ
      have hp2 : Pt σ * Pt σ ≤ (M * f₀) ^ 2 := by nlinarith
      calc ‖cxG ν n Λ z σ‖ * ‖cxY₁ ν z σ‖ * ‖cxγ' z z' σ‖
          ≤ (ε * ‖psiC (z σ)‖ + C₁ * ‖remR ν n (z σ)‖) * Pt σ * (C₁ * Pt σ) * ‖cxγ' z z' σ‖ := by
            gcongr
        _ = C₁ * (Pt σ * Pt σ) * (ε * (‖psiC (z σ)‖ * ‖cxγ' z z' σ‖) +
            C₁ * (‖remR ν n (z σ)‖ * ‖cxγ' z z' σ‖)) := by ring
        _ ≤ C₁ * (M * f₀) ^ 2 * (ε * (‖psiC (z σ)‖ * ‖cxγ' z z' σ‖) +
            C₁ * (‖remR ν n (z σ)‖ * ‖cxγ' z z' σ‖)) := by gcongr
  -- assemble
  have hFT : kapF (z T) ^ ν ≤ M * f₀ := hmon 0 T le_rfl hT
  have hfT0 : 0 < kapF (z T) ^ ν := hF0 T
  set p4 := (1 + ‖u 0‖) ^ (1 / 4 : ℝ)
  have hp4 : 0 ≤ p4 := by positivity
  have hP1 : pathP1 ν z 0 = p4 * f₀ := rfl
  have hinv : f₀⁻¹ ≤ M ^ 2 * ((kapF (z T) ^ ν)⁻¹) ^ 2 * f₀ := by
    rw [inv_pow, show M ^ 2 * ((kapF (z T) ^ ν) ^ 2)⁻¹ * f₀ = M ^ 2 * f₀ / (kapF (z T) ^ ν) ^ 2 by
      field_simp, le_div_iff₀ (by positivity)]
    calc f₀⁻¹ * (kapF (z T) ^ ν) ^ 2 ≤ f₀⁻¹ * (M * f₀) ^ 2 := by gcongr
      _ = M ^ 2 * f₀ := by field_simp
  have hJ0 : 0 ≤ ε * Jψ + C₁ * JR := by
    have : 0 ≤ Jψ := setIntegral_nonneg measurableSet_Ioi fun _ _ => by positivity
    have : 0 ≤ JR := setIntegral_nonneg measurableSet_Ioi fun _ _ => by positivity
    positivity
  have hcW := cN_div_cxW hν
  have hcN : 0 ≤ ‖cN ν‖ := norm_nonneg _
  refine hbound.trans ?_
  set I₁ := ∫ σ in Ioi 0, ‖cxG ν n Λ z σ * cxY₁ ν z σ * cxγ' z z' σ‖
  set I₂ := ∫ σ in Ioi 0, ‖cxG ν n Λ z σ * cxY₂ ν z σ * cxγ' z z' σ‖
  have hI₁0 : 0 ≤ I₁ := setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _
  have hI₂0 : 0 ≤ I₂ := setIntegral_nonneg measurableSet_Ioi fun _ _ => norm_nonneg _
  calc (‖a‖ + I₂ / ‖cxW ν‖) * ‖cxY₁d ν z 0‖ + (‖b‖ + I₁ / ‖cxW ν‖) * ‖cxY₂d ν z 0‖
      ≤ (‖a‖ + C' * (ε * Jψ + C₁ * JR) / ‖cxW ν‖) * (‖cN ν‖ * (CD * pathP1 ν z 0)) +
        (‖b‖ + C₁ * (M * f₀) ^ 2 * (ε * Jψ + C₁ * JR) / ‖cxW ν‖) *
          (‖cN ν‖ * (C' * (p4 * f₀⁻¹))) := by gcongr
    _ = ‖cN ν‖ * pathP1 ν z 0 * (CD * ‖a‖) + ‖cN ν‖ * C' * p4 * (‖b‖ * f₀⁻¹) +
        ‖cN ν‖ / ‖cxW ν‖ * pathP1 ν z 0 * (CD * C' + C' * C₁ * M ^ 2) * (ε * Jψ + C₁ * JR) := by
        rw [hP1]; field_simp; ring
    _ ≤ ‖cN ν‖ * pathP1 ν z 0 * (CD * ‖a‖) +
        ‖cN ν‖ * C' * p4 * (‖b‖ * (M ^ 2 * ((kapF (z T) ^ ν)⁻¹) ^ 2 * f₀)) +
        ‖cN ν‖ / ‖cxW ν‖ * pathP1 ν z 0 * (CD * C' + C' * C₁ * M ^ 2) *
          (ε * Jψ + C₁ * JR) := by gcongr
    _ = _ := by rw [hcW, hP1]; ring

end Azurite.DLMF
