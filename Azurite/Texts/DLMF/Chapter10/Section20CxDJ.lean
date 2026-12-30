/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxDVol

@[expose] public section

/-!
# `DE` along `radArc`

With the boundary Wronskians at `r₁` bounded by `Cβ/N` as hypotheses (one `Λ` for all paths),
`|E(z)| ≤ εP(z)` at every point of every `radArc` in the sector (`errE_radArc_of`, and
`errE_const_of` at the endpoint `r₁`), with `ε = O(ν^{1/3}/ν^{2n−1})`; then
`errE1_path_bound` gives `|DE(z₀)| ≤ K P₁(z₀)ν/ν^{2n−1}`, `P₁ = (1 + |u|)^{1/4}F^ν`
(`errE1_radArc_bound`).
-/

open Filter Topology Set Complex MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- The boundary Wronskians at the real point `x`. -/
noncomputable def bdA (ν : ℝ) (n : ℕ) (Λ : ℂ) (x : ℝ) : ℂ :=
  (errE ν n Λ x * (cN ν * omegaA * airyAiD (cN ν * zetaCut x * omegaA)) -
    errE1 ν n Λ x * airyAi (cN ν * zetaCut x * omegaA)) / cxW ν

noncomputable def bdB (ν : ℝ) (n : ℕ) (Λ : ℂ) (x : ℝ) : ℂ :=
  (errE1 ν n Λ x * airyAi (cN ν * zetaCut x) -
    errE ν n Λ x * (cN ν * airyAiD (cN ν * zetaCut x))) / cxW ν

/-- **`E` at the real endpoint.** -/
theorem errE_const_of : ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ {ν : ℝ} (_ : 0 < ν) {n : ℕ} (_ : 1 ≤ n)
    (Λ : ℂ) {x : ℝ} (_ : 0 < x) (_ : x < 1),
    ‖errE ν n Λ x‖ ≤ pathP ν (fun _ => (x : ℂ)) 0 *
      (C₁ * ‖bdA ν n Λ x‖ + C₂ * ‖bdB ν n Λ x‖ * ((kapF x ^ ν)⁻¹) ^ 2) := by
  obtain ⟨K₀, C₁, C₂, hK₀, hC₁, hC₂, hPB⟩ := errE_path_bound
  refine ⟨C₁, C₂, hC₁, hC₂, fun {ν} hν {n} hn Λ {x} hx hx1 => ?_⟩
  have h := hPB hν hn Λ (z := fun _ => (x : ℂ)) (z' := fun _ => 0) (fun t => hasDerivAt_const t _)
    continuous_const (fun _ => upPt_ofReal hx hx1) (T := 0) le_rfl (fun _ _ => rfl) le_rfl
    (fun s σ _ _ => by simp)
  simp only [cxγ', mul_zero, norm_zero, integral_zero, mul_zero, add_zero, Real.exp_zero,
    mul_one, one_pow] at h
  simpa [cxE, vopA, vopB, cxE₁, cxY₁, cxY₁d, cxY₂, cxY₂d, bdA, bdB] using h

/-- **`E` at the start of `radArc`, boundary bounds as hypotheses.** -/
theorem errE_radArc_of {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K₀ C₁ C₂ Ca Kψ KG : ℝ, 0 < K₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < Ca ∧ 0 ≤ Kψ ∧ 0 ≤ KG ∧
    ∀ {ν : ℝ} (_ : 0 < ν) (Λ : ℂ) {Cβ N : ℝ} (_ : 0 ≤ Cβ) (_ : 0 < N) {r₀ r₁ θ₀ : ℝ},
      0 < r₁ → r₁ ≤ r₀ → r₁ < 1 → ν * r₁ ^ 2 ≤ 1 → 0 < θ₀ → θ₀ ≤ π - δ →
      ‖bdA ν n Λ r₁‖ ≤ Cβ / N → ‖bdB ν n Λ r₁‖ * ((kapF r₁ ^ ν)⁻¹) ^ 2 ≤ Cβ / N →
      ‖errE ν n Λ (radArc r₀ r₁ θ₀ 0)‖ ≤ pathP ν (radArc r₀ r₁ θ₀) 0 *
        ((C₁ + C₂ * Real.exp 8) * Cβ / N + K₀ * (1 + Real.exp 8) / ‖cxW ν‖ *
          (Ca * KG / ν ^ (2 * (n - 1)) * (3 + π))) *
        Real.exp (K₀ * (1 + Real.exp 8) / ‖cxW ν‖ * (Kψ * (3 + π))) := by
  obtain ⟨K₀, C₁, C₂, hK₀, hC₁, hC₂, hPB⟩ := errE_path_bound
  obtain ⟨Ca, hCa, hY⟩ := pathQ_mul_cxY₁_le
  obtain ⟨Kψ, hKψ, hψ⟩ := psi_majorant hδ
  obtain ⟨KG, hKG, hG⟩ := gFun_majorant (n - 1) hδ
  refine ⟨K₀, C₁, C₂, Ca, Kψ, KG, hK₀, hC₁, hC₂, hCa, hKψ, hKG,
    fun {ν} hν Λ {Cβ N} hCβ hN {r₀ r₁ θ₀} h0 h h1 hνr hθ0 hθδ hA hB => ?_⟩
  have hθπ : θ₀ < π := by linarith
  set z := radArc r₀ r₁ θ₀
  set M := Real.exp (4 * ν * r₁ ^ 2)
  have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
  have hM8 : M ^ 2 ≤ Real.exp 8 := by
    rw [← Real.exp_natCast_mul]; exact Real.exp_le_exp.2 (by push_cast; nlinarith)
  have hz2 : z 2 = (r₁ : ℂ) := radArc_of_two_le le_rfl
  have hup : ∀ t, UpPt (z t) := UpPt.radArc h0 h h1 hθ0 hθπ
  have hPB' := hPB hν (n := n) hn Λ (hasDerivAt_radArc r₀ r₁ θ₀) (continuous_deriv_radArc r₀ r₁ θ₀)
    hup (T := 2) (by norm_num)
    (fun t ht => by rw [radArc_of_two_le ht, radArc_of_two_le le_rfl]) hM1
    (fun s σ _ hsσ => kapF_rpow_radArc h0 h h1 hθ0 hθπ hν hsσ)
  have eA : vopA (cxE ν n Λ z) (cxE₁ ν n Λ z) (cxY₂ ν z) (cxY₂d ν z) (cxW ν) 2 = bdA ν n Λ r₁ := by
    simp only [vopA, cxE, cxE₁, cxY₂, cxY₂d, hz2, bdA]
  have eB : vopB (cxE ν n Λ z) (cxE₁ ν n Λ z) (cxY₁ ν z) (cxY₁d ν z) (cxW ν) 2 = bdB ν n Λ r₁ := by
    simp only [vopB, cxE, cxE₁, cxY₁, cxY₁d, hz2, bdB]
  rw [eA, eB, show kapF (z 2) = kapF (r₁ : ℂ) by rw [hz2]] at hPB'
  have hW0 : 0 < ‖cxW ν‖ := norm_pos_iff.2 (pW_ne_zero hν)
  have hF0 : ∀ t, 0 < kapF (z t) ^ ν := fun t => kapF_rpow_pos (hup t)
  have hQ0 : ∀ t, 0 ≤ pathQ ν z t := fun t => mul_nonneg (by positivity) (inv_nonneg.2 (hF0 t).le)
  have hP0 : ∀ t, 0 ≤ pathP ν z t := fun t => mul_nonneg (by positivity) (hF0 t).le
  have hβ : C₁ * ‖bdA ν n Λ r₁‖ + C₂ * M ^ 2 * ‖bdB ν n Λ r₁‖ * ((kapF (r₁ : ℂ) ^ ν)⁻¹) ^ 2 ≤
      (C₁ + C₂ * Real.exp 8) * Cβ / N := by
    have t1 := mul_le_mul_of_nonneg_left hA hC₁.le
    have t2 : C₂ * M ^ 2 * ‖bdB ν n Λ r₁‖ * ((kapF (r₁ : ℂ) ^ ν)⁻¹) ^ 2 ≤
        C₂ * Real.exp 8 * (Cβ / N) := by
      rw [mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hM8 hC₂.le) hB (by positivity) (by positivity)
    have : C₁ * (Cβ / N) + C₂ * Real.exp 8 * (Cβ / N) = (C₁ + C₂ * Real.exp 8) * Cβ / N := by ring
    linarith
  -- the integrals
  have hθ0' := hθ0.le
  have hIR : ∫ σ in Ioi 0, pathQ ν z σ * (‖remR ν n (z σ)‖ * ‖cxY₁ ν z σ‖) *
      ‖cxγ' z (deriv z) σ‖ ≤ Ca * KG / ν ^ (2 * (n - 1)) * (3 + θ₀) := by
    refine integral_le_majF_radArc h0 h hθ0' (by positivity) fun σ _ => ?_
    obtain ⟨hz, ha, hn'⟩ := radArc_sector h0 h h1 hθ0 hθδ hδ σ
    have hm := hG _ hz ha
    rw [hn'] at hm
    have hy := hY hν (z := z) (t := σ) (hup σ)
    simp only [cxγ', norm_mul]
    rw [norm_remR hν]
    have hq0 := hQ0 σ
    calc pathQ ν z σ * (‖gFun (n - 1) (z σ)‖ / ν ^ (2 * (n - 1)) * ‖cxY₁ ν z σ‖) *
          (‖deriv zetaCut (z σ)‖ * ‖deriv z σ‖)
        = (pathQ ν z σ * ‖cxY₁ ν z σ‖) * (‖gFun (n - 1) (z σ)‖ * ‖deriv zetaCut (z σ)‖) /
          ν ^ (2 * (n - 1)) * ‖deriv z σ‖ := by ring
      _ ≤ Ca * (KG * majF (pathRho r₀ r₁ σ)) / ν ^ (2 * (n - 1)) * ‖deriv z σ‖ := by gcongr
      _ = _ := by ring
  have hIψ : ∫ σ in Ioi 0, pathP ν z σ * pathQ ν z σ * ‖psiC (z σ)‖ *
      ‖cxγ' z (deriv z) σ‖ ≤ Kψ * (3 + θ₀) := by
    refine integral_le_majF_radArc h0 h hθ0' hKψ fun σ _ => ?_
    obtain ⟨hz, ha, hn'⟩ := radArc_sector h0 h h1 hθ0 hθδ hδ σ
    have hm := hψ _ hz ha
    rw [hn'] at hm
    have hpq := pathP_mul_pathQ_le (ν := ν) hup σ
    have hpq0 := mul_nonneg (hP0 σ) (hQ0 σ)
    simp only [cxγ', norm_mul]
    calc pathP ν z σ * pathQ ν z σ * ‖psiC (z σ)‖ * (‖deriv zetaCut (z σ)‖ * ‖deriv z σ‖)
        = pathP ν z σ * pathQ ν z σ * (‖psiC (z σ)‖ * ‖deriv zetaCut (z σ)‖) * ‖deriv z σ‖ := by
          ring
      _ ≤ 1 * (Kψ * majF (pathRho r₀ r₁ σ)) * ‖deriv z σ‖ := by gcongr
      _ = _ := by ring
  have hθ3 : 3 + θ₀ ≤ 3 + π := by linarith
  have hIR0 : 0 ≤ ∫ σ in Ioi 0, pathQ ν z σ * (‖remR ν n (z σ)‖ * ‖cxY₁ ν z σ‖) *
      ‖cxγ' z (deriv z) σ‖ := setIntegral_nonneg measurableSet_Ioi fun t _ => by
    have := hQ0 t; positivity
  have hκ : K₀ * (1 + M ^ 2) / ‖cxW ν‖ ≤ K₀ * (1 + Real.exp 8) / ‖cxW ν‖ := by gcongr
  have hIψ0 : 0 ≤ ∫ σ in Ioi 0, pathP ν z σ * pathQ ν z σ * ‖psiC (z σ)‖ *
      ‖cxγ' z (deriv z) σ‖ := setIntegral_nonneg measurableSet_Ioi fun t _ => by
    have := hQ0 t; have := hP0 t; positivity
  have hIR' := hIR.trans (mul_le_mul_of_nonneg_left hθ3 (by positivity))
  have hIψ' := hIψ.trans (mul_le_mul_of_nonneg_left hθ3 hKψ)
  have hκ0 : 0 ≤ K₀ * (1 + M ^ 2) / ‖cxW ν‖ := by positivity
  refine hPB'.trans ?_
  have hP00 := hP0 0
  refine mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hβ
    (mul_le_mul hκ hIR' hIR0 (by positivity))) hP00)
    (Real.exp_le_exp.2 (mul_le_mul hκ hIψ' hIψ0 (by positivity))) (by positivity) (by positivity)

theorem radArc_at (r₀ r₁ θ₀ σ : ℝ) :
    radArc r₀ r₁ θ₀ σ = radArc (pathRho r₀ r₁ σ) r₁ (pathTheta θ₀ σ) 0 := by
  rw [radArc_zero]; rfl

theorem pathTheta_pos {θ₀ σ : ℝ} (hθ : 0 < θ₀) (hσ : σ < 2) : 0 < pathTheta θ₀ σ := by
  unfold pathTheta
  have := Real.smoothTransition.lt_one_of_lt_one (show σ - 1 < 1 by linarith)
  exact mul_pos hθ (by linarith)

/-- `κ₈/ν^{2n−2} = 2πK(1 + e⁸)ν^{1/3}/ν^{2n−1}`, `κ₈ ≤ 2πK(1 + e⁸)`. -/
theorem kappa8_facts {ν : ℝ} (hν : 1 ≤ ν) {K₀ : ℝ} (hK₀ : 0 ≤ K₀) {n : ℕ} (hn : 1 ≤ n) :
    K₀ * (1 + Real.exp 8) / ‖cxW ν‖ ≤ 2 * π * (K₀ * (1 + Real.exp 8)) ∧
    K₀ * (1 + Real.exp 8) / ‖cxW ν‖ / ν ^ (2 * (n - 1)) =
      2 * π * (K₀ * (1 + Real.exp 8)) * ν ^ (1 / 3 : ℝ) / ν ^ (2 * n - 1) := by
  have h := kappa_facts hν (K₀ * (1 + Real.exp 8) / 2) (by positivity) hn
  have e : 2 * (K₀ * (1 + Real.exp 8) / 2) = K₀ * (1 + Real.exp 8) := by ring
  rw [e] at h
  refine ⟨h.1.trans (le_of_eq (by ring)), h.2.trans (by ring)⟩

theorem pathP_nonneg' (ν : ℝ) (z : ℝ → ℂ) (t : ℝ) : 0 ≤ pathP ν z t :=
  mul_nonneg (by positivity) (Real.rpow_nonneg (kapF_nonneg _) _)

/-- **`|E| ≤ εP` at every point of `radArc`.** -/
theorem errE_radArc_pt {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) : ∃ Kε : ℝ, 0 ≤ Kε ∧
    ∀ {ν : ℝ} (_ : 1 ≤ ν) (Λ : ℂ) {Cβ : ℝ} (_ : 0 ≤ Cβ) {r₀ r₁ θ₀ : ℝ},
      0 < r₁ → r₁ ≤ r₀ → r₁ < 1 → ν * r₁ ^ 2 ≤ 1 → 0 < θ₀ → θ₀ ≤ π - δ →
      ‖bdA ν n Λ r₁‖ ≤ Cβ / ν ^ (2 * n - 1) →
      ‖bdB ν n Λ r₁‖ * ((kapF r₁ ^ ν)⁻¹) ^ 2 ≤ Cβ / ν ^ (2 * n - 1) →
      ∀ σ, ‖cxE ν n Λ (radArc r₀ r₁ θ₀) σ‖ ≤
        Kε * (1 + Cβ) * ν ^ (1 / 3 : ℝ) / ν ^ (2 * n - 1) * pathP ν (radArc r₀ r₁ θ₀) σ := by
  obtain ⟨K₀, C₁, C₂, Ca, Kψ, KG, hK₀, hC₁, hC₂, hCa, hKψ, hKG, hR⟩ := errE_radArc_of hn hδ
  obtain ⟨C₁', C₂', hC₁', hC₂', hK⟩ := errE_const_of
  set κ' := 2 * π * (K₀ * (1 + Real.exp 8))
  set E₀ := Real.exp (κ' * (Kψ * (3 + π)))
  have hE₀ : 1 ≤ E₀ := Real.one_le_exp (by positivity)
  set Kε := ((C₁ + C₂ * Real.exp 8) + κ' * (Ca * KG * (3 + π))) * E₀ + (C₁' + C₂')
  have hKε0 : 0 ≤ Kε := by positivity
  refine ⟨Kε, hKε0, fun {ν} hν1 Λ {Cβ} hCβ {r₀ r₁ θ₀} h0 h h1 hνr hθ0 hθδ hA' hB' σ => ?_⟩
  have hνp : 0 < ν := by linarith
  set N := ν ^ (2 * n - 1)
  have hN : 0 < N := by positivity
  obtain ⟨hκ1, hκn⟩ := kappa8_facts hν1 hK₀.le hn
  set κ₈ := K₀ * (1 + Real.exp 8) / ‖cxW ν‖
  have hκ0 : 0 ≤ κ₈ := by positivity
  have h13 : 1 ≤ ν ^ (1 / 3 : ℝ) := Real.one_le_rpow hν1 (by norm_num)
  set z := radArc r₀ r₁ θ₀
  have hθπ : θ₀ < π := by linarith
  have hup : ∀ t, UpPt (z t) := UpPt.radArc h0 h h1 hθ0 hθπ
  have hPσ := pathP_nonneg' ν z σ
  have hPeq : ∀ (w : ℝ → ℂ), w 0 = z σ → pathP ν w 0 = pathP ν z σ := fun w hw => by
    simp only [pathP, hw]
  have hKε : ((C₁ + C₂ * Real.exp 8) * Cβ + κ' * (Ca * KG * (3 + π))) * E₀ + (C₁' + C₂') * Cβ ≤
      Kε * (1 + Cβ) := by
    simp only [Kε]
    have : 0 ≤ (C₁ + C₂ * Real.exp 8) * E₀ := by positivity
    have : 0 ≤ κ' * (Ca * KG * (3 + π)) * E₀ := by positivity
    nlinarith
  rcases lt_or_ge σ 2 with hσ | hσ
  · have hρ := pathRho_mem h σ
    have hΘ := pathTheta_mem hθ0.le σ
    have hr := hR hνp Λ hCβ hN (r₀ := pathRho r₀ r₁ σ) (θ₀ := pathTheta θ₀ σ) h0 hρ.1 h1 hνr
      (pathTheta_pos hθ0 hσ) (by linarith [hΘ.2]) hA' hB'
    rw [← radArc_at, hPeq _ (radArc_at r₀ r₁ θ₀ σ).symm] at hr
    have e1 : κ₈ * (Ca * KG / ν ^ (2 * (n - 1)) * (3 + π)) =
        κ' * (Ca * KG * (3 + π)) * ν ^ (1 / 3 : ℝ) / N := by
      rw [show κ₈ * (Ca * KG / ν ^ (2 * (n - 1)) * (3 + π)) =
        κ₈ / ν ^ (2 * (n - 1)) * (Ca * KG * (3 + π)) by ring, hκn]; ring
    have e3 : Real.exp (κ₈ * (Kψ * (3 + π))) ≤ E₀ := Real.exp_le_exp.2 (by gcongr)
    have hX : (C₁ + C₂ * Real.exp 8) * Cβ / N + κ₈ * (Ca * KG / ν ^ (2 * (n - 1)) * (3 + π)) ≤
        ((C₁ + C₂ * Real.exp 8) * Cβ + κ' * (Ca * KG * (3 + π))) * ν ^ (1 / 3 : ℝ) / N := by
      rw [e1]
      have a1 : (C₁ + C₂ * Real.exp 8) * Cβ / N ≤ (C₁ + C₂ * Real.exp 8) * Cβ * ν ^ (1 / 3 : ℝ) / N := by
        rw [div_le_div_iff_of_pos_right hN]
        have := mul_nonneg (by positivity : (0 : ℝ) ≤ C₁ + C₂ * Real.exp 8) hCβ
        nlinarith
      calc _ ≤ (C₁ + C₂ * Real.exp 8) * Cβ * ν ^ (1 / 3 : ℝ) / N +
            κ' * (Ca * KG * (3 + π)) * ν ^ (1 / 3 : ℝ) / N := by linarith
        _ = _ := by ring
    have hX0 : 0 ≤ (C₁ + C₂ * Real.exp 8) * Cβ / N +
        κ₈ * (Ca * KG / ν ^ (2 * (n - 1)) * (3 + π)) := by positivity
    calc ‖cxE ν n Λ z σ‖ ≤ _ := hr
      _ ≤ pathP ν z σ * (((C₁ + C₂ * Real.exp 8) * Cβ + κ' * (Ca * KG * (3 + π))) *
          ν ^ (1 / 3 : ℝ) / N) * E₀ := by gcongr
      _ ≤ pathP ν z σ * ((((C₁ + C₂ * Real.exp 8) * Cβ + κ' * (Ca * KG * (3 + π))) * E₀ +
          (C₁' + C₂') * Cβ) * ν ^ (1 / 3 : ℝ) / N) := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ hPσ
          set X := (C₁ + C₂ * Real.exp 8) * Cβ + κ' * (Ca * KG * (3 + π))
          set Y := (C₁' + C₂') * Cβ
          set v := ν ^ (1 / 3 : ℝ)
          have hY : 0 ≤ Y * v / N := by positivity
          calc X * v / N * E₀ = X * E₀ * v / N := by ring
            _ ≤ X * E₀ * v / N + Y * v / N := le_add_of_nonneg_right hY
            _ = (X * E₀ + Y) * v / N := by ring
      _ ≤ pathP ν z σ * (Kε * (1 + Cβ) * ν ^ (1 / 3 : ℝ) / N) := by gcongr
      _ = _ := by ring
  · have hzσ : z σ = (r₁ : ℂ) := radArc_of_two_le hσ
    have hk := hK hνp hn Λ h0 h1
    rw [hPeq (fun _ => (r₁ : ℂ)) hzσ.symm] at hk
    have hkb : C₁' * ‖bdA ν n Λ r₁‖ + C₂' * ‖bdB ν n Λ r₁‖ * ((kapF (r₁ : ℂ) ^ ν)⁻¹) ^ 2 ≤
        (C₁' + C₂') * Cβ / N := by
      have t1 := mul_le_mul_of_nonneg_left hA' hC₁'.le
      have t2 := mul_le_mul_of_nonneg_left hB' hC₂'.le
      rw [← mul_assoc] at t2
      have : C₁' * (Cβ / N) + C₂' * (Cβ / N) = (C₁' + C₂') * Cβ / N := by ring
      linarith
    simp only [cxE, hzσ]
    calc ‖errE ν n Λ r₁‖ ≤ _ := hk
      _ ≤ pathP ν z σ * ((C₁' + C₂') * Cβ / N) := by gcongr
      _ ≤ pathP ν z σ * (Kε * (1 + Cβ) * ν ^ (1 / 3 : ℝ) / N) := by
          refine mul_le_mul_of_nonneg_left ?_ hPσ
          rw [div_le_div_iff_of_pos_right hN]
          have h1' : (C₁' + C₂') * Cβ ≤ Kε * (1 + Cβ) := by
            have : 0 ≤ ((C₁ + C₂ * Real.exp 8) * Cβ + κ' * (Ca * KG * (3 + π))) * E₀ := by
              positivity
            linarith
          have hK1 : 0 ≤ Kε * (1 + Cβ) := mul_nonneg hKε0 (by linarith)
          exact h1'.trans (le_mul_of_one_le_right hK1 h13)
      _ = _ := by ring

/-- **`E` and `DE` at the start of `radArc`.** -/
theorem errE1_radArc_bound {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K Cδ ν₀ : ℝ, 0 ≤ K ∧ 1 ≤ ν₀ ∧ ∀ ν ≥ ν₀, ∃ δΛ : ℝ, |δΛ| ≤ Cδ / ν ^ (2 * n - 1) ∧
      |δΛ| ≤ 1 / 2 ∧ ∀ {r₀ r₁ θ₀ : ℝ}, 0 < r₁ → r₁ ≤ r₀ → r₁ < 1 → ν * r₁ ^ 2 ≤ 1 → 0 < θ₀ →
        θ₀ ≤ π - δ →
        ‖errE ν n ((√2 * ν ^ (-(1 / 3 : ℝ)) * (1 + δΛ) : ℝ) : ℂ) (radArc r₀ r₁ θ₀ 0)‖ ≤
          K * pathP ν (radArc r₀ r₁ θ₀) 0 * ν ^ (1 / 3 : ℝ) / ν ^ (2 * n - 1) ∧
        ‖errE1 ν n ((√2 * ν ^ (-(1 / 3 : ℝ)) * (1 + δΛ) : ℝ) : ℂ) (radArc r₀ r₁ θ₀ 0)‖ ≤
          K * pathP1 ν (radArc r₀ r₁ θ₀) 0 * ν / ν ^ (2 * n - 1) := by
  obtain ⟨Cβ, Cδ, ν₀, hCβ, hν₀, hB⟩ := cx_boundary_terms hn
  obtain ⟨Kε, hKε, hpt⟩ := errE_radArc_pt hn hδ
  obtain ⟨CD, C', C₁, hCD, hC', hC₁, hD⟩ := errE1_path_bound
  obtain ⟨Kψ, hKψ, hψ⟩ := psi_majorant hδ
  obtain ⟨KG, hKG, hG⟩ := gFun_majorant (n - 1) hδ
  set K₁ := Kε * (1 + Cβ)
  have hK₁ : 0 ≤ K₁ := by positivity
  set K₂ := (CD + C' * Real.exp 8) * Cβ +
    2 * π * (CD * C' + C' * C₁ * Real.exp 8) * (K₁ * (Kψ * (3 + π)) + C₁ * (KG * (3 + π)))
  have hK₂ : 0 ≤ K₂ := by positivity
  refine ⟨K₁ + K₂, Cδ, ν₀, by positivity, hν₀, fun ν hν => ?_⟩
  have hν1 : 1 ≤ ν := le_trans hν₀ hν
  have hνp : 0 < ν := by linarith
  obtain ⟨δΛ, hδ1, hδ2, hbd⟩ := hB ν hν
  refine ⟨δΛ, hδ1, hδ2, fun {r₀ r₁ θ₀} h0 h h1 hνr hθ0 hθδ => ?_⟩
  set Λ : ℂ := ((√2 * ν ^ (-(1 / 3 : ℝ)) * (1 + δΛ) : ℝ) : ℂ)
  set N := ν ^ (2 * n - 1)
  have hN : 0 < N := by positivity
  obtain ⟨hA, hBb⟩ := hbd r₁ h0 h1
  have hA' : ‖bdA ν n Λ r₁‖ ≤ Cβ / N := hA
  have hB' : ‖bdB ν n Λ r₁‖ * ((kapF (r₁ : ℂ) ^ ν)⁻¹) ^ 2 ≤ Cβ / N := hBb
  have hθπ : θ₀ < π := by linarith
  set z := radArc r₀ r₁ θ₀
  have hup : ∀ t, UpPt (z t) := UpPt.radArc h0 h h1 hθ0 hθπ
  have hp := hpt hν1 Λ hCβ h0 h h1 hνr hθ0 hθδ hA' hB'
  set ε := K₁ * ν ^ (1 / 3 : ℝ) / N
  have hε0 : 0 ≤ ε := by positivity
  have h13 : 1 ≤ ν ^ (1 / 3 : ℝ) := Real.one_le_rpow hν1 (by norm_num)
  have hP0 := pathP_nonneg' ν z 0
  constructor
  · have := hp 0
    calc _ ≤ K₁ * ν ^ (1 / 3 : ℝ) / N * pathP ν z 0 := this
      _ ≤ (K₁ + K₂) * pathP ν z 0 * ν ^ (1 / 3 : ℝ) / N := by
          rw [show K₁ * ν ^ (1 / 3 : ℝ) / N * pathP ν z 0 = K₁ * pathP ν z 0 * ν ^ (1 / 3 : ℝ) / N
            by ring]
          gcongr; linarith
  -- the derivative
  set M := Real.exp (4 * ν * r₁ ^ 2)
  have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
  have hM8 : M ^ 2 ≤ Real.exp 8 := by
    rw [← Real.exp_natCast_mul]; exact Real.exp_le_exp.2 (by push_cast; nlinarith)
  have hz2 : z 2 = (r₁ : ℂ) := radArc_of_two_le le_rfl
  have hd := hD hνp hn Λ (hasDerivAt_radArc r₀ r₁ θ₀) (continuous_deriv_radArc r₀ r₁ θ₀) hup
    (T := 2) (by norm_num) (fun t ht => by rw [radArc_of_two_le ht, radArc_of_two_le le_rfl]) hM1
    (fun s σ _ hsσ => kapF_rpow_radArc h0 h h1 hθ0 hθπ hνp hsσ) hε0 (fun σ _ => hp σ)
  have eA : vopA (cxE ν n Λ z) (cxE₁ ν n Λ z) (cxY₂ ν z) (cxY₂d ν z) (cxW ν) 2 = bdA ν n Λ r₁ := by
    simp only [vopA, cxE, cxE₁, cxY₂, cxY₂d, hz2, bdA]
  have eB : vopB (cxE ν n Λ z) (cxE₁ ν n Λ z) (cxY₁ ν z) (cxY₁d ν z) (cxW ν) 2 = bdB ν n Λ r₁ := by
    simp only [vopB, cxE, cxE₁, cxY₁, cxY₁d, hz2, bdB]
  rw [eA, eB, show kapF (z 2) = kapF (r₁ : ℂ) by rw [hz2]] at hd
  -- the integrals
  have hJψ : ∫ σ in Ioi 0, ‖psiC (z σ)‖ * ‖cxγ' z (deriv z) σ‖ ≤ Kψ * (3 + π) := by
    refine (integral_le_majF_radArc h0 h hθ0.le hKψ fun σ _ => ?_).trans (by gcongr)
    obtain ⟨hz, ha, hn'⟩ := radArc_sector h0 h h1 hθ0 hθδ hδ σ
    have hm := hψ _ hz ha
    rw [hn'] at hm
    simp only [cxγ', norm_mul]
    calc ‖psiC (z σ)‖ * (‖deriv zetaCut (z σ)‖ * ‖deriv z σ‖)
        = ‖psiC (z σ)‖ * ‖deriv zetaCut (z σ)‖ * ‖deriv z σ‖ := by ring
      _ ≤ Kψ * majF (pathRho r₀ r₁ σ) * ‖deriv z σ‖ := by gcongr
      _ = _ := by ring
  have hJR : ∫ σ in Ioi 0, ‖remR ν n (z σ)‖ * ‖cxγ' z (deriv z) σ‖ ≤
      KG * (3 + π) * ν / N := by
    have e : KG * (3 + π) * ν / N = KG / ν ^ (2 * (n - 1)) * (3 + π) := by
      have e1 : N = ν ^ (2 * (n - 1)) * ν := by
        simp only [N]; rw [← pow_succ]; congr 1; omega
      rw [e1]; field_simp
    rw [e]
    refine (integral_le_majF_radArc (K := KG / ν ^ (2 * (n - 1))) h0 h hθ0.le (by positivity)
      fun σ _ => ?_).trans (by gcongr)
    obtain ⟨hz, ha, hn'⟩ := radArc_sector h0 h h1 hθ0 hθδ hδ σ
    have hm := hG _ hz ha
    rw [hn'] at hm
    simp only [cxγ', norm_mul]
    rw [norm_remR hνp]
    calc ‖gFun (n - 1) (z σ)‖ / ν ^ (2 * (n - 1)) * (‖deriv zetaCut (z σ)‖ * ‖deriv z σ‖)
        = ‖gFun (n - 1) (z σ)‖ * ‖deriv zetaCut (z σ)‖ / ν ^ (2 * (n - 1)) * ‖deriv z σ‖ := by
          ring
      _ ≤ KG * majF (pathRho r₀ r₁ σ) / ν ^ (2 * (n - 1)) * ‖deriv z σ‖ := by gcongr
      _ = _ := by ring
  -- assemble
  have hP1 : 0 ≤ pathP1 ν z 0 := mul_nonneg (by positivity) (Real.rpow_nonneg (kapF_nonneg _) _)
  have hcN : ‖cN ν‖ ≤ ν := by
    rw [norm_cN hνp]
    calc ν ^ (2 / 3 : ℝ) ≤ ν ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hν1 (by norm_num)
      _ = ν := Real.rpow_one ν
  have hν13 : ν ^ (1 / 3 : ℝ) ≤ ν := by
    calc ν ^ (1 / 3 : ℝ) ≤ ν ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hν1 (by norm_num)
      _ = ν := Real.rpow_one ν
  have hbdry : CD * ‖bdA ν n Λ r₁‖ + C' * M ^ 2 * ‖bdB ν n Λ r₁‖ * ((kapF (r₁ : ℂ) ^ ν)⁻¹) ^ 2 ≤
      (CD + C' * Real.exp 8) * Cβ / N := by
    have t1 := mul_le_mul_of_nonneg_left hA' hCD.le
    have t2 : C' * M ^ 2 * ‖bdB ν n Λ r₁‖ * ((kapF (r₁ : ℂ) ^ ν)⁻¹) ^ 2 ≤ C' * Real.exp 8 * (Cβ / N) := by
      rw [mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hM8 hC'.le) hB' (by positivity) (by positivity)
    have : CD * (Cβ / N) + C' * Real.exp 8 * (Cβ / N) = (CD + C' * Real.exp 8) * Cβ / N := by ring
    linarith
  have hJψ0 : 0 ≤ ∫ σ in Ioi 0, ‖psiC (z σ)‖ * ‖cxγ' z (deriv z) σ‖ :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ => by positivity
  have hJR0 : 0 ≤ ∫ σ in Ioi 0, ‖remR ν n (z σ)‖ * ‖cxγ' z (deriv z) σ‖ :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ => by positivity
  have hεν : ε ≤ K₁ * ν / N := by
    simp only [ε]; gcongr
  have hint : ε * (∫ σ in Ioi 0, ‖psiC (z σ)‖ * ‖cxγ' z (deriv z) σ‖) +
      C₁ * ∫ σ in Ioi 0, ‖remR ν n (z σ)‖ * ‖cxγ' z (deriv z) σ‖ ≤
      (K₁ * (Kψ * (3 + π)) + C₁ * (KG * (3 + π))) * ν / N := by
    calc _ ≤ K₁ * ν / N * (Kψ * (3 + π)) + C₁ * (KG * (3 + π) * ν / N) := by
          gcongr
      _ = _ := by ring
  have hb0 : 0 ≤ (CD + C' * Real.exp 8) * Cβ / N := by positivity
  calc ‖errE1 ν n Λ (z 0)‖ = ‖cxE₁ ν n Λ z 0‖ := rfl
    _ ≤ _ := hd
    _ ≤ ν * pathP1 ν z 0 * ((CD + C' * Real.exp 8) * Cβ / N) +
        2 * π * pathP1 ν z 0 * (CD * C' + C' * C₁ * Real.exp 8) *
          ((K₁ * (Kψ * (3 + π)) + C₁ * (KG * (3 + π))) * ν / N) := by
        gcongr
    _ = K₂ * pathP1 ν z 0 * ν / N := by simp only [K₂]; ring
    _ ≤ (K₁ + K₂) * pathP1 ν z 0 * ν / N := by gcongr; linarith

end Azurite.DLMF
