/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxBdry

@[expose] public section

/-!
# The error bound along `radArc`, with the boundary terms

`radArc r₀ r₁ θ₀` is `C^∞`; along it `F(z(σ))^ν ≤ e^{4νr₁²}F(z(s))^ν` (`kapF_rpow_radArc`), and its
end point `r₁ ∈ (0, 1)` is real, where the boundary Wronskians are `O(ν^{1−2n})`
(`cx_boundary_terms`). With `νr₁² ≤ 1` (so `M = e^{4νr₁²} ≤ e⁴`), `errE_path_bound` gives
`|E(z₀)| ≤ P(0)·(C/ν^{2n−1} + κ∫QR|Ai||γ′|)·exp(κ∫PQ|ψ||γ′|)` (`errE_radArc_bound`).
-/

open Filter Topology Set Complex MeasureTheory
open scoped Real ContDiff

namespace Azurite.DLMF

theorem contDiff_radArc (r₀ r₁ θ₀ : ℝ) : ContDiff ℝ ∞ (radArc r₀ r₁ θ₀) := by
  have h1 : ContDiff ℝ ∞ (pathRho r₀ r₁) := by
    unfold pathRho; exact contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
  have h2 : ContDiff ℝ ∞ (pathTheta θ₀) := by
    unfold pathTheta
    exact contDiff_const.mul (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))
  unfold radArc
  exact (ofRealCLM.contDiff.comp h1).mul
    (Complex.contDiff_exp.comp ((ofRealCLM.contDiff.comp h2).mul contDiff_const))

theorem hasDerivAt_radArc (r₀ r₁ θ₀ t : ℝ) :
    HasDerivAt (radArc r₀ r₁ θ₀) (deriv (radArc r₀ r₁ θ₀) t) t :=
  ((contDiff_radArc r₀ r₁ θ₀).differentiable (by simp) t).hasDerivAt

theorem continuous_deriv_radArc (r₀ r₁ θ₀ : ℝ) : Continuous (deriv (radArc r₀ r₁ θ₀)) :=
  (contDiff_radArc r₀ r₁ θ₀).continuous_deriv (by simp)

/-- `F(z(σ))^ν ≤ e^{4νr₁²}F(z(s))^ν` along `radArc`. -/
theorem kapF_rpow_radArc {r₀ r₁ θ₀ ν : ℝ} (h0 : 0 < r₁) (h : r₁ ≤ r₀) (h1 : r₁ < 1)
    (hθ0 : 0 < θ₀) (hθπ : θ₀ < π) (hν : 0 < ν) {s σ : ℝ} (hsσ : s ≤ σ) :
    kapF (radArc r₀ r₁ θ₀ σ) ^ ν ≤ Real.exp (4 * ν * r₁ ^ 2) * kapF (radArc r₀ r₁ θ₀ s) ^ ν := by
  have hp : ∀ t, 0 < kapF (radArc r₀ r₁ θ₀ t) := fun t =>
    kapF_pos (UpPt.radArc h0 h h1 hθ0 hθπ t).ne_zero
  have hl := log_kapF_radArc (θ₀ := θ₀) h0 h hsσ
  rw [Real.rpow_def_of_pos (hp σ), Real.rpow_def_of_pos (hp s), ← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith)


/-- **The error bound along `radArc`** (`νr₁² ≤ 1`): the boundary terms are `O(ν^{1−2n})`. -/
theorem errE_radArc_bound {n : ℕ} (hn : 1 ≤ n) : ∃ K₀ C₁ C₂ Cβ Cδ ν₀ : ℝ, 0 < K₀ ∧ 0 < C₁ ∧
    0 < C₂ ∧ 0 ≤ Cβ ∧ 1 ≤ ν₀ ∧ ∀ ν ≥ ν₀, ∃ δ : ℝ, |δ| ≤ Cδ / ν ^ (2 * n - 1) ∧ |δ| ≤ 1 / 2 ∧
      ∀ {r₀ r₁ θ₀ : ℝ}, 0 < r₁ → r₁ ≤ r₀ → r₁ < 1 → ν * r₁ ^ 2 ≤ 1 → 0 < θ₀ → θ₀ < π →
        ‖errE ν n ((√2 * ν ^ (-(1 / 3 : ℝ)) * (1 + δ) : ℝ) : ℂ) (radArc r₀ r₁ θ₀ 0)‖ ≤
          pathP ν (radArc r₀ r₁ θ₀) 0 *
            ((C₁ + C₂ * Real.exp 8) * Cβ / ν ^ (2 * n - 1) +
              K₀ * (1 + Real.exp 8) / ‖cxW ν‖ * ∫ σ in Ioi 0, pathQ ν (radArc r₀ r₁ θ₀) σ *
                (‖remR ν n (radArc r₀ r₁ θ₀ σ)‖ * ‖cxY₁ ν (radArc r₀ r₁ θ₀) σ‖) *
                ‖cxγ' (radArc r₀ r₁ θ₀) (deriv (radArc r₀ r₁ θ₀)) σ‖) *
            Real.exp (K₀ * (1 + Real.exp 8) / ‖cxW ν‖ * ∫ σ in Ioi 0,
              pathP ν (radArc r₀ r₁ θ₀) σ * pathQ ν (radArc r₀ r₁ θ₀) σ *
                ‖psiC (radArc r₀ r₁ θ₀ σ)‖ *
                ‖cxγ' (radArc r₀ r₁ θ₀) (deriv (radArc r₀ r₁ θ₀)) σ‖) := by
  obtain ⟨K₀, C₁, C₂, hK₀, hC₁, hC₂, hPB⟩ := errE_path_bound
  obtain ⟨Cβ, Cδ, ν₀, hCβ, hν₀, hB⟩ := cx_boundary_terms hn
  refine ⟨K₀, C₁, C₂, Cβ, Cδ, ν₀, hK₀, hC₁, hC₂, hCβ, hν₀, fun ν hν => ?_⟩
  have hνpos : 0 < ν := by linarith
  obtain ⟨δ, hδ1, hδ2, hbd⟩ := hB ν hν
  refine ⟨δ, hδ1, hδ2, fun {r₀ r₁ θ₀} h0 h h1 hνr hθ0 hθπ => ?_⟩
  set z := radArc r₀ r₁ θ₀
  set Λ : ℂ := ((√2 * ν ^ (-(1 / 3 : ℝ)) * (1 + δ) : ℝ) : ℂ)
  set M := Real.exp (4 * ν * r₁ ^ 2)
  have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
  have hM8 : M ^ 2 ≤ Real.exp 8 := by
    rw [← Real.exp_natCast_mul]; exact Real.exp_le_exp.2 (by push_cast; nlinarith)
  have hz2 : z 2 = (r₁ : ℂ) := radArc_of_two_le le_rfl
  have hPB' := hPB hνpos hn Λ (hasDerivAt_radArc r₀ r₁ θ₀) (continuous_deriv_radArc r₀ r₁ θ₀)
    (UpPt.radArc h0 h h1 hθ0 hθπ) (T := 2) (by norm_num)
    (fun t ht => by rw [radArc_of_two_le ht, radArc_of_two_le le_rfl]) hM1
    (fun s σ _ hsσ => kapF_rpow_radArc h0 h h1 hθ0 hθπ hνpos hsσ)
  obtain ⟨hA, hBb⟩ := hbd r₁ h0 h1
  -- identify the boundary Wronskians
  have eA : vopA (cxE ν n Λ z) (cxE₁ ν n Λ z) (cxY₂ ν z) (cxY₂d ν z) (cxW ν) 2 =
      (errE ν n Λ r₁ * (cN ν * omegaA * airyAiD (cN ν * zetaCut r₁ * omegaA)) -
        errE1 ν n Λ r₁ * airyAi (cN ν * zetaCut r₁ * omegaA)) / cxW ν := by
    simp only [vopA, cxE, cxE₁, cxY₂, cxY₂d, hz2]
  have eB : vopB (cxE ν n Λ z) (cxE₁ ν n Λ z) (cxY₁ ν z) (cxY₁d ν z) (cxW ν) 2 =
      (errE1 ν n Λ r₁ * airyAi (cN ν * zetaCut r₁) -
        errE ν n Λ r₁ * (cN ν * airyAiD (cN ν * zetaCut r₁))) / cxW ν := by
    simp only [vopB, cxE, cxE₁, cxY₁, cxY₁d, hz2]
  rw [eA, eB] at hPB'
  rw [show kapF (z 2) = kapF (r₁ : ℂ) by rw [hz2]] at hPB'
  set N := ν ^ (2 * n - 1)
  have hNpos : 0 < N := by positivity
  have hW0 : 0 < ‖cxW ν‖ := norm_pos_iff.2 (pW_ne_zero hνpos)
  -- the integrals are nonnegative
  set IR := ∫ σ in Ioi 0, pathQ ν z σ * (‖remR ν n (z σ)‖ * ‖cxY₁ ν z σ‖) * ‖cxγ' z (deriv z) σ‖
  set Iψ := ∫ σ in Ioi 0, pathP ν z σ * pathQ ν z σ * ‖psiC (z σ)‖ * ‖cxγ' z (deriv z) σ‖
  have hF0 : ∀ t, 0 < kapF (z t) ^ ν := fun t =>
    Real.rpow_pos_of_pos (kapF_pos (UpPt.radArc h0 h h1 hθ0 hθπ t).ne_zero) _
  have hQ0 : ∀ t, 0 ≤ pathQ ν z t := fun t => mul_nonneg (by positivity) (inv_nonneg.2 (hF0 t).le)
  have hP0 : ∀ t, 0 ≤ pathP ν z t := fun t => mul_nonneg (by positivity) (hF0 t).le
  have hIR : 0 ≤ IR := setIntegral_nonneg measurableSet_Ioi fun t _ => by
    have := hQ0 t; positivity
  have hIψ : 0 ≤ Iψ := setIntegral_nonneg measurableSet_Ioi fun t _ => by
    have := hQ0 t; have := hP0 t; positivity
  have hκ : K₀ * (1 + M ^ 2) / ‖cxW ν‖ ≤ K₀ * (1 + Real.exp 8) / ‖cxW ν‖ := by gcongr
  have hβ : C₁ * ‖(errE ν n Λ r₁ * (cN ν * omegaA * airyAiD (cN ν * zetaCut r₁ * omegaA)) -
        errE1 ν n Λ r₁ * airyAi (cN ν * zetaCut r₁ * omegaA)) / cxW ν‖ +
      C₂ * M ^ 2 * ‖(errE1 ν n Λ r₁ * airyAi (cN ν * zetaCut r₁) -
        errE ν n Λ r₁ * (cN ν * airyAiD (cN ν * zetaCut r₁))) / cxW ν‖ *
        ((kapF (r₁ : ℂ) ^ ν)⁻¹) ^ 2 ≤ (C₁ + C₂ * Real.exp 8) * Cβ / N := by
    have t1 := mul_le_mul_of_nonneg_left hA hC₁.le
    have t2 : C₂ * M ^ 2 * ‖(errE1 ν n Λ r₁ * airyAi (cN ν * zetaCut r₁) -
        errE ν n Λ r₁ * (cN ν * airyAiD (cN ν * zetaCut r₁))) / cxW ν‖ *
        ((kapF (r₁ : ℂ) ^ ν)⁻¹) ^ 2 ≤ C₂ * Real.exp 8 * (Cβ / N) := by
      rw [mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hM8 hC₂.le) hBb (by positivity) (by positivity)
    have : C₁ * (Cβ / N) + C₂ * Real.exp 8 * (Cβ / N) = (C₁ + C₂ * Real.exp 8) * Cβ / N := by ring
    linarith
  have hP00 := hP0 0
  refine hPB'.trans ?_
  gcongr

end Azurite.DLMF
