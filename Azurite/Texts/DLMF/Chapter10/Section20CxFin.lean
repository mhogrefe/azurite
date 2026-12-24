/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxVar

@[expose] public section

/-!
# The error bound in a closed sector

On `radArc` paths in `0 ≤ ph z ≤ π − δ`, `PQ ≤ 1` and `Q|Ai(cζ)| ≤ C`, so the two variation
integrals of `errE_radArc_bound` are majorized (`integrand_majorant`, `variation_radArc_le`) by
constants, the residual one carrying `|R_n| = |ψA_{n−1} − A″_{n−1}|/ν^{2n−2}`. With
`1/|𝒲| = 2πν^{−2/3}` this gives `|E(z)| ≤ K P(z)/(ν^{2n−2}ν^{2/3})` (`errE_sector_bound`).
-/

open Filter Topology Set Complex MeasureTheory MvPolynomial
open scoped Real

namespace Azurite.DLMF

theorem kapF_rpow_pos {ν : ℝ} {z : ℂ} (h : UpPt z) : 0 < kapF z ^ ν :=
  Real.rpow_pos_of_pos (kapF_pos h.ne_zero) _

theorem pathP_nonneg {ν : ℝ} {z : ℝ → ℂ} (h : ∀ t, UpPt (z t)) (t : ℝ) : 0 ≤ pathP ν z t := by
  have := kapF_rpow_pos (ν := ν) (h t)
  unfold pathP; positivity

theorem pathQ_nonneg {ν : ℝ} {z : ℝ → ℂ} (h : ∀ t, UpPt (z t)) (t : ℝ) : 0 ≤ pathQ ν z t := by
  have := kapF_rpow_pos (ν := ν) (h t)
  unfold pathQ; positivity

/-- **`PQ ≤ 1`.** -/
theorem pathP_mul_pathQ_le {ν : ℝ} {z : ℝ → ℂ} (h : ∀ t, UpPt (z t)) (t : ℝ) :
    pathP ν z t * pathQ ν z t ≤ 1 := by
  have hk := kapF_rpow_pos (ν := ν) (h t)
  have h1 : (1 + ‖cN ν * zetaCut (z t)‖) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (cN ν * zetaCut (z t))])
      (by norm_num)
  have h0 : 0 ≤ (1 + ‖cN ν * zetaCut (z t)‖) ^ (-(1 / 4 : ℝ)) := by positivity
  unfold pathP pathQ
  calc _ = (1 + ‖cN ν * zetaCut (z t)‖) ^ (-(1 / 4 : ℝ)) *
        (1 + ‖cN ν * zetaCut (z t)‖) ^ (-(1 / 4 : ℝ)) := by field_simp
    _ ≤ 1 * 1 := by gcongr
    _ = 1 := by ring

/-- **`Q|Ai(cζ)| ≤ C`.** -/
theorem pathQ_mul_cxY₁_le : ∃ C, 0 < C ∧ ∀ {ν : ℝ}, 0 < ν → ∀ {z : ℝ → ℂ} {t : ℝ}, UpPt (z t) →
    pathQ ν z t * ‖cxY₁ ν z t‖ ≤ C := by
  obtain ⟨C, hC, hA⟩ := airyAi_weighted
  refine ⟨C, hC, fun {ν} hν {z t} h => ?_⟩
  have hk := kapF_rpow_pos (ν := ν) h
  have he := exp_neg_re_airyZeta_scaled hν h
  have hb := hA (cN ν * zetaCut (z t))
  rw [cN] at hb
  rw [he] at hb
  set a := (1 + ‖((ν ^ (2 / 3 : ℝ) : ℝ) : ℂ) * zetaCut (z t)‖) ^ (-(1 / 4 : ℝ))
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith [norm_nonneg (((ν ^ (2 / 3 : ℝ) : ℝ) : ℂ) * zetaCut (z t))]) (by norm_num)
  unfold pathQ cxY₁
  rw [cN]
  calc a * (kapF (z t) ^ ν)⁻¹ * ‖airyAi (((ν ^ (2 / 3 : ℝ) : ℝ) : ℂ) * zetaCut (z t))‖
      ≤ a * (kapF (z t) ^ ν)⁻¹ * (C * a * kapF (z t) ^ ν) := by gcongr
    _ = C * a * a := by field_simp
    _ ≤ C * 1 * 1 := by gcongr
    _ = C := by ring

/-- `ψA_k − A_k″`. -/
noncomputable def gFun (k : ℕ) (z : ℂ) : ℂ := psiC z * ucAh k z - dOp (dOp (ucAh k)) z

theorem norm_remR {ν : ℝ} (hν : 0 < ν) (n : ℕ) (z : ℂ) :
    ‖remR ν n z‖ = ‖gFun (n - 1) z‖ / ν ^ (2 * (n - 1)) := by
  rw [remR, norm_div, cN_cube hν, norm_pow, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hν.le, ← pow_mul, gFun, norm_sub_rev]

theorem continuousOn_gFun (k : ℕ) : ContinuousOn (gFun k) slitPlane :=
  ((differentiableOn_psiC.mul (differentiableOn_ucAh k)).sub
    (differentiableOn_dOp (differentiableOn_dOp (differentiableOn_ucAh k)))).continuousOn

/-- The majorant for `16ψ`. -/
theorem psi_majorant {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, UpPt z → arg z ≤ π - δ →
    ‖psiC z‖ * ‖deriv zetaCut z‖ ≤ K * majF ‖z‖ := by
  obtain ⟨K, hK, h⟩ := integrand_majorant (H := fun z => 16 * psiC z)
    (differentiableOn_psiC.const_mul 16).continuousOn UfWt.psiPoly UfWt.psiPoly_pos
    (fun z hz => by rw [psiC_eq_aeval hz.mem_slitPlane hz.ne_one]; ring) hδ
  refine ⟨K / 16, by positivity, fun z hz ha => ?_⟩
  have := h z hz ha
  rw [norm_mul, Complex.norm_ofNat] at this
  linarith

/-- The majorant for `ψA_k − A_k″`. -/
theorem gFun_majorant (k : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z, UpPt z →
    arg z ≤ π - δ → ‖gFun k z‖ * ‖deriv zetaCut z‖ ≤ K * majF ‖z‖ :=
  integrand_majorant (continuousOn_gFun k) (UfWt.gPoly_neg k) (UfWt.gPoly_pos k)
    (fun _ hz => gC_eq_aeval k hz.mem_slitPlane hz.ne_one) hδ

theorem radArc_sector {r₀ r₁ θ₀ δ : ℝ} (h0 : 0 < r₁) (h : r₁ ≤ r₀) (h1 : r₁ < 1) (hθ0 : 0 < θ₀)
    (hθδ : θ₀ ≤ π - δ) (hδ : 0 < δ) (σ : ℝ) :
    UpPt (radArc r₀ r₁ θ₀ σ) ∧ arg (radArc r₀ r₁ θ₀ σ) ≤ π - δ ∧
      ‖radArc r₀ r₁ θ₀ σ‖ = pathRho r₀ r₁ σ := by
  have hθπ : θ₀ < π := by linarith
  refine ⟨UpPt.radArc h0 h h1 hθ0 hθπ σ, ?_, norm_radArc h0 h σ⟩
  rw [arg_radArc h0 h hθ0.le hθπ]; linarith [(pathTheta_mem hθ0.le σ).2]

/-- **The error bound in the sector `0 ≤ ph z ≤ π − δ`**: along every `radArc` path,
`|E(z₀)| ≤ K P(z₀)/(ν^{2n−2}ν^{2/3})`. -/
theorem errE_sector_bound {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K Cδ ν₀ : ℝ, 0 ≤ K ∧ 1 ≤ ν₀ ∧ ∀ ν ≥ ν₀, ∃ δΛ : ℝ, |δΛ| ≤ Cδ / ν ^ (2 * n - 1) ∧
      |δΛ| ≤ 1 / 2 ∧ ∀ {r₀ r₁ θ₀ : ℝ}, 0 < r₁ → r₁ ≤ r₀ → r₁ < 1 → ν * r₁ ^ 2 ≤ 1 → 0 < θ₀ →
        θ₀ ≤ π - δ →
        ‖errE ν n ((√2 * ν ^ (-(1 / 3 : ℝ)) * (1 + δΛ) : ℝ) : ℂ) (radArc r₀ r₁ θ₀ 0)‖ ≤
          pathP ν (radArc r₀ r₁ θ₀) 0 * K / (ν ^ (2 * n - 2) * ν ^ (2 / 3 : ℝ)) := by
  obtain ⟨K₀, C₁, C₂, Cβ, Cδ, ν₀, hK₀, hC₁, hC₂, hCβ, hν₀, hB⟩ := errE_radArc_bound hn
  obtain ⟨Kψ, hKψ, hψ⟩ := psi_majorant hδ
  obtain ⟨KG, hKG, hG⟩ := gFun_majorant (n - 1) hδ
  obtain ⟨Ca, hCa, hY⟩ := pathQ_mul_cxY₁_le
  set A₀ := K₀ * (1 + Real.exp 8) * (2 * π)
  have hA₀ : 0 ≤ A₀ := by positivity
  set K := ((C₁ + C₂ * Real.exp 8) * Cβ + A₀ * (Ca * KG * (3 + π))) *
    Real.exp (A₀ * (Kψ * (3 + π)))
  refine ⟨K, Cδ, ν₀, by positivity, hν₀, fun ν hν => ?_⟩
  have hν1 : 1 ≤ ν := le_trans hν₀ hν
  have hνp : 0 < ν := by linarith
  obtain ⟨δΛ, hδ1, hδ2, hbd⟩ := hB ν hν
  refine ⟨δΛ, hδ1, hδ2, fun {r₀ r₁ θ₀} h0 h h1 hνr hθ0 hθδ => ?_⟩
  have hX := hbd h0 h h1 hνr hθ0 (by linarith)
  set z := radArc r₀ r₁ θ₀
  have hup : ∀ t, UpPt (z t) := fun t => (radArc_sector h0 h h1 hθ0 hθδ hδ t).1
  have hν23 : 1 ≤ ν ^ (2 / 3 : ℝ) := Real.one_le_rpow hν1 (by norm_num)
  have hW : K₀ * (1 + Real.exp 8) / ‖cxW ν‖ = A₀ / ν ^ (2 / 3 : ℝ) := by
    rw [norm_cxW hνp]; simp only [A₀]; field_simp
  rw [hW] at hX
  set A := A₀ / ν ^ (2 / 3 : ℝ)
  have hA : 0 ≤ A := by positivity
  have hAA : A ≤ A₀ := div_le_self hA₀ hν23
  set Nn : ℝ := ν ^ (2 * n - 2)
  have hNn : 0 < Nn := by positivity
  have hrem : 2 * (n - 1) = 2 * n - 2 := by omega
  -- the two integrals
  have hIψ : ∫ σ in Ioi 0, pathP ν z σ * pathQ ν z σ * ‖psiC (z σ)‖ *
      ‖cxγ' z (deriv z) σ‖ ≤ Kψ * (3 + θ₀) := by
    refine integral_le_majF_radArc h0 h hθ0.le hKψ fun σ _ => ?_
    obtain ⟨hz, ha, hn'⟩ := radArc_sector h0 h h1 hθ0 hθδ hδ σ
    have hm := hψ _ hz ha
    rw [hn'] at hm
    have hpq := pathP_mul_pathQ_le (ν := ν) hup σ
    have hpq0 := mul_nonneg (pathP_nonneg (ν := ν) hup σ) (pathQ_nonneg (ν := ν) hup σ)
    simp only [cxγ', norm_mul]
    calc pathP ν z σ * pathQ ν z σ * ‖psiC (z σ)‖ * (‖deriv zetaCut (z σ)‖ * ‖deriv z σ‖)
        = pathP ν z σ * pathQ ν z σ * (‖psiC (z σ)‖ * ‖deriv zetaCut (z σ)‖) * ‖deriv z σ‖ := by
          ring
      _ ≤ 1 * (Kψ * majF (pathRho r₀ r₁ σ)) * ‖deriv z σ‖ := by gcongr
      _ = _ := by ring
  have hIR : ∫ σ in Ioi 0, pathQ ν z σ * (‖remR ν n (z σ)‖ * ‖cxY₁ ν z σ‖) *
      ‖cxγ' z (deriv z) σ‖ ≤ Ca / Nn * KG * (3 + θ₀) := by
    refine integral_le_majF_radArc h0 h hθ0.le (by positivity) fun σ _ => ?_
    obtain ⟨hz, ha, hn'⟩ := radArc_sector h0 h h1 hθ0 hθδ hδ σ
    have hm := hG _ hz ha
    rw [hn'] at hm
    have hy := hY hνp (z := z) (t := σ) (hup σ)
    simp only [cxγ', norm_mul]
    rw [norm_remR hνp, hrem]
    have hq0 := pathQ_nonneg (ν := ν) hup σ
    calc pathQ ν z σ * (‖gFun (n - 1) (z σ)‖ / Nn * ‖cxY₁ ν z σ‖) *
          (‖deriv zetaCut (z σ)‖ * ‖deriv z σ‖)
        = (pathQ ν z σ * ‖cxY₁ ν z σ‖) * (‖gFun (n - 1) (z σ)‖ * ‖deriv zetaCut (z σ)‖) / Nn *
          ‖deriv z σ‖ := by ring
      _ ≤ Ca * (KG * majF (pathRho r₀ r₁ σ)) / Nn * ‖deriv z σ‖ := by gcongr
      _ = _ := by ring
  have hθπ : 3 + θ₀ ≤ 3 + π := by linarith
  have hP0 := pathP_nonneg (ν := ν) hup 0
  -- assemble
  have hexp : Real.exp (A * ∫ σ in Ioi 0, pathP ν z σ * pathQ ν z σ * ‖psiC (z σ)‖ *
      ‖cxγ' z (deriv z) σ‖) ≤ Real.exp (A₀ * (Kψ * (3 + π))) := by
    refine Real.exp_le_exp.2 ?_
    calc _ ≤ A * (Kψ * (3 + π)) := by gcongr; exact hIψ.trans (by gcongr)
      _ ≤ _ := by gcongr
  have hT1 : (C₁ + C₂ * Real.exp 8) * Cβ / ν ^ (2 * n - 1) ≤
      (C₁ + C₂ * Real.exp 8) * Cβ / (Nn * ν ^ (2 / 3 : ℝ)) := by
    have e : ν ^ (2 * n - 1) = Nn * ν := by
      simp only [Nn]; rw [← pow_succ]; congr 1; omega
    rw [e]
    have : ν ^ (2 / 3 : ℝ) ≤ ν := by
      calc ν ^ (2 / 3 : ℝ) ≤ ν ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hν1 (by norm_num)
        _ = ν := Real.rpow_one ν
    gcongr
  have hT2 : A * ∫ σ in Ioi 0, pathQ ν z σ * (‖remR ν n (z σ)‖ * ‖cxY₁ ν z σ‖) *
      ‖cxγ' z (deriv z) σ‖ ≤ A₀ * (Ca * KG * (3 + π)) / (Nn * ν ^ (2 / 3 : ℝ)) := by
    calc _ ≤ A * (Ca / Nn * KG * (3 + π)) := by gcongr; exact hIR.trans (by gcongr)
      _ = _ := by simp only [A]; field_simp
  calc _ ≤ _ := hX
    _ ≤ pathP ν z 0 * (((C₁ + C₂ * Real.exp 8) * Cβ + A₀ * (Ca * KG * (3 + π))) /
          (Nn * ν ^ (2 / 3 : ℝ))) * Real.exp (A₀ * (Kψ * (3 + π))) := by
        gcongr
        rw [add_div]; exact add_le_add hT1 hT2
    _ = _ := by simp only [K]; ring

end Azurite.DLMF
