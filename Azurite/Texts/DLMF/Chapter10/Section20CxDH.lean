/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxDHVop

@[expose] public section

/-!
# `H^{(1)′}_ν(νz)`: the exact identity

`DŶ_H + χŶ_H = −z r⁻¹ νH^{(1)′}_ν(νz)` (`besselYHc_deriv_id`), and with `Ŷ_H = Λ₀(W^H_{n+1} + E_H)`
and the sum identities (which only involve the coefficients),
`H^{(1)′}_ν(νz) = −Λ₀ν⁻¹(r/z)[𝒜(u)(∑C_k/ν^{2k} + E_n/ν^{2n}) + DE_H + χE_H +
𝒜′(u)ν^{2/3}(∑D_k/ν^{2k} + D_n/ν^{2n})]` (`hankelH1_deriv_eq`).
-/

open Filter Topology Set Complex MeasureTheory
open scoped Real

namespace Azurite.DLMF

theorem besselYHc_deriv_id {ν : ℝ} (hν : 0 < ν) {z : ℂ} (hz : z ∈ slitPlane) :
    dOp (besselYHc ν) z + chiQ z * besselYHc ν z =
      -(z * (rC z)⁻¹ * (ν * deriv (hankelH1 ν) (ν * z))) := by
  have hO := isOpen_slitPlane
  have hr := differentiableOn_rC.differentiableAt (hO.mem_nhds hz)
  have hu := hasDerivAt_besselHsc hν hz
  have hY : deriv (besselYHc ν) z = deriv rC z * besselHsc ν z +
      rC z * (ν * deriv (hankelH1 ν) (ν * z)) :=
    (hr.hasDerivAt.mul hu).deriv
  have hdr := dOp_rC hz
  have hsq := rC_sq hz
  have hrz : rC z ≠ 0 := rC_ne_zero hz
  rw [dOp] at hdr
  have h1 : chiQ z * rC z = z * qCut z * deriv rC z := by linear_combination hdr
  have h2 : qCut z * rC z = (rC z)⁻¹ := by
    field_simp; linear_combination hsq
  rw [dOp, hY, besselYHc]
  linear_combination besselHsc ν z * h1 - (z * (ν * deriv (hankelH1 ν) (ν * z))) * h2

/-- **The exact identity for `H^{(1)′}`.** -/
theorem hankelH1_deriv_eq {ν : ℝ} (hν : 0 < ν) (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (hankelH1 ν) (ν * z) = -(lamH ν / ν * (rC z / z) *
      (aiW (cN ν * zetaCut z) * (sumCc (cN ν) n z + ucEh n z / (cN ν ^ 3) ^ n) +
        errE1H ν (n + 1) (lamH ν) z + chiQ z * errEH ν (n + 1) (lamH ν) z +
        aiWD (cN ν * zetaCut z) * (cN ν * (sumDc (cN ν) n z + ucDh n z / (cN ν ^ 3) ^ n)))) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hr := rC_ne_zero hz
  have hc := cN_ne_zero hν
  have hΛ := lamH_ne_zero hν
  have hid := besselYHc_deriv_id hν hz
  have hY : besselYHc ν z = lamH ν * (apprWH ν (n + 1) z + errEH ν (n + 1) (lamH ν) z) := by
    simp only [errEH]; field_simp; ring
  have hDY : dOp (besselYHc ν) z = lamH ν * (apprW1H ν (n + 1) z + errE1H ν (n + 1) (lamH ν) z) := by
    simp only [errE1H]; field_simp; ring
  have hC := sum_identity_Cc hc n z
  have hD := sum_identity_Dc hc n z
  have hDs : sumDc (cN ν) (n + 1) z = sumDc (cN ν) n z + ucDh n z / (cN ν ^ 3) ^ n := by
    simp only [sumDc, Finset.sum_range_succ]
  have hW : apprW1H ν (n + 1) z + chiQ z * apprWH ν (n + 1) z =
      aiW (cN ν * zetaCut z) * (sumCc (cN ν) n z + ucEh n z / (cN ν ^ 3) ^ n) +
        aiWD (cN ν * zetaCut z) * (cN ν * (sumDc (cN ν) n z + ucDh n z / (cN ν ^ 3) ^ n)) := by
    rw [← hC, ← hDs, ← hD]; simp only [apprW1H, apprWH]; ring
  have hν0 : (ν : ℂ) ≠ 0 := ofReal_ne_zero.2 hν.ne'
  have hJ : deriv (hankelH1 ν) (ν * z) = -(rC z / z * (dOp (besselYHc ν) z +
      chiQ z * besselYHc ν z)) / ν := by
    rw [hid]; field_simp
  rw [hJ, hDY, hY]
  rw [show lamH ν * (apprW1H ν (n + 1) z + errE1H ν (n + 1) (lamH ν) z) +
      chiQ z * (lamH ν * (apprWH ν (n + 1) z + errEH ν (n + 1) (lamH ν) z)) =
      lamH ν * ((apprW1H ν (n + 1) z + chiQ z * apprWH ν (n + 1) z) + errE1H ν (n + 1) (lamH ν) z +
        chiQ z * errEH ν (n + 1) (lamH ν) z) by ring, hW]
  field_simp
  ring

/-- The `H` derivative envelope `(1 + |ν^{2/3}ζ|)^{1/4}F^{−ν}`. -/
noncomputable def envPH1 (ν : ℝ) (z : ℂ) : ℝ :=
  (1 + ‖cN ν * zetaCut z‖) ^ (1 / 4 : ℝ) * (kapF z ^ ν)⁻¹

theorem envPH1_nonneg (ν : ℝ) (z : ℂ) : 0 ≤ envPH1 ν z :=
  mul_nonneg (by positivity) (inv_nonneg.2 (Real.rpow_nonneg (kapF_nonneg _) _))

theorem envPH_le_envPH1 (ν : ℝ) (z : ℂ) : envPH ν z ≤ envPH1 ν z := by
  unfold envPH envPH1
  have h1 : 1 ≤ 1 + ‖cN ν * zetaCut z‖ := by linarith [norm_nonneg (cN ν * zetaCut z)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num))
    (inv_nonneg.2 (Real.rpow_nonneg (kapF_nonneg _) _))

/-- The remainder in 10.20.9 (`H^{(1)}`). -/
noncomputable def etaHD (ν : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  deriv (hankelH1 ν) (ν * z) + lamH ν / ν * (rC z / z) *
    (aiW (cN ν * zetaCut z) * sumCc (cN ν) n z + aiWD (cN ν * zetaCut z) * (cN ν * sumDc (cN ν) n z))

theorem etaHD_eq {ν : ℝ} (hν : 0 < ν) (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    etaHD ν n z = -(lamH ν / ν * (rC z / z) *
      (aiW (cN ν * zetaCut z) * (ucEh n z / (cN ν ^ 3) ^ n) + errE1H ν (n + 1) (lamH ν) z +
        chiQ z * errEH ν (n + 1) (lamH ν) z +
        aiWD (cN ν * zetaCut z) * (cN ν * (ucDh n z / (cN ν ^ 3) ^ n)))) := by
  rw [etaHD, hankelH1_deriv_eq hν n hz]
  ring

/-- **The open upper sector.** -/
theorem etaHD_upper (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ π / 2) : ∃ K ν₀ : ℝ, 0 ≤ K ∧ 1 ≤ ν₀ ∧
    ∀ ν ≥ ν₀, ∀ z : ℂ, 0 < z.im → arg z ≤ π - δ →
      ‖etaHD ν n z‖ ≤ K * ‖lamH ν / ν * (rC z / z)‖ * ν ^ (2 / 3 : ℝ) * envPH1 ν z / ν ^ (2 * n) := by
  obtain ⟨KH, νH, hKH, hνH, hU⟩ := errEH_upper_closed (n := n + 1) (by omega) hδ hδ2
  obtain ⟨Cb, νb, hCb, hνb, hb⟩ := bH_small (n := n + 1) (by omega)
  obtain ⟨CD, C', C₀, C₁, hCD, hC', hC₀, hC₁, hD⟩ := errE1H_arcUp_bound (n := n + 1) (by omega) hδ hδ2
  obtain ⟨Ca, Ca2, hCa, hCa2, hAW⟩ := aiW_envPH_bound
  obtain ⟨Cp, hCp, hP⟩ := airy_partner_weighted
  obtain ⟨Kψ, hKψ, hψm⟩ := psi_majorant hδ
  obtain ⟨KG, hKG, hGm⟩ := gFun_majorant n hδ
  obtain ⟨KE, hKE0, hKE⟩ := ucEh_sector_bound n hδ
  obtain ⟨KDn, hKDn0, hKDn⟩ := ucDh_sector_bound n hδ
  obtain ⟨Kχ, hKχ0, hKχ⟩ := chiQ_sector_bound hδ
  set K2 := C' * Cb + 2 * π * (CD * C₁ + C' * C₀) * (KH * (Kψ * (3 + π)) + C₁ * (KG * (3 + π)))
  have hK2 : 0 ≤ K2 := by positivity
  set K := Ca * KE + K2 + Kχ * KH + Cp * KDn
  have hK : 0 ≤ K := by positivity
  refine ⟨K, max νH νb, hK, le_trans hνH (le_max_left _ _), fun ν hν z hz ha => ?_⟩
  have hν1 : 1 ≤ ν := le_trans hνH ((le_max_left _ _).trans hν)
  have hνp : 0 < ν := by linarith
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hs : z ∈ slitPlane := im_pos_mem_slitPlane hz
  have hup : UpPt z := Or.inl hz
  set N := ν ^ (2 * n)
  have hN : 0 < N := by positivity
  have hN1 : ν ^ (2 * (n + 1) - 1) = N * ν := by
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, pow_succ]
  set P := envPH ν z
  set P1 := envPH1 ν z
  have hP0 : 0 ≤ P := envPH_nonneg ν z
  have hP10 : 0 ≤ P1 := envPH1_nonneg ν z
  have hPP1 : P ≤ P1 := envPH_le_envPH1 ν z
  have h23 : 1 ≤ ν ^ (2 / 3 : ℝ) := Real.one_le_rpow hν1 (by norm_num)
  have hc0 : ‖cN ν‖ = ν ^ (2 / 3 : ℝ) := norm_cN hνp
  -- `E_H` along the path, and at `z`
  set r₀ := ‖z‖
  have hr₀ : 0 < r₀ := norm_pos_iff.2 hz0
  have hθ0 := arg_pos_of_im_pos hz
  have hzr : arcUp r₀ (arg z) 0 = z := by rw [arcUp_zero]; exact Complex.norm_mul_exp_arg_mul_I z
  set ε := KH / (N * ν)
  have hε0 : 0 ≤ ε := by positivity
  have hpt : ∀ σ, 0 ≤ σ → ‖errEH ν (n + 1) (lamH ν) (arcUp r₀ (arg z) σ)‖ ≤
      ε * pathQ ν (arcUp r₀ (arg z)) σ := by
    intro σ _
    have hw := arcUp_im_pos hr₀ hθ0 (by linarith) σ
    have h := hU ν ((le_max_left _ _).trans hν) _ (im_pos_mem_slitPlane hw) hw.le
      (arg_arcUp_le hδ hδ2 hr₀ hθ0 ha σ)
    rw [hN1] at h
    calc _ ≤ _ := h
      _ = ε * pathQ ν (arcUp r₀ (arg z)) σ := by simp only [ε, envPH, pathQ]; ring
  have hE := hpt 0 le_rfl
  rw [hzr] at hE
  have hEz : ‖errEH ν (n + 1) (lamH ν) z‖ ≤ ε * P := by
    calc _ ≤ _ := hE
      _ = ε * P := by simp only [pathQ, hzr]; rfl
  have hD1 := hD hν1 (lamH_ne_zero hνp) hr₀ hθ0 ha hε0 hpt
  rw [hzr] at hD1
  have hQ1 : pathQ1 ν (arcUp r₀ (arg z)) 0 = P1 := by simp only [pathQ1, hzr]; rfl
  rw [hQ1] at hD1
  -- the integrals
  have hθ : |π / 2 - arg z| ≤ π := by
    rw [abs_le]; constructor <;> linarith [Real.pi_pos, Complex.arg_le_pi z]
  have hJψ : ∫ σ in Ioi 0, ‖psiC (arcUp r₀ (arg z) σ)‖ *
      ‖cxγ' (arcUp r₀ (arg z)) (deriv (arcUp r₀ (arg z))) σ‖ ≤ Kψ * (3 + π) :=
    integral_le_majF_arcUp hr₀ hθ hKψ fun σ _ => arcUp_maj hψm hδ hδ2 hr₀ hθ0 ha σ
  have hJR : ∫ σ in Ioi 0, ‖remR ν (n + 1) (arcUp r₀ (arg z) σ)‖ *
      ‖cxγ' (arcUp r₀ (arg z)) (deriv (arcUp r₀ (arg z))) σ‖ ≤ KG / N * (3 + π) := by
    refine integral_le_majF_arcUp (K := KG / N) hr₀ hθ (by positivity) fun σ _ => ?_
    have hm := arcUp_maj hGm hδ hδ2 hr₀ hθ0 ha σ
    rw [norm_remR hνp, show n + 1 - 1 = n by omega]
    calc ‖gFun n (arcUp r₀ (arg z) σ)‖ / ν ^ (2 * n) *
          ‖cxγ' (arcUp r₀ (arg z)) (deriv (arcUp r₀ (arg z))) σ‖
        = ‖gFun n (arcUp r₀ (arg z) σ)‖ *
          ‖cxγ' (arcUp r₀ (arg z)) (deriv (arcUp r₀ (arg z))) σ‖ / N := by ring
      _ ≤ KG * (majF (upRho r₀ σ) * ‖deriv (arcUp r₀ (arg z)) σ‖) / N := by gcongr
      _ = _ := by ring
  have hbb : ‖bH ν (n + 1) (lamH ν)‖ ≤ Cb / N := by
    have := hb ν ((le_max_right _ _).trans hν)
    rw [hN1] at this
    refine this.trans ?_
    rw [div_le_div_iff₀ (by positivity) hN]
    have h13 : ν ^ (1 / 3 : ℝ) ≤ ν := by
      calc ν ^ (1 / 3 : ℝ) ≤ ν ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hν1 (by norm_num)
        _ = ν := Real.rpow_one ν
    calc Cb * ν ^ (1 / 3 : ℝ) * N = (Cb * N) * ν ^ (1 / 3 : ℝ) := by ring
      _ ≤ (Cb * N) * ν := mul_le_mul_of_nonneg_left h13 (by positivity)
      _ = Cb * (N * ν) := by ring
  have hE1 : ‖errE1H ν (n + 1) (lamH ν) z‖ ≤ K2 * ν ^ (2 / 3 : ℝ) * P1 / N := by
    refine hD1.trans ?_
    rw [hc0]
    have hεN : ε ≤ KH / N := div_le_div_of_nonneg_left hKH hN (le_mul_of_one_le_right hN.le hν1)
    have hJψ0 : 0 ≤ ∫ σ in Ioi 0, ‖psiC (arcUp r₀ (arg z) σ)‖ *
        ‖cxγ' (arcUp r₀ (arg z)) (deriv (arcUp r₀ (arg z))) σ‖ :=
      setIntegral_nonneg measurableSet_Ioi fun _ _ => by positivity
    have hint : ε * (∫ σ in Ioi 0, ‖psiC (arcUp r₀ (arg z) σ)‖ *
        ‖cxγ' (arcUp r₀ (arg z)) (deriv (arcUp r₀ (arg z))) σ‖) +
        C₁ * ∫ σ in Ioi 0, ‖remR ν (n + 1) (arcUp r₀ (arg z) σ)‖ *
          ‖cxγ' (arcUp r₀ (arg z)) (deriv (arcUp r₀ (arg z))) σ‖ ≤
        (KH * (Kψ * (3 + π)) + C₁ * (KG * (3 + π))) / N := by
      calc _ ≤ KH / N * (Kψ * (3 + π)) + C₁ * (KG / N * (3 + π)) := by gcongr
        _ = _ := by ring
    calc _ ≤ ν ^ (2 / 3 : ℝ) * C' * (Cb / N) * P1 +
          2 * π * P1 * (CD * C₁ + C' * C₀) *
            ((KH * (Kψ * (3 + π)) + C₁ * (KG * (3 + π))) / N) := by gcongr
      _ ≤ ν ^ (2 / 3 : ℝ) * C' * (Cb / N) * P1 +
          ν ^ (2 / 3 : ℝ) * (2 * π * P1 * (CD * C₁ + C' * C₀) *
            ((KH * (Kψ * (3 + π)) + C₁ * (KG * (3 + π))) / N)) :=
          add_le_add le_rfl (le_mul_of_one_le_left (by positivity) h23)
      _ = K2 * ν ^ (2 / 3 : ℝ) * P1 / N := by simp only [K2]; ring
  -- coefficient and Airy bounds
  have hAiW := (hAW ν hν1 z hup).1
  have hωn : ‖omegaA‖ = 1 := by
    rw [omegaA, show (2 * π * I / 3 : ℂ) = ((2 * π / 3 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hAiWD : ‖aiWD (cN ν * zetaCut z)‖ ≤ Cp * P1 := by
    have := ((hP (cN ν * zetaCut z)).1 (arg_scaled_zeta_nonpos hνp hup)).2
    rw [show Real.exp (airyZeta (cN ν * zetaCut z)).re = (kapF z ^ ν)⁻¹ by
      rw [← exp_neg_re_airyZeta_scaled hνp hup, ← Real.exp_neg, neg_neg]; rfl] at this
    rw [aiWD, norm_mul, hωn, one_mul]
    calc _ ≤ _ := this
      _ = _ := by simp only [P1, envPH1]; ring
  have hEn : ‖ucEh n z / (cN ν ^ 3) ^ n‖ ≤ KE / N := by
    rw [norm_div, norm_cN_pow hνp]; gcongr; exact hKE z hup ha
  have hDn : ‖ucDh n z / (cN ν ^ 3) ^ n‖ ≤ KDn / N := by
    rw [norm_div, norm_cN_pow hνp]; gcongr; exact hKDn z hup ha
  have hχ := hKχ z hup ha
  -- assemble
  rw [etaHD_eq hνp n hs, norm_neg, norm_mul]
  set pr := ‖lamH ν / ν * (rC z / z)‖
  have hpr : 0 ≤ pr := norm_nonneg _
  have hbr : ‖aiW (cN ν * zetaCut z) * (ucEh n z / (cN ν ^ 3) ^ n) + errE1H ν (n + 1) (lamH ν) z +
      chiQ z * errEH ν (n + 1) (lamH ν) z +
      aiWD (cN ν * zetaCut z) * (cN ν * (ucDh n z / (cN ν ^ 3) ^ n))‖ ≤
      K * ν ^ (2 / 3 : ℝ) * P1 / N := by
    have t1 : ‖aiW (cN ν * zetaCut z) * (ucEh n z / (cN ν ^ 3) ^ n)‖ ≤
        Ca * KE * ν ^ (2 / 3 : ℝ) * P1 / N := by
      rw [norm_mul]
      calc _ ≤ Ca * P * (KE / N) := by gcongr
        _ ≤ Ca * P1 * (KE / N) := by gcongr
        _ ≤ Ca * P1 * (KE / N) * ν ^ (2 / 3 : ℝ) := le_mul_of_one_le_right (by positivity) h23
        _ = _ := by ring
    have t3 : ‖chiQ z * errEH ν (n + 1) (lamH ν) z‖ ≤ Kχ * KH * ν ^ (2 / 3 : ℝ) * P1 / N := by
      rw [norm_mul]
      have hεN : ε ≤ KH / N := div_le_div_of_nonneg_left hKH hN (le_mul_of_one_le_right hN.le hν1)
      calc _ ≤ Kχ * (ε * P) := by gcongr
        _ ≤ Kχ * (KH / N * P1) := by gcongr
        _ ≤ Kχ * (KH / N * P1) * ν ^ (2 / 3 : ℝ) :=
            le_mul_of_one_le_right (by positivity) h23
        _ = _ := by ring
    have t4 : ‖aiWD (cN ν * zetaCut z) * (cN ν * (ucDh n z / (cN ν ^ 3) ^ n))‖ ≤
        Cp * KDn * ν ^ (2 / 3 : ℝ) * P1 / N := by
      rw [norm_mul, norm_mul, hc0]
      calc _ ≤ Cp * P1 * (ν ^ (2 / 3 : ℝ) * (KDn / N)) := by gcongr
        _ = _ := by ring
    calc _ ≤ ‖aiW (cN ν * zetaCut z) * (ucEh n z / (cN ν ^ 3) ^ n)‖ +
          ‖errE1H ν (n + 1) (lamH ν) z‖ + ‖chiQ z * errEH ν (n + 1) (lamH ν) z‖ +
          ‖aiWD (cN ν * zetaCut z) * (cN ν * (ucDh n z / (cN ν ^ 3) ^ n))‖ := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ ≤ Ca * KE * ν ^ (2 / 3 : ℝ) * P1 / N + K2 * ν ^ (2 / 3 : ℝ) * P1 / N +
          Kχ * KH * ν ^ (2 / 3 : ℝ) * P1 / N + Cp * KDn * ν ^ (2 / 3 : ℝ) * P1 / N := by
          gcongr
      _ = _ := by simp only [K]; ring
  calc pr * _ ≤ pr * (K * ν ^ (2 / 3 : ℝ) * P1 / N) := by gcongr
    _ = _ := by ring

end Azurite.DLMF
