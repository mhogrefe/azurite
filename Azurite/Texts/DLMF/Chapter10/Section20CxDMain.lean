/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxDId

@[expose] public section

/-!
# DLMF 10.20.7 for complex `z`

With `Ŷ = Λ(W_{n+1} + E)`, `DŶ = Λ(DW_{n+1} + DE)` and the sum identities,
`J_ν′(νz) = −(√2/z)r(1 + δ)(ν^{−4/3}[Ai(u)(∑_{k<n}C_k/ν^{2k} + E_n/ν^{2n}) + DE + χE] +
ν^{−2/3}Ai′(u)(∑_{k<n}D_k/ν^{2k} + D_n/ν^{2n}))` exactly (`besselJ_deriv_eq`).
-/

open Filter Topology Set Complex
open scoped Real

namespace Azurite.DLMF

theorem rpow_neg_four_thirds {ν : ℝ} (hν : 0 < ν) :
    ν ^ (-(1 / 3 : ℝ)) / ν = ν ^ (-(4 / 3 : ℝ)) := by
  rw [div_eq_iff hν.ne', ← Real.rpow_add_one hν.ne']; norm_num

theorem rpow_four_thirds_two_thirds {ν : ℝ} (hν : 0 < ν) :
    ν ^ (-(4 / 3 : ℝ)) * ν ^ (2 / 3 : ℝ) = ν ^ (-(2 / 3 : ℝ)) := by
  rw [← Real.rpow_add hν]; norm_num

/-- **The exact derivative identity.** -/
theorem besselJ_deriv_eq {ν : ℝ} (hν : 0 < ν) (n : ℕ) {δΛ : ℝ} (hδ : 1 + δΛ ≠ 0) {z : ℂ}
    (hz : z ∈ slitPlane) :
    deriv (besselJ ν) (ν * z) = -(((√2 : ℝ) : ℂ) / z * rC z * (1 + δΛ) *
      (((ν ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * (airyAi (cN ν * zetaCut z) *
          (sumCc (cN ν) n z + ucEh n z / (cN ν ^ 3) ^ n) +
        errE1 ν (n + 1) ((√2 * ν ^ (-(1 / 3 : ℝ)) * (1 + δΛ) : ℝ) : ℂ) z +
        chiQ z * errE ν (n + 1) ((√2 * ν ^ (-(1 / 3 : ℝ)) * (1 + δΛ) : ℝ) : ℂ) z) +
      ((ν ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * airyAiD (cN ν * zetaCut z) *
        (sumDc (cN ν) n z + ucDh n z / (cN ν ^ 3) ^ n))) := by
  set Λ : ℂ := ((√2 * ν ^ (-(1 / 3 : ℝ)) * (1 + δΛ) : ℝ) : ℂ)
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hr := rC_ne_zero hz
  have hc := cN_ne_zero hν
  have hΛ : Λ ≠ 0 := ofReal_ne_zero.2 (mul_ne_zero (by positivity) hδ)
  have hid := besselYc_deriv_id hν hz
  have hY : besselYc ν z = Λ * (apprW ν (n + 1) z + errE ν (n + 1) Λ z) := by
    simp only [errE]; field_simp; ring
  have hDY : dOp (besselYc ν) z = Λ * (apprW1 ν (n + 1) z + errE1 ν (n + 1) Λ z) := by
    simp only [errE1]; field_simp; ring
  have hC := sum_identity_Cc hc n z
  have hD := sum_identity_Dc hc n z
  have hDs : sumDc (cN ν) (n + 1) z = sumDc (cN ν) n z + ucDh n z / (cN ν ^ 3) ^ n := by
    simp only [sumDc, Finset.sum_range_succ]
  have hW : apprW1 ν (n + 1) z + chiQ z * apprW ν (n + 1) z =
      airyAi (cN ν * zetaCut z) * (sumCc (cN ν) n z + ucEh n z / (cN ν ^ 3) ^ n) +
        airyAiD (cN ν * zetaCut z) * (cN ν * (sumDc (cN ν) n z + ucDh n z / (cN ν ^ 3) ^ n)) := by
    rw [← hC, ← hDs, ← hD]; simp only [apprW1, apprW]; ring
  -- `νJ′ = −r(DŶ + χŶ)/z`
  have hJ : (ν : ℂ) * deriv (besselJ ν) (ν * z) = -(rC z / z * (dOp (besselYc ν) z +
      chiQ z * besselYc ν z)) := by
    rw [hid]; field_simp
  have hν0 : (ν : ℂ) ≠ 0 := ofReal_ne_zero.2 hν.ne'
  have e43 : ((ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) / ν = ((ν ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) := by
    rw [← rpow_neg_four_thirds hν]; push_cast; rfl
  have e23 : ((ν ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * cN ν = ((ν ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) := by
    rw [cN, ← ofReal_mul, rpow_four_thirds_two_thirds hν]
  have hJ' : deriv (besselJ ν) (ν * z) = -(rC z / z * (dOp (besselYc ν) z +
      chiQ z * besselYc ν z)) / ν := by
    rw [← hJ]; field_simp
  rw [hJ', hDY, hY]
  rw [show Λ * (apprW1 ν (n + 1) z + errE1 ν (n + 1) Λ z) +
      chiQ z * (Λ * (apprW ν (n + 1) z + errE ν (n + 1) Λ z)) =
      Λ * ((apprW1 ν (n + 1) z + chiQ z * apprW ν (n + 1) z) + errE1 ν (n + 1) Λ z +
        chiQ z * errE ν (n + 1) Λ z) by ring, hW]
  simp only [Λ]
  push_cast
  rw [← e23, ← e43]
  field_simp
  ring

/-- The derivative envelope `(1 + |ν^{2/3}ζ|)^{1/4}F^ν`. -/
noncomputable def envP1 (ν : ℝ) (z : ℂ) : ℝ :=
  (1 + ‖cN ν * zetaCut z‖) ^ (1 / 4 : ℝ) * kapF z ^ ν

theorem envP1_nonneg (ν : ℝ) (z : ℂ) : 0 ≤ envP1 ν z :=
  mul_nonneg (by positivity) (Real.rpow_nonneg (kapF_nonneg _) _)

theorem envP_le_envP1 (ν : ℝ) (z : ℂ) : envP ν z ≤ envP1 ν z := by
  unfold envP envP1
  have h1 : 1 ≤ 1 + ‖cN ν * zetaCut z‖ := by linarith [norm_nonneg (cN ν * zetaCut z)]
  have hk := Real.rpow_nonneg (kapF_nonneg z) ν
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)) hk

theorem envP_mul_le_envP1 {ν : ℝ} (hν : 1 ≤ ν) (z : ℂ) :
    envP ν z * (1 + Real.sqrt ‖zetaCut z‖) ≤ 2 * envP1 ν z := by
  have hνp : 0 < ν := by linarith
  set a := 1 + ‖cN ν * zetaCut z‖
  have ha1 : 1 ≤ a := by simp only [a]; linarith [norm_nonneg (cN ν * zetaCut z)]
  have hc₀1 : 1 ≤ ν ^ (2 / 3 : ℝ) := Real.one_le_rpow hν (by norm_num)
  have hcn : ‖cN ν * zetaCut z‖ = ν ^ (2 / 3 : ℝ) * ‖zetaCut z‖ := by rw [norm_mul, norm_cN hνp]
  have hsa : 1 + Real.sqrt ‖zetaCut z‖ ≤ 2 * Real.sqrt a := by
    have h1 : Real.sqrt ‖zetaCut z‖ ≤ Real.sqrt a := Real.sqrt_le_sqrt (by
      simp only [a]; rw [hcn]; nlinarith [norm_nonneg (zetaCut z)])
    have h2 : 1 ≤ Real.sqrt a := by rw [Real.one_le_sqrt]; exact ha1
    linarith
  have hk := Real.rpow_nonneg (kapF_nonneg z) ν
  have e : a ^ (-(1 / 4 : ℝ)) * Real.sqrt a = a ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by linarith)]; norm_num
  unfold envP envP1
  calc a ^ (-(1 / 4 : ℝ)) * kapF z ^ ν * (1 + Real.sqrt ‖zetaCut z‖)
      ≤ a ^ (-(1 / 4 : ℝ)) * kapF z ^ ν * (2 * Real.sqrt a) := by gcongr
    _ = 2 * (a ^ (-(1 / 4 : ℝ)) * Real.sqrt a) * kapF z ^ ν := by ring
    _ = _ := by rw [e]; ring

/-- `|Ai(u)| ≤ C envP`, `|Ai′(u)| ≤ C envP1` in the upper half-plane. -/
theorem airy_envP1_bound : ∃ C₁ CD : ℝ, 0 < C₁ ∧ 0 < CD ∧ ∀ {ν : ℝ}, 0 < ν → ∀ z, UpPt z →
    ‖airyAi (cN ν * zetaCut z)‖ ≤ C₁ * envP ν z ∧ ‖airyAiD (cN ν * zetaCut z)‖ ≤ CD * envP1 ν z := by
  obtain ⟨C₁, hC₁, h₁⟩ := airyAi_weighted
  obtain ⟨CD, hCD, hD⟩ := airyAiD_weighted
  refine ⟨C₁, CD, hC₁, hCD, fun {ν} hν z hz => ?_⟩
  have he : Real.exp (-(airyZeta (cN ν * zetaCut z)).re) = kapF z ^ ν :=
    exp_neg_re_airyZeta_scaled hν hz
  constructor
  · have := h₁ (cN ν * zetaCut z); rw [he] at this
    calc _ ≤ _ := this
      _ = _ := by simp only [envP]; ring
  · have := hD (cN ν * zetaCut z); rw [he] at this
    calc _ ≤ _ := this
      _ = _ := by simp only [envP1]; ring

/-- The remainder in 10.20.7: `J_ν′(νz) + (√2/z)r(Ai(u)ν^{−4/3}∑C_k/ν^{2k} + Ai′(u)ν^{−2/3}∑D_k/ν^{2k})`. -/
noncomputable def etaJD (ν : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  deriv (besselJ ν) (ν * z) + ((√2 : ℝ) : ℂ) / z * rC z *
    (airyAi (cN ν * zetaCut z) * ((ν ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * sumCc (cN ν) n z +
      airyAiD (cN ν * zetaCut z) * ((ν ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * sumDc (cN ν) n z)

theorem etaJD_eq {ν : ℝ} (hν : 0 < ν) (n : ℕ) {δΛ : ℝ} (hδ : 1 + δΛ ≠ 0) {z : ℂ}
    (hz : z ∈ slitPlane) :
    etaJD ν n z = -(((√2 : ℝ) : ℂ) / z * rC z *
      ((1 + δΛ) * (((ν ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * (airyAi (cN ν * zetaCut z) *
          (ucEh n z / (cN ν ^ 3) ^ n) +
        errE1 ν (n + 1) ((√2 * ν ^ (-(1 / 3 : ℝ)) * (1 + δΛ) : ℝ) : ℂ) z +
        chiQ z * errE ν (n + 1) ((√2 * ν ^ (-(1 / 3 : ℝ)) * (1 + δΛ) : ℝ) : ℂ) z) +
        ((ν ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * airyAiD (cN ν * zetaCut z) * (ucDh n z / (cN ν ^ 3) ^ n)) +
      δΛ * (((ν ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * airyAi (cN ν * zetaCut z) * sumCc (cN ν) n z +
        ((ν ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * airyAiD (cN ν * zetaCut z) * sumDc (cN ν) n z))) := by
  rw [etaJD, besselJ_deriv_eq hν n hδ hz]
  ring

theorem norm_cN_pow {ν : ℝ} (hν : 0 < ν) (k : ℕ) : ‖(cN ν ^ 3) ^ k‖ = ν ^ (2 * k) := by
  rw [norm_pow, norm_pow, norm_cN hν, ← Real.rpow_natCast, ← Real.rpow_natCast,
    ← Real.rpow_mul hν.le, ← Real.rpow_natCast, ← Real.rpow_mul hν.le]
  push_cast; ring_nf

/-- **The open upper sector.** -/
theorem etaJD_upper (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∃ K ν₀ : ℝ, 0 ≤ K ∧ 1 ≤ ν₀ ∧ ∀ ν ≥ ν₀,
    ∀ z : ℂ, 0 < z.im → arg z ≤ π - δ →
      ‖etaJD ν n z‖ ≤ K * (‖((√2 : ℝ) : ℂ) / z * rC z‖ * ν ^ (-(2 / 3 : ℝ))) * envP1 ν z /
        ν ^ (2 * n) := by
  obtain ⟨K₁, Cδ, ν₁, hK₁, hν₁, hE⟩ := errE1_radArc_bound (n := n + 1) (by omega) hδ
  obtain ⟨C₁, CD, hC₁, hCD, hA⟩ := airy_envP1_bound
  choose KC hKC0 hKC using fun k => ucCh_sector_bound k hδ
  choose KD hKD0 hKD using fun k => ucDh_sector_bound k hδ
  obtain ⟨KE, hKE0, hKE⟩ := ucEh_sector_bound n hδ
  obtain ⟨Kχ, hKχ0, hKχ⟩ := chiQ_sector_bound hδ
  set SC := ∑ k ∈ Finset.range n, KC k
  set SD := ∑ k ∈ Finset.range n, KD k
  have hSC : 0 ≤ SC := Finset.sum_nonneg fun k _ => hKC0 k
  have hSD : 0 ≤ SD := Finset.sum_nonneg fun k _ => hKD0 k
  have hCδ : 0 ≤ Cδ := by
    obtain ⟨δ', h1, -⟩ := hE ν₁ le_rfl
    have := (abs_nonneg δ').trans h1
    exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 (by positivity)))
  set K := 3 / 2 * (C₁ * KE + K₁ + Kχ * K₁ + CD * KD n) + Cδ * (2 * C₁ * SC + CD * SD)
  have hc1 : 0 ≤ C₁ * KE + K₁ + Kχ * K₁ :=
    add_nonneg (add_nonneg (mul_nonneg hC₁.le hKE0) hK₁) (mul_nonneg hKχ0 hK₁)
  have hc2 : 0 ≤ CD * KD n := mul_nonneg hCD.le (hKD0 n)
  have hc3 : 0 ≤ 2 * C₁ * SC + CD * SD :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC₁.le) hSC) (mul_nonneg hCD.le hSD)
  have hK : 0 ≤ K := add_nonneg (mul_nonneg (by norm_num) (add_nonneg hc1 hc2))
    (mul_nonneg hCδ hc3)
  refine ⟨K, ν₁, hK, hν₁, fun ν hν z hz ha => ?_⟩
  have hν1 : 1 ≤ ν := le_trans hν₁ hν
  have hνp : 0 < ν := by linarith
  obtain ⟨δΛ, hδ1, hδ2, hb⟩ := hE ν hν
  have hδ1' : 1 + δΛ ≠ 0 := by
    have := neg_abs_le δΛ; intro h; linarith
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hs : z ∈ slitPlane := im_pos_mem_slitPlane hz
  have hup : UpPt z := Or.inl hz
  -- the error bounds at `z`
  set r₀ := ‖z‖
  have hr₀ : 0 < r₀ := norm_pos_iff.2 hz0
  set r₁ := min r₀ (1 / (2 * Real.sqrt ν))
  have hsν : 1 ≤ Real.sqrt ν := by rw [Real.one_le_sqrt]; exact hν1
  have hr₁ : 0 < r₁ := lt_min hr₀ (by positivity)
  have hr₁₀ : r₁ ≤ r₀ := min_le_left _ _
  have hr₁h : r₁ ≤ 1 / (2 * Real.sqrt ν) := min_le_right _ _
  have hr₁1 : r₁ < 1 := hr₁h.trans_lt (by rw [div_lt_one (by positivity)]; linarith)
  have hνr : ν * r₁ ^ 2 ≤ 1 := by
    have h2 : r₁ ^ 2 ≤ (1 / (2 * Real.sqrt ν)) ^ 2 := pow_le_pow_left₀ hr₁.le hr₁h 2
    rw [div_pow, mul_pow, Real.sq_sqrt hνp.le] at h2
    calc ν * r₁ ^ 2 ≤ ν * (1 ^ 2 / (2 ^ 2 * ν)) := by gcongr
      _ = 1 / 4 := by field_simp; norm_num
      _ ≤ 1 := by norm_num
  have hzr : radArc r₀ r₁ (arg z) 0 = z := by
    rw [radArc_zero]; exact Complex.norm_mul_exp_arg_mul_I z
  obtain ⟨hEb, hE1b⟩ := hb hr₁ hr₁₀ hr₁1 hνr (arg_pos_of_im_pos hz) ha
  rw [hzr] at hEb hE1b
  have hPP : pathP ν (radArc r₀ r₁ (arg z)) 0 = envP ν z := by simp only [pathP, envP, hzr]
  have hP1P : pathP1 ν (radArc r₀ r₁ (arg z)) 0 = envP1 ν z := by simp only [pathP1, envP1, hzr]
  rw [hPP] at hEb; rw [hP1P] at hE1b
  rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega] at hEb hE1b
  -- abbreviations
  set P := envP ν z
  set P1 := envP1 ν z
  have hP0 : 0 ≤ P := envP_nonneg ν z
  have hP10 : 0 ≤ P1 := envP1_nonneg ν z
  have hPP1 : P ≤ P1 := envP_le_envP1 ν z
  have hPs := envP_mul_le_envP1 hν1 z
  obtain ⟨hAi, hAiD⟩ := hA hνp z hup
  set N := ν ^ (2 * n)
  have hN : 0 < N := by positivity
  have hN1 : ν ^ (2 * n + 1) = N * ν := by rw [pow_succ]
  set v23 := ν ^ (-(2 / 3 : ℝ))
  set v43 := ν ^ (-(4 / 3 : ℝ))
  have hv23 : 0 < v23 := by positivity
  have hv43 : 0 ≤ v43 := by positivity
  have hv4 : v43 ≤ v23 := Real.rpow_le_rpow_of_exponent_le hν1 (by norm_num)
  have h13 : ν ^ (1 / 3 : ℝ) ≤ ν := by
    calc ν ^ (1 / 3 : ℝ) ≤ ν ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hν1 (by norm_num)
      _ = ν := Real.rpow_one ν
  -- coefficient bounds
  have hsC : ‖sumCc (cN ν) n z‖ ≤ SC * (1 + Real.sqrt ‖zetaCut z‖) := by
    unfold sumCc
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_div, norm_cN_pow hνp]
    exact (div_le_self (norm_nonneg _) (one_le_pow₀ hν1)).trans (hKC k z hup ha)
  have hsD : ‖sumDc (cN ν) n z‖ ≤ SD := by
    unfold sumDc
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_div, norm_cN_pow hνp]
    exact (div_le_self (norm_nonneg _) (one_le_pow₀ hν1)).trans (hKD k z hup ha)
  have hEn : ‖ucEh n z / (cN ν ^ 3) ^ n‖ ≤ KE / N := by
    rw [norm_div, norm_cN_pow hνp]; gcongr; exact hKE z hup ha
  have hDn : ‖ucDh n z / (cN ν ^ 3) ^ n‖ ≤ KD n / N := by
    rw [norm_div, norm_cN_pow hνp]; gcongr; exact hKD n z hup ha
  have hχ := hKχ z hup ha
  have hδN : |δΛ| ≤ Cδ / N := by
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, hN1] at hδ1
    exact hδ1.trans (div_le_div_of_nonneg_left hCδ hN (le_mul_of_one_le_right hN.le hν1))
  have h1δ : ‖(1 + (δΛ : ℂ))‖ ≤ 3 / 2 := by
    have : ‖(1 + (δΛ : ℂ))‖ = |1 + δΛ| := by
      rw [show (1 + (δΛ : ℂ)) = ((1 + δΛ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs]
    rw [this]; have := abs_add_le 1 δΛ; rw [abs_one] at this; linarith
  set Λ : ℂ := ((√2 * ν ^ (-(1 / 3 : ℝ)) * (1 + δΛ) : ℝ) : ℂ)
  -- the bracket
  set X := (1 + (δΛ : ℂ)) * ((v43 : ℂ) * (airyAi (cN ν * zetaCut z) * (ucEh n z / (cN ν ^ 3) ^ n) +
        errE1 ν (n + 1) Λ z + chiQ z * errE ν (n + 1) Λ z) +
        (v23 : ℂ) * airyAiD (cN ν * zetaCut z) * (ucDh n z / (cN ν ^ 3) ^ n)) +
      (δΛ : ℂ) * ((v43 : ℂ) * airyAi (cN ν * zetaCut z) * sumCc (cN ν) n z +
        (v23 : ℂ) * airyAiD (cN ν * zetaCut z) * sumDc (cN ν) n z)
  have hX : ‖X‖ ≤ K * v23 * P1 / N := by
    have nv : ∀ r : ℝ, 0 ≤ r → ‖(r : ℂ)‖ = r := fun r hr => by
      rw [Complex.norm_real, Real.norm_of_nonneg hr]
    have t1 : ‖(v43 : ℂ) * (airyAi (cN ν * zetaCut z) * (ucEh n z / (cN ν ^ 3) ^ n) +
        errE1 ν (n + 1) Λ z + chiQ z * errE ν (n + 1) Λ z)‖ ≤
        v23 * ((C₁ * KE + K₁ + Kχ * K₁) * P1 / N) := by
      rw [norm_mul, nv _ hv43]
      refine mul_le_mul hv4 ?_ (norm_nonneg _) hv23.le
      refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
      rw [norm_mul, norm_mul]
      have a1 : ‖airyAi (cN ν * zetaCut z)‖ * ‖ucEh n z / (cN ν ^ 3) ^ n‖ ≤ C₁ * KE * P1 / N := by
        calc _ ≤ C₁ * P * (KE / N) := by gcongr
          _ ≤ C₁ * P1 * (KE / N) := by gcongr
          _ = _ := by ring
      have a2 : ‖errE1 ν (n + 1) Λ z‖ ≤ K₁ * P1 / N := by
        calc _ ≤ _ := hE1b
          _ = K₁ * P1 / N := by rw [hN1]; field_simp
      have a3 : ‖chiQ z‖ * ‖errE ν (n + 1) Λ z‖ ≤ Kχ * K₁ * P1 / N := by
        calc _ ≤ Kχ * (K₁ * P * ν ^ (1 / 3 : ℝ) / ν ^ (2 * n + 1)) := by gcongr
          _ ≤ Kχ * (K₁ * P1 * ν / (N * ν)) := by rw [hN1]; gcongr
          _ = _ := by field_simp
      calc _ ≤ C₁ * KE * P1 / N + K₁ * P1 / N + Kχ * K₁ * P1 / N := by linarith
        _ = _ := by ring
    have t2 : ‖(v23 : ℂ) * airyAiD (cN ν * zetaCut z) * (ucDh n z / (cN ν ^ 3) ^ n)‖ ≤
        v23 * (CD * KD n * P1 / N) := by
      rw [norm_mul, norm_mul, nv _ hv23.le]
      calc v23 * ‖airyAiD (cN ν * zetaCut z)‖ * ‖ucDh n z / (cN ν ^ 3) ^ n‖
          ≤ v23 * (CD * P1) * (KD n / N) := by gcongr
        _ = _ := by ring
    have t3 : ‖(v43 : ℂ) * airyAi (cN ν * zetaCut z) * sumCc (cN ν) n z +
        (v23 : ℂ) * airyAiD (cN ν * zetaCut z) * sumDc (cN ν) n z‖ ≤
        v23 * ((2 * C₁ * SC + CD * SD) * P1) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_mul, nv _ hv43, nv _ hv23.le]
      calc v43 * ‖airyAi (cN ν * zetaCut z)‖ * ‖sumCc (cN ν) n z‖ +
            v23 * ‖airyAiD (cN ν * zetaCut z)‖ * ‖sumDc (cN ν) n z‖
          ≤ v23 * (C₁ * P) * (SC * (1 + Real.sqrt ‖zetaCut z‖)) + v23 * (CD * P1) * SD := by
            gcongr
        _ = v23 * (C₁ * SC * (P * (1 + Real.sqrt ‖zetaCut z‖)) + CD * SD * P1) := by ring
        _ ≤ v23 * (C₁ * SC * (2 * P1) + CD * SD * P1) := by gcongr
        _ = _ := by ring
    have hδc : ‖(δΛ : ℂ)‖ ≤ Cδ / N := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hδN
    calc ‖X‖ ≤ ‖(1 + (δΛ : ℂ))‖ * (v23 * ((C₁ * KE + K₁ + Kχ * K₁) * P1 / N) +
          v23 * (CD * KD n * P1 / N)) + Cδ / N * (v23 * ((2 * C₁ * SC + CD * SD) * P1)) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul]; gcongr; exact (norm_add_le _ _).trans (add_le_add t1 t2)
          · rw [norm_mul]; gcongr
      _ ≤ 3 / 2 * (v23 * ((C₁ * KE + K₁ + Kχ * K₁) * P1 / N) + v23 * (CD * KD n * P1 / N)) +
          Cδ / N * (v23 * ((2 * C₁ * SC + CD * SD) * P1)) := by
          have : 0 ≤ v23 * ((C₁ * KE + K₁ + Kχ * K₁) * P1 / N) + v23 * (CD * KD n * P1 / N) :=
            add_nonneg (mul_nonneg hv23.le (div_nonneg (mul_nonneg hc1 hP10) hN.le))
              (mul_nonneg hv23.le (div_nonneg (mul_nonneg hc2 hP10) hN.le))
          gcongr
      _ = K * v23 * P1 / N := by simp only [K]; ring
  rw [etaJD_eq hνp n hδ1' hs, norm_neg, norm_mul]
  calc ‖((√2 : ℝ) : ℂ) / z * rC z‖ * ‖X‖ ≤ ‖((√2 : ℝ) : ℂ) / z * rC z‖ * (K * v23 * P1 / N) := by
        gcongr
    _ = _ := by ring

end Azurite.DLMF
