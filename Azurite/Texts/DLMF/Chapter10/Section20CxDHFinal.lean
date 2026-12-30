/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxDH

@[expose] public section

/-!
# DLMF 10.20.9 for complex `z`

`etaHD_upper` extends to `z > 0` by continuity. Below the real axis
`H^{(1)′} = 2J′ − H^{(2)′}`, `H^{(2)′}_ν(νz) = conj H^{(1)′}_ν(νz̄)`, and the derivative approximants
add up by 9.2.12, so `η_H(z) = 2η_J(z) − conj η_H(z̄)` (`etaHD_lower_eq`).
**`dlmf_10_20_9_H1_complex`**, **`dlmf_10_20_9_H2_complex`**.
-/

open Filter Topology Set Complex
open scoped Real ComplexConjugate

namespace Azurite.DLMF

theorem continuousOn_envPH1 (ν : ℝ) : ContinuousOn (envPH1 ν) slitPlane := by
  intro z hz
  have hk : 0 < kapF z := kapF_pos (by rintro rfl; exact slitPlane_ne_zero hz rfl)
  have h1 : ContinuousWithinAt (fun w => (1 + ‖cN ν * zetaCut w‖) ^ (1 / 4 : ℝ)) slitPlane z :=
    ((continuousWithinAt_const.add ((continuousWithinAt_const.mul
      (differentiableOn_zetaCut.continuousOn z hz)).norm)).rpow_const (Or.inr (by norm_num)))
  exact h1.mul ((continuous_kapF.continuousWithinAt.rpow_const (Or.inl hk.ne')).inv₀
    (Real.rpow_pos_of_pos hk _).ne')

theorem envPH1_conj (ν : ℝ) {z : ℂ} (hz : z ∈ slitPlane) : envPH1 ν (conj z) = envPH1 ν z := by
  simp only [envPH1, zetaCut_conj hz, kapF_conj]
  congr 3
  rw [← cN_conj ν, ← map_mul, Complex.norm_conj, cN_conj]

theorem norm_lamH_pref {ν : ℝ} (hν : 0 < ν) (z : ℂ) :
    ‖lamH ν / ν * (rC z / z)‖ = 2 * prefD z * ν ^ (-(4 / 3 : ℝ)) := by
  rw [prefD, norm_mul, norm_div, norm_lamH hν, Complex.norm_real, Real.norm_of_nonneg hν.le,
    norm_div, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    ← rpow_neg_four_thirds hν]
  ring

theorem differentiableOn_hankelH1sc {ν : ℝ} (hν : 0 < ν) :
    DifferentiableOn ℂ (fun z => deriv (hankelH1 ν) (ν * z)) slitPlane := by
  have hd := (differentiableOn_hankelH1 (ν : ℂ)).deriv isOpen_slitPlane
  intro z hz
  have hνz := ofReal_mul_mem_slitPlane hν hz
  exact ((hd.differentiableAt (isOpen_slitPlane.mem_nhds hνz)).comp z
    ((differentiable_id.const_mul (ν : ℂ)) z)).differentiableWithinAt

theorem continuousOn_etaHD {ν : ℝ} (hν : 0 < ν) (n : ℕ) : ContinuousOn (etaHD ν n) slitPlane := by
  have hζ := differentiableOn_zetaCut.continuousOn
  have hu : ContinuousOn (fun z => cN ν * zetaCut z) slitPlane := continuousOn_const.mul hζ
  have hW : Continuous aiW := differentiable_airyAi.continuous.comp (continuous_id.mul continuous_const)
  have hWD : Continuous aiWD :=
    continuous_const.mul (differentiable_airyAiD.continuous.comp (continuous_id.mul continuous_const))
  unfold etaHD sumCc sumDc
  refine (differentiableOn_hankelH1sc hν).continuousOn.add ((continuousOn_const.mul
    (differentiableOn_rC.continuousOn.div continuousOn_id fun _ hz => slitPlane_ne_zero hz)).mul
    (((hW.comp_continuousOn hu).mul ?_).add ((hWD.comp_continuousOn hu).mul
      (continuousOn_const.mul ?_))))
  · exact continuousOn_finsetSum _ fun k _ => (differentiableOn_ucCh k).continuousOn.div_const _
  · exact continuousOn_finsetSum _ fun k _ => (differentiableOn_ucDh k).continuousOn.div_const _

/-- **The closed upper sector.** -/
theorem etaHD_closed (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ π / 2) : ∃ K ν₀ : ℝ, 0 ≤ K ∧ 1 ≤ ν₀ ∧
    ∀ ν ≥ ν₀, ∀ z : ℂ, z ∈ slitPlane → 0 ≤ z.im → arg z ≤ π - δ →
      ‖etaHD ν n z‖ ≤ K * (prefD z * ν ^ (-(2 / 3 : ℝ))) * envPH1 ν z / ν ^ (2 * n) := by
  obtain ⟨K, ν₀, hK, hν₀, hU⟩ := etaHD_upper n hδ hδ2
  refine ⟨2 * K, ν₀, by positivity, hν₀, fun ν hν z hz him ha => ?_⟩
  have hνp : 0 < ν := by linarith [le_trans hν₀ hν]
  have hconv : ∀ w : ℂ, K * ‖lamH ν / ν * (rC w / w)‖ * ν ^ (2 / 3 : ℝ) * envPH1 ν w / ν ^ (2 * n) =
      2 * K * (prefD w * ν ^ (-(2 / 3 : ℝ))) * envPH1 ν w / ν ^ (2 * n) := fun w => by
    rw [norm_lamH_pref hνp]
    have : ν ^ (-(4 / 3 : ℝ)) * ν ^ (2 / 3 : ℝ) = ν ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_add hνp]; norm_num
    rw [← this]; ring
  rcases him.lt_or_eq with him | him
  · rw [← hconv]; exact hU ν hν z him ha
  have hx : 0 < z.re := by
    rcases mem_slitPlane_iff.1 hz with h | h
    · exact h
    · exact absurd him.symm h
  set x := z.re
  have hzx : z = (x : ℂ) := Complex.ext (by simp [x]) (by simp [him])
  set g : ℂ → ℝ := fun w => 2 * K * (prefD w * ν ^ (-(2 / 3 : ℝ))) * envPH1 ν w / ν ^ (2 * n) -
    ‖etaHD ν n w‖
  have hg : ContinuousAt g z := by
    have h1 := continuousOn_prefD.continuousAt (isOpen_slitPlane.mem_nhds hz)
    have h2 := (continuousOn_envPH1 ν).continuousAt (isOpen_slitPlane.mem_nhds hz)
    have h3 := (continuousOn_etaHD hνp n).continuousAt (isOpen_slitPlane.mem_nhds hz)
    exact (((continuousAt_const.mul (h1.mul continuousAt_const)).mul h2).div_const _).sub h3.norm
  set f : ℝ → ℂ := fun θ => (x : ℂ) * cexp ((θ : ℂ) * I)
  have hf : Tendsto f (𝓝[>] 0) (𝓝 z) := by
    have : Continuous f := by fun_prop
    have h0 : f 0 = z := by simp [f, hzx]
    rw [← h0]
    exact this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 ≤ g (f θ) := by
    have hpos : (0 : ℝ) < π - δ := by linarith [Real.pi_pos]
    filter_upwards [Ioo_mem_nhdsGT hpos] with θ hθ
    have harg : arg (f θ) = θ := by
      simp only [f]
      rw [Complex.arg_ofReal_mul hx _, Complex.exp_mul_I,
        Complex.arg_cos_add_sin_mul_I ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩]
    have him' : 0 < (f θ).im := by
      simp only [f, Complex.mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
      exact mul_pos hx (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2]))
    have := hU ν hν (f θ) him' (by rw [harg]; exact hθ.2.le)
    rw [hconv] at this
    simp only [g]; linarith
  have := ge_of_tendsto (hg.tendsto.comp hf) hev
  simp only [g] at this; linarith

theorem hankelH2_deriv_conj (ν : ℝ) {w : ℂ} (hw : w ∈ slitPlane) :
    deriv (hankelH2 ν) w = conj (deriv (hankelH1 ν) (conj w)) := by
  have hcs : ∀ v ∈ slitPlane, conj v ∈ slitPlane := fun v hv => by
    rw [mem_slitPlane_iff] at hv ⊢; simpa using hv
  have heq : hankelH2 ν =ᶠ[𝓝 w] fun v => conj (hankelH1 ν (conj v)) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hw] with v hv
    have h := hankelH1_conj (mem_slitPlane_iff_arg.1 hv).1 (slitPlane_ne_zero hv) ν
    rw [h, conj_conj]
  have hd := (((differentiableOn_hankelH1 (ν : ℂ)).differentiableAt
    (isOpen_slitPlane.mem_nhds (hcs w hw))).hasDerivAt).conj_conj
  rw [conj_conj] at hd
  rw [heq.deriv_eq]
  exact hd.deriv

theorem hankel_deriv_sum (ν : ℝ) {w : ℂ} (hw : w ∈ slitPlane) :
    deriv (hankelH1 ν) w + deriv (hankelH2 ν) w = 2 * deriv (besselJ ν) w := by
  have hJ := ((differentiableOn_besselJ' (ν : ℂ)).differentiableAt
    (isOpen_slitPlane.mem_nhds hw)).hasDerivAt
  have hY : DifferentiableAt ℂ (besselY ν) w :=
    (isODESolution_besselY (ν : ℂ)).1.differentiableAt (isOpen_slitPlane.mem_nhds hw)
  have e1 : deriv (hankelH1 ν) w = deriv (besselJ ν) w + I * deriv (besselY ν) w :=
    (hJ.add (hY.hasDerivAt.const_mul I)).deriv
  have e2 : deriv (hankelH2 ν) w = deriv (besselJ ν) w - I * deriv (besselY ν) w :=
    (hJ.sub (hY.hasDerivAt.const_mul I)).deriv
  rw [e1, e2]; ring

/-- **`η_H(z) = 2η_J(z) − conj η_H(z̄)`.** -/
theorem etaHD_lower_eq {ν : ℝ} (hν : 0 < ν) (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    etaHD ν n z = 2 * etaJD ν n z - conj (etaHD ν n (conj z)) := by
  have hcz : conj z ∈ slitPlane := by rw [mem_slitPlane_iff] at hz ⊢; simpa using hz
  have hνz := ofReal_mul_mem_slitPlane hν hz
  have hH2 : conj (deriv (hankelH1 ν) (ν * conj z)) = deriv (hankelH2 ν) (ν * z) := by
    rw [hankelH2_deriv_conj ν hνz, map_mul, conj_ofReal]
  have hsum := hankel_deriv_sum ν hνz
  have h12 := dlmf_9_2_12 (cN ν * zetaCut z)
  have h12d := dlmf_9_2_12_deriv (cN ν * zetaCut z)
  rw [show cexp (2 * π * I / 3) = omegaA from rfl, show cexp (-(2 * π * I / 3)) = omegaB from rfl]
    at h12 h12d
  have hz0 := slitPlane_ne_zero hz
  have hc : conj (cN ν) = cN ν := cN_conj ν
  simp only [etaHD, etaJD, map_add, map_mul, map_div₀, conj_ofReal, hH2, rC_conj hz,
    zetaCut_conj hz, conj_sumCc ν n hz, conj_sumDc ν n hz, hc, conj_conj, aiW, aiWD,
    ← airyAi_conj, ← airyAiD_conj, conj_omegaA, conj_lamH]
  rw [show lamH ν = 2 * cexp (-(π * I / 3)) * ((√2 * ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) from rfl,
    exp_neg_pi_third_eq, exp_pi_third_eq]
  have hν0 : (ν : ℂ) ≠ 0 := ofReal_ne_zero.2 hν.ne'
  have e43 : ((ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) / ν = ((ν ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) := by
    rw [← rpow_neg_four_thirds hν]; push_cast; rfl
  have e23 : ((ν ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * cN ν = ((ν ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) := by
    rw [cN, ← ofReal_mul, rpow_four_thirds_two_thirds hν]
  push_cast at e43 ⊢
  rw [← e23, ← e43]
  linear_combination hsum - 2 * ((√2 : ℂ) * ((ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) / ν) * (rC z / z) *
    sumCc (cN ν) n z * h12 - 2 * ((√2 : ℂ) * ((ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) / ν) * (rC z / z) *
    cN ν * sumDc (cN ν) n z * h12d

/-- **DLMF 10.20.9, `H^{(1)′}`, for complex `z`**, `|ph z| ≤ π − δ`:
`H^{(1)′}_ν(νz) = −Λ₀ν⁻¹(r/z)(Ai(e^{2πi/3}ν^{2/3}ζ)∑_{k<n}C_k/ν^{2k} +
e^{2πi/3}Ai′(e^{2πi/3}ν^{2/3}ζ)ν^{2/3}∑_{k<n}D_k/ν^{2k}) + η`
(`Λ₀ν⁻¹(r/z) = 2e^{−πi/3}(√2/z)r ν^{−4/3}`, i.e. DLMF's `(4e^{−2πi/3}/z)((1 − z²)/(4ζ))^{1/4}` form)
with `|η| ≤ (C/ν^{2n})|(√2/z)r|ν^{−2/3}(1 + ν^{2/3}|ζ|)^{1/4}(F^ν + F^{−ν})`, and only `F^{−ν}` in
the closed upper half-plane. -/
theorem dlmf_10_20_9_H1_complex (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π) :
    ∃ C ν₀ : ℝ, 0 ≤ C ∧ 1 ≤ ν₀ ∧ ∀ ν ≥ ν₀, ∀ z : ℂ, z ≠ 0 → |arg z| ≤ π - δ →
      ‖deriv (hankelH1 ν) (ν * z) + lamH ν / ν * (rC z / z) *
        (aiW (cN ν * zetaCut z) * sumCc (cN ν) n z +
          aiWD (cN ν * zetaCut z) * (cN ν * sumDc (cN ν) n z))‖ ≤
        C / ν ^ (2 * n) * (prefD z * ν ^ (-(2 / 3 : ℝ)) * (envP1 ν z + envPH1 ν z)) ∧
      (0 ≤ z.im → ‖deriv (hankelH1 ν) (ν * z) + lamH ν / ν * (rC z / z) *
        (aiW (cN ν * zetaCut z) * sumCc (cN ν) n z +
          aiWD (cN ν * zetaCut z) * (cN ν * sumDc (cN ν) n z))‖ ≤
        C / ν ^ (2 * n) * (prefD z * ν ^ (-(2 / 3 : ℝ)) * envPH1 ν z)) := by
  set δ' := min δ (π / 2)
  have hδ' : 0 < δ' := lt_min hδ (by positivity)
  have hδ'2 : δ' ≤ π / 2 := min_le_right _ _
  have hδδ : δ' ≤ δ := min_le_left _ _
  obtain ⟨KH, νH, hKH, hνH, hU⟩ := etaHD_closed n hδ' hδ'2
  obtain ⟨CJ, νJ, hCJ, hνJ, hJ⟩ := dlmf_10_20_7_complex n hδ hδπ
  refine ⟨2 * CJ + KH, max νH νJ, by positivity, le_trans hνH (le_max_left _ _),
    fun ν hν z hz0 ha => ?_⟩
  have hνH' : νH ≤ ν := (le_max_left _ _).trans hν
  have hνJ' : νJ ≤ ν := (le_max_right _ _).trans hν
  have hνp : 0 < ν := by linarith [le_trans hνH hνH']
  have hapi : arg z ≠ π := by intro h; rw [h, abs_of_pos Real.pi_pos] at ha; linarith
  have hz : z ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨hapi, hz0⟩
  have hN : 0 < ν ^ (2 * n) := by positivity
  have hpr : 0 ≤ prefD z * ν ^ (-(2 / 3 : ℝ)) := by unfold prefD; positivity
  have hP1 := envP1_nonneg ν z
  have hQ1 := envPH1_nonneg ν z
  change ‖etaHD ν n z‖ ≤ _ ∧ (0 ≤ z.im → ‖etaHD ν n z‖ ≤ _)
  have harg : arg z ≤ π - δ' := by linarith [le_abs_self (arg z)]
  have hup : 0 ≤ z.im → ‖etaHD ν n z‖ ≤
      KH * (prefD z * ν ^ (-(2 / 3 : ℝ))) * envPH1 ν z / ν ^ (2 * n) := fun him =>
    hU ν hνH' z hz him harg
  refine ⟨?_, fun him => (hup him).trans ?_⟩
  · rcases le_or_gt 0 z.im with him | him
    · refine (hup him).trans ?_
      rw [show KH * (prefD z * ν ^ (-(2 / 3 : ℝ))) * envPH1 ν z / ν ^ (2 * n) =
        KH / ν ^ (2 * n) * (prefD z * ν ^ (-(2 / 3 : ℝ)) * envPH1 ν z) by ring]
      gcongr
      · linarith
      · linarith
    · have hcz : conj z ∈ slitPlane := by rw [mem_slitPlane_iff] at hz ⊢; simpa using hz
      have hcim : 0 ≤ (conj z).im := by simp; linarith
      have hcarg : arg (conj z) ≤ π - δ' := by
        rw [Complex.arg_conj]; simp only [hapi, ↓reduceIte]; linarith [neg_abs_le (arg z)]
      have hc := hU ν hνH' (conj z) hcz hcim hcarg
      rw [prefD_conj hz, envPH1_conj ν hz] at hc
      have hj := hJ ν hνJ' z hz0 ha
      change ‖etaJD ν n z‖ ≤ _ at hj
      rw [etaHD_lower_eq hνp n hz]
      calc ‖2 * etaJD ν n z - conj (etaHD ν n (conj z))‖
          ≤ 2 * ‖etaJD ν n z‖ + ‖etaHD ν n (conj z)‖ := by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_mul, Complex.norm_conj, Complex.norm_two]
        _ ≤ 2 * (CJ / ν ^ (2 * n) * (prefD z * ν ^ (-(2 / 3 : ℝ)) * envP1 ν z)) +
            KH * (prefD z * ν ^ (-(2 / 3 : ℝ))) * envPH1 ν z / ν ^ (2 * n) := by
            gcongr; simpa [prefD, envP1] using hj
        _ ≤ _ := by
            rw [show 2 * (CJ / ν ^ (2 * n) * (prefD z * ν ^ (-(2 / 3 : ℝ)) * envP1 ν z)) +
              KH * (prefD z * ν ^ (-(2 / 3 : ℝ))) * envPH1 ν z / ν ^ (2 * n) =
              (2 * CJ * (prefD z * ν ^ (-(2 / 3 : ℝ)) * envP1 ν z) +
                KH * (prefD z * ν ^ (-(2 / 3 : ℝ)) * envPH1 ν z)) / ν ^ (2 * n) by ring,
              div_mul_eq_mul_div, div_le_div_iff_of_pos_right hN]
            have a1 := mul_nonneg hpr hP1
            have a2 := mul_nonneg hpr hQ1
            nlinarith
  · rw [show KH * (prefD z * ν ^ (-(2 / 3 : ℝ))) * envPH1 ν z / ν ^ (2 * n) =
      KH / ν ^ (2 * n) * (prefD z * ν ^ (-(2 / 3 : ℝ)) * envPH1 ν z) by ring]
    gcongr; linarith

theorem etaHD2_eq {ν : ℝ} (hν : 0 < ν) (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (hankelH2 ν) (ν * z) + conj (lamH ν) / ν * (rC z / z) *
      (airyAi (cN ν * zetaCut z * omegaB) * sumCc (cN ν) n z +
        omegaB * airyAiD (cN ν * zetaCut z * omegaB) * (cN ν * sumDc (cN ν) n z)) =
      conj (etaHD ν n (conj z)) := by
  have hνz := ofReal_mul_mem_slitPlane hν hz
  have hH2 : conj (deriv (hankelH1 ν) (ν * conj z)) = deriv (hankelH2 ν) (ν * z) := by
    rw [hankelH2_deriv_conj ν hνz, map_mul, conj_ofReal]
  simp only [etaHD, map_add, map_mul, map_div₀, conj_ofReal, hH2, rC_conj hz,
    zetaCut_conj hz, conj_sumCc ν n hz, conj_sumDc ν n hz, cN_conj, conj_conj, aiW, aiWD,
    ← airyAi_conj, ← airyAiD_conj, conj_omegaA]

/-- **DLMF 10.20.9, `H^{(2)′}`, for complex `z`**, `|ph z| ≤ π − δ`: the conjugate statement
(`e^{−2πi/3}` in place of `e^{2πi/3}`, prefactor `Λ̄₀ν⁻¹(r/z)`), with only `F^{−ν}` in the closed
lower half-plane. -/
theorem dlmf_10_20_9_H2_complex (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π) :
    ∃ C ν₀ : ℝ, 0 ≤ C ∧ 1 ≤ ν₀ ∧ ∀ ν ≥ ν₀, ∀ z : ℂ, z ≠ 0 → |arg z| ≤ π - δ →
      ‖deriv (hankelH2 ν) (ν * z) + conj (lamH ν) / ν * (rC z / z) *
        (airyAi (cN ν * zetaCut z * omegaB) * sumCc (cN ν) n z +
          omegaB * airyAiD (cN ν * zetaCut z * omegaB) * (cN ν * sumDc (cN ν) n z))‖ ≤
        C / ν ^ (2 * n) * (prefD z * ν ^ (-(2 / 3 : ℝ)) * (envP1 ν z + envPH1 ν z)) ∧
      (z.im ≤ 0 → ‖deriv (hankelH2 ν) (ν * z) + conj (lamH ν) / ν * (rC z / z) *
        (airyAi (cN ν * zetaCut z * omegaB) * sumCc (cN ν) n z +
          omegaB * airyAiD (cN ν * zetaCut z * omegaB) * (cN ν * sumDc (cN ν) n z))‖ ≤
        C / ν ^ (2 * n) * (prefD z * ν ^ (-(2 / 3 : ℝ)) * envPH1 ν z)) := by
  obtain ⟨C, ν₀, hC, hν₀, h⟩ := dlmf_10_20_9_H1_complex n hδ hδπ
  refine ⟨C, ν₀, hC, hν₀, fun ν hν z hz0 ha => ?_⟩
  have hνp : 0 < ν := by linarith [le_trans hν₀ hν]
  have hapi : arg z ≠ π := by intro h; rw [h, abs_of_pos Real.pi_pos] at ha; linarith
  have hz : z ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨hapi, hz0⟩
  have hcarg : |arg (conj z)| ≤ π - δ := by
    rw [Complex.arg_conj]; simp only [hapi, ↓reduceIte, abs_neg]; exact ha
  obtain ⟨h1, h2⟩ := h ν hν (conj z) (by simpa using hz0) hcarg
  change ‖etaHD ν n (conj z)‖ ≤ _ at h1
  change 0 ≤ (conj z).im → ‖etaHD ν n (conj z)‖ ≤ _ at h2
  rw [etaHD2_eq hνp n hz, Complex.norm_conj]
  have e1 := prefD_conj hz
  have e2 := envP1_conj ν hz
  have e3 := envPH1_conj ν hz
  refine ⟨?_, fun him => ?_⟩
  · calc _ ≤ _ := h1
      _ = _ := by rw [e1, e2, e3]
  · calc _ ≤ _ := h2 (by simp; linarith)
      _ = _ := by rw [e1, e3]

end Azurite.DLMF
