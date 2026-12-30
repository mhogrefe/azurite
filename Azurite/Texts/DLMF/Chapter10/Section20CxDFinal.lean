/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxDMain

@[expose] public section

/-!
# DLMF 10.20.7 for complex `z`

`etaJD_upper` extends to `z > 0` by continuity and to the lower half-plane by reflection
(`J_ν′(νz̄) = conj J_ν′(νz)`: holomorphic and real on `(0, 1)`): **`dlmf_10_20_7_complex`**.
-/

open Filter Topology Set Complex
open scoped Real ComplexConjugate

namespace Azurite.DLMF

theorem continuousOn_envP1 (ν : ℝ) : ContinuousOn (envP1 ν) slitPlane := by
  intro z hz
  have hk : 0 < kapF z := kapF_pos (by rintro rfl; exact slitPlane_ne_zero hz rfl)
  have h1 : ContinuousWithinAt (fun w => (1 + ‖cN ν * zetaCut w‖) ^ (1 / 4 : ℝ)) slitPlane z :=
    ((continuousWithinAt_const.add ((continuousWithinAt_const.mul
      (differentiableOn_zetaCut.continuousOn z hz)).norm)).rpow_const (Or.inr (by norm_num)))
  exact h1.mul (continuous_kapF.continuousWithinAt.rpow_const (Or.inl hk.ne'))

theorem envP1_conj (ν : ℝ) {z : ℂ} (hz : z ∈ slitPlane) : envP1 ν (conj z) = envP1 ν z := by
  simp only [envP1, zetaCut_conj hz, kapF_conj]
  congr 3
  rw [← cN_conj ν, ← map_mul, Complex.norm_conj, cN_conj]

/-- `z ↦ J_ν′(νz)` is holomorphic on the cut plane. -/
theorem differentiableOn_besselJ1sc {ν : ℝ} (hν : 0 < ν) :
    DifferentiableOn ℂ (fun z => deriv (besselJ ν) (ν * z)) slitPlane := by
  have hd := (differentiableOn_besselJ' (ν : ℂ)).deriv isOpen_slitPlane
  intro z hz
  have hνz := ofReal_mul_mem_slitPlane hν hz
  exact ((hd.differentiableAt (isOpen_slitPlane.mem_nhds hνz)).comp z
    ((differentiable_id.const_mul (ν : ℂ)) z)).differentiableWithinAt

theorem besselJ1sc_conj {ν : ℝ} (hν : 0 < ν) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (besselJ ν) (ν * conj z) = conj (deriv (besselJ ν) (ν * z)) :=
  conj_symm_of_real (f := fun z => deriv (besselJ ν) (ν * z)) (differentiableOn_besselJ1sc hν)
    (fun x hx _ => by
      rw [← ofReal_mul, Complex.conj_eq_iff_im]
      exact deriv_besselJ_ofReal_im ν (mul_pos hν hx)) hz

theorem conj_sumCc (ν : ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    sumCc (cN ν) n (conj z) = conj (sumCc (cN ν) n z) := by
  simp only [sumCc, map_sum, map_div₀, map_pow, ucCh_conj _ hz, cN_conj]

theorem conj_sumDc (ν : ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    sumDc (cN ν) n (conj z) = conj (sumDc (cN ν) n z) := by
  simp only [sumDc, map_sum, map_div₀, map_pow, ucDh_conj _ hz, cN_conj]

theorem etaJD_conj {ν : ℝ} (hν : 0 < ν) (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    etaJD ν n (conj z) = conj (etaJD ν n z) := by
  simp only [etaJD, map_add, map_mul, map_div₀, conj_ofReal, besselJ1sc_conj hν hz,
    rC_conj hz, zetaCut_conj hz, cN_conj, conj_sumCc ν n hz, conj_sumDc ν n hz,
    ← airyAi_conj, ← airyAiD_conj]

theorem continuousOn_etaJD {ν : ℝ} (hν : 0 < ν) (n : ℕ) : ContinuousOn (etaJD ν n) slitPlane := by
  have hζ := differentiableOn_zetaCut.continuousOn
  have hu : ContinuousOn (fun z => cN ν * zetaCut z) slitPlane := continuousOn_const.mul hζ
  have hinv : ContinuousOn (fun z : ℂ => ((√2 : ℝ) : ℂ) / z) slitPlane :=
    continuousOn_const.div continuousOn_id fun z hz => slitPlane_ne_zero hz
  unfold etaJD sumCc sumDc
  refine (differentiableOn_besselJ1sc hν).continuousOn.add ((hinv.mul differentiableOn_rC.continuousOn).mul
    ((((differentiable_airyAi.continuous.comp_continuousOn hu).mul continuousOn_const).mul ?_).add
      (((differentiable_airyAiD.continuous.comp_continuousOn hu).mul continuousOn_const).mul ?_)))
  · exact continuousOn_finsetSum _ fun k _ => (differentiableOn_ucCh k).continuousOn.div_const _
  · exact continuousOn_finsetSum _ fun k _ => (differentiableOn_ucDh k).continuousOn.div_const _

/-- `|(√2/z) r(z)|`. -/
noncomputable def prefD (z : ℂ) : ℝ := ‖((√2 : ℝ) : ℂ) / z * rC z‖

theorem continuousOn_prefD : ContinuousOn prefD slitPlane :=
  ((continuousOn_const.div continuousOn_id fun _ hz => slitPlane_ne_zero hz).mul
    differentiableOn_rC.continuousOn).norm

theorem prefD_conj {z : ℂ} (hz : z ∈ slitPlane) : prefD (conj z) = prefD z := by
  simp only [prefD]
  rw [rC_conj hz, show ((√2 : ℝ) : ℂ) = conj ((√2 : ℝ) : ℂ) from (conj_ofReal _).symm,
    ← map_div₀, ← map_mul, Complex.norm_conj, conj_ofReal]

/-- **The closed upper sector.** -/
theorem etaJD_closed (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π) : ∃ K ν₀ : ℝ, 0 ≤ K ∧ 1 ≤ ν₀ ∧
    ∀ ν ≥ ν₀, ∀ z : ℂ, z ∈ slitPlane → 0 ≤ z.im → arg z ≤ π - δ →
      ‖etaJD ν n z‖ ≤ K * (prefD z * ν ^ (-(2 / 3 : ℝ))) * envP1 ν z / ν ^ (2 * n) := by
  obtain ⟨K, ν₀, hK, hν₀, hU⟩ := etaJD_upper n hδ
  refine ⟨K, ν₀, hK, hν₀, fun ν hν z hz him ha => ?_⟩
  have hνp : 0 < ν := by linarith [le_trans hν₀ hν]
  rcases him.lt_or_eq with him | him
  · exact hU ν hν z him ha
  have hx : 0 < z.re := by
    rcases mem_slitPlane_iff.1 hz with h | h
    · exact h
    · exact absurd him.symm h
  set x := z.re
  have hzx : z = (x : ℂ) := Complex.ext (by simp [x]) (by simp [him])
  set g : ℂ → ℝ := fun w => K * (prefD w * ν ^ (-(2 / 3 : ℝ))) * envP1 ν w / ν ^ (2 * n) -
    ‖etaJD ν n w‖
  have hg : ContinuousAt g z := by
    have h1 := continuousOn_prefD.continuousAt (isOpen_slitPlane.mem_nhds hz)
    have h2 := (continuousOn_envP1 ν).continuousAt (isOpen_slitPlane.mem_nhds hz)
    have h3 := (continuousOn_etaJD hνp n).continuousAt (isOpen_slitPlane.mem_nhds hz)
    exact (((continuousAt_const.mul (h1.mul continuousAt_const)).mul h2).div_const _).sub h3.norm
  set f : ℝ → ℂ := fun θ => (x : ℂ) * cexp ((θ : ℂ) * I)
  have hf : Tendsto f (𝓝[>] 0) (𝓝 z) := by
    have : Continuous f := by fun_prop
    have h0 : f 0 = z := by simp [f, hzx]
    rw [← h0]
    exact this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 ≤ g (f θ) := by
    have hpos : (0 : ℝ) < π - δ := by linarith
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
    simp only [g, prefD]; linarith
  have := ge_of_tendsto (hg.tendsto.comp hf) hev
  simp only [g] at this; linarith

/-- **DLMF 10.20.7 for complex `z`**, `|ph z| ≤ π − δ`:
`J_ν′(νz) = −(2/z)((1 − z²)/(4ζ))^{1/4}(Ai(ν^{2/3}ζ)ν^{−4/3}∑_{k<n}C_k(ζ)/ν^{2k} +
Ai′(ν^{2/3}ζ)ν^{−2/3}∑_{k<n}D_k(ζ)/ν^{2k}) + η` with
`|η| ≤ (C/ν^{2n})|(2/z)((1 − z²)/(4ζ))^{1/4}|ν^{−2/3}(1 + ν^{2/3}|ζ|)^{1/4}F(z)^ν` (the envelope form
2.8.22; the prefactor is `(√2/z)r(z)`, `r⁻¹` the branch of `q^{1/2}` positive on `(0, ∞)`;
`C_k`, `D_k` = `ucCh`, `ucDh`, the holomorphic continuations of 10.20.12–13). -/
theorem dlmf_10_20_7_complex (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδπ : δ < π) :
    ∃ C ν₀ : ℝ, 0 ≤ C ∧ 1 ≤ ν₀ ∧ ∀ ν ≥ ν₀, ∀ z : ℂ, z ≠ 0 → |arg z| ≤ π - δ →
      ‖deriv (besselJ ν) (ν * z) + ((√2 : ℝ) : ℂ) / z * rC z *
        (airyAi (cN ν * zetaCut z) * ((ν ^ (-(4 / 3 : ℝ)) : ℝ) : ℂ) * sumCc (cN ν) n z +
          airyAiD (cN ν * zetaCut z) * ((ν ^ (-(2 / 3 : ℝ)) : ℝ) : ℂ) * sumDc (cN ν) n z)‖ ≤
        C / ν ^ (2 * n) * (‖((√2 : ℝ) : ℂ) / z * rC z‖ * ν ^ (-(2 / 3 : ℝ)) *
          ((1 + ‖cN ν * zetaCut z‖) ^ (1 / 4 : ℝ) * kapF z ^ ν)) := by
  obtain ⟨K, ν₀, hK, hν₀, hR⟩ := etaJD_closed n hδ hδπ
  refine ⟨K, ν₀, hK, hν₀, fun ν hν z hz0 ha => ?_⟩
  have hνp : 0 < ν := by linarith [le_trans hν₀ hν]
  have hapi : arg z ≠ π := by intro h; rw [h, abs_of_pos Real.pi_pos] at ha; linarith
  have hz : z ∈ slitPlane := mem_slitPlane_iff_arg.2 ⟨hapi, hz0⟩
  change ‖etaJD ν n z‖ ≤ K / ν ^ (2 * n) * (prefD z * ν ^ (-(2 / 3 : ℝ)) * envP1 ν z)
  rw [show K / ν ^ (2 * n) * (prefD z * ν ^ (-(2 / 3 : ℝ)) * envP1 ν z) =
    K * (prefD z * ν ^ (-(2 / 3 : ℝ))) * envP1 ν z / ν ^ (2 * n) by ring]
  rcases le_or_gt 0 z.im with him | him
  · exact hR ν hν z hz him (le_of_abs_le ha)
  · have hcz : conj z ∈ slitPlane := by rw [mem_slitPlane_iff] at hz ⊢; simpa using hz
    have hcim : 0 ≤ (conj z).im := by simp; linarith
    have hcarg : arg (conj z) ≤ π - δ := by
      rw [Complex.arg_conj]; simp only [hapi, ↓reduceIte]; linarith [neg_abs_le (arg z)]
    have h := hR ν hν (conj z) hcz hcim hcarg
    rwa [etaJD_conj hνp n hz, Complex.norm_conj, prefD_conj hz, envP1_conj ν hz] at h

end Azurite.DLMF
