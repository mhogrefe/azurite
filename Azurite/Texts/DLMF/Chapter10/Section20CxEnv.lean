/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxNext

@[expose] public section

/-!
# The envelope, the remainder, and reflection

* `kapF z = |z|e^{a}/(1 + 2a + |1 − z²|)^{1/2}` with `a = ℜ(1 − z²)^{1/2} = ((|v| + ℜv)/2)^{1/2}`
  (`kapF_eq_sqrt`), so `kapF` is continuous on `ℂ` (`continuous_kapF`) — also across `z > 1`.
* The envelope `envP ν z = (1 + |ν^{2/3}ζ|)^{−1/4}F(z)^ν` (`= (1 + |u|)^{−1/4}e^{−ℜξ(u)}`).
* The remainder `etaJ`, defined by `J_ν(νz) = √2 r(z)⁻¹ν^{−1/3}(W_n(z) + η(z))`.
* Holomorphic functions real on `(0, 1)` commute with conjugation (`conj_symm_of_real`), hence
  `etaJ(z̄) = conj η(z)` (`etaJ_conj`).
* `|W_n| ≤ K envP` on closed sectors (`apprW_sector_bound`).
-/

open Filter Topology Set Complex MvPolynomial
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### `kapF` is continuous -/

theorem re_cw_eq (z : ℂ) :
    (cw z).re = Real.sqrt ((‖1 - z ^ 2‖ + (1 - z ^ 2).re) / 2) := by
  have h := two_re_sq_of_sq_eq (cw_sq z)
  have h0 : 0 ≤ (cw z).re := zero_le_re_cpow_half _
  have e : (‖1 - z ^ 2‖ + (1 - z ^ 2).re) / 2 = (cw z).re ^ 2 := by linarith
  rw [e, Real.sqrt_sq h0]

theorem norm_one_add_cw (z : ℂ) :
    ‖1 + cw z‖ = Real.sqrt (1 + 2 * (cw z).re + ‖1 - z ^ 2‖) := by
  rw [← norm_cw_sq, ← Real.sqrt_sq (norm_nonneg (1 + cw z))]
  congr 1
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [add_re, one_re, add_im, one_im]; ring

/-- **`kapF` without branch cuts.** -/
theorem kapF_eq_sqrt (z : ℂ) : kapF z = ‖z‖ * Real.exp (Real.sqrt ((‖1 - z ^ 2‖ +
    (1 - z ^ 2).re) / 2)) / Real.sqrt (1 + 2 * Real.sqrt ((‖1 - z ^ 2‖ + (1 - z ^ 2).re) / 2) +
      ‖1 - z ^ 2‖) := by
  rw [kapF_eq, norm_one_add_cw, re_cw_eq]

theorem continuous_kapF : Continuous kapF := by
  rw [funext kapF_eq_sqrt]
  have ha : Continuous fun z : ℂ => Real.sqrt ((‖1 - z ^ 2‖ + (1 - z ^ 2).re) / 2) := by
    fun_prop
  refine Continuous.div (continuous_norm.mul (Real.continuous_exp.comp ha)) ?_ fun z => ?_
  · exact ((continuous_const.add (continuous_const.mul ha)).add (by fun_prop)).sqrt
  · refine (Real.sqrt_pos.2 ?_).ne'
    have := Real.sqrt_nonneg ((‖1 - z ^ 2‖ + (1 - z ^ 2).re) / 2)
    have := norm_nonneg (1 - z ^ 2)
    linarith

/-! ### Envelope and remainder -/

/-- The Airy envelope `(1 + |ν^{2/3}ζ|)^{−1/4}F(z)^ν`. -/
noncomputable def envP (ν : ℝ) (z : ℂ) : ℝ :=
  (1 + ‖cN ν * zetaCut z‖) ^ (-(1 / 4 : ℝ)) * kapF z ^ ν

theorem envP_nonneg (ν : ℝ) (z : ℂ) : 0 ≤ envP ν z := by
  unfold envP
  have := kapF_nonneg z
  positivity

theorem continuousOn_envP (ν : ℝ) : ContinuousOn (envP ν) slitPlane := by
  intro z hz
  have hk : 0 < kapF z := kapF_pos (by rintro rfl; exact slitPlane_ne_zero hz rfl)
  have h1 : ContinuousWithinAt (fun w => (1 + ‖cN ν * zetaCut w‖) ^ (-(1 / 4 : ℝ))) slitPlane z :=
    ((continuousWithinAt_const.add ((continuousWithinAt_const.mul
      (differentiableOn_zetaCut.continuousOn z hz)).norm)).rpow_const
      (Or.inl (by have := norm_nonneg (cN ν * zetaCut z); linarith : (0 : ℝ) < 1 + ‖cN ν * zetaCut z‖).ne'))
  exact h1.mul (continuous_kapF.continuousWithinAt.rpow_const (Or.inl hk.ne'))

/-- The remainder: `J_ν(νz) = √2 r(z)⁻¹ν^{−1/3}(W_n(z) + η(z))`. -/
noncomputable def etaJ (ν : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  rC z * besselJ ν (ν * z) / ((√2 * ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) - apprW ν n z

theorem rC_ne_zero {z : ℂ} (hz : z ∈ slitPlane) : rC z ≠ 0 := by
  intro h; have := rC_sq hz; rw [h] at this; simp at this

theorem besselJ_eq_etaJ {ν : ℝ} (hν : 0 < ν) (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    besselJ ν (ν * z) = ((√2 : ℝ) : ℂ) * (rC z)⁻¹ * ((ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) *
      (apprW ν n z + etaJ ν n z) := by
  have hr := rC_ne_zero hz
  have hc : ((√2 * ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (by positivity)
  have ha : ((ν ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  rw [etaJ, add_sub_cancel, ofReal_mul]
  field_simp

theorem continuousOn_apprW {ν : ℝ} (n : ℕ) : ContinuousOn (apprW ν n) slitPlane := by
  have hζ := differentiableOn_zetaCut.continuousOn
  have hu : ContinuousOn (fun z => cN ν * zetaCut z) slitPlane := continuousOn_const.mul hζ
  unfold apprW sumAc sumBc
  refine ((differentiable_airyAi.continuous.comp_continuousOn hu).mul ?_).add
    ((differentiable_airyAiD.continuous.comp_continuousOn hu).mul ?_)
  · exact continuousOn_finsetSum _ fun s _ =>
      (differentiableOn_ucAh s).continuousOn.div_const _
  · exact continuousOn_finsetSum _ fun s _ =>
      (differentiableOn_ucBh s).continuousOn.div_const _

theorem continuousOn_etaJ {ν : ℝ} (hν : 0 < ν) (n : ℕ) : ContinuousOn (etaJ ν n) slitPlane := by
  unfold etaJ
  refine ContinuousOn.sub (ContinuousOn.div_const ?_ _) (continuousOn_apprW n)
  exact differentiableOn_rC.continuousOn.mul (differentiableOn_besselJsc hν).continuousOn

/-! ### Reflection -/

/-- A holomorphic function on the cut plane that is real on `(0, 1)` commutes with `conj`. -/
theorem conj_symm_of_real {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f slitPlane)
    (hr : ∀ x : ℝ, 0 < x → x < 1 → conj (f x) = f x) {z : ℂ} (hz : z ∈ slitPlane) :
    f (conj z) = conj (f z) := by
  have hcs : ∀ w ∈ slitPlane, conj w ∈ slitPlane := fun w hw => by
    rw [mem_slitPlane_iff] at hw ⊢; simpa using hw
  have hg : DifferentiableOn ℂ (conj ∘ f ∘ conj) slitPlane := fun w hw => by
    have := ((hf.differentiableAt (isOpen_slitPlane.mem_nhds (hcs w hw))).conj_conj)
    rw [conj_conj] at this
    exact this.differentiableWithinAt
  have hfreq : ∃ᶠ v in 𝓝[≠] ((1 / 2 : ℝ) : ℂ), f v = (conj ∘ f ∘ conj) v :=
    frequently_real_near_half fun x hx hx1 => by
      simp only [Function.comp_apply, conj_ofReal, hr x hx hx1]
  have := (hf.analyticOnNhd isOpen_slitPlane).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd isOpen_slitPlane) isConnected_slitPlane.isPreconnected
    (slit_of_ucRhp half_mem_ucRhp) hfreq (hcs z hz)
  simp only [Function.comp_apply, conj_conj] at this
  rw [this]

theorem rC_conj {z : ℂ} (hz : z ∈ slitPlane) : rC (conj z) = conj (rC z) :=
  conj_symm_of_real differentiableOn_rC (fun x hx _ => by rw [rC_ofReal hx, conj_ofReal]) hz

theorem ucAh_conj (k : ℕ) {z : ℂ} (hz : z ∈ slitPlane) : ucAh k (conj z) = conj (ucAh k z) :=
  conj_symm_of_real (differentiableOn_ucAh k)
    (fun x hx _ => by rw [ucAh_ofReal k hx, conj_ofReal]) hz

theorem ucBh_conj (k : ℕ) {z : ℂ} (hz : z ∈ slitPlane) : ucBh k (conj z) = conj (ucBh k z) :=
  conj_symm_of_real (differentiableOn_ucBh k)
    (fun x hx _ => by rw [ucBh_ofReal k hx, conj_ofReal]) hz

theorem cN_conj (ν : ℝ) : conj (cN ν) = cN ν := by rw [cN, conj_ofReal]

theorem apprW_conj (ν : ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    apprW ν n (conj z) = conj (apprW ν n z) := by
  simp only [apprW, sumAc, sumBc, map_add, map_mul, map_sum, map_div₀, map_pow, zetaCut_conj hz,
    ucAh_conj _ hz, ucBh_conj _ hz, cN_conj, ← airyAi_conj, ← airyAiD_conj]

theorem etaJ_conj {ν : ℝ} (hν : 0 < ν) (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    etaJ ν n (conj z) = conj (etaJ ν n z) := by
  have hνz : ((ν : ℂ) * z).arg ≠ π :=
    (mem_slitPlane_iff_arg.1 (ofReal_mul_mem_slitPlane hν hz)).1
  have hJ : besselJ ν (ν * conj z) = conj (besselJ ν (ν * z)) := by
    have := besselJ_conj hνz (ν : ℂ)
    rw [conj_ofReal, map_mul, conj_ofReal] at this
    exact this
  simp only [etaJ, map_sub, map_div₀, map_mul, conj_ofReal, rC_conj hz, hJ, apprW_conj ν n hz]

theorem envP_conj (ν : ℝ) {z : ℂ} (hz : z ∈ slitPlane) : envP ν (conj z) = envP ν z := by
  simp only [envP, zetaCut_conj hz, kapF_conj]
  congr 3
  rw [← cN_conj ν, ← map_mul, Complex.norm_conj, cN_conj]

end Azurite.DLMF
