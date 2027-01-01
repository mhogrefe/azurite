/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter2.Section7NumSat
public import Azurite.Texts.DLMF.Chapter10.Section25Table
public import Azurite.Texts.DLMF.Chapter11.Section2

@[expose] public section

/-!
# DLMF §11.2 on the Riemann surface; §11.2(iii) numerically satisfactory solutions

`struveHL`, `struveLL`, `struveKL`, `struveML` are `𝐇_ν, 𝐋_ν, 𝐊_ν, 𝐌_ν` as functions of `w = ln z`, on the whole surface: 11.2.2 holds for
every `ph z` (`struveLL_eq_HL`), and the differential equations for `|ph z| < π` continue to the surface (`isInhomSolution_surface`).

**(iii)** The general solutions: 11.2.11, 11.2.12 on `0 < x < ∞` (`dlmf_11_2_11`); 11.2.13–11.2.17 on the surface, so in every closed sector
(`dlmf_11_2_13`, `dlmf_11_2_16`). That they are numerically satisfactory: a particular solution `w₀` with a pair `w₁, w₂` is tested by
`NumSatInhom` (§2.7(iv)): `w₀ + Aw₁ + Bw₂`, with the derivatives, suffers no severe cancellation for any `A`, `B`. Proven here for `z → 0`:
11.2.11, 11.2.13, 11.2.14 and 11.2.16 (`dlmf_11_2_iii_zero`), `ℜν ≥ 0`, because `𝐇_ν, 𝐋_ν` are smaller than every solution of the homogeneous
equation there. The claims for `z → ∞` (11.2.12, 11.2.15, 11.2.17) need the behavior of `𝐊_ν`, `𝐌_ν` at `∞` (§11.6): see `Section2Inf.lean`.
-/

open Complex Set Filter Topology
open scoped Real

namespace Azurite.DLMF

/-! ### The functions on the surface -/

/-- `𝐇_ν(e^w)`. -/
noncomputable def struveHL (ν w : ℂ) : ℂ := cexp ((ν + 1) * (w - Real.log 2)) * pseries (struveC ν) (1 / 4 * cexp w ^ 2)
/-- `𝐋_ν(e^w)`. -/
noncomputable def struveLL (ν w : ℂ) : ℂ := cexp ((ν + 1) * (w - Real.log 2)) * pseries (struveC ν) (-(1 / 4 * cexp w ^ 2))
/-- `𝐊_ν(e^w)`, 11.2.5. -/
noncomputable def struveKL (ν w : ℂ) : ℂ := struveHL ν w - besselYL ν w
/-- `𝐌_ν(e^w)`, 11.2.6. -/
noncomputable def struveML (ν w : ℂ) : ℂ := struveLL ν w - besselIL ν w

theorem half_cpow_eq_exp (μ : ℂ) {z : ℂ} (hz : z ≠ 0) : (1 / 2 * z) ^ μ = cexp (μ * (log z - Real.log 2)) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 (by norm_num)) hz),
    log_ofReal_mul (by norm_num) hz, Real.log_div (by norm_num) (by norm_num), Real.log_one]
  congr 1; push_cast; ring

theorem struveL_log (ν : ℂ) {z : ℂ} (hz : z ≠ 0) : struveHL ν (log z) = struveH ν z ∧ struveLL ν (log z) = struveL ν z ∧
    struveKL ν (log z) = struveK ν z ∧ struveML ν (log z) = struveM ν z := by
  have h1 : struveHL ν (log z) = struveH ν z := by rw [struveHL, Complex.exp_log hz, struveH_eq, half_cpow_eq_exp _ hz]; rfl
  have h2 : struveLL ν (log z) = struveL ν z := by rw [struveLL, Complex.exp_log hz, struveL_eq, half_cpow_eq_exp _ hz]
  exact ⟨h1, h2, by rw [struveKL, struveK, h1, besselYL_log ν hz], by rw [struveML, struveM, h2, besselIL_log ν hz]⟩

/-- **DLMF 11.2.2** for every `ph z`: `𝐋_ν(z) = −ie^{−πiν/2}𝐇_ν(iz)`. -/
theorem struveLL_eq_HL (ν w : ℂ) : struveLL ν w = -I * cexp (-(1 / 2 * π * I * ν)) * struveHL ν (w + π / 2 * I) := by
  have hE : cexp (w + π / 2 * I) = I * cexp w := exp_add_half_pi_I w
  rw [struveLL, struveHL, hE, show 1 / 4 * (I * cexp w) ^ 2 = -(1 / 4 * cexp w ^ 2) by rw [mul_pow, I_sq]; ring,
    show (ν + 1) * (w + π / 2 * I - Real.log 2) = (ν + 1) * (w - Real.log 2) + (1 / 2 * π * I * ν + π / 2 * I) by ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  have e : cexp (-(1 / 2 * π * I * ν)) * cexp (1 / 2 * π * I * ν) = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  generalize pseries (struveC ν) (-(1 / 4 * cexp w ^ 2)) = P
  generalize cexp ((ν + 1) * (w - Real.log 2)) = Q
  linear_combination (-(Q * P)) * e + (cexp (-(1 / 2 * π * I * ν)) * cexp (1 / 2 * π * I * ν) * Q * P) * I_sq

theorem differentiable_pseries_struveC_z (ν : ℂ) : Differentiable ℂ (pseries (struveC ν)) := fun u =>
  ((struveC_entire ν).hasDerivAt u).differentiableAt

theorem differentiable_struveL (ν : ℂ) : Differentiable ℂ (struveHL ν) ∧ Differentiable ℂ (struveLL ν) ∧ Differentiable ℂ (struveKL ν) ∧
    Differentiable ℂ (struveML ν) := by
  have hP := differentiable_pseries_struveC_z ν
  have h1 : Differentiable ℂ (struveHL ν) := (by fun_prop : Differentiable ℂ fun w : ℂ => cexp ((ν + 1) * (w - Real.log 2))).mul
    (hP.comp (by fun_prop : Differentiable ℂ fun w : ℂ => 1 / 4 * cexp w ^ 2))
  have h2 : Differentiable ℂ (struveLL ν) := (by fun_prop : Differentiable ℂ fun w : ℂ => cexp ((ν + 1) * (w - Real.log 2))).mul
    (hP.comp (by fun_prop : Differentiable ℂ fun w : ℂ => -(1 / 4 * cexp w ^ 2)))
  exact ⟨h1, h2, h1.sub (differentiable_besselYL ν), h2.sub (differentiable_besselIL ν)⟩

/-! ### The equations on the surface -/

theorem log_exp_of_strip {w : ℂ} (hw : |w.im| < π) : cexp w ∈ slitPlane ∧ log (cexp w) = w := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hw
  have h := log_exp h1 h2.le
  refine ⟨?_, h⟩
  rw [mem_slitPlane_iff_arg]; refine ⟨?_, Complex.exp_ne_zero w⟩
  rw [← log_im, h]; exact h2.ne

theorem strip_mem_nhds {w : ℂ} (hw : |w.im| < π) : {w : ℂ | |w.im| < π} ∈ 𝓝 w :=
  (isOpen_lt (by fun_prop) continuous_const).mem_nhds hw

/-- `dG/dw = z f′(z)` for the lift `G` of `f`, `|ph z| < π`. -/
theorem deriv_lift {f G : ℂ → ℂ} (hf : DifferentiableOn ℂ f slitPlane) (hfG : ∀ z ∈ slitPlane, G (log z) = f z) {w : ℂ} (hw : |w.im| < π) :
    deriv G w = cexp w * deriv f (cexp w) := by
  obtain ⟨hs, -⟩ := log_exp_of_strip hw
  have e : G =ᶠ[𝓝 w] fun w => f (cexp w) := by
    filter_upwards [strip_mem_nhds hw] with v hv
    obtain ⟨h1, h2⟩ := log_exp_of_strip hv
    rw [← hfG _ h1, h2]
  have h := (hf.differentiableAt (isOpen_slitPlane.mem_nhds hs)).hasDerivAt.comp w (Complex.hasDerivAt_exp w)
  rw [e.deriv_eq]; exact h.deriv.trans (mul_comm _ _)

/-- An equation `f″ + f′/z + gf = r` with `z²g = σz² − ν²` in `|ph z| < π` becomes `G″ + (σe^{2w} − ν²)G = e^{2w}r(e^w)` on the whole surface. -/
theorem isInhomSolution_surface {f G g r R : ℂ → ℂ} {σ ν : ℂ} (hf : IsInhomSolution slitPlane (fun z => 1 / z) g r f)
    (hg : ∀ z ∈ slitPlane, z ^ 2 * g z = σ * z ^ 2 - ν ^ 2) (hG : Differentiable ℂ G) (hfG : ∀ z ∈ slitPlane, G (log z) = f z)
    (hR : Differentiable ℂ R) (hrR : ∀ z ∈ slitPlane, R (log z) = z ^ 2 * r z) :
    IsInhomSolution univ (fun _ => 0) (fun w => σ * cexp w ^ 2 - ν ^ 2) R G := by
  refine ⟨hG.differentiableOn, fun w _ => ?_⟩
  have hF : Differentiable ℂ fun w => deriv (deriv G) w + 0 * deriv G w + (σ * cexp w ^ 2 - ν ^ 2) * G w - R w :=
    ((hG.deriv.deriv.add (hG.deriv.const_mul 0)).add ((by fun_prop : Differentiable ℂ fun w : ℂ => σ * cexp w ^ 2 - ν ^ 2).mul hG)).sub hR
  have hloc : (fun w => deriv (deriv G) w + 0 * deriv G w + (σ * cexp w ^ 2 - ν ^ 2) * G w - R w) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [strip_mem_nhds (w := 0) (by simpa using Real.pi_pos)] with v hv
    have hv' : |v.im| < π := hv
    obtain ⟨hs, hl⟩ := log_exp_of_strip hv'
    have e1 : deriv G =ᶠ[𝓝 v] fun w => cexp w * deriv f (cexp w) := by
      filter_upwards [strip_mem_nhds hv'] with u hu using deriv_lift hf.1 hfG hu
    have hd := ((hf.1.deriv isOpen_slitPlane).differentiableAt (isOpen_slitPlane.mem_nhds hs)).hasDerivAt
    have e2 : deriv (deriv G) v = cexp v * deriv f (cexp v) + cexp v * (deriv (deriv f) (cexp v) * cexp v) := by
      rw [e1.deriv_eq]; exact ((Complex.hasDerivAt_exp v).mul (hd.comp v (Complex.hasDerivAt_exp v))).deriv
    have h1 := hf.2 _ hs
    have h2 := hfG _ hs
    have h3 := hrR _ hs
    have h4 := hg _ hs
    rw [hl] at h2 h3
    have h5 : cexp v * (1 / cexp v) = 1 := mul_one_div_cancel (Complex.exp_ne_zero v)
    rw [e2, h2, h3]
    linear_combination cexp v ^ 2 * h1 - f (cexp v) * h4 - cexp v * deriv f (cexp v) * h5
  have := congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hF.analyticAt z) (fun z _ => analyticAt_const) hloc) w
  linear_combination this

theorem isInhomSolution_zero_iff {D : Set ℂ} {f g w : ℂ → ℂ} : IsInhomSolution D f g (fun _ => 0) w ↔ IsODESolution D f g w := Iff.rfl

/-- `σ = 1`: Bessel's equation, `σ = −1`: the modified equation, on the surface. -/
def IsSurfaceBessel (σ ν : ℂ) (F : ℂ → ℂ) : Prop := IsODESolution univ (fun _ => 0) (fun w => σ * cexp w ^ 2 - ν ^ 2) F

theorem struve_g_one (ν : ℂ) : ∀ z ∈ slitPlane, z ^ 2 * (1 - ν ^ 2 / z ^ 2) = 1 * z ^ 2 - ν ^ 2 := fun z hz => by
  have := slitPlane_ne_zero hz; field_simp

theorem struve_g_neg_one (ν : ℂ) : ∀ z ∈ slitPlane, z ^ 2 * -(1 + ν ^ 2 / z ^ 2) = -1 * z ^ 2 - ν ^ 2 := fun z hz => by
  have := slitPlane_ne_zero hz; field_simp; ring

theorem isSurfaceBessel_of {f G g : ℂ → ℂ} {σ ν : ℂ} (hf : IsODESolution slitPlane (fun z => 1 / z) g f)
    (hg : ∀ z ∈ slitPlane, z ^ 2 * g z = σ * z ^ 2 - ν ^ 2) (hG : Differentiable ℂ G) (hfG : ∀ z ≠ 0, G (log z) = f z) : IsSurfaceBessel σ ν G :=
  isInhomSolution_surface (r := fun _ => 0) (R := fun _ => 0) hf hg hG (fun z hz => hfG z (slitPlane_ne_zero hz)) (differentiable_const 0)
    fun z _ => by rw [mul_zero]

theorem differentiable_hankelL (ν : ℂ) : Differentiable ℂ (hankelH1L ν) ∧ Differentiable ℂ (hankelH2L ν) :=
  ⟨(differentiable_besselJL ν).add ((differentiable_besselYL ν).const_mul I), (differentiable_besselJL ν).sub ((differentiable_besselYL ν).const_mul I)⟩

/-- Bessel's equation and the modified equation on the surface. -/
theorem isSurfaceBessel_all (ν : ℂ) : (IsSurfaceBessel 1 ν (besselJL ν) ∧ IsSurfaceBessel 1 ν (besselYL ν) ∧ IsSurfaceBessel 1 ν (hankelH1L ν) ∧
    IsSurfaceBessel 1 ν (hankelH2L ν)) ∧ IsSurfaceBessel (-1) ν (besselIL ν) ∧ IsSurfaceBessel (-1) ν (besselKL ν) :=
  ⟨⟨isSurfaceBessel_of (isODESolution_besselJ ν) (struve_g_one ν) (differentiable_besselJL ν) fun _ hz => besselJL_log ν hz,
    isSurfaceBessel_of (isODESolution_besselY ν) (struve_g_one ν) (differentiable_besselYL ν) fun _ hz => besselYL_log ν hz,
    isSurfaceBessel_of (isODESolution_hankelH1 ν) (struve_g_one ν) (differentiable_hankelL ν).1 fun _ hz => hankelH1L_log ν hz,
    isSurfaceBessel_of (isODESolution_hankelH2 ν) (struve_g_one ν) (differentiable_hankelL ν).2 fun _ hz => hankelH2L_log ν hz⟩,
    isSurfaceBessel_of (isModBesselSol_besselI ν) (struve_g_neg_one ν) (differentiable_besselIL ν) fun _ hz => besselIL_log ν hz,
    isSurfaceBessel_of (isModBesselSol_besselK ν) (struve_g_neg_one ν) (differentiable_besselKL ν) fun _ hz => besselKL_log ν hz⟩

/-- The right-hand side on the surface, `z²(½z)^{ν−1}/(√πΓ(ν + ½))`. -/
noncomputable def struveRhsL (ν w : ℂ) : ℂ := 4 * cexp ((ν + 1) * (w - Real.log 2)) / (√π * Gamma (ν + 1 / 2))

/-- `F` solves 11.2.7 (`σ = 1`), 11.2.9 (`σ = −1`) on the surface: `F″ + (σe^{2w} − ν²)F = e^{2w}(½e^w)^{ν−1}/(√πΓ(ν + ½))`. -/
def IsSurfaceStruve (σ ν : ℂ) (F : ℂ → ℂ) : Prop := IsInhomSolution univ (fun _ => 0) (fun w => σ * cexp w ^ 2 - ν ^ 2) (struveRhsL ν) F

theorem struveRhsL_log (ν : ℂ) : ∀ z ∈ slitPlane, struveRhsL ν (log z) = z ^ 2 * struveRhs ν z := fun z hz => by
  have hz0 := slitPlane_ne_zero hz
  have e : (1 / 2 * z) ^ (ν + 1) = (1 / 2 * z) ^ (ν - 1) * (1 / 2 * z) ^ 2 := by
    rw [show ν + 1 = ν - 1 + 1 + 1 by ring, half_cpow_add_one hz0, half_cpow_add_one hz0]; ring
  rw [struveRhsL, struveRhs, ← half_cpow_eq_exp _ hz0, e]; ring

/-- **DLMF 11.2.7–11.2.10** on the surface. -/
theorem isSurfaceStruve_all (ν : ℂ) : (IsSurfaceStruve 1 ν (struveHL ν) ∧ IsSurfaceStruve 1 ν (struveKL ν)) ∧
    IsSurfaceStruve (-1) ν (struveLL ν) ∧ IsSurfaceStruve (-1) ν (struveML ν) := by
  have hR : Differentiable ℂ (struveRhsL ν) := by unfold struveRhsL; fun_prop
  obtain ⟨d1, d2, d3, d4⟩ := differentiable_struveL ν
  obtain ⟨h1, h2⟩ := dlmf_11_2_7 ν
  obtain ⟨h3, h4⟩ := dlmf_11_2_9 ν
  have hl {z : ℂ} (hz : z ∈ slitPlane) := struveL_log ν (slitPlane_ne_zero hz)
  exact ⟨⟨isInhomSolution_surface h1 (struve_g_one ν) d1 (fun z hz => (hl hz).1) hR (struveRhsL_log ν),
    isInhomSolution_surface h2 (struve_g_one ν) d3 (fun z hz => (hl hz).2.2.1) hR (struveRhsL_log ν)⟩,
    isInhomSolution_surface h3 (struve_g_neg_one ν) d2 (fun z hz => (hl hz).2.1) hR (struveRhsL_log ν),
    isInhomSolution_surface h4 (struve_g_neg_one ν) d4 (fun z hz => (hl hz).2.2.2) hR (struveRhsL_log ν)⟩

/-! ### Wronskians and fundamental pairs -/

/-- `𝒲` on the surface at `z = 1`. -/
theorem wronskian_lift {f₁ f₂ G₁ G₂ : ℂ → ℂ} (h₁ : DifferentiableOn ℂ f₁ slitPlane) (h₂ : DifferentiableOn ℂ f₂ slitPlane)
    (e₁ : ∀ z ≠ 0, G₁ (log z) = f₁ z) (e₂ : ∀ z ≠ 0, G₂ (log z) = f₂ z) : wronskian G₁ G₂ 0 = wronskian f₁ f₂ 1 := by
  have h0 : |(0 : ℂ).im| < π := by simpa using Real.pi_pos
  have a1 := e₁ 1 one_ne_zero
  have a2 := e₂ 1 one_ne_zero
  rw [log_one] at a1 a2
  rw [wronskian, wronskian, deriv_lift h₁ (fun z hz => e₁ z (slitPlane_ne_zero hz)) h0, deriv_lift h₂ (fun z hz => e₂ z (slitPlane_ne_zero hz)) h0,
    a1, a2, Complex.exp_zero, one_mul, one_mul]

/-- Two solutions on the surface have a constant Wronskian. -/
theorem wronskian_surface_const {σ ν : ℂ} {F G : ℂ → ℂ} (hF : IsSurfaceBessel σ ν F) (hG : IsSurfaceBessel σ ν G) (w : ℂ) :
    wronskian F G w = wronskian F G 0 := by
  have h (w : ℂ) : HasDerivAt (wronskian F G) 0 w :=
    (wronskian_hasDerivAt isOpen_univ hF hG (mem_univ w)).congr_deriv (by simp)
  exact is_const_of_deriv_eq_zero (fun w => (h w).differentiableAt) (fun w => (h w).deriv) w 0

/-- The Wronskians on the surface (10.5.2–10.5.5, 10.28.2). -/
theorem wronskian_surface (ν w : ℂ) : wronskian (besselJL ν) (besselYL ν) w = 2 / π ∧ wronskian (besselJL ν) (hankelH1L ν) w = 2 * I / π ∧
    wronskian (besselJL ν) (hankelH2L ν) w = -2 * I / π ∧ wronskian (hankelH1L ν) (hankelH2L ν) w = -4 * I / π ∧
    wronskian (besselKL ν) (besselIL ν) w = 1 := by
  obtain ⟨⟨hJ, hY, h1, h2⟩, hI, hK⟩ := isSurfaceBessel_all ν
  have m1 : (1 : ℂ) ∈ slitPlane := one_mem_slitPlane
  have dJ := (isODESolution_besselJ ν).1
  have dY := (isODESolution_besselY ν).1
  have d1 := (isODESolution_hankelH1 ν).1
  have d2 := (isODESolution_hankelH2 ν).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [wronskian_surface_const hJ hY, wronskian_lift dJ dY (fun _ hz => besselJL_log ν hz) (fun _ hz => besselYL_log ν hz), (dlmf_10_5_2 ν m1).2, mul_one]
  · rw [wronskian_surface_const hJ h1, wronskian_lift dJ d1 (fun _ hz => besselJL_log ν hz) (fun _ hz => hankelH1L_log ν hz), (dlmf_10_5_3 ν m1).2, mul_one]
  · rw [wronskian_surface_const hJ h2, wronskian_lift dJ d2 (fun _ hz => besselJL_log ν hz) (fun _ hz => hankelH2L_log ν hz), (dlmf_10_5_4 ν m1).2, mul_one]
  · rw [wronskian_surface_const h1 h2, wronskian_lift d1 d2 (fun _ hz => hankelH1L_log ν hz) (fun _ hz => hankelH2L_log ν hz), (dlmf_10_5_5 ν m1).2, mul_one]
  · rw [wronskian_surface_const hK hI, wronskian_lift (isModBesselSol_besselK ν).1 (isModBesselSol_besselI ν).1 (fun _ hz => besselKL_log ν hz)
      (fun _ hz => besselIL_log ν hz), (dlmf_10_28_2 ν m1).2, div_one]

/-- The general solution on the surface, from a particular solution and a pair with `𝒲 ≠ 0`. -/
theorem surface_general {σ ν : ℂ} {F₀ F G : ℂ → ℂ} (h₀ : IsSurfaceStruve σ ν F₀) (hF : IsSurfaceBessel σ ν F) (hG : IsSurfaceBessel σ ν G)
    (hW : wronskian F G 0 ≠ 0) (W : ℂ → ℂ) : IsSurfaceStruve σ ν W ↔ ∃ A B : ℂ, W = fun w => F₀ w + A * F w + B * G w := by
  have hfp : IsFundamentalPair univ (fun _ => 0) (fun w => σ * cexp w ^ 2 - ν ^ 2) F G :=
    isFundamentalPair_of_wronskian_ne_zero isSCDomain_univ (by fun_prop) (by fun_prop) (mem_univ 0) hF hG hW
  constructor
  · intro h
    obtain ⟨A, B, hAB⟩ := dlmf_1_13_9 isOpen_univ hfp h₀ h
    exact ⟨A, B, funext fun w => hAB w (mem_univ w)⟩
  · rintro ⟨A, B, rfl⟩
    exact dlmf_1_13_9_converse isOpen_univ hF hG h₀ A B

theorem two_div_pi_ne : (2 / π : ℂ) ≠ 0 ∧ (2 * I / π : ℂ) ≠ 0 ∧ (-2 * I / π : ℂ) ≠ 0 ∧ (-4 * I / π : ℂ) ≠ 0 := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hπ]

/-- **DLMF 11.2.13–11.2.15** (with 11.2.11, 11.2.12 for complex `z`): the general solution of 11.2.7, on the whole surface, any `ν`. -/
theorem dlmf_11_2_13 (ν : ℂ) (W : ℂ → ℂ) :
    (IsSurfaceStruve 1 ν W ↔ ∃ A B : ℂ, W = fun w => struveHL ν w + A * besselJL ν w + B * besselYL ν w) ∧
    (IsSurfaceStruve 1 ν W ↔ ∃ A B : ℂ, W = fun w => struveKL ν w + A * besselJL ν w + B * besselYL ν w) ∧
    (IsSurfaceStruve 1 ν W ↔ ∃ A B : ℂ, W = fun w => struveHL ν w + A * besselJL ν w + B * hankelH1L ν w) ∧
    (IsSurfaceStruve 1 ν W ↔ ∃ A B : ℂ, W = fun w => struveHL ν w + A * besselJL ν w + B * hankelH2L ν w) ∧
    (IsSurfaceStruve 1 ν W ↔ ∃ A B : ℂ, W = fun w => struveKL ν w + A * hankelH1L ν w + B * hankelH2L ν w) := by
  obtain ⟨⟨hJ, hY, h1, h2⟩, -, -⟩ := isSurfaceBessel_all ν
  obtain ⟨⟨hH, hK⟩, -⟩ := isSurfaceStruve_all ν
  obtain ⟨w1, w2, w3, w4, -⟩ := wronskian_surface ν 0
  obtain ⟨n1, n2, n3, n4⟩ := two_div_pi_ne
  exact ⟨surface_general hH hJ hY (by rw [w1]; exact n1) W, surface_general hK hJ hY (by rw [w1]; exact n1) W,
    surface_general hH hJ h1 (by rw [w2]; exact n2) W, surface_general hH hJ h2 (by rw [w3]; exact n3) W,
    surface_general hK h1 h2 (by rw [w4]; exact n4) W⟩

/-- **DLMF 11.2.16, 11.2.17**: the general solution of 11.2.9, on the whole surface, any `ν`. -/
theorem dlmf_11_2_16 (ν : ℂ) (W : ℂ → ℂ) :
    (IsSurfaceStruve (-1) ν W ↔ ∃ A B : ℂ, W = fun w => struveLL ν w + A * besselKL ν w + B * besselIL ν w) ∧
    (IsSurfaceStruve (-1) ν W ↔ ∃ A B : ℂ, W = fun w => struveML ν w + A * besselKL ν w + B * besselIL ν w) := by
  obtain ⟨-, hI, hK⟩ := isSurfaceBessel_all ν
  obtain ⟨-, hL, hM⟩ := isSurfaceStruve_all ν
  have w5 : wronskian (besselKL ν) (besselIL ν) 0 ≠ 0 := by rw [(wronskian_surface ν 0).2.2.2.2]; exact one_ne_zero
  exact ⟨surface_general hL hK hI w5 W, surface_general hM hK hI w5 W⟩

/-! ### The positive axis -/

/-- `W` solves 11.2.7 on `0 < x < ∞`, with `W′ = W₁`. -/
def IsRealStruve (ν : ℂ) (W W₁ : ℝ → ℂ) : Prop := ∀ x : ℝ, 0 < x →
  HasDerivAt W (W₁ x) x ∧ HasDerivAt W₁ (struveRhs ν x - (1 / x * W₁ x + (1 - ν ^ 2 / x ^ 2) * W x)) x

/-- **DLMF 11.2.11, 11.2.12**: the general solution of 11.2.7 on `0 < x < ∞`, any `ν`. -/
theorem dlmf_11_2_11 (ν : ℂ) {W W₁ : ℝ → ℂ} (h : IsRealStruve ν W W₁) :
    (∃ A B : ℂ, ∀ x : ℝ, 0 < x → W x = struveH ν x + A * besselJ ν x + B * besselY ν x) ∧
    ∃ A B : ℂ, ∀ x : ℝ, 0 < x → W x = struveK ν x + A * besselJ ν x + B * besselY ν x := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have key : ∃ A B : ℂ, ∀ x : ℝ, 0 < x → W x = struveH ν x + A * besselJ ν x + B * besselY ν x := by
    -- the difference from `𝐇_ν` and its products with `J, Y`
    set J' := deriv (besselJ ν)
    set Y' := deriv (besselY ν)
    set H' := deriv (struveH ν)
    have hs {x : ℝ} (hx : 0 < x) : (x : ℂ) ∈ slitPlane := ofReal_mem_slitPlane hx
    set P : ℝ → ℂ := fun x => x * ((W x - struveH ν x) * Y' x - (W₁ x - H' x) * besselY ν x) with hP
    set Q : ℝ → ℂ := fun x => x * (besselJ ν x * (W₁ x - H' x) - J' x * (W x - struveH ν x)) with hQ
    have hd (x : ℝ) (hx : 0 < x) : HasDerivAt P 0 x ∧ HasDerivAt Q 0 x := by
      obtain ⟨a1, a2⟩ := h x hx
      obtain ⟨b1, b2⟩ := (dlmf_11_2_7 ν).1.hasDerivAt isOpen_slitPlane (hs hx)
      obtain ⟨c1, c2⟩ := (isODESolution_besselJ ν).hasDerivAt isOpen_slitPlane (hs hx)
      obtain ⟨d1, d2⟩ := (isODESolution_besselY ν).hasDerivAt isOpen_slitPlane (hs hx)
      have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
      have hid : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
      constructor
      · refine (hid.mul (((a1.sub b1.comp_ofReal).mul d2.comp_ofReal).sub ((a2.sub b2.comp_ofReal).mul d1.comp_ofReal))).congr_deriv ?_
        simp only [Pi.sub_apply, Pi.mul_apply]; field_simp; ring
      · refine (hid.mul ((c1.comp_ofReal.mul (a2.sub b2.comp_ofReal)).sub (c2.comp_ofReal.mul (a1.sub b1.comp_ofReal)))).congr_deriv ?_
        simp only [Pi.sub_apply, Pi.mul_apply]; field_simp; ring
    have hconst {R : ℝ → ℂ} (hR : ∀ x : ℝ, 0 < x → HasDerivAt R 0 x) (x : ℝ) (hx : 0 < x) : R x = R 1 :=
      isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi (fun v hv => (hR v hv).differentiableAt.differentiableWithinAt)
        (fun v hv => (hR v hv).deriv) (mem_Ioi.2 hx) (mem_Ioi.2 one_pos)
    refine ⟨π / 2 * P 1, π / 2 * Q 1, fun x hx => ?_⟩
    rw [← hconst (fun x hx => (hd x hx).1) x hx, ← hconst (fun x hx => (hd x hx).2) x hx]
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
    have hW := (dlmf_10_5_2 ν (hs hx)).2
    rw [wronskian, eq_div_iff (mul_ne_zero hπ hx0)] at hW
    simp only [hP, hQ, J', Y']
    linear_combination (-(1 / 2) * (W x - struveH ν x)) * hW
  refine ⟨key, ?_⟩
  obtain ⟨A, B, hAB⟩ := key
  exact ⟨A, B + 1, fun x hx => by rw [hAB x hx, struveK]; ring⟩

/-! ### (iii) Numerically satisfactory solutions near `0` -/

/-- No severe cancellation in `p + Au + Bv` along `l`, for each `A`, `B`. -/
def NumSatInhom {α : Type*} (l : Filter α) (p u v : α → ℂ × ℂ) : Prop :=
  ∀ A B : ℂ, ∃ c > 0, ∀ᶠ x in l, c * (‖p x‖ + ‖A • u x‖ + ‖B • v x‖) ≤ ‖p x + A • u x + B • v x‖

/-- A satisfactory pair stays so with a particular solution that is smaller than both. -/
theorem NumSat.inhom {α : Type*} {l : Filter α} {p u v : α → ℂ × ℂ} (h : NumSat l u v)
    (hu : ∀ ε > 0, ∀ᶠ x in l, ‖p x‖ ≤ ε * ‖u x‖) (hv : ∀ ε > 0, ∀ᶠ x in l, ‖p x‖ ≤ ε * ‖v x‖) : NumSatInhom l p u v := by
  intro A B
  by_cases hAB : A = 0 ∧ B = 0
  · exact ⟨1, one_pos, Eventually.of_forall fun x => by simp [hAB.1, hAB.2]⟩
  have hAB' : A ≠ 0 ∨ B ≠ 0 := by rwa [not_and_or] at hAB
  obtain ⟨c, hc, he⟩ := h A B hAB'
  set c₁ := min c 1
  have hc₁ : 0 < c₁ := lt_min hc one_pos
  have hc₁' : c₁ ≤ 1 := min_le_right _ _
  -- `‖p‖ ≤ (c₁/4)(‖Au‖ + ‖Bv‖)`
  have hsmall : ∀ᶠ x in l, ‖p x‖ ≤ c₁ / 4 * (‖A • u x‖ + ‖B • v x‖) := by
    rcases hAB' with hA | hB
    · have hA0 : 0 < ‖A‖ := norm_pos_iff.2 hA
      filter_upwards [hu (c₁ / 4 * ‖A‖) (by positivity)] with x hx
      rw [norm_smul A]
      have : 0 ≤ c₁ / 4 * ‖B • v x‖ := by positivity
      linarith
    · have hB0 : 0 < ‖B‖ := norm_pos_iff.2 hB
      filter_upwards [hv (c₁ / 4 * ‖B‖) (by positivity)] with x hx
      rw [norm_smul B]
      have : 0 ≤ c₁ / 4 * ‖A • u x‖ := by positivity
      linarith
  refine ⟨c₁ / 4, by positivity, ?_⟩
  filter_upwards [he, hsmall] with x h1 h2
  set T := ‖A • u x‖ + ‖B • v x‖
  have hT : 0 ≤ T := by positivity
  have h3 : c₁ * T ≤ c * T := mul_le_mul_of_nonneg_right (min_le_left _ _) hT
  have h0 : 0 ≤ c₁ * T := by positivity
  have h4 : c₁ * T ≤ T := mul_le_of_le_one_left hT (min_le_right _ _)
  have h5 : ‖A • u x + B • v x‖ - ‖p x‖ ≤ ‖p x + A • u x + B • v x‖ := by
    have := norm_sub_norm_le (A • u x + B • v x) (-p x)
    rwa [norm_neg, sub_neg_eq_add, add_comm (A • u x + B • v x), ← add_assoc] at this
  have h6 : c₁ / 4 * ‖p x‖ ≤ ‖p x‖ := mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  calc c₁ / 4 * (‖p x‖ + ‖A • u x‖ + ‖B • v x‖) = c₁ / 4 * ‖p x‖ + c₁ / 4 * T := by simp only [T]; ring
    _ ≤ _ := by linarith

/-- `(F, zF′)` for `F = (½z)^μE(z)`, `E` entire. -/
theorem jetZ_power {E : ℂ → ℂ} (hE : Differentiable ℂ E) (μ w : ℂ) : jetZ (fun w => cexp (μ * (w - Real.log 2)) * E (cexp w)) w =
    cexp (μ * (w - Real.log 2)) • ((E (cexp w), μ * E (cexp w) + cexp w * deriv E (cexp w)) : ℂ × ℂ) := by
  have k1 : HasDerivAt (fun w : ℂ => cexp (μ * (w - Real.log 2))) (cexp (μ * (w - Real.log 2)) * μ) w :=
    (((hasDerivAt_id w).sub_const ((Real.log 2 : ℝ) : ℂ)).const_mul μ).cexp.congr_deriv (by simp only [id, mul_one])
  have k3 := k1.mul ((hE (cexp w)).hasDerivAt.comp w (Complex.hasDerivAt_exp w))
  ext
  · rfl
  · refine (show deriv (fun w => cexp (μ * (w - Real.log 2)) * E (cexp w)) w = _ from k3.deriv).trans ?_
    simp only [Prod.smul_snd, smul_eq_mul, Function.comp_apply]; ring

theorem tendsto_exp_sectorZero (a b : ℝ) : Tendsto (fun w : ℂ => cexp w) (sectorZero a b) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact (Real.tendsto_exp_atBot.comp (tendsto_comap.mono_left inf_le_left)).congr fun w => (Complex.norm_exp w).symm

/-- `(½z)^{ν+1}E₁(z)` is smaller than `(½z)^νE₀(z)` near `0`, with derivatives, `E₀(0) ≠ 0`. -/
theorem jetZ_power_small {E₀ E₁ : ℂ → ℂ} (h₀ : Differentiable ℂ E₀) (h₁ : Differentiable ℂ E₁) (hE : E₀ 0 ≠ 0) (ν : ℂ) (a b : ℝ) :
    ∀ ε > 0, ∀ᶠ w in sectorZero a b, ‖jetZ (fun w => cexp ((ν + 1) * (w - Real.log 2)) * E₁ (cexp w)) w‖ ≤
      ε * ‖jetZ (fun w => cexp (ν * (w - Real.log 2)) * E₀ (cexp w)) w‖ := by
  intro ε hε
  have hz := tendsto_exp_sectorZero a b
  have hlim {E : ℂ → ℂ} (h : Differentiable ℂ E) (μ : ℂ) : Tendsto (fun w => ((E (cexp w), μ * E (cexp w) + cexp w * deriv E (cexp w)) : ℂ × ℂ))
      (sectorZero a b) (𝓝 (E 0, μ * E 0 + 0 * deriv E 0)) :=
    ((h.continuous.tendsto 0).comp hz).prodMk_nhds ((((h.continuous.tendsto 0).comp hz).const_mul μ).add
      (hz.mul ((h.deriv.continuous.tendsto 0).comp hz)))
  have l0 := (hlim h₀ ν).norm
  have l1 := ((hz.norm).mul (hlim h₁ (ν + 1)).norm).mul_const (1 / 2 : ℝ)
  rw [norm_zero, zero_mul, zero_mul] at l1
  have hm : 0 < ‖E₀ 0‖ := norm_pos_iff.2 hE
  have hm' : ‖E₀ 0‖ / 2 < ‖((E₀ 0, ν * E₀ 0 + 0 * deriv E₀ 0) : ℂ × ℂ)‖ := lt_of_lt_of_le (by linarith) (norm_fst_le _)
  filter_upwards [l0.eventually_const_lt hm', l1.eventually_lt_const (show 0 < ε * (‖E₀ 0‖ / 2) by positivity)] with w a1 a2
  rw [jetZ_power h₁, jetZ_power h₀, norm_smul, norm_smul]
  have e : ‖cexp ((ν + 1) * (w - Real.log 2))‖ = ‖cexp (ν * (w - Real.log 2))‖ * (‖cexp w‖ * (1 / 2)) := by
    have h2 : cexp ((Real.log 2 : ℝ) : ℂ) = 2 := by rw [← ofReal_exp, Real.exp_log two_pos]; norm_num
    rw [add_mul, one_mul, Complex.exp_add, norm_mul, Complex.exp_sub, norm_div, h2, Complex.norm_two]; ring
  rw [e]
  set N := ‖cexp (ν * (w - Real.log 2))‖
  have hN : 0 ≤ N := norm_nonneg _
  calc _ = N * (‖cexp w‖ * ‖((E₁ (cexp w), (ν + 1) * E₁ (cexp w) + cexp w * deriv E₁ (cexp w)) : ℂ × ℂ)‖ * (1 / 2)) := by ring
    _ ≤ N * (ε * (‖E₀ 0‖ / 2)) := by gcongr
    _ ≤ N * (ε * ‖((E₀ (cexp w), ν * E₀ (cexp w) + cexp w * deriv E₀ (cexp w)) : ℂ × ℂ)‖) := by gcongr
    _ = _ := by ring

/-- A pair `J, V` with constant Wronskian near `0`, `ℜν ≥ 0`, together with a particular solution smaller than `J`. -/
theorem numSatInhom_zero {p J V : ℂ → ℂ} {d : ℂ} (hd : d ≠ 0) (hW : ∀ w, wronskian J V w = d) {a b C : ℝ}
    (hJ : ∀ᶠ w in sectorZero a b, ‖jetZ J w‖ ≤ C) (hp : ∀ ε > 0, ∀ᶠ w in sectorZero a b, ‖jetZ p w‖ ≤ ε * ‖jetZ J w‖) :
    NumSatInhom (sectorZero a b) (jetZ p) (jetZ J) (jetZ V) := by
  obtain ⟨h1, C', hC', h2⟩ := numSat_of_det (l := sectorZero a b) (u := jetZ J) (v := jetZ V) hd hJ (Eventually.of_forall fun w => by
    have := hW w; rw [wronskian] at this; simp only [jetZ]; linear_combination this)
  refine h1.inhom hp fun ε hε => ?_
  filter_upwards [hp (ε / (C' + 1)) (by positivity), h2] with w a1 a2
  calc _ ≤ ε / (C' + 1) * (C' * ‖jetZ V w‖) := a1.trans (by gcongr)
    _ = ε * ‖jetZ V w‖ * (C' / (C' + 1)) := by ring
    _ ≤ ε * ‖jetZ V w‖ * 1 := by gcongr; rw [div_le_one (by positivity)]; linarith
    _ = _ := mul_one _

/-- **DLMF §11.2(iii)** near `0`, `ℜν ≥ 0`: the general solutions 11.2.11, 11.2.13, 11.2.14, 11.2.16 are numerically satisfactory as `z → 0`, in
every sector `a ≤ ph z ≤ b` (DLMF: `ph z = 0`; `[0, π]`; `[−π, 0]`; `[−½π, ½π]`). -/
theorem dlmf_11_2_iii_zero {ν : ℂ} (hν : 0 ≤ ν.re) (a b : ℝ) :
    NumSatInhom (sectorZero a b) (jetZ (struveHL ν)) (jetZ (besselJL ν)) (jetZ (besselYL ν)) ∧
    NumSatInhom (sectorZero a b) (jetZ (struveHL ν)) (jetZ (besselJL ν)) (jetZ (hankelH1L ν)) ∧
    NumSatInhom (sectorZero a b) (jetZ (struveHL ν)) (jetZ (besselJL ν)) (jetZ (hankelH2L ν)) ∧
    NumSatInhom (sectorZero a b) (jetZ (struveLL ν)) (jetZ (besselKL ν)) (jetZ (besselIL ν)) := by
  have hE0 : besselE ν 0 ≠ 0 := by
    rw [besselE_zero]; exact inv_ne_zero (Gamma_ne_zero_of_re_pos (by simp; linarith))
  have hPs := differentiable_pseries_struveC_z ν
  have sJ := jetZ_power_small (differentiable_besselE_z ν) (hPs.comp (by fun_prop : Differentiable ℂ fun z : ℂ => 1 / 4 * z ^ 2)) hE0 ν a b
  have hEI : Differentiable ℂ fun z : ℂ => besselE ν (I * z) := (differentiable_besselE_z ν).comp (by fun_prop : Differentiable ℂ fun z : ℂ => I * z)
  have sI := jetZ_power_small hEI (hPs.comp (by fun_prop : Differentiable ℂ fun z : ℂ => -(1 / 4 * z ^ 2))) (by simpa using hE0) ν a b
  -- `J_ν` is bounded: `J_ν(z) = e^{νπi/2}I_ν(ze^{−πi/2})`
  have bJ : ∃ C : ℝ, ∀ᶠ w in sectorZero a b, ‖jetZ (besselJL ν) w‖ ≤ C := by
    obtain ⟨C, hC⟩ := exists_jetZ_besselIL_le hν (a + -(π / 2)) (b + -(π / 2))
    refine ⟨‖cexp (ν * π * I / 2)‖ * C, ?_⟩
    filter_upwards [(tendsto_shift_logSector atBot a b (-(π / 2))).eventually hC] with w hw
    have e : besselJL ν = fun w => cexp (ν * π * I / 2) * besselIL ν (w + ((-(π / 2) : ℝ) : ℂ) * I) :=
      funext fun w => (besselJL_hankelL_eq_IK ν w).1
    rw [e, jetZ_const_mul (f := fun w => besselIL ν (w + ((-(π / 2) : ℝ) : ℂ) * I)) ((differentiable_besselIL ν).comp (by fun_prop)), jetZ_shift, norm_smul]
    gcongr
  obtain ⟨C, hC⟩ := bJ
  obtain ⟨C', hC'⟩ := exists_jetZ_besselIL_le hν a b
  obtain ⟨n1, n2, n3, -⟩ := two_div_pi_ne
  have hW := wronskian_surface ν
  refine ⟨numSatInhom_zero n1 (fun w => (hW w).1) hC sJ, numSatInhom_zero n2 (fun w => (hW w).2.1) hC sJ,
    numSatInhom_zero n3 (fun w => (hW w).2.2.1) hC sJ, ?_⟩
  have h := numSatInhom_zero (V := besselKL ν) (d := -1) (by simp) (fun w => by
    have := besselIL_KL_wronskian ν w; rw [wronskian]; linear_combination this) hC' sI
  intro A B
  obtain ⟨c, hc, he⟩ := h B A
  exact ⟨c, hc, he.mono fun w hw => by
    rwa [add_right_comm (‖_‖) (‖_‖), add_right_comm (jetZ _ w) (_ • _)]⟩

end Azurite.DLMF
