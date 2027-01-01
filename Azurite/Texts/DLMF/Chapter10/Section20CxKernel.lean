/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxPath
public import Azurite.Texts.DLMF.Chapter10.Section20CxAiry

@[expose] public section

/-!
# The Airy weights at `ν^{2/3}ζ(z)`

For `ν > 0`, `c = ν^{2/3}` and `z` in the closed upper half-plane of the cut plane with `|z| < 1`
when real: `e^{−ℜξ(cζ(z))} = F(z)^ν` (`exp_neg_re_airyZeta_scaled`), `F` the Kapteyn modulus, and
`ph(cζ) ≤ 0` (`arg_scaled_zeta_nonpos`), so the bounds of `Section20CxAiry` apply.
-/

open Filter Topology Set Complex
open scoped Real

namespace Azurite.DLMF

/-- `ζ^{3/2} = (3/2)φ` on `(0, 1)` (by continuity from the upper half-plane). -/
theorem zetaCut_cpow_three_halves_ofReal {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    zetaCut x ^ (3 / 2 : ℂ) = 3 / 2 * phiC x := by
  have hs : (x : ℂ) ∈ slitPlane := Or.inl (by simpa using hx0)
  have hζ : zetaCut x ∈ slitPlane := by
    rw [zetaCut_ofReal hx0]
    refine Or.inl ?_
    simp only [ofReal_re]
    have := strictAntiOn_unifZeta (show x ∈ Ioi (0 : ℝ) from hx0) (show (1 : ℝ) ∈ Ioi 0 from one_pos)
      hx1
    rwa [unifZeta_one] at this
  have hom : (x : ℂ) ∈ om0 := ⟨hs, Or.inl (by simp [sq]; nlinarith)⟩
  have h1 : ContinuousAt (fun z => zetaCut z ^ (3 / 2 : ℂ)) x :=
    (continuousAt_cpow_const (by simpa using hζ) |>.comp (continuousAt_zetaCut hs))
  have h2 : ContinuousAt (fun z => 3 / 2 * phiC z) x :=
    continuousAt_const.mul (differentiableOn_phiC.differentiableAt
      (isOpen_om0.mem_nhds hom)).continuousAt
  -- approach along `x + i t`, `t ↓ 0`
  have ht : Tendsto (fun t : ℝ => (x : ℂ) + t * I) (𝓝[>] 0) (𝓝 x) := by
    have : Tendsto (fun t : ℝ => (x : ℂ) + t * I) (𝓝 0) (𝓝 ((x : ℂ) + (0 : ℝ) * I)) :=
      (by fun_prop : Continuous fun t : ℝ => (x : ℂ) + t * I).continuousAt
    simpa using this.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (h1.tendsto.comp ht) ((h2.tendsto.comp ht).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t (htp : 0 < t)
  simp only [Function.comp_apply]
  exact (zetaCut_cpow_three_halves (by simpa using htp)).symm

/-- Points of the closed upper half-plane, real ones in `(0, 1)`. -/
def UpPt (z : ℂ) : Prop := 0 < z.im ∨ (z.im = 0 ∧ 0 < z.re ∧ z.re < 1)

theorem UpPt.mem_slitPlane {z : ℂ} (h : UpPt z) : z ∈ slitPlane := by
  rcases h with h | ⟨_, h, _⟩
  · exact Or.inr h.ne'
  · exact Or.inl h

theorem UpPt.ne_zero {z : ℂ} (h : UpPt z) : z ≠ 0 := slitPlane_ne_zero h.mem_slitPlane

theorem UpPt.cpow {z : ℂ} (h : UpPt z) : zetaCut z ^ (3 / 2 : ℂ) = 3 / 2 * phiC z := by
  rcases h with h | ⟨h0, h1, h2⟩
  · exact zetaCut_cpow_three_halves' h.ne'
  · have hz : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h0])
    rw [hz]; exact zetaCut_cpow_three_halves_ofReal h1 h2

theorem UpPt.zetaCut_ne_zero {z : ℂ} (h : UpPt z) : zetaCut z ≠ 0 := by
  intro h0
  have := zetaCut_eq_zero_iff.1 h0
  rcases h with h | ⟨_, _, h2⟩ <;> simp_all

/-- `ξ(cζ) = νφ`, `c = ν^{2/3}`. -/
theorem airyZeta_scaled {ν : ℝ} (hν : 0 < ν) {z : ℂ} (h : UpPt z) :
    airyZeta (((ν ^ (2 / 3 : ℝ) : ℝ) : ℂ) * zetaCut z) = ν * phiC z := by
  have hc : 0 < ν ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hν _
  have hζ := h.zetaCut_ne_zero
  have hcpow : (((ν ^ (2 / 3 : ℝ) : ℝ) : ℂ) * zetaCut z) ^ (3 / 2 : ℂ) =
      ν * zetaCut z ^ (3 / 2 : ℂ) := by
    rw [cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hc.ne') hζ), log_ofReal_mul hc hζ,
      add_mul, Complex.exp_add, ← cpow_def_of_ne_zero hζ]
    congr 1
    rw [show ((Real.log (ν ^ (2 / 3 : ℝ)) : ℂ) * (3 / 2)) =
      ((Real.log (ν ^ (2 / 3 : ℝ)) * (3 / 2) : ℝ) : ℂ) by push_cast; ring, ← ofReal_exp,
      Real.log_rpow hν, show 2 / 3 * Real.log ν * (3 / 2) = Real.log ν by ring, Real.exp_log hν]
  rw [airyZeta, hcpow, h.cpow]; ring

/-- **`e^{−ℜξ(ν^{2/3}ζ(z))} = F(z)^ν`.** -/
theorem exp_neg_re_airyZeta_scaled {ν : ℝ} (hν : 0 < ν) {z : ℂ} (h : UpPt z) :
    Real.exp (-(airyZeta (((ν ^ (2 / 3 : ℝ) : ℝ) : ℂ) * zetaCut z)).re) = kapF z ^ ν := by
  rw [airyZeta_scaled hν h, re_ofReal_mul, kapF_eq_exp h.ne_zero, ← Real.exp_mul]
  ring_nf

/-- `ph(ν^{2/3}ζ(z)) ≤ 0`. -/
theorem arg_scaled_zeta_nonpos {ν : ℝ} (hν : 0 < ν) {z : ℂ} (h : UpPt z) :
    arg (((ν ^ (2 / 3 : ℝ) : ℝ) : ℂ) * zetaCut z) ≤ 0 := by
  have hc : 0 < ν ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hν _
  rw [Complex.arg_ofReal_mul hc _]
  rcases h with h | ⟨h0, h1, h2⟩
  · exact (Complex.arg_neg_iff.2 (zetaCut_im_neg h)).le
  · have hz : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h0])
    rw [hz, zetaCut_ofReal h1]
    have := strictAntiOn_unifZeta (show z.re ∈ Ioi (0 : ℝ) from h1)
      (show (1 : ℝ) ∈ Ioi 0 from one_pos) h2
    rw [unifZeta_one] at this
    rw [Complex.arg_ofReal_of_nonneg this.le]

theorem UpPt.radArc {r₀ r₁ θ₀ : ℝ} (h0 : 0 < r₁) (h : r₁ ≤ r₀) (h1 : r₁ < 1) (hθ0 : 0 < θ₀)
    (hθπ : θ₀ < π) (t : ℝ) : UpPt (radArc r₀ r₁ θ₀ t) := by
  have hθ := hθ0.le
  rcases (radArc_im_nonneg h0 h hθ hθπ t).lt_or_eq with hi | hi
  · exact Or.inl hi
  · right
    refine ⟨hi.symm, ?_, ?_⟩
    · have hs := radArc_mem_slitPlane h0 h hθ hθπ t
      rw [mem_slitPlane_iff] at hs
      rcases hs with hs | hs
      · exact hs
      · exact absurd hi.symm hs
    · -- a real point of the path has `Θ = 0`, i.e. it lies at radius `r₁`
      obtain ⟨a, b⟩ := pathTheta_mem hθ t
      have hρ := (pathRho_mem h t).1
      have hΘ : pathTheta θ₀ t = 0 := by
        by_contra hne
        have hpos := lt_of_le_of_ne a (Ne.symm hne)
        have : 0 < (Azurite.DLMF.radArc r₀ r₁ θ₀ t).im := by
          rw [Azurite.DLMF.radArc, Complex.mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
            Complex.exp_ofReal_mul_I_im]
          exact mul_pos (by linarith) (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith))
        linarith
      have ht2 : 2 ≤ t := by
        by_contra hc; push Not at hc
        have := Real.smoothTransition.lt_one_of_lt_one (by linarith : t - 1 < 1)
        have : 0 < pathTheta θ₀ t := by unfold pathTheta; exact mul_pos hθ0 (by linarith)
        linarith
      rw [radArc_of_two_le ht2]; simpa using h1

/-! ### The Airy kernel along a path -/

/-- `ω = e^{2πi/3}`. -/
noncomputable def omegaA : ℂ := cexp (2 * π * I / 3)

/-- `|Ai(u)Ai(vω) − Ai(uω)Ai(v)| ≤ K₀(1 + M²)(1 + |u|)^{−1/4}(1 + |v|)^{−1/4} f_u/f_v` whenever
`ph u, ph v ≤ 0`, `f = e^{−ℜξ}` and `f_v ≤ M f_u`. -/
theorem airy_kernel_bound : ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ {u v : ℂ} {M : ℝ}, arg u ≤ 0 → arg v ≤ 0 →
    1 ≤ M → Real.exp (-(airyZeta v).re) ≤ M * Real.exp (-(airyZeta u).re) →
    ‖airyAi u * airyAi (v * omegaA) - airyAi (u * omegaA) * airyAi v‖ ≤
      K₀ * (1 + M ^ 2) * ((1 + ‖u‖) ^ (-(1 / 4 : ℝ)) * Real.exp (-(airyZeta u).re)) *
        ((1 + ‖v‖) ^ (-(1 / 4 : ℝ)) * Real.exp (airyZeta v).re) := by
  obtain ⟨C₁, hC₁, h₁⟩ := airyAi_weighted
  obtain ⟨C₂, hC₂, h₂⟩ := airy_partner_weighted
  refine ⟨C₁ * C₂, by positivity, fun {u v M} hu hv hM hf => ?_⟩
  set fu := Real.exp (-(airyZeta u).re)
  set fv := Real.exp (-(airyZeta v).re)
  have hfu : 0 < fu := Real.exp_pos _
  have hfv : 0 < fv := Real.exp_pos _
  have hinv_u : Real.exp (airyZeta u).re = fu⁻¹ := by rw [← Real.exp_neg, neg_neg]
  have hinv_v : Real.exp (airyZeta v).re = fv⁻¹ := by rw [← Real.exp_neg, neg_neg]
  set pu := (1 + ‖u‖) ^ (-(1 / 4 : ℝ))
  set pv := (1 + ‖v‖) ^ (-(1 / 4 : ℝ))
  have hpu : 0 ≤ pu := by positivity
  have hpv : 0 ≤ pv := by positivity
  have a1 := h₁ u
  have a2 := h₁ v
  have b1 := ((h₂ u).1 hu).1
  have b2 := ((h₂ v).1 hv).1
  rw [hinv_u] at b1
  rw [hinv_v] at b2
  -- the two products
  have t1 : ‖airyAi u * airyAi (v * omegaA)‖ ≤ C₁ * C₂ * (pu * fu) * (pv * fv⁻¹) := by
    rw [norm_mul]
    calc ‖airyAi u‖ * ‖airyAi (v * omegaA)‖ ≤ (C₁ * pu * fu) * (C₂ * pv * fv⁻¹) :=
          mul_le_mul a1 b2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have t2 : ‖airyAi (u * omegaA) * airyAi v‖ ≤ C₁ * C₂ * M ^ 2 * (pu * fu) * (pv * fv⁻¹) := by
    rw [norm_mul]
    have hq : fu⁻¹ * fv ≤ M ^ 2 * (fu * fv⁻¹) := by
      rw [inv_mul_le_iff₀ hfu]
      have : fv * fv ≤ (M * fu) * (M * fu) := mul_le_mul hf hf hfv.le (by positivity)
      calc fv = fv * fv * fv⁻¹ := by field_simp
        _ ≤ (M * fu) * (M * fu) * fv⁻¹ := by gcongr
        _ = fu * (M ^ 2 * (fu * fv⁻¹)) := by ring
    calc ‖airyAi (u * omegaA)‖ * ‖airyAi v‖ ≤ (C₂ * pu * fu⁻¹) * (C₁ * pv * fv) :=
          mul_le_mul b1 a2 (norm_nonneg _) (by positivity)
      _ = C₁ * C₂ * pu * pv * (fu⁻¹ * fv) := by ring
      _ ≤ C₁ * C₂ * pu * pv * (M ^ 2 * (fu * fv⁻¹)) := by gcongr
      _ = _ := by ring
  rw [hinv_v]
  calc _ ≤ ‖airyAi u * airyAi (v * omegaA)‖ + ‖airyAi (u * omegaA) * airyAi v‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add t1 t2
    _ = _ := by ring

end Azurite.DLMF
