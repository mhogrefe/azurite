/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section11RayContour
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section

/-!
# §8.11: the phase `p_λ(t) = λt − ln(1 + t)` along rays

`Γ(a, λa) = z^a e^{−z} ∫₀^∞ e^{−a p_λ(t)} dt/(1 + t)` (`z = λa`), and
`Γ(z + 1, z) = z^{z+1} e^{−z} ∫₀^∞ e^{−z p₁(t)} dt`.

Along `t = r e^{iω}`:
`d/dr ℜ(e^{iθ} p_λ(r e^{iω})) = λ cos(θ + ω) − (cos(θ + ω) + r cos θ)/(1 + 2r cos ω + r²)`
(`hasDerivAt_rayPhase_re`). For `λ = 1` this is
`r (cos(θ + 2ω) + r cos(θ + ω))/(1 + 2r cos ω + r²)` (saddle point at `t = 0`, `μ = 2`).

Near `t = 0`: `p₁(t) = t² P₁(t)`, `P₁(0) = ½` (`saddleP`), and `p_λ(t) = t P_λ(t)`,
`P_λ(0) = λ − 1` (`endP`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat Interval

namespace Azurite.DLMF

/-- `p_λ(t) = λt − ln(1 + t)`. -/
noncomputable def rayPhase (l : ℝ) (t : ℂ) : ℂ := l * t - Complex.log (1 + t)

theorem rayPhase_zero (l : ℝ) : rayPhase l 0 = 0 := by simp [rayPhase]

theorem hasDerivAt_rayPhase (l : ℝ) {t : ℂ} (ht : t ∈ raySlit) :
    HasDerivAt (rayPhase l) (l - (1 + t)⁻¹) t := by
  have h := ((hasDerivAt_id t).const_mul (l : ℂ)).sub (((hasDerivAt_id t).const_add 1).clog ht)
  refine h.congr_deriv ?_
  simp [div_eq_mul_inv]

theorem differentiableOn_rayPhase (l : ℝ) : DifferentiableOn ℂ (rayPhase l) raySlit :=
  fun _ ht => (hasDerivAt_rayPhase l ht).differentiableAt.differentiableWithinAt

/-- The derivative of the real part of the rotated phase along a ray. -/
theorem hasDerivAt_rayPhase_re (l θ : ℝ) {ω : ℝ} (hω : |ω| < π) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (fun r : ℝ => (cexp (θ * I) * rayPhase l (r * cexp (ω * I))).re)
      (l * Real.cos (θ + ω) -
        (Real.cos (θ + ω) + r * Real.cos θ) / (1 + 2 * r * Real.cos ω + r ^ 2)) r := by
  have hmem : (r : ℂ) * cexp (ω * I) ∈ raySlit := one_add_polar_mem_slitPlane hω hr
  have h1 := ((hasDerivAt_rayPhase l hmem).comp r (hasDerivAt_ofReal_mul_const (cexp (ω * I)) r)
    ).const_mul (cexp (θ * I))
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r h1
  refine HasDerivAt.congr_deriv (f' := (cexp (θ * I) * ((l - (1 + (r : ℂ) * cexp (ω * I))⁻¹) *
    cexp (ω * I))).re) h2 ?_
  have hN : Complex.normSq (1 + (r : ℂ) * cexp (ω * I)) = 1 + 2 * r * Real.cos ω + r ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, norm_one_add_polar_sq]
  have hN0 : 1 + 2 * r * Real.cos ω + r ^ 2 ≠ 0 := by
    rw [← hN]
    exact (Complex.normSq_pos.2 (slitPlane_ne_zero hmem)).ne'
  have e1 : cexp (θ * I) * ((l - (1 + (r : ℂ) * cexp (ω * I))⁻¹) * cexp (ω * I)) =
      cexp ((θ + ω : ℝ) * I) * ((l : ℂ) - (1 + (r : ℂ) * cexp (ω * I))⁻¹) := by
    push_cast; rw [add_mul, Complex.exp_add]; ring
  rw [e1, mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_re, sub_im,
    ofReal_re, ofReal_im, Complex.inv_re, Complex.inv_im, hN, (one_add_polar_re_im r ω).1,
    (one_add_polar_re_im r ω).2, Real.cos_add θ ω, Real.sin_add θ ω]
  have hsc := Real.sin_sq_add_cos_sq ω
  have hN0' : 1 + Real.cos ω * r * 2 + r ^ 2 ≠ 0 := by
    intro h; apply hN0; linarith
  field_simp
  linear_combination (-(r * Real.cos θ)) * hsc

/-! ### Growth from a bound on the derivative -/

theorem ray_growth_log {G G' : ℝ → ℝ} {κ : ℝ} (h0 : G 0 = 0)
    (hd : ∀ r, 0 ≤ r → HasDerivAt G (G' r) r) (hb : ∀ r, 0 ≤ r → κ * r / (1 + r) ^ 2 ≤ G' r)
    {r : ℝ} (hr : 0 ≤ r) : κ * (Real.log (1 + r) - r / (1 + r)) ≤ G r := by
  set D : ℝ → ℝ := fun r => G r - κ * (Real.log (1 + r) - r / (1 + r)) with hD
  have hDd : ∀ x, 0 ≤ x → HasDerivAt D (G' x - κ * x / (1 + x) ^ 2) x := by
    intro x hx
    have hx1 : (1 : ℝ) + x ≠ 0 := by linarith
    have hl := ((hasDerivAt_id x).const_add 1).log hx1
    have hq := (hasDerivAt_id x).div ((hasDerivAt_id x).const_add 1) hx1
    refine ((hd x hx).sub ((hl.sub hq).const_mul κ)).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hmono : MonotoneOn D (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x hx => (hDd x hx).continuousAt.continuousWithinAt)
    (fun x hx => by
      rw [interior_Ici] at hx
      exact (hDd x (le_of_lt hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [interior_Ici] at hx
      rw [(hDd x (le_of_lt hx)).deriv]
      linarith [hb x (le_of_lt hx)])
  have h := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hr hr
  simp only [hD, h0, add_zero, Real.log_one, zero_div, sub_self, mul_zero] at h
  linarith

theorem log_one_add_sub_pos {r : ℝ} (hr : 0 < r) : 0 < Real.log (1 + r) - r / (1 + r) := by
  have h := Real.log_lt_sub_one_of_pos (show 0 < (1 + r)⁻¹ by positivity)
    (by rw [Ne, inv_eq_one]; linarith)
  rw [Real.log_inv] at h
  have : (1 + r)⁻¹ - 1 = -(r / (1 + r)) := by field_simp; ring
  linarith

theorem ray_growth_lin {G G' : ℝ → ℝ} {m : ℝ} (h0 : G 0 = 0)
    (hd : ∀ r, 0 ≤ r → HasDerivAt G (G' r) r) (hb : ∀ r, 0 ≤ r → m ≤ G' r)
    {r : ℝ} (hr : 0 ≤ r) : m * r ≤ G r := by
  set D : ℝ → ℝ := fun r => G r - m * r with hD
  have hDd : ∀ x, 0 ≤ x → HasDerivAt D (G' x - m) x := fun x hx =>
    ((hd x hx).sub ((hasDerivAt_id x).const_mul m)).congr_deriv (by simp)
  have hmono : MonotoneOn D (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x hx => (hDd x hx).continuousAt.continuousWithinAt)
    (fun x hx => by
      rw [interior_Ici] at hx
      exact (hDd x (le_of_lt hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [interior_Ici] at hx
      rw [(hDd x (le_of_lt hx)).deriv]
      linarith [hb x (le_of_lt hx)])
  have h := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hr hr
  simp only [hD, h0, mul_zero, sub_zero] at h
  linarith

/-! ### The local factors -/

theorem ball_subset_raySlit {ρ : ℝ} (hρ : ρ ≤ 1) : Metric.ball (0 : ℂ) ρ ⊆ raySlit := by
  intro t ht
  rw [Metric.mem_ball, dist_zero_right] at ht
  refine mem_slitPlane_iff.2 (Or.inl ?_)
  have := (Complex.abs_re_le_norm t)
  simp only [add_re, one_re]
  linarith [(abs_le.1 this).1]

/-- `P_λ(t) = p_λ(t)/t`, `P_λ(0) = λ − 1`. -/
noncomputable def endP (l : ℝ) : ℂ → ℂ := dslope (rayPhase l) 0

theorem endP_zero (l : ℝ) : endP l 0 = l - 1 := by
  rw [endP, dslope_same, (hasDerivAt_rayPhase l (ball_subset_raySlit le_rfl
    (Metric.mem_ball_self one_pos))).deriv]
  simp

theorem endP_of_ne (l : ℝ) {t : ℂ} (ht : t ≠ 0) : rayPhase l t = t * endP l t := by
  rw [endP, dslope_of_ne _ ht, slope_def_field, rayPhase_zero, sub_zero, sub_zero]
  field_simp

theorem differentiableOn_endP (l : ℝ) : DifferentiableOn ℂ (endP l) (Metric.ball 0 1) :=
  (differentiableOn_dslope (Metric.ball_mem_nhds _ one_pos)).2
    ((differentiableOn_rayPhase l).mono (ball_subset_raySlit le_rfl))

/-- `P₁(t) = p₁(t)/t²`, `P₁(0) = ½`. -/
noncomputable def saddleP : ℂ → ℂ := dslope (endP 1) 0

theorem differentiableOn_saddleP : DifferentiableOn ℂ saddleP (Metric.ball 0 1) :=
  (differentiableOn_dslope (Metric.ball_mem_nhds _ one_pos)).2 (differentiableOn_endP 1)

theorem saddleP_of_ne {t : ℂ} (ht : t ≠ 0) : rayPhase 1 t = t ^ 2 * saddleP t := by
  have h1 := endP_of_ne 1 ht
  have h2 : endP 1 t = t * saddleP t := by
    rw [saddleP, dslope_of_ne _ ht, slope_def_field, endP_zero, sub_zero]
    simp
    field_simp
  rw [h1, h2]; ring

theorem saddleP_zero : saddleP 0 = 1 / 2 := by
  have hc : ContinuousAt saddleP 0 :=
    (differentiableOn_saddleP.differentiableAt (Metric.ball_mem_nhds _ one_pos)).continuousAt
  have hlim : Tendsto saddleP (𝓝[≠] 0) (𝓝 (1 / 2)) := by
    have hb : Tendsto (fun t : ℂ => ‖t‖ * 2 / 3) (𝓝[≠] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℂ => ‖t‖ * 2 / 3) (𝓝 0) (𝓝 0) := by
        have h : Continuous fun t : ℂ => ‖t‖ * 2 / 3 := by fun_prop
        simpa using h.tendsto 0
      exact this.mono_left nhdsWithin_le_nhds
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
      norm_nonneg _) ?_ hb)
    have hball : Metric.ball (0 : ℂ) (1 / 2) ∈ 𝓝[≠] (0 : ℂ) :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (by norm_num))
    filter_upwards [hball, self_mem_nhdsWithin] with t ht ht0
    rw [Metric.mem_ball, dist_zero_right] at ht
    have ht0' : t ≠ 0 := ht0
    have hT := Complex.norm_log_sub_logTaylor_le 2 (show ‖t‖ < 1 by linarith)
    have hlt : Complex.logTaylor 3 t = t - t ^ 2 / 2 := by
      simp [Complex.logTaylor, Finset.sum_range_succ]
      ring
    rw [hlt] at hT
    have hs := saddleP_of_ne ht0'
    have hval : saddleP t - 1 / 2 = -(Complex.log (1 + t) - (t - t ^ 2 / 2)) / t ^ 2 := by
      have : saddleP t = rayPhase 1 t / t ^ 2 := by rw [hs]; field_simp
      rw [this, rayPhase]
      field_simp
      push_cast
      ring
    rw [hval, norm_div, norm_neg, norm_pow]
    have hn : 0 < ‖t‖ := norm_pos_iff.2 ht0'
    rw [div_le_iff₀ (by positivity)]
    refine hT.trans ?_
    have hinv : (1 - ‖t‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    push_cast
    calc ‖t‖ ^ (2 + 1) * (1 - ‖t‖)⁻¹ / (2 + 1) ≤ ‖t‖ ^ (2 + 1) * 2 / (2 + 1) := by gcongr
      _ = ‖t‖ * 2 / 3 * ‖t‖ ^ 2 := by ring
  exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hlim

end Azurite.DLMF
