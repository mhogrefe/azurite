/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section12
public import Azurite.Texts.DLMF.Chapter12.Section5MellinBarnes

@[expose] public section

/-!
# DLMF 12.12.3

With `b = ½ − a` put `Φ(x) = ∫₀^∞t^{b−1}E_a(xt)/(1 + t²)dt` (`pcfPhi`), `E_a(t) = e^{−¼t²}U(a, t)`; the integral in 12.12.3 is `x^{b−2}Φ(x)`. Differentiation under the integral sign and 12.12.1 give
`Φ″ = xΦ′ + bΦ` (`pcfPhi_ode`), so `e^{−¼x²}Φ(x)` solves 12.2.2 with `−a` in place of `a`. It decreases like `e^{−¼x²}`, so it is a multiple of `U(−a, x)`, and
`x^bΦ(x) → ∫₀^∞t^{b−1}E_a(t)dt = √(π/2)Γ(b)`, again by 12.12.1.
-/

open Complex Set MeasureTheory Filter Topology
open scoped Real

namespace Azurite.DLMF

/-- `∫₀^∞t^{β−1}E_α(xt)/(1 + t²)dt`. -/
noncomputable def pcfPhi (β α : ℂ) (x : ℝ) : ℂ := ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (β - 1) * pcfE α (x * t) / (1 + (t : ℂ) ^ 2)

theorem one_add_sq_ne (t : ℝ) : (1 + (t : ℂ) ^ 2) ≠ 0 ∧ 1 ≤ ‖(1 + (t : ℂ) ^ 2)‖ := by
  have e : (1 + (t : ℂ) ^ 2) = ((1 + t ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have h : 1 ≤ ‖(1 + (t : ℂ) ^ 2)‖ := by rw [e, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; nlinarith [sq_nonneg t]
  exact ⟨norm_pos_iff.1 (by linarith), h⟩

theorem aestronglyMeasurable_pcfPhi (β α : ℂ) (x : ℝ) : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (β - 1) * pcfE α (x * t) / (1 + (t : ℂ) ^ 2)) (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
  have h1 : Continuous fun t : ℝ => pcfE α (x * t) := (continuous_pcfE α).comp (by fun_prop)
  exact (((hasDerivAt_cpow_ofReal (β - 1) ht).continuousAt.mul h1.continuousAt).div (by fun_prop) (one_add_sq_ne t).1).continuousWithinAt

/-- Domination for `x ≥ x₀ > 0`. -/
theorem pcfPhi_dom (α : ℂ) {x₀ : ℝ} (hx₀ : 0 < x₀) : ∃ C : ℝ, 0 ≤ C ∧ (∀ β : ℂ, 0 < β.re → IntegrableOn (fun t : ℝ => C * (t ^ (β.re - 1) * Real.exp (-(1 / 4 * x₀ ^ 2) * t ^ 2))) (Ioi 0)) ∧
    ∀ β : ℂ, ∀ x : ℝ, x₀ ≤ x → ∀ t ∈ Ioi (0 : ℝ), ‖(t : ℂ) ^ (β - 1) * pcfE α (x * t)‖ ≤ C * (t ^ (β.re - 1) * Real.exp (-(1 / 4 * x₀ ^ 2) * t ^ 2)) ∧
      ‖(t : ℂ) ^ (β - 1) * pcfE α (x * t) / (1 + (t : ℂ) ^ 2)‖ ≤ C * (t ^ (β.re - 1) * Real.exp (-(1 / 4 * x₀ ^ 2) * t ^ 2)) := by
  obtain ⟨C, hC, h⟩ := exists_pcfE_bound α
  refine ⟨C, hC, fun β hβ => (integrableOn_rpow_mul_exp_neg_mul_sq (by positivity) (by linarith)).const_mul C, fun β x hx t ht => ?_⟩
  have ht0 : 0 < t := ht
  have hx0 : 0 < x := by linarith
  have h1 : ‖(t : ℂ) ^ (β - 1) * pcfE α (x * t)‖ ≤ C * (t ^ (β.re - 1) * Real.exp (-(1 / 4 * x₀ ^ 2) * t ^ 2)) := by
    rw [norm_mul, norm_cpow_ofReal_pos ht0, sub_re, one_re]
    have h2 := h (x * t) (by positivity)
    have h3 : Real.exp (-(1 / 4) * (x * t) ^ 2) ≤ Real.exp (-(1 / 4 * x₀ ^ 2) * t ^ 2) := by
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx₀.le hx 2) (sq_nonneg t)
      nlinarith
    calc _ ≤ t ^ (β.re - 1) * (C * Real.exp (-(1 / 4 * x₀ ^ 2) * t ^ 2)) := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hC)) (by positivity)
      _ = _ := by ring
  refine ⟨h1, ?_⟩
  rw [norm_div]; exact (div_le_self (norm_nonneg _) (one_add_sq_ne t).2).trans h1

theorem integrableOn_pcfPhi {β : ℂ} (hβ : 0 < β.re) (α : ℂ) {x : ℝ} (hx : 0 < x) : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (β - 1) * pcfE α (x * t) / (1 + (t : ℂ) ^ 2)) (Ioi 0) := by
  obtain ⟨C, hC, h1, h2⟩ := pcfPhi_dom α hx
  exact Integrable.mono' (h1 β hβ) (aestronglyMeasurable_pcfPhi β α x) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => (h2 β x le_rfl t ht).2))

theorem hasDerivAt_pcfPhi {β : ℂ} (hβ : 0 < β.re) (α : ℂ) {x : ℝ} (hx : 0 < x) : HasDerivAt (pcfPhi β α) (-pcfPhi (β + 1) (α - 1) x) x := by
  have hβ1 : 0 < (β + 1).re := by rw [add_re, one_re]; linarith
  obtain ⟨C, hC, h1, h2⟩ := pcfPhi_dom (α - 1) (half_pos hx)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ))) (x₀ := x) (s := Ioi (x / 2)) (F := fun x t => (t : ℂ) ^ (β - 1) * pcfE α (x * t) / (1 + (t : ℂ) ^ 2))
    (F' := fun x t => -((t : ℂ) ^ (β + 1 - 1) * pcfE (α - 1) (x * t) / (1 + (t : ℂ) ^ 2))) (bound := fun t => C * (t ^ ((β + 1).re - 1) * Real.exp (-(1 / 4 * (x / 2) ^ 2) * t ^ 2)))
    (Ioi_mem_nhds (by linarith)) (Eventually.of_forall fun y => aestronglyMeasurable_pcfPhi β α y) (integrableOn_pcfPhi hβ α hx) (aestronglyMeasurable_pcfPhi (β + 1) (α - 1) x).neg
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht y hy => by rw [norm_neg]; exact (h2 (β + 1) y (le_of_lt hy) t ht).2)) (h1 (β + 1) hβ1)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht y _ => by
      have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt ht)
      have d := (hasDerivAt_pcfE α (y * t)).scomp y ((hasDerivAt_id y).mul_const t)
      refine ((d.const_mul ((t : ℂ) ^ (β - 1))).div_const _).congr_deriv ?_
      have hp : (t : ℂ) ^ (β + 1 - 1) = (t : ℂ) ^ (β - 1) * t := by rw [show β + 1 - 1 = (β - 1) + 1 by ring, cpow_add _ _ ht', cpow_one]
      rw [hp, one_mul, Complex.real_smul]; ring))
  refine h.2.congr_deriv ?_
  rw [integral_neg]; rfl

/-- `∫₀^∞t^{β−1}E_α(xt)dt = x^{−β}∫₀^∞t^{β−1}E_α(t)dt`. -/
theorem pcfE_mellin_scale (β α : ℂ) {x : ℝ} (hx : 0 < x) : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (β - 1) * pcfE α (x * t) = (x : ℂ) ^ (-β) * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (β - 1) * pcfE α t := by
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have h := integral_comp_mul_left_Ioi (fun s : ℝ => (s : ℂ) ^ (β - 1) * pcfE α s) 0 hx
  rw [mul_zero, Complex.real_smul, ofReal_inv] at h
  have e : ∫ t in Ioi (0 : ℝ), ((x * t : ℝ) : ℂ) ^ (β - 1) * pcfE α (x * t) = (x : ℂ) ^ (β - 1) * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (β - 1) * pcfE α (x * t) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := ht
    simp only [ofReal_mul]; rw [Complex.ofReal_mul_cpow hx.le]; ring
  rw [e] at h
  have h1 : (x : ℂ) ^ (-β) = ((x : ℂ) ^ (β - 1))⁻¹ * (x : ℂ)⁻¹ := by rw [← cpow_neg, ← cpow_neg_one, ← cpow_add _ _ hx']; congr 1; ring
  have h2 : (x : ℂ) ^ (β - 1) ≠ 0 := fun h0 => hx' ((cpow_eq_zero_iff _ _).1 h0).1
  rw [h1, mul_assoc, ← h]; field_simp

theorem pcfE_mellin (α : ℂ) {β : ℂ} (hβ : 0 < β.re) : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (β - 1) * pcfE α t = √π * 2 ^ (-(1 / 2 * (β + α + 1 / 2))) * Gamma β / Gamma (1 / 2 * (β + α + 3 / 2)) := by
  rw [← (dlmf_12_12_1 α hβ).2]
  exact integral_congr_ae (Eventually.of_forall fun t => by simp only [pcfE]; ring)

/-- `Φ″ = xΦ′ + bΦ`, `Φ′ = −Φ_{b+1,a−1}`, `Φ″ = Φ_{b+2,a−2}`. -/
theorem pcfPhi_ode {a : ℂ} (ha : 0 < (1 / 2 - a).re) {x : ℝ} (hx : 0 < x) :
    pcfPhi (1 / 2 - a + 1 + 1) (a - 1 - 1) x + x * pcfPhi (1 / 2 - a + 1) (a - 1) x - (1 / 2 - a) * pcfPhi (1 / 2 - a) a x = 0 := by
  set b := 1 / 2 - a with hb
  have hb1 : 0 < (b + 1).re := by rw [add_re, one_re]; linarith
  have hb2 : 0 < (b + 1 + 1).re := by rw [add_re, one_re]; linarith
  have hbne : b ≠ 0 := fun h => by rw [h, zero_re] at ha; exact lt_irrefl _ ha
  have i2 := integrableOn_pcfPhi hb2 (a - 1 - 1) hx
  have i1 := (integrableOn_pcfPhi hb1 (a - 1) hx).const_mul (x : ℂ)
  have i0 := (integrableOn_pcfPhi ha a hx).const_mul b
  obtain ⟨C, hC, d1, d2⟩ := pcfPhi_dom a hx
  obtain ⟨C', hC', d1', d2'⟩ := pcfPhi_dom (a - 1) hx
  have mE (β α : ℂ) : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (β - 1) * pcfE α (x * t)) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
    have h1 : Continuous fun t : ℝ => pcfE α (x * t) := (continuous_pcfE α).comp (by fun_prop)
    exact ((hasDerivAt_cpow_ofReal (β - 1) ht).continuousAt.mul h1.continuousAt).continuousWithinAt
  have j0 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (b - 1) * pcfE a (x * t)) (Ioi 0) := Integrable.mono' (d1 b ha) (mE b a) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => (d2 b x le_rfl t ht).1))
  have j1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (b + 1 - 1) * pcfE (a - 1) (x * t)) (Ioi 0) := Integrable.mono' (d1' (b + 1) hb1) (mE (b + 1) (a - 1)) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => (d2' (b + 1) x le_rfl t ht).1))
  have hM : x * (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (b + 1 - 1) * pcfE (a - 1) (x * t)) - b * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (b - 1) * pcfE a (x * t) = 0 := by
    have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
    rw [pcfE_mellin_scale (b + 1) (a - 1) hx, pcfE_mellin_scale b a hx, pcfE_mellin (a - 1) hb1, pcfE_mellin a ha, Complex.Gamma_add_one b hbne, show b + 1 + (a - 1) + 1 / 2 = b + a + 1 / 2 by ring,
      show b + 1 + (a - 1) + 3 / 2 = b + a + 3 / 2 by ring, show -(b + 1) = -b + -1 by ring, cpow_add _ _ hx', cpow_neg_one]
    field_simp; ring
  have s2 := integral_sub (i2.add i1) i0
  simp only [Pi.add_apply] at s2
  rw [← hM, pcfPhi, pcfPhi, pcfPhi, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add i2 i1, ← s2, ← integral_sub (j1.const_mul _) (j0.const_mul _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt ht)
  have hq := (one_add_sq_ne t).1
  have h3 : pcfE (a - 1 - 1) (x * t) = x * t * pcfE (a - 1) (x * t) - b * pcfE a (x * t) := by
    have := pcfU_three_term (a - 1) ((x * t : ℝ) : ℂ)
    rw [sub_add_cancel] at this
    simp only [pcfE, hb]; push_cast at this ⊢
    linear_combination (-cexp (-(1 / 4 * ((x : ℂ) * t) ^ 2))) * this
  have p1 : (t : ℂ) ^ (b + 1 - 1) = (t : ℂ) ^ (b - 1) * t := by rw [show b + 1 - 1 = (b - 1) + 1 by ring, cpow_add _ _ ht', cpow_one]
  have p2 : (t : ℂ) ^ (b + 1 + 1 - 1) = (t : ℂ) ^ (b - 1) * t ^ 2 := by rw [show b + 1 + 1 - 1 = (b - 1) + 1 + 1 by ring, cpow_add _ _ ht', cpow_add _ _ ht', cpow_one]; ring
  rw [h3, p1, p2]; field_simp; ring

/-- `Φ` is bounded on `[1, ∞)`. -/
theorem pcfPhi_bdd {β : ℂ} (hβ : 0 < β.re) (α : ℂ) : ∃ K : ℝ, ∀ x : ℝ, 1 ≤ x → ‖pcfPhi β α x‖ ≤ K := by
  obtain ⟨C, hC, h1, h2⟩ := pcfPhi_dom α one_pos
  exact ⟨_, fun x hx => norm_integral_le_of_norm_le (h1 β hβ) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => (h2 β x hx t ht).2))⟩

/-- `x^bΦ(x) → ∫₀^∞t^{b−1}E_a(t)dt`. -/
theorem tendsto_pcfPhi {β : ℂ} (hβ : 0 < β.re) (α : ℂ) : Tendsto (fun x : ℝ => (x : ℂ) ^ β * pcfPhi β α x) atTop (𝓝 (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (β - 1) * pcfE α t)) := by
  have hI := integrableOn_pcfE hβ α
  have h1 : Tendsto (fun x : ℝ => ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (β - 1) * pcfE α t / (1 + ((t / x : ℝ) : ℂ) ^ 2)) atTop (𝓝 (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (β - 1) * pcfE α t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖(t : ℂ) ^ (β - 1) * pcfE α t‖) (Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => Eventually.of_forall fun t => ?_) hI.norm
      (Eventually.of_forall fun t => ?_)
    · have hc : Continuous fun t : ℝ => (1 + ((t / x : ℝ) : ℂ) ^ 2)⁻¹ := Continuous.inv₀ (by fun_prop) fun t => (one_add_sq_ne (t / x)).1
      exact hI.aestronglyMeasurable.mul hc.aestronglyMeasurable
    · rw [norm_div]; exact div_le_self (norm_nonneg _) (one_add_sq_ne (t / x)).2
    · have h2 : Tendsto (fun x : ℝ => t / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
      have h3 : Continuous fun y : ℝ => (t : ℂ) ^ (β - 1) * pcfE α t / (1 + ((y : ℝ) : ℂ) ^ 2) := Continuous.div (by fun_prop) (by fun_prop) fun y => (one_add_sq_ne y).1
      have := (h3.tendsto 0).comp h2
      simpa [Function.comp_def] using this
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have h := integral_comp_mul_left_Ioi (fun s : ℝ => (s : ℂ) ^ (β - 1) * pcfE α s / (1 + ((s / x : ℝ) : ℂ) ^ 2)) 0 hx
  rw [mul_zero, Complex.real_smul, ofReal_inv] at h
  have h4 : (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (β - 1) * pcfE α t / (1 + ((t / x : ℝ) : ℂ) ^ 2)) = (x : ℂ) * ∫ t in Ioi (0 : ℝ), ((x * t : ℝ) : ℂ) ^ (β - 1) * pcfE α (x * t) / (1 + ((x * t / x : ℝ) : ℂ) ^ 2) := by rw [h]; field_simp
  rw [h4, pcfPhi, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hxb : (x : ℂ) ^ β = (x : ℂ) ^ (β - 1) * x := by nth_rw 1 [show β = (β - 1) + 1 by ring]; rw [cpow_add _ _ hx', cpow_one]
  rw [mul_div_cancel_left₀ _ hx.ne', ofReal_mul, Complex.ofReal_mul_cpow hx.le, hxb]; ring

/-- `Φ(x) = √(π/2)Γ(½ − a)e^{¼x²}U(−a, x)`. -/
theorem pcfPhi_eq {a : ℂ} (ha : a.re < 1 / 2) {x : ℝ} (hx : 0 < x) : pcfPhi (1 / 2 - a) a x = √(π / 2) * Gamma (1 / 2 - a) * (cexp (1 / 4 * (x : ℂ) ^ 2) * pcfU (-a) x) := by
  have hb : 0 < (1 / 2 - a).re := by rw [show (1 / 2 - a : ℂ) = ((1 / 2 : ℝ) : ℂ) - a by push_cast; rfl, sub_re, ofReal_re]; linarith
  set b := 1 / 2 - a with hbd
  have hb1 : 0 < (b + 1).re := by rw [add_re, one_re]; linarith
  set w : ℝ → ℂ := fun x => cexp (-(1 / 4 * (x : ℂ) ^ 2)) * pcfPhi b a x with hw
  set w₁ : ℝ → ℂ := fun x => cexp (-(1 / 4 * (x : ℂ) ^ 2)) * (-pcfPhi (b + 1) (a - 1) x - x / 2 * pcfPhi b a x) with hw₁
  have dE (x : ℝ) : HasDerivAt (fun x : ℝ => cexp (-(1 / 4 * (x : ℂ) ^ 2))) (-(x / 2) * cexp (-(1 / 4 * (x : ℂ) ^ 2))) x := (hasDerivAt_exp_quarter (x : ℂ)).comp_ofReal
  have dw {x : ℝ} (hx : 0 < x) : HasDerivAt w (w₁ x) x := ((dE x).mul (hasDerivAt_pcfPhi hb a hx)).congr_deriv (by simp only [hw₁]; ring)
  have dw₁ {x : ℝ} (hx : 0 < x) : HasDerivAt w₁ ((1 / 4 * (x : ℂ) ^ 2 + -a) * w x) x := by
    have d1 := (hasDerivAt_pcfPhi hb1 (a - 1) hx).neg
    have d2 : HasDerivAt (fun x : ℝ => (x : ℂ) / 2) (1 / 2) x := ((hasDerivAt_id (x : ℂ)).div_const 2).comp_ofReal
    refine ((dE x).mul (d1.sub (d2.mul (hasDerivAt_pcfPhi hb a hx)))).congr_deriv ?_
    have := pcfPhi_ode hb hx
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.mul_apply, hw]
    linear_combination cexp (-(1 / 4 * (x : ℂ) ^ 2)) * this + cexp (-(1 / 4 * (x : ℂ) ^ 2)) * pcfPhi b a x * hbd
  have hpcf {f f₁ : ℂ → ℂ} (h : IsPCFOn univ (-a) f f₁) (x : ℝ) : HasDerivAt (fun x : ℝ => f x) (f₁ x) x ∧ HasDerivAt (fun x : ℝ => f₁ x) ((1 / 4 * (x : ℂ) ^ 2 + -a) * f x) x :=
    ⟨(h x (mem_univ _)).1.comp_ofReal, (h x (mem_univ _)).2.comp_ofReal⟩
  have hU := isPCFOn_pcfU (-a)
  have hV := isPCFOn_pcfV (-a)
  -- Wronskians with `w` are constant on `(0, ∞)`
  have hconst {f f₁ : ℂ → ℂ} (h : IsPCFOn univ (-a) f f₁) : ∃ c : ℂ, ∀ x : ℝ, 0 < x → w x * f₁ x - w₁ x * f x = c := by
    have hd {x : ℝ} (hx : 0 < x) : HasDerivAt (fun x : ℝ => w x * f₁ x - w₁ x * f x) 0 x := by
      refine (((dw hx).mul (hpcf h x).2).sub ((dw₁ hx).mul (hpcf h x).1)).congr_deriv ?_
      ring
    refine ⟨w 1 * f₁ (1 : ℝ) - w₁ 1 * f (1 : ℝ), fun x hx => ?_⟩
    exact (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := fun x : ℝ => w x * f₁ x - w₁ x * f x) (fun y hy => (hd hy).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        have := (hd hy).hasFDerivAt.hasFDerivWithinAt (s := Ioi (0 : ℝ))
        rw [this.fderivWithin (isOpen_Ioi.uniqueDiffWithinAt hy)]; ext; simp) hx (one_pos : (0 : ℝ) < 1)
  obtain ⟨c₁, hc₁⟩ := hconst hU
  obtain ⟨c₂, hc₂⟩ := hconst hV
  -- `c₁ = 0`
  have hc0 : c₁ = 0 := by
    obtain ⟨K₀, hK₀⟩ := pcfPhi_bdd hb a
    obtain ⟨K₁, hK₁⟩ := pcfPhi_bdd hb1 (a - 1)
    obtain ⟨C₀, hC₀, h0⟩ := exists_pcfE_bound (-a)
    obtain ⟨C₁, hC₁, h1⟩ := exists_pcfE_bound (-a - 1)
    -- `wU₁ − w₁U = e^{−¼x²}·e^{¼x²}(…E…)`
    have hUE (α : ℂ) (x : ℝ) : pcfU α x = cexp (1 / 4 * (x : ℂ) ^ 2) * pcfE α x := by rw [pcfE, ← mul_assoc, exp_quarter_mul, one_mul]
    have hform (x : ℝ) : w x * pcfUD (-a) x - w₁ x * pcfU (-a) x = pcfPhi b a x * (x * pcfE (-a) x - pcfE (-a - 1) x) + pcfPhi (b + 1) (a - 1) x * pcfE (-a) x := by
      have e1 : pcfUD (-a) x = x / 2 * pcfU (-a) x - pcfU (-a - 1) x := by have := pcfU_lower (-a) (x : ℂ); linear_combination this
      have e2 := exp_quarter_mul (x : ℂ)
      rw [e1, hUE (-a), hUE (-a - 1)]; simp only [hw, hw₁]
      generalize cexp (1 / 4 * (x : ℂ) ^ 2) = P at e2 ⊢
      generalize cexp (-(1 / 4 * (x : ℂ) ^ 2)) = Q at e2 ⊢
      linear_combination (pcfPhi b a x * (x * pcfE (-a) x - pcfE (-a - 1) x) + pcfPhi (b + 1) (a - 1) x * pcfE (-a) x) * e2
    have hlim : Tendsto (fun x : ℝ => K₀ * (C₀ * (x ^ (1 : ℝ) * Real.exp (-(1 / 4) * x ^ 2)) + C₁ * (x ^ (0 : ℝ) * Real.exp (-(1 / 4) * x ^ 2))) + K₁ * (C₀ * (x ^ (0 : ℝ) * Real.exp (-(1 / 4) * x ^ 2)))) atTop (𝓝 0) := by
      have g1 := tendsto_rpow_gauss 1 (by norm_num : (0 : ℝ) < 1 / 4)
      have g0 := tendsto_rpow_gauss 0 (by norm_num : (0 : ℝ) < 1 / 4)
      simpa using (((g1.const_mul C₀).add (g0.const_mul C₁)).const_mul K₀).add ((g0.const_mul C₀).const_mul K₁)
    have hz : Tendsto (fun _ : ℝ => c₁) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_ge_atTop 1] with x hx1
      have hx0 : 0 < x := by linarith
      rw [← hc₁ x hx0, hform]
      have k0 := hK₀ x hx1
      have k1 := hK₁ x hx1
      have l0 := h0 x hx0.le
      have l1 := h1 x hx0.le
      have nK0 := (norm_nonneg _).trans k0
      have nK1 := (norm_nonneg _).trans k1
      have n1 : ‖(x : ℂ) * pcfE (-a) x - pcfE (-a - 1) x‖ ≤ C₀ * (x ^ (1 : ℝ) * Real.exp (-(1 / 4) * x ^ 2)) + C₁ * (x ^ (0 : ℝ) * Real.exp (-(1 / 4) * x ^ 2)) := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx0.le, Real.rpow_one]; exact (mul_le_mul_of_nonneg_left l0 hx0.le).trans_eq (by ring)
        · rw [Real.rpow_zero, one_mul]; exact l1
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]; exact mul_le_mul k0 n1 (norm_nonneg _) nK0
      · rw [norm_mul, Real.rpow_zero, one_mul]; exact mul_le_mul k1 l0 (norm_nonneg _) nK1
    exact tendsto_nhds_unique tendsto_const_nhds hz
  -- `w = κU`
  have hs : ((√(2 / π) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  set κ := c₂ / √(2 / π) with hκ
  have hwU {x : ℝ} (hx : 0 < x) : w x = κ * pcfU (-a) x := by
    have hW := dlmf_12_2_10 (-a) (x : ℂ)
    rw [((hV x (mem_univ _)).1).deriv, ((hU x (mem_univ _)).1).deriv] at hW
    have h1 := hc₁ x hx
    have h2 := hc₂ x hx
    rw [hc0] at h1
    rw [hκ, div_mul_eq_mul_div, eq_div_iff hs]
    linear_combination pcfU (-a) x * h2 - pcfV (-a) x * h1 - w x * hW
  have hΦ {x : ℝ} (hx : 0 < x) : pcfPhi b a x = κ * (cexp (1 / 4 * (x : ℂ) ^ 2) * pcfU (-a) x) := by
    have h1 := hwU hx
    have h2 := exp_quarter_mul (x : ℂ)
    simp only [hw] at h1
    linear_combination cexp (1 / 4 * (x : ℂ) ^ 2) * h1 - pcfPhi b a x * h2
  -- the constant
  have hGb := Complex.Gamma_ne_zero_of_re_pos hb
  have hκ' : κ = √(π / 2) * Gamma b := by
    have l1 := tendsto_pcfPhi hb a
    have l2 : Tendsto (fun x : ℝ => κ / Gamma b * ((x : ℂ) ^ b * pcfJc b x)) atTop (𝓝 (κ / Gamma b * Gamma b)) :=
      (tendsto_rpow_mul_pcfJc fun j h => by
        rw [h, neg_re, natCast_re] at hb; have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith).const_mul _
    have l3 := tendsto_nhds_unique l1 (l2.congr' (by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [hΦ hx, pcfJc, show b - 1 / 2 = -a by rw [hbd]; ring]; field_simp))
    rw [pcfE_mellin a hb, div_mul_cancel₀ _ hGb, show 1 / 2 * (b + a + 3 / 2) = 1 by rw [hbd]; ring, Complex.Gamma_one, div_one, show -(1 / 2 * (b + a + 1 / 2)) = ((-(1 / 2) : ℝ) : ℂ) by rw [hbd]; push_cast; ring,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow two_pos.le] at l3
    rw [← l3, Real.sqrt_div Real.pi_pos.le, Real.rpow_neg two_pos.le, ← Real.sqrt_eq_rpow]; push_cast; ring
  rw [hΦ hx, hκ']

/-- **DLMF 12.12.3**: `∫₀^∞e^{−¼t²}t^{−a−½}(x² + t²)^{−1}U(a, t)dt = √(π/2)Γ(½ − a)x^{−a−3/2}e^{¼x²}U(−a, x)`, `ℜa < ½`, `x > 0`. -/
theorem dlmf_12_12_3 {a : ℂ} (ha : a.re < 1 / 2) {x : ℝ} (hx : 0 < x) : IntegrableOn (fun t : ℝ => cexp (-(1 / 4 * (t : ℂ) ^ 2)) * (t : ℂ) ^ (-a - 1 / 2) * ((x : ℂ) ^ 2 + (t : ℂ) ^ 2)⁻¹ * pcfU a t) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), cexp (-(1 / 4 * (t : ℂ) ^ 2)) * (t : ℂ) ^ (-a - 1 / 2) * ((x : ℂ) ^ 2 + (t : ℂ) ^ 2)⁻¹ * pcfU a t =
      √(π / 2) * Gamma (1 / 2 - a) * (x : ℂ) ^ (-a - 3 / 2) * cexp (1 / 4 * (x : ℂ) ^ 2) * pcfU (-a) x := by
  have hb : 0 < (1 / 2 - a).re := by rw [show (1 / 2 - a : ℂ) = ((1 / 2 : ℝ) : ℂ) - a by push_cast; rfl, sub_re, ofReal_re]; linarith
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  set f : ℝ → ℂ := fun t => cexp (-(1 / 4 * (t : ℂ) ^ 2)) * (t : ℂ) ^ (-a - 1 / 2) * ((x : ℂ) ^ 2 + (t : ℂ) ^ 2)⁻¹ * pcfU a t with hf
  have e (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : f (x * t) = (x : ℂ) ^ (-a - 1 / 2 - 2) * ((t : ℂ) ^ (1 / 2 - a - 1) * pcfE a (x * t) / (1 + (t : ℂ) ^ 2)) := by
    have hq := (one_add_sq_ne t).1
    have h1 : (x : ℂ) ^ (-a - 1 / 2 - 2) = (x : ℂ) ^ (-a - 1 / 2) / (x : ℂ) ^ 2 := by rw [cpow_sub _ _ hx']; norm_cast
    have h2 : ((x : ℂ) ^ 2 + ((x * t : ℝ) : ℂ) ^ 2) = (x : ℂ) ^ 2 * (1 + (t : ℂ) ^ 2) := by push_cast; ring
    simp only [hf]
    rw [h2, h1, ofReal_mul, Complex.ofReal_mul_cpow hx.le, show (1 / 2 - a - 1 : ℂ) = -a - 1 / 2 by ring, pcfE, ofReal_mul]; field_simp
  constructor
  · have h := (integrableOn_Ioi_comp_mul_left_iff f 0 hx).1 (IntegrableOn.congr_fun (Integrable.const_mul (integrableOn_pcfPhi hb a hx) ((x : ℂ) ^ (-a - 1 / 2 - 2))) (fun t ht => (e t ht).symm) measurableSet_Ioi)
    rwa [mul_zero] at h
  · have h := integral_comp_mul_left_Ioi f 0 hx
    rw [mul_zero, setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, Complex.real_smul, ofReal_inv] at h
    change _ * pcfPhi (1 / 2 - a) a x = _ at h
    rw [pcfPhi_eq ha hx] at h
    have h3 : (x : ℂ) ^ (-a - 3 / 2) = x * (x : ℂ) ^ (-a - 1 / 2 - 2) := by
      nth_rw 2 [← cpow_one (x : ℂ)]; rw [← cpow_add _ _ hx']; congr 1; ring
    change ∫ t in Ioi (0 : ℝ), f t = _
    rw [h3]
    have h4 : (∫ t in Ioi (0 : ℝ), f t) = x * ((x : ℂ)⁻¹ * ∫ t in Ioi (0 : ℝ), f t) := by field_simp
    rw [h4, ← h]; ring

end Azurite.DLMF
