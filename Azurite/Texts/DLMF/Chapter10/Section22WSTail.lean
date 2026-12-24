/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22LorentzY

@[expose] public section

/-!
# Weber–Schafheitlin integrals: convergence and holomorphy in the parameters

For `a ≠ b` positive and `−1 < ℜλ < ℜ(μ + ν + 1)`, `∫₀^∞ t^{−λ}J_μ(at)J_ν(bt)dt` converges (for
`ℜλ ≤ 0` conditionally). The antiderivative-type identity `hasDerivAt_wsPhi` replaces the tail by an
absolutely convergent integral (`wsValue`, `tendsto_integral_ws`), which is holomorphic in `λ`
(`differentiableOn_wsValue_lam`) and in `μ` (`differentiableOn_wsValue_mu`). The latter uses
`|J_μ(at)| ≤ Ct^{−1/2}`, `t ≥ 1`, uniformly for bounded `μ` (`exists_norm_besselJ_uniform`), from the
energy `a²|u|² + |u′|²` of `u = √t J_μ(at)`, `u″ + (a² − (μ² − ¼)/t²)u = 0`.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### The energy estimate -/

/-- If `u′ = v`, `v′ = (q/t² − a²)u` on `[1, ∞)` then `a²|u|² + |v|²` is bounded by `e^{|q|/a}` times
its value at `1`. -/
theorem energy_bound {u v : ℝ → ℂ} {q : ℂ} {a : ℝ} (ha : 0 < a)
    (hu : ∀ t : ℝ, 1 ≤ t → HasDerivAt u (v t) t)
    (hv : ∀ t : ℝ, 1 ≤ t → HasDerivAt v ((q / (t : ℂ) ^ 2 - (a : ℂ) ^ 2) * u t) t) {t : ℝ}
    (ht : 1 ≤ t) :
    a ^ 2 * ‖u t‖ ^ 2 + ‖v t‖ ^ 2 ≤
      Real.exp (‖q‖ / a) * (a ^ 2 * ‖u 1‖ ^ 2 + ‖v 1‖ ^ 2) := by
  set K := ‖q‖ / a with hK
  have hK0 : 0 ≤ K := by positivity
  set E : ℝ → ℝ := fun t => a ^ 2 * ‖u t‖ ^ 2 + ‖v t‖ ^ 2 with hE
  have hE0 : ∀ t, 0 ≤ E t := fun t => by positivity
  have hEd : ∀ t : ℝ, 1 ≤ t → HasDerivAt E (a ^ 2 * (2 * inner ℝ (u t) (v t)) +
      2 * inner ℝ (v t) ((q / (t : ℂ) ^ 2 - (a : ℂ) ^ 2) * u t)) t := fun t ht =>
    ((hu t ht).norm_sq.const_mul (a ^ 2)).add (hv t ht).norm_sq
  have hEb : ∀ t : ℝ, 1 ≤ t → a ^ 2 * (2 * inner ℝ (u t) (v t)) +
      2 * inner ℝ (v t) ((q / (t : ℂ) ^ 2 - (a : ℂ) ^ 2) * u t) ≤ K / t ^ 2 * E t := fun t ht => by
    have ht0 : 0 < t := one_pos.trans_le ht
    have e1 : (q / (t : ℂ) ^ 2 - (a : ℂ) ^ 2) * u t = q / (t : ℂ) ^ 2 * u t - (a ^ 2 : ℝ) • u t := by
      rw [real_smul]; push_cast; ring
    rw [e1, inner_sub_right, inner_smul_right, real_inner_comm (u t) (v t)]
    have h1 := real_inner_le_norm (v t) (q / (t : ℂ) ^ 2 * u t)
    rw [norm_mul, norm_div, norm_pow, norm_real, Real.norm_of_nonneg ht0.le] at h1
    have h2 : 2 * (‖v t‖ * (‖q‖ / t ^ 2 * ‖u t‖)) ≤ K / t ^ 2 * E t := by
      have h3 : 2 * (a * ‖u t‖) * ‖v t‖ ≤ E t := by
        simp only [hE]; nlinarith [sq_nonneg (a * ‖u t‖ - ‖v t‖)]
      calc 2 * (‖v t‖ * (‖q‖ / t ^ 2 * ‖u t‖)) = K / t ^ 2 * (2 * (a * ‖u t‖) * ‖v t‖) := by
            rw [hK]; field_simp
        _ ≤ _ := by gcongr
    linarith
  set G : ℝ → ℝ := fun t => E t * Real.exp (K / t) with hG
  have hGd : ∀ t : ℝ, 1 ≤ t → HasDerivAt G ((a ^ 2 * (2 * inner ℝ (u t) (v t)) +
      2 * inner ℝ (v t) ((q / (t : ℂ) ^ 2 - (a : ℂ) ^ 2) * u t)) * Real.exp (K / t) +
        E t * (Real.exp (K / t) * (-K / t ^ 2))) t := fun t ht => by
    have ht0 : t ≠ 0 := (one_pos.trans_le ht).ne'
    have h1 : HasDerivAt (fun t : ℝ => K / t) (-K / t ^ 2) t := by
      simpa [div_eq_mul_inv, neg_mul] using (hasDerivAt_inv ht0).const_mul K
    exact (hEd t ht).mul h1.exp
  have hanti : AntitoneOn G (Ici 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1)
      (fun t ht => (hGd t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Ici] at ht
      exact (hGd t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht
      rw [(hGd t (le_of_lt ht)).deriv]
      have h1 := hEb t (le_of_lt ht)
      have h2 := Real.exp_pos (K / t)
      have h3 := mul_le_mul_of_nonneg_right h1 h2.le
      have h4 : E t * (Real.exp (K / t) * (-K / t ^ 2)) =
          -(K / t ^ 2 * E t * Real.exp (K / t)) := by ring
      rw [h4]; linarith
  have h1 := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  simp only [hG, div_one] at h1
  have ht0 : 0 < t := one_pos.trans_le ht
  have h2 : E t ≤ E t * Real.exp (K / t) :=
    le_mul_of_one_le_right (hE0 t) (Real.one_le_exp (by positivity))
  calc E t ≤ _ := h2.trans h1
    _ = _ := by rw [mul_comm]

theorem hasDerivAt_besselJ_scaled (μ : ℂ) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => besselJ μ (a * t)) (μ / t * besselJ μ (a * t) -
      a * besselJ (μ + 1) (a * t)) t ∧
    HasDerivAt (fun t : ℝ => besselJ (μ + 1) (a * t)) (a * besselJ μ (a * t) -
      (μ + 1) / t * besselJ (μ + 1) (a * t)) t := by
  have hm := ofReal_mul_ofReal_mem_slitPlane ha ht
  have hac : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have h1 := (hasDerivAt_cylinderC_mul 1 0 μ (a : ℂ) (z := (t : ℂ)) hm).comp_ofReal
  have h2 := (hasDerivAt_cylinderC_mul_sub 1 0 (μ + 1) (a : ℂ) (z := (t : ℂ)) hm).comp_ofReal
  simp only [← cylinderC_besselJ, add_sub_cancel_right] at h1 h2
  exact ⟨h1.congr_deriv (by field_simp), h2.congr_deriv (by field_simp)⟩

/-- `‖J_μ(at)‖ ≤ Ct^{−1/2}` for `t ≥ 1`, uniformly for `‖μ‖ ≤ M`. -/
theorem exists_norm_besselJ_uniform {a : ℝ} (ha : 0 < a) (M : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ μ : ℂ, ‖μ‖ ≤ M → ∀ t : ℝ, 1 ≤ t → ‖besselJ μ (a * t)‖ ≤ C * t ^ (-(1 / 2) : ℝ) := by
  have hac : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  have hJc : Continuous fun μ : ℂ => besselJ μ a := (dlmf_10_2_2_entire_nu hac).continuous
  have hcont : Continuous fun μ : ℂ => Real.exp (‖μ ^ 2 - 1 / 4‖ / a) *
      (a ^ 2 * ‖besselJ μ a‖ ^ 2 +
        ‖(μ + 1 / 2) * besselJ μ a - a * besselJ (μ + 1) a‖ ^ 2) := by
    have h2 : Continuous fun μ : ℂ => besselJ (μ + 1) a := hJc.comp (continuous_id.add_const 1)
    exact (by fun_prop : Continuous fun μ : ℂ => Real.exp (‖μ ^ 2 - 1 / 4‖ / a)).mul
      ((continuous_const.mul (hJc.norm.pow 2)).add
        ((((by fun_prop : Continuous fun μ : ℂ => μ + 1 / 2).mul hJc).sub
          (continuous_const.mul h2)).norm.pow 2))
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) M).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨√(max B 0) / a, by positivity, fun μ hμ t ht => ?_⟩
  have ht0 : 0 < t := one_pos.trans_le ht
  set u : ℝ → ℂ := fun t => (√t : ℝ) * besselJ μ (a * t) with hu
  set v : ℝ → ℂ := fun t => (√t : ℝ) * ((μ + 1 / 2) / t * besselJ μ (a * t) -
    a * besselJ (μ + 1) (a * t)) with hv
  have hsq : ∀ t : ℝ, 0 < t → HasDerivAt (fun t : ℝ => ((√t : ℝ) : ℂ)) (((√t : ℝ) : ℂ) / (2 * t)) t :=
    fun t ht => by
      refine ((Real.hasDerivAt_sqrt ht.ne').ofReal_comp).congr_deriv ?_
      have h1 : (√t : ℝ) ≠ 0 := (Real.sqrt_pos.2 ht).ne'
      have h2 : 1 / (2 * √t) = √t / (2 * t) := by
        rw [div_eq_div_iff (by positivity) (by positivity)]
        nlinarith [Real.mul_self_sqrt ht.le]
      rw [h2]; push_cast; rfl
  have hud : ∀ t : ℝ, 1 ≤ t → HasDerivAt u (v t) t := fun t ht => by
    have ht0 : 0 < t := one_pos.trans_le ht
    have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht0.ne'
    refine ((hsq t ht0).mul (hasDerivAt_besselJ_scaled μ ha ht0).1).congr_deriv ?_
    simp only [hv]; field_simp; ring
  have hvd : ∀ t : ℝ, 1 ≤ t →
      HasDerivAt v (((μ ^ 2 - 1 / 4) / (t : ℂ) ^ 2 - (a : ℂ) ^ 2) * u t) t := fun t ht => by
    have ht0 : 0 < t := one_pos.trans_le ht
    have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht0.ne'
    obtain ⟨d1, d2⟩ := hasDerivAt_besselJ_scaled μ ha ht0
    have d3 : HasDerivAt (fun t : ℝ => (μ + 1 / 2) / (t : ℂ)) (-(μ + 1 / 2) / (t : ℂ) ^ 2) t := by
      have := ((hasDerivAt_inv htc).const_mul (μ + 1 / 2)).comp_ofReal
      refine this.congr_deriv ?_
      field_simp
    refine ((hsq t ht0).mul ((d3.mul d1).sub (d2.const_mul (a : ℂ)))).congr_deriv ?_
    simp only [hu, Pi.sub_apply, Pi.mul_apply]
    field_simp
    ring
  have h := energy_bound ha hud hvd ht
  have h1 : u 1 = besselJ μ a := by simp [hu]
  have h2 : v 1 = (μ + 1 / 2) * besselJ μ a - a * besselJ (μ + 1) a := by simp [hv]
  rw [h1, h2] at h
  have h3 := (le_abs_self _).trans (hB μ (mem_closedBall_zero_iff.2 hμ))
  have h4 : (a * ‖u t‖) ^ 2 ≤ max B 0 := by
    have : 0 ≤ ‖v t‖ ^ 2 := by positivity
    calc (a * ‖u t‖) ^ 2 = a ^ 2 * ‖u t‖ ^ 2 := by ring
      _ ≤ _ := by linarith [le_max_left B 0]
  have h5 : a * ‖u t‖ ≤ √(max B 0) := Real.le_sqrt_of_sq_le h4
  have h6 : ‖u t‖ = t ^ (1 / 2 : ℝ) * ‖besselJ μ (a * t)‖ := by
    simp only [hu]
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg t), Real.sqrt_eq_rpow]
  rw [h6] at h5
  have hp : 0 < t ^ (1 / 2 : ℝ) := by positivity
  rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv, le_div_iff₀ hp, le_div_iff₀ ha]
  linarith

/-! ### Holomorphy of parametric integrals -/

/-- Holomorphy of `z ↦ ∫_S F(z, t)dt` under local domination; `F(·, t)` entire. -/
theorem differentiableOn_param_integral {S : Set ℝ} (hS : MeasurableSet S) {F : ℂ → ℝ → ℂ}
    {U : Set ℂ} (hU : IsOpen U) (hm : ∀ z, AEStronglyMeasurable (F z) (volume.restrict S))
    (hd : ∀ t ∈ S, Differentiable ℂ fun z => F z t)
    (hdom : ∀ z₀ ∈ U, ∃ δ > 0, ∃ g : ℝ → ℝ, IntegrableOn g S ∧
      ∀ z, ‖z - z₀‖ ≤ δ → ∀ t ∈ S, ‖F z t‖ ≤ g t) :
    DifferentiableOn ℂ (fun z => ∫ t in S, F z t) U := by
  have hD : ∀ z, ∀ t ∈ S, HasDerivAt (fun z => F z t) (deriv (fun z => F z t) z) z :=
    fun z t ht => (hd t ht z).hasDerivAt
  refine differentiableOn_integral_of_holo (F' := fun z t => deriv (fun z => F z t) z)
    (fun z _ => hm z) (fun z _ => aestronglyMeasurable_param_deriv (F := F)
      (F' := fun z t => deriv (fun z => F z t) z) z hm
        (ae_restrict_of_forall_mem hS fun t ht => hD z t ht)) ?_
  intro z₀ hz₀
  obtain ⟨r0, hr0, hball⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
  obtain ⟨δ, hδ, g, hg, hb⟩ := hdom z₀ hz₀
  have hmin : 0 < min r0 δ := lt_min hr0 hδ
  refine ⟨min r0 δ / 2, by positivity, (Metric.ball_subset_ball (by
    linarith [min_le_left r0 δ])).trans hball, g, hg, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem hS] with t ht z _ using hD z t ht
  · filter_upwards [ae_restrict_mem hS] with t ht z hz
    rw [mem_closedBall_iff_norm] at hz
    exact hb z (by linarith [min_le_right r0 δ]) t ht

/-! ### The Weber–Schafheitlin integrand -/

/-- `t^{−λ}J_μ(at)J_ν(bt)`. -/
noncomputable def wsIntegrand (a b : ℝ) (l μ ν : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (-l) * (besselJ μ (a * t) * besselJ ν (b * t))

/-- The integrated part. -/
noncomputable def wsPhi (a b : ℝ) (l μ ν : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (-l) * (b * (besselJ μ (a * t) * besselJ (ν + 1) (b * t)) -
    a * (besselJ (μ + 1) (a * t) * besselJ ν (b * t))) / ((b : ℂ) ^ 2 - (a : ℂ) ^ 2)

/-- The remaining integrand, `O(t^{−ℜλ−2})`. -/
noncomputable def wsRest (a b : ℝ) (l μ ν : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (-l - 1) * (b * (μ - ν - 1 - l) * (besselJ μ (a * t) * besselJ (ν + 1) (b * t)) -
    a * (ν - μ - 1 - l) * (besselJ (μ + 1) (a * t) * besselJ ν (b * t))) /
      ((b : ℂ) ^ 2 - (a : ℂ) ^ 2)

theorem ws_sq_sub_ne {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    (b : ℂ) ^ 2 - (a : ℂ) ^ 2 ≠ 0 := by
  rw [← ofReal_pow, ← ofReal_pow, ← ofReal_sub, ofReal_ne_zero, sub_ne_zero]
  exact fun h => hab ((sq_eq_sq₀ hb.le ha.le).1 h).symm

theorem hasDerivAt_wsPhi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (l μ ν : ℂ) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt (wsPhi a b l μ ν) (wsIntegrand a b l μ ν t + wsRest a b l μ ν t) t := by
  have hne := ws_sq_sub_ne ha hb hab
  have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  obtain ⟨x0, x1⟩ := hasDerivAt_besselJ_scaled μ ha ht
  obtain ⟨w0, w1⟩ := hasDerivAt_besselJ_scaled ν hb ht
  refine (((hasDerivAt_cpow_ofReal (-l) ht).mul (((x0.mul w1).const_mul (b : ℂ)).sub
    ((x1.mul w0).const_mul (a : ℂ)))).div_const _).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply, wsIntegrand, wsRest]
  rw [div_eq_iff hne, add_mul, div_mul_cancel₀ _ hne]
  rw [cpow_sub _ _ htc, cpow_one]
  field_simp
  ring

theorem continuousOn_besselJ_scaled (μ : ℂ) {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ => besselJ μ (a * t)) (Ioi 0) := fun _ ht =>
  (hasDerivAt_besselJ_scaled μ ha ht).1.continuousAt.continuousWithinAt

theorem continuousOn_wsIntegrand {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (l μ ν : ℂ) :
    ContinuousOn (wsIntegrand a b l μ ν) (Ioi 0) :=
  (show ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-l)) (Ioi 0) from fun _ ht =>
    (hasDerivAt_cpow_ofReal (-l) ht).continuousAt.continuousWithinAt).mul
    ((continuousOn_besselJ_scaled μ ha).mul (continuousOn_besselJ_scaled ν hb))

theorem continuousOn_wsRest {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (l μ ν : ℂ) :
    ContinuousOn (wsRest a b l μ ν) (Ioi 0) :=
  ((show ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-l - 1)) (Ioi 0) from fun _ ht =>
    (hasDerivAt_cpow_ofReal (-l - 1) ht).continuousAt.continuousWithinAt).mul
    ((continuousOn_const.mul ((continuousOn_besselJ_scaled μ ha).mul
      (continuousOn_besselJ_scaled (ν + 1) hb))).sub (continuousOn_const.mul
        ((continuousOn_besselJ_scaled (μ + 1) ha).mul
          (continuousOn_besselJ_scaled ν hb))))).div_const _

/-- Domination near `0`, locally uniform in `(λ, μ)`. -/
theorem exists_wsIntegrand_dom {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {l₀ μ₀ ν : ℂ}
    (h : l₀.re < (μ₀ + ν + 1).re) : ∃ δ > 0, ∃ g : ℝ → ℝ, IntegrableOn g (Ioc 0 1) ∧
      ∀ l μ : ℂ, ‖l - l₀‖ ≤ δ → ‖μ - μ₀‖ ≤ δ → ∀ t ∈ Ioc (0 : ℝ) 1,
        ‖wsIntegrand a b l μ ν t‖ ≤ g t := by
  rw [add_re, add_re, one_re] at h
  set δ := (μ₀.re + ν.re + 1 - l₀.re) / 4 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨A, hA0, hA⟩ := exists_besselJ_mul_ofReal_bound (z := (a : ℂ)) (ofReal_ne_zero.2 ha.ne')
    (ρ := ‖μ₀‖ + δ) (by positivity)
  obtain ⟨B, hB0, hB⟩ := exists_besselJ_mul_ofReal_bound (z := (b : ℂ)) (ofReal_ne_zero.2 hb.ne')
    (ρ := ‖ν‖) (norm_nonneg _)
  refine ⟨δ, hδ0, fun t => A * B * t ^ (-l₀.re + μ₀.re + ν.re - 2 * δ),
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by rw [hδ]; linarith))).const_mul _,
    fun l μ hl hμ t ht => ?_⟩
  have ht0 := ht.1
  have hμn : ‖μ‖ ≤ ‖μ₀‖ + δ := by
    have := norm_add_le (μ - μ₀) μ₀; rw [sub_add_cancel] at this; linarith
  have r1 := (abs_le.1 ((abs_re_le_norm (l - l₀)).trans hl)).2
  have r2 := (abs_le.1 ((abs_re_le_norm (μ - μ₀)).trans hμ)).1
  rw [sub_re] at r1 r2
  rw [wsIntegrand, norm_mul, norm_mul, norm_cpow_ofReal_pos ht.1, neg_re]
  calc _ ≤ t ^ (-l.re) * ((A * t ^ μ.re) * (B * t ^ ν.re)) := by
        gcongr
        · exact hA μ hμn t ht.1 ht.2
        · exact hB ν le_rfl t ht.1 ht.2
    _ = A * B * t ^ (-l.re + μ.re + ν.re) := by
        rw [Real.rpow_add ht.1, Real.rpow_add ht.1]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith)

/-- Domination at `∞`, locally uniform in `(λ, μ)`. -/
theorem exists_wsRest_dom {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {l₀ : ℂ} (μ₀ ν : ℂ)
    (h : -1 < l₀.re) : ∃ δ > 0, ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 1) ∧
      ∀ l μ : ℂ, ‖l - l₀‖ ≤ δ → ‖μ - μ₀‖ ≤ δ → ∀ t ∈ Ioi (1 : ℝ),
        ‖wsRest a b l μ ν t‖ ≤ g t := by
  set δ := (l₀.re + 1) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨A, hA0, hA⟩ := exists_norm_besselJ_uniform ha (‖μ₀‖ + δ + 1)
  obtain ⟨B, hB0, hB⟩ := exists_norm_besselJ_uniform hb (‖ν‖ + 1)
  set c := ‖μ₀‖ + δ + ‖ν‖ + 1 + (‖l₀‖ + δ) with hc
  have hc0 : 0 ≤ c := by positivity
  set D := ‖(b : ℂ) ^ 2 - (a : ℂ) ^ 2‖
  refine ⟨δ, hδ0, fun t => (b * c * (A * B) + a * c * (A * B)) / D * t ^ (-l₀.re + δ - 2),
    (integrableOn_Ioi_rpow_of_lt (by rw [hδ]; linarith) one_pos).const_mul _,
    fun l μ hl hμ t ht => ?_⟩
  have ht1 : (1 : ℝ) < t := ht
  have ht0 : 0 < t := one_pos.trans ht1
  have hμn : ‖μ‖ ≤ ‖μ₀‖ + δ := by
    have := norm_add_le (μ - μ₀) μ₀; rw [sub_add_cancel] at this; linarith
  have hln : ‖l‖ ≤ ‖l₀‖ + δ := by
    have := norm_add_le (l - l₀) l₀; rw [sub_add_cancel] at this; linarith
  have hμ1 : ‖μ + 1‖ ≤ ‖μ₀‖ + δ + 1 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have hν1 : ‖ν + 1‖ ≤ ‖ν‖ + 1 := (norm_add_le _ _).trans (by rw [norm_one])
  have r1 := (abs_le.1 ((abs_re_le_norm (l - l₀)).trans hl)).1
  rw [sub_re] at r1
  have c1 : ‖μ - ν - 1 - l‖ ≤ c := by
    have h1 := norm_sub_le (μ - ν - 1) l
    have h2 := norm_sub_le (μ - ν) 1
    have h3 := norm_sub_le μ ν
    rw [norm_one] at h2; linarith
  have c2 : ‖ν - μ - 1 - l‖ ≤ c := by
    have h1 := norm_sub_le (ν - μ - 1) l
    have h2 := norm_sub_le (ν - μ) 1
    have h3 := norm_sub_le ν μ
    rw [norm_one] at h2; linarith
  have hh : t ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ) = t ^ (-1 : ℝ) := by
    rw [← Real.rpow_add ht0]; norm_num
  have p1 : ‖besselJ μ (a * t) * besselJ (ν + 1) (b * t)‖ ≤ A * B * t ^ (-1 : ℝ) := by
    rw [norm_mul, ← hh]
    calc _ ≤ (A * t ^ (-(1 / 2) : ℝ)) * (B * t ^ (-(1 / 2) : ℝ)) := by
          gcongr
          · exact hA μ (by linarith) t ht1.le
          · exact hB _ hν1 t ht1.le
      _ = _ := by ring
  have p2 : ‖besselJ (μ + 1) (a * t) * besselJ ν (b * t)‖ ≤ A * B * t ^ (-1 : ℝ) := by
    rw [norm_mul, ← hh]
    calc _ ≤ (A * t ^ (-(1 / 2) : ℝ)) * (B * t ^ (-(1 / 2) : ℝ)) := by
          gcongr
          · exact hA _ hμ1 t ht1.le
          · exact hB ν (by linarith) t ht1.le
      _ = _ := by ring
  have e1 : (-l - 1).re = -l.re - 1 := by simp
  have hq : t ^ (-l.re - 1) * t ^ (-1 : ℝ) ≤ t ^ (-l₀.re + δ - 2) := by
    rw [← Real.rpow_add ht0]
    exact Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
  rw [wsRest, norm_div, norm_mul, norm_cpow_ofReal_pos ht0, e1]
  have hn : ‖(b : ℂ) * (μ - ν - 1 - l) * (besselJ μ (a * t) * besselJ (ν + 1) (b * t)) -
      a * (ν - μ - 1 - l) * (besselJ (μ + 1) (a * t) * besselJ ν (b * t))‖ ≤
      (b * c * (A * B) + a * c * (A * B)) * t ^ (-1 : ℝ) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul _ (_ * _), norm_mul (b : ℂ), norm_mul _ (besselJ (μ + 1) _ * _), norm_mul (a : ℂ),
      norm_real, norm_real, Real.norm_of_nonneg hb.le, Real.norm_of_nonneg ha.le]
    calc _ ≤ b * c * (A * B * t ^ (-1 : ℝ)) + a * c * (A * B * t ^ (-1 : ℝ)) := by gcongr
      _ = _ := by ring
  calc _ ≤ t ^ (-l.re - 1) * ((b * c * (A * B) + a * c * (A * B)) * t ^ (-1 : ℝ)) / D := by gcongr
    _ = (b * c * (A * B) + a * c * (A * B)) / D * (t ^ (-l.re - 1) * t ^ (-1 : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hq (by positivity)

/-! ### The value of the integral -/

/-- The value of `∫₀^∞ t^{−λ}J_μ(at)J_ν(bt)dt`, through absolutely convergent integrals. -/
noncomputable def wsValue (a b : ℝ) (l μ ν : ℂ) : ℂ :=
  (∫ t in Ioc (0 : ℝ) 1, wsIntegrand a b l μ ν t) - wsPhi a b l μ ν 1 -
    ∫ t in Ioi (1 : ℝ), wsRest a b l μ ν t

theorem integrableOn_wsIntegrand_head {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {l μ ν : ℂ}
    (h : l.re < (μ + ν + 1).re) : IntegrableOn (wsIntegrand a b l μ ν) (Ioc 0 1) := by
  obtain ⟨δ, hδ, g, hg, hgb⟩ := exists_wsIntegrand_dom ha hb h
  exact Integrable.mono' hg (((continuousOn_wsIntegrand ha hb l μ ν).mono
    Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
      hgb l μ (by simpa using hδ.le) (by simpa using hδ.le) t ht)

theorem integrableOn_wsRest {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {l : ℂ} (μ ν : ℂ)
    (h : -1 < l.re) : IntegrableOn (wsRest a b l μ ν) (Ioi 1) := by
  obtain ⟨δ, hδ, g, hg, hgb⟩ := exists_wsRest_dom ha hb μ ν h
  exact Integrable.mono' hg (((continuousOn_wsRest ha hb l μ ν).mono
    (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      hgb l μ (by simpa using hδ.le) (by simpa using hδ.le) t ht)

theorem tendsto_wsPhi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {l : ℂ} (μ ν : ℂ) (h : -1 < l.re) :
    Tendsto (wsPhi a b l μ ν) atTop (𝓝 0) := by
  obtain ⟨A, hA0, hA⟩ := exists_norm_besselJ_uniform ha (‖μ‖ + 1)
  obtain ⟨B, hB0, hB⟩ := exists_norm_besselJ_uniform hb (‖ν‖ + 1)
  set D := ‖(b : ℂ) ^ 2 - (a : ℂ) ^ 2‖
  have hμ1 : ‖μ + 1‖ ≤ ‖μ‖ + 1 := (norm_add_le _ _).trans (by rw [norm_one])
  have hν1 : ‖ν + 1‖ ≤ ‖ν‖ + 1 := (norm_add_le _ _).trans (by rw [norm_one])
  refine squeeze_zero_norm' (a := fun t : ℝ => (b * (A * B) + a * (A * B)) / D *
    t ^ (-(l.re + 1))) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : 0 < t := one_pos.trans_le ht
    have hh : t ^ (-(l.re + 1)) = t ^ (-l.re) * (t ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ)) := by
      rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]; congr 1; ring
    rw [wsPhi, norm_div, norm_mul, norm_cpow_ofReal_pos ht0, neg_re, hh]
    have hn : ‖(b : ℂ) * (besselJ μ (a * t) * besselJ (ν + 1) (b * t)) -
        a * (besselJ (μ + 1) (a * t) * besselJ ν (b * t))‖ ≤
        b * ((A * t ^ (-(1 / 2) : ℝ)) * (B * t ^ (-(1 / 2) : ℝ))) +
          a * ((A * t ^ (-(1 / 2) : ℝ)) * (B * t ^ (-(1 / 2) : ℝ))) := by
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_mul]
      rw [norm_real, norm_real, Real.norm_of_nonneg hb.le, Real.norm_of_nonneg ha.le]
      gcongr
      · exact hA μ (by linarith) t ht
      · exact hB _ hν1 t ht
      · exact hA _ hμ1 t ht
      · exact hB ν (by linarith) t ht
    calc _ ≤ t ^ (-l.re) * (b * ((A * t ^ (-(1 / 2) : ℝ)) * (B * t ^ (-(1 / 2) : ℝ))) +
          a * ((A * t ^ (-(1 / 2) : ℝ)) * (B * t ^ (-(1 / 2) : ℝ)))) / D := by gcongr
      _ = _ := by ring
  · simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < l.re + 1)).const_mul
      ((b * (A * B) + a * (A * B)) / D)

/-- `∫₀^R t^{−λ}J_μ(at)J_ν(bt)dt → wsValue` for `a ≠ b`, `−1 < ℜλ < ℜ(μ + ν + 1)`. -/
theorem tendsto_integral_ws {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) {l μ ν : ℂ}
    (h0 : -1 < l.re) (h1 : l.re < (μ + ν + 1).re) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, wsIntegrand a b l μ ν t) atTop
      (𝓝 (wsValue a b l μ ν)) := by
  have hr := integrableOn_wsRest ha hb μ ν h0
  have hlim := (((tendsto_wsPhi ha hb μ ν h0).sub_const (wsPhi a b l μ ν 1)).sub
    (intervalIntegral_tendsto_integral_Ioi 1 hr tendsto_id)).const_add
      (∫ t in Ioc (0 : ℝ) 1, wsIntegrand a b l μ ν t)
  have hval : (∫ t in Ioc (0 : ℝ) 1, wsIntegrand a b l μ ν t) + (0 - wsPhi a b l μ ν 1 -
      ∫ t in Ioi (1 : ℝ), wsRest a b l μ ν t) = wsValue a b l μ ν := by rw [wsValue]; ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hsub : uIcc 1 R ⊆ Ioi 0 := fun t ht => by
    rw [uIcc_of_le hR] at ht; exact one_pos.trans_le ht.1
  have i0 : IntervalIntegrable (wsIntegrand a b l μ ν) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      (integrableOn_wsIntegrand_head ha hb h1)
  have i1 : IntervalIntegrable (wsIntegrand a b l μ ν) volume 1 R :=
    ((continuousOn_wsIntegrand ha hb l μ ν).mono hsub).intervalIntegrable
  have i2 : IntervalIntegrable (wsRest a b l μ ν) volume 1 R :=
    ((continuousOn_wsRest ha hb l μ ν).mono hsub).intervalIntegrable
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hasDerivAt_wsPhi ha hb hab l μ ν (hsub ht)) (i1.add i2)
  rw [intervalIntegral.integral_add i1 i2] at h2
  rw [← intervalIntegral.integral_add_adjacent_intervals i0 i1,
    intervalIntegral.integral_of_le zero_le_one]
  simp only [id]
  linear_combination -h2

theorem wsValue_swap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) {l μ ν : ℂ}
    (h0 : -1 < l.re) (h1 : l.re < (μ + ν + 1).re) :
    wsValue a b l μ ν = wsValue b a l ν μ := by
  refine tendsto_nhds_unique (tendsto_integral_ws ha hb hab h0 h1)
    ((tendsto_integral_ws hb ha hab.symm h0 (by rwa [add_comm ν μ])).congr fun R => ?_)
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [wsIntegrand]; ring

theorem differentiable_besselJ_scaled_nu {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (k : ℂ) :
    Differentiable ℂ fun μ : ℂ => besselJ (μ + k) (a * t) :=
  (dlmf_10_2_2_entire_nu (mul_ne_zero (ofReal_ne_zero.2 ha.ne') (ofReal_ne_zero.2 ht.ne'))).comp
    (differentiable_id.add_const k)

/-- `wsValue` is holomorphic in `μ` on `ℜμ > ℜ(λ − ν − 1)`. -/
theorem differentiableOn_wsValue_mu {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {l : ℂ} (ν : ℂ)
    (h0 : -1 < l.re) :
    DifferentiableOn ℂ (fun μ => wsValue a b l μ ν) {μ | l.re < (μ + ν + 1).re} := by
  have hU : IsOpen {μ : ℂ | l.re < (μ + ν + 1).re} :=
    isOpen_lt continuous_const (by fun_prop)
  have d0 : ∀ t : ℝ, 0 < t → Differentiable ℂ fun μ : ℂ => besselJ μ (a * t) := fun t ht => by
    simpa using differentiable_besselJ_scaled_nu ha ht 0
  have d1 : ∀ t : ℝ, 0 < t → Differentiable ℂ fun μ : ℂ => besselJ (μ + 1) (a * t) := fun t ht =>
    differentiable_besselJ_scaled_nu ha ht 1
  have dc : ∀ c : ℂ, Differentiable ℂ fun μ : ℂ => μ + c := fun c => by fun_prop
  have hH := differentiableOn_param_integral (S := Ioc 0 1) measurableSet_Ioc
    (F := fun μ t => wsIntegrand a b l μ ν t) hU
    (fun μ => ((continuousOn_wsIntegrand ha hb l μ ν).mono
      Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
    (fun t ht => ((d0 t ht.1).mul_const _).const_mul _) (fun μ₀ hμ₀ => by
      obtain ⟨δ, hδ, g, hg, hgb⟩ := exists_wsIntegrand_dom ha hb hμ₀
      exact ⟨δ, hδ, g, hg, fun μ hμ t ht => hgb l μ (by simpa using hδ.le) hμ t ht⟩)
  have hR := differentiableOn_param_integral (S := Ioi 1) measurableSet_Ioi
    (F := fun μ t => wsRest a b l μ ν t) hU
    (fun μ => ((continuousOn_wsRest ha hb l μ ν).mono
      (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
    (fun t ht => by
      have ht0 : (0 : ℝ) < t := one_pos.trans ht
      exact ((((((by fun_prop : Differentiable ℂ fun μ : ℂ => (b : ℂ) * (μ - ν - 1 - l)).mul
        ((d0 t ht0).mul_const _)).sub ((by fun_prop : Differentiable ℂ fun μ : ℂ =>
          (a : ℂ) * (ν - μ - 1 - l)).mul ((d1 t ht0).mul_const _))).const_mul _)).div_const _))
    (fun μ₀ _ => by
      obtain ⟨δ, hδ, g, hg, hgb⟩ := exists_wsRest_dom ha hb μ₀ ν h0
      exact ⟨δ, hδ, g, hg, fun μ hμ t ht => hgb l μ (by simpa using hδ.le) hμ t ht⟩)
  have hP : Differentiable ℂ fun μ : ℂ => wsPhi a b l μ ν 1 :=
    ((((d0 1 one_pos).mul_const _).const_mul _).sub
      (((d1 1 one_pos).mul_const _).const_mul _)).const_mul _ |>.div_const _
  exact (hH.sub hP.differentiableOn).sub hR

/-- `wsValue` is holomorphic in `λ` on `−1 < ℜλ < ℜ(μ + ν + 1)`. -/
theorem differentiableOn_wsValue_lam {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (μ ν : ℂ) :
    DifferentiableOn ℂ (fun l => wsValue a b l μ ν) {l | -1 < l.re ∧ l.re < (μ + ν + 1).re} := by
  have hU : IsOpen {l : ℂ | -1 < l.re ∧ l.re < (μ + ν + 1).re} :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have dp : ∀ (k : ℂ) (t : ℝ), 0 < t → Differentiable ℂ fun l : ℂ => (t : ℂ) ^ (-l - k) :=
    fun k t ht => (by fun_prop : Differentiable ℂ fun l : ℂ => -l - k).const_cpow
      (Or.inl (ofReal_ne_zero.2 ht.ne'))
  have dp0 : ∀ t : ℝ, 0 < t → Differentiable ℂ fun l : ℂ => (t : ℂ) ^ (-l) := fun t ht => by
    simpa using dp 0 t ht
  have hH := differentiableOn_param_integral (S := Ioc 0 1) measurableSet_Ioc
    (F := fun l t => wsIntegrand a b l μ ν t) hU
    (fun l => ((continuousOn_wsIntegrand ha hb l μ ν).mono
      Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
    (fun t ht => (dp0 t ht.1).mul_const _) (fun l₀ hl₀ => by
      obtain ⟨δ, hδ, g, hg, hgb⟩ := exists_wsIntegrand_dom ha hb hl₀.2
      exact ⟨δ, hδ, g, hg, fun l hl t ht => hgb l μ hl (by simpa using hδ.le) t ht⟩)
  have hR := differentiableOn_param_integral (S := Ioi 1) measurableSet_Ioi
    (F := fun l t => wsRest a b l μ ν t) hU
    (fun l => ((continuousOn_wsRest ha hb l μ ν).mono
      (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
    (fun t ht => ((dp 1 t (one_pos.trans ht)).mul ((((by fun_prop : Differentiable ℂ fun l : ℂ =>
      (b : ℂ) * (μ - ν - 1 - l)).mul_const _).sub ((by fun_prop : Differentiable ℂ fun l : ℂ =>
        (a : ℂ) * (ν - μ - 1 - l)).mul_const _)))).div_const _)
    (fun l₀ hl₀ => by
      obtain ⟨δ, hδ, g, hg, hgb⟩ := exists_wsRest_dom ha hb μ ν hl₀.1
      exact ⟨δ, hδ, g, hg, fun l hl t ht => hgb l μ hl (by simpa using hδ.le) t ht⟩)
  have hP : Differentiable ℂ fun l : ℂ => wsPhi a b l μ ν 1 :=
    ((dp0 1 one_pos).mul_const _).div_const _
  exact (hH.sub hP.differentiableOn).sub hR

end Azurite.DLMF
