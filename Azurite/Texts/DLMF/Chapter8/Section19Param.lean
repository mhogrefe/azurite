/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section19Real

@[expose] public section

/-!
# DLMF 8.19.4, 8.19.6, 8.19.15

* **8.19.6** (`dlmf_8_19_6`): `E_p(0) = 1/(p − 1)`, `ℜp > 1`. The definition 8.19.1 gives a junk
  value at `z = 0`; the statement is the value of the integral 8.19.3 at `z = 0` and the limit of
  `E_p(z)` as `z → 0` in `ℜz > 0`.
* **8.19.15** (`dlmf_8_19_15`): `∂ʲE_p(z)/∂pʲ = (−1)ʲ ∫_1^∞ (ln t)ʲ t^{−p} e^{−zt} dt`, `ℜz > 0`,
  by differentiation under the integral sign in 8.19.3.
* **8.19.4** (`dlmf_8_19_4`): `E_p(z) = (z^{p−1} e^{−z}/Γ(p)) ∫_0^∞ t^{p−1} e^{−zt}/(1 + t) dt`,
  `ℜz > 0`, `ℜp > 0`: 8.6.4 gives `E_p(z) = (e^{−z}/Γ(p)) ∫_0^∞ t^{p−1} e^{−t}/(z + t) dt`
  (`genExpIntE_stieltjes`, all `|ph z| < π`); for `z > 0` substitute `t = zs`, then continue
  analytically.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### 8.19.6 -/

theorem norm_genExp_integrand (p z : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖cexp (-(z * t)) / (t : ℂ) ^ p‖ = Real.exp (-(z.re * t)) * t ^ (-p.re) := by
  rw [norm_div, Complex.norm_exp, norm_cpow_eq_rpow_re_of_pos ht, Real.rpow_neg ht.le,
    div_eq_mul_inv]
  simp

theorem aestronglyMeasurable_genExp_integrand (p z : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => cexp (-(z * t)) / (t : ℂ) ^ p)
      (volume.restrict (Ioi 1)) := by
  refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
  have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
  have hc : ContinuousAt (fun t : ℝ => (t : ℂ)) t := continuous_ofReal.continuousAt
  refine ContinuousAt.continuousWithinAt (ContinuousAt.div (by fun_prop)
    (hc.cpow continuousAt_const (ofReal_mem_slitPlane.2 ht0)) ?_)
  rw [Ne, cpow_eq_zero_iff]
  exact fun h => (ofReal_ne_zero.2 ht0.ne') h.1

/-- **DLMF 8.19.6**: `E_p(0) = 1/(p − 1)`, `ℜp > 1`: the integral 8.19.3 at `z = 0`, and the limit
of `E_p(z)` as `z → 0` in the right half-plane. -/
theorem dlmf_8_19_6 {p : ℂ} (hp : 1 < p.re) :
    ∫ t in Ioi (1 : ℝ), cexp (-((0 : ℂ) * t)) / (t : ℂ) ^ p = 1 / (p - 1) ∧
      Tendsto (fun z => genExpIntE p z) (𝓝[{z : ℂ | 0 < z.re}] 0) (𝓝 (1 / (p - 1))) := by
  have hval : ∫ t in Ioi (1 : ℝ), cexp (-((0 : ℂ) * t)) / (t : ℂ) ^ p = 1 / (p - 1) := by
    have h := integral_Ioi_cpow_of_lt (a := -p) (by simp; linarith) one_pos
    have hp1 : p - 1 ≠ 0 := fun h0 => by
      have := congrArg re h0; simp at this; linarith
    have e : ∀ t : ℝ, cexp (-((0 : ℂ) * t)) / (t : ℂ) ^ p = (t : ℂ) ^ (-p) := fun t => by
      rw [zero_mul, neg_zero, Complex.exp_zero, cpow_neg, one_div]
    simp only [e]
    rw [h]
    simp only [ofReal_one, one_cpow]
    have hp1' : -p + 1 ≠ 0 := fun h0 => hp1 (by linear_combination -h0)
    field_simp
    ring
  refine ⟨hval, ?_⟩
  rw [← hval]
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi (1 : ℝ))) (l := 𝓝[{z : ℂ | 0 < z.re}] 0)
    (F := fun (z : ℂ) (t : ℝ) => cexp (-(z * t)) / (t : ℂ) ^ p)
    (f := fun t : ℝ => cexp (-((0 : ℂ) * t)) / (t : ℂ) ^ p)
    (fun t : ℝ => t ^ (-p.re))
    (Eventually.of_forall fun z => aestronglyMeasurable_genExp_integrand p z)
    (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
      have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
      rw [norm_genExp_integrand p z ht0]
      have h1 : Real.exp (-(z.re * t)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hz' : (0 : ℝ) < z.re := hz
        nlinarith
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) h1)
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos)
    (ae_of_all _ fun t => by
      have hc : Continuous fun z : ℂ => cexp (-(z * t)) / (t : ℂ) ^ p := by fun_prop
      exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (dlmf_8_19_3 p hz).symm

/-! ### 8.19.15 -/

/-- `∫_1^∞ (ln t)ʲ t^{−p} e^{−zt} dt`. -/
noncomputable def genExpLogInt (j : ℕ) (p z : ℂ) : ℂ :=
  ∫ t in Ioi (1 : ℝ), ((Real.log t : ℝ) : ℂ) ^ j * (t : ℂ) ^ (-p) * cexp (-(z * t))

theorem norm_genExpLog_integrand (j : ℕ) (p z : ℂ) {t : ℝ} (ht : 1 < t) :
    ‖((Real.log t : ℝ) : ℂ) ^ j * (t : ℂ) ^ (-p) * cexp (-(z * t))‖ =
      Real.log t ^ j * t ^ (-p.re) * Real.exp (-(z.re * t)) := by
  have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg ht.le), norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_exp]
  simp

theorem genExpLog_bound (j : ℕ) {q c : ℝ} {t : ℝ} (ht : 1 < t) :
    Real.log t ^ j * t ^ (-q) * Real.exp (-(c * t)) ≤
      Real.exp (-(c * t)) * t ^ (-(q - j)) := by
  have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
  have hlog : Real.log t ≤ t := (Real.log_le_sub_one_of_pos ht0).trans (by linarith)
  have h1 : Real.log t ^ j ≤ t ^ j := pow_le_pow_left₀ (Real.log_nonneg ht.le) hlog j
  have e : t ^ (-(q - j)) = t ^ j * t ^ (-q) := by
    rw [show -(q - (j : ℝ)) = (j : ℝ) + -q by ring, Real.rpow_add ht0, Real.rpow_natCast]
  rw [e]
  have h2 : 0 ≤ t ^ (-q) := Real.rpow_nonneg ht0.le _
  have h3 := (Real.exp_pos (-(c * t))).le
  calc Real.log t ^ j * t ^ (-q) * Real.exp (-(c * t))
      ≤ t ^ j * t ^ (-q) * Real.exp (-(c * t)) := by gcongr
    _ = _ := by ring

theorem aestronglyMeasurable_genExpLog (j : ℕ) (p z : ℂ) :
    AEStronglyMeasurable
      (fun t : ℝ => ((Real.log t : ℝ) : ℂ) ^ j * (t : ℂ) ^ (-p) * cexp (-(z * t)))
      (volume.restrict (Ioi 1)) := by
  refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
  have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
  have hc : ContinuousAt (fun t : ℝ => (t : ℂ)) t := continuous_ofReal.continuousAt
  have hl : ContinuousAt (fun t : ℝ => ((Real.log t : ℝ) : ℂ)) t :=
    continuous_ofReal.continuousAt.comp (Real.continuousAt_log ht0.ne')
  exact (((hl.pow j).mul (hc.cpow continuousAt_const (ofReal_mem_slitPlane.2 ht0))).mul
    (by fun_prop)).continuousWithinAt

theorem integrableOn_genExpLog (j : ℕ) (p : ℂ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => ((Real.log t : ℝ) : ℂ) ^ j * (t : ℂ) ^ (-p) * cexp (-(z * t)))
      (Ioi 1) := by
  refine (integrableOn_genExpIntR (p.re - j) hz).mono' (aestronglyMeasurable_genExpLog j p z) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
  rw [norm_genExpLog_integrand j p z ht]
  exact genExpLog_bound j ht

theorem hasDerivAt_genExpLogInt (j : ℕ) {z : ℂ} (hz : 0 < z.re) (p₀ : ℂ) :
    HasDerivAt (fun p => genExpLogInt j p z) (-genExpLogInt (j + 1) p₀ z) p₀ := by
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 1))
    (F := fun (p : ℂ) (t : ℝ) => ((Real.log t : ℝ) : ℂ) ^ j * (t : ℂ) ^ (-p) * cexp (-(z * t)))
    (F' := fun (p : ℂ) (t : ℝ) =>
      -(((Real.log t : ℝ) : ℂ) ^ (j + 1) * (t : ℂ) ^ (-p) * cexp (-(z * t))))
    (bound := fun t => Real.exp (-(z.re * t)) * t ^ (-(p₀.re - 1 - (j + 1 : ℕ)))) (x₀ := p₀)
    (Metric.ball_mem_nhds p₀ one_pos)
    (Eventually.of_forall fun p => aestronglyMeasurable_genExpLog j p z)
    (integrableOn_genExpLog j p₀ hz)
    (aestronglyMeasurable_genExpLog (j + 1) p₀ z).neg
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht p hp => by
      have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
      rw [norm_neg, norm_genExpLog_integrand (j + 1) p z ht]
      have hre : p₀.re - 1 ≤ p.re := by
        have := (Complex.abs_re_le_norm (p - p₀)).trans_lt (by rwa [← dist_eq_norm])
        rw [sub_re, abs_lt] at this
        linarith [this.1]
      refine le_trans ?_ (genExpLog_bound (j + 1) (q := p₀.re - 1) ht)
      have h1 : t ^ (-p.re) ≤ t ^ (-(p₀.re - 1)) :=
        Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)
      have h2 : 0 ≤ Real.log t ^ (j + 1) := pow_nonneg (Real.log_nonneg ht.le) _
      gcongr))
    (integrableOn_genExpIntR _ hz)
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht p _ => by
      have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
      have ht0' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht0.ne'
      have h1 : HasDerivAt (fun p : ℂ => (t : ℂ) ^ (-p)) ((t : ℂ) ^ (-p) * log t * (-1)) p :=
        ((hasDerivAt_id p).neg).const_cpow (Or.inl ht0')
      have h2 := (h1.const_mul (((Real.log t : ℝ) : ℂ) ^ j)).mul_const (cexp (-(z * t)))
      refine h2.congr_deriv ?_
      rw [← ofReal_log ht0.le, pow_succ]
      ring))
  have h := key.2
  rw [integral_neg] at h
  exact h

/-- **DLMF 8.19.15**: `∂ʲE_p(z)/∂pʲ = (−1)ʲ ∫_1^∞ (ln t)ʲ t^{−p} e^{−zt} dt`, `ℜz > 0`
(also for `j = 0`, which is 8.19.3). -/
theorem dlmf_8_19_15 (j : ℕ) {z : ℂ} (hz : 0 < z.re) (p : ℂ) :
    iteratedDeriv j (fun q => genExpIntE q z) p = (-1) ^ j * genExpLogInt j p z := by
  have hfun : ∀ j : ℕ, iteratedDeriv j (fun q => genExpIntE q z) =
      fun q => (-1) ^ j * genExpLogInt j q z := by
    intro j
    induction j with
    | zero =>
      funext q
      rw [iteratedDeriv_zero, dlmf_8_19_3 q hz, genExpLogInt, pow_zero, one_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      rw [pow_zero, one_mul, cpow_neg, div_eq_mul_inv, mul_comm]
    | succ j ih =>
      funext q
      rw [iteratedDeriv_succ, ih]
      have h := (hasDerivAt_genExpLogInt j hz q).const_mul ((-1 : ℂ) ^ j)
      rw [h.deriv, pow_succ]
      ring
  rw [hfun j]

/-! ### 8.19.4 -/

/-- `E_p(z) = (e^{−z}/Γ(p)) ∫_0^∞ t^{p−1} e^{−t}/(z + t) dt`, `ℜp > 0`, `|ph z| < π` (8.6.4). -/
theorem genExpIntE_stieltjes {p : ℂ} (hp : 0 < p.re) {z : ℂ} (hz : z ∈ slitPlane) :
    genExpIntE p z = cexp (-z) / Gamma p *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (p - 1) * cexp (-(t : ℂ)) / (z + t) := by
  have hz0 := slitPlane_ne_zero hz
  have h := dlmf_8_6_4 (a := 1 - p) (by simp; linarith) hz
  simp only [show (1 : ℂ) - (1 - p) = p by ring, show -(1 - p) = p - 1 by ring] at h
  rw [genExpIntE, h]
  have hc := cpow_sub_one_mul_cpow_one_sub hz0 p
  linear_combination (cexp (-z) / Gamma p *
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (p - 1) * cexp (-(t : ℂ)) / (z + t)) * hc

theorem genExp_stieltjes_scale (p : ℂ) {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (p - 1) * cexp (-(t : ℂ)) / ((x : ℂ) + t) =
      (x : ℂ) ^ (p - 1) *
        ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (p - 1) * cexp (-((x : ℂ) * s)) / (1 + s) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have h := integral_comp_mul_left_Ioi
    (fun t : ℝ => (t : ℂ) ^ (p - 1) * cexp (-(t : ℂ)) / ((x : ℂ) + t)) 0 hx
  rw [mul_zero] at h
  have h' : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (p - 1) * cexp (-(t : ℂ)) / ((x : ℂ) + t) =
      (x : ℂ) * ∫ s in Ioi (0 : ℝ), ((x * s : ℝ) : ℂ) ^ (p - 1) * cexp (-((x * s : ℝ) : ℂ)) /
        ((x : ℂ) + (x * s : ℝ)) := by
    rw [h, real_smul, ← mul_assoc]
    push_cast
    rw [mul_inv_cancel₀ hx0, one_mul]
  rw [h', ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
  have h1s : (1 : ℂ) + s ≠ 0 := by
    have : (0 : ℝ) < 1 + s := by linarith
    exact_mod_cast this.ne'
  push_cast
  rw [mul_cpow_ofReal_nonneg hx.le hs0]
  field_simp

theorem norm_one_add_ofReal_inv_le {s : ℝ} (hs : 0 < s) : ‖((1 : ℂ) + s)⁻¹‖ ≤ 1 := by
  have h : ((1 : ℂ) + s) = ((1 + s : ℝ) : ℂ) := by push_cast; ring
  rw [h, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  exact inv_le_one_of_one_le₀ (by linarith)

theorem differentiableAt_genExpJ {p : ℂ} (hp : 0 < p.re) {z₀ : ℂ} (hz : 0 < z₀.re) :
    DifferentiableAt ℂ (fun z : ℂ =>
      ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (p - 1) * cexp (-(z * s)) / (1 + s)) z₀ := by
  set ε := z₀.re / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  have hre : ∀ z ∈ Metric.ball z₀ ε, ε < z.re := fun z hz' => by
    have := (Complex.abs_re_le_norm (z - z₀)).trans_lt (by rwa [← dist_eq_norm])
    rw [sub_re, abs_lt] at this
    linarith [this.1]
  have hcont : ∀ (q z : ℂ), ContinuousOn
      (fun s : ℝ => (s : ℂ) ^ (q - 1) * cexp (-(z * s)) / (1 + s)) (Ioi 0) := by
    intro q z s hs
    have hs0 : (0 : ℝ) < s := hs
    have hc : ContinuousAt (fun t : ℝ => (t : ℂ)) s := continuous_ofReal.continuousAt
    have h1s : (1 : ℂ) + s ≠ 0 := by
      have : (0 : ℝ) < 1 + s := by linarith
      exact_mod_cast this.ne'
    exact (((hc.cpow continuousAt_const (ofReal_mem_slitPlane.2 hs0)).mul (by fun_prop)).div
      (by fun_prop) h1s).continuousWithinAt
  have hbd : ∀ (q z : ℂ) (s : ℝ), 0 < s → ‖(s : ℂ) ^ (q - 1) * cexp (-(z * s)) / (1 + s)‖ ≤
      s ^ (q.re - 1) * Real.exp (-(z.re * s)) := by
    intro q z s hs
    rw [div_eq_mul_inv, norm_mul, norm_cpow_mul_cexp_neg hs]
    exact mul_le_of_le_one_right (by positivity) (norm_one_add_ofReal_inv_le hs)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun (z : ℂ) (s : ℝ) => (s : ℂ) ^ (p - 1) * cexp (-(z * s)) / (1 + s))
    (F' := fun (z : ℂ) (s : ℝ) => -((s : ℂ) ^ (p + 1 - 1) * cexp (-(z * s)) / (1 + s)))
    (bound := fun s => s ^ ((p + 1).re - 1) * Real.exp (-(ε * s))) (x₀ := z₀)
    (Metric.ball_mem_nhds z₀ hε)
    (Eventually.of_forall fun z => (hcont p z).aestronglyMeasurable measurableSet_Ioi)
    ((integrableOn_rpow_mul_exp_neg_mul (s := p.re - 1) (by linarith) hz).mono'
      ((hcont p z₀).aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs => hbd p z₀ s hs)))
    ((hcont (p + 1) z₀).aestronglyMeasurable measurableSet_Ioi).neg
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs z hz' => by
      have hs0 : (0 : ℝ) < s := hs
      rw [norm_neg]
      refine (hbd (p + 1) z s hs0).trans ?_
      have := hre z hz'
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg hs0.le _)
      nlinarith))
    (integrableOn_rpow_mul_exp_neg_mul (by simp; linarith) hε)
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs z _ => by
      have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hs)
      have h1 : HasDerivAt (fun z : ℂ => -(z * s)) (-(s : ℂ)) z := by
        have := ((hasDerivAt_id z).mul_const (s : ℂ)).neg
        exact this.congr_deriv (by simp)
      refine ((h1.cexp.const_mul ((s : ℂ) ^ (p - 1))).div_const ((1 : ℂ) + s)).congr_deriv ?_
      rw [show p + 1 - 1 = (p - 1) + 1 by ring, cpow_add _ _ hs0, cpow_one]
      ring))
  exact key.2.differentiableAt

/-- **DLMF 8.19.4**: `E_p(z) = (z^{p−1} e^{−z}/Γ(p)) ∫_0^∞ t^{p−1} e^{−zt}/(1 + t) dt`,
`ℜz > 0`, `ℜp > 0`. -/
theorem dlmf_8_19_4 {p : ℂ} (hp : 0 < p.re) {z : ℂ} (hz : 0 < z.re) :
    genExpIntE p z = z ^ (p - 1) * cexp (-z) / Gamma p *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (p - 1) * cexp (-(z * t)) / (1 + t) := by
  set U : Set ℂ := {w | 0 < w.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hF : AnalyticOnNhd ℂ (fun z : ℂ => genExpIntE p z) U :=
    DifferentiableOn.analyticOnNhd (fun w hw =>
      (dlmf_8_19_13 p (Or.inl hw)).differentiableAt.differentiableWithinAt) hUo
  have hG : AnalyticOnNhd ℂ (fun z : ℂ => z ^ (p - 1) * cexp (-z) / Gamma p *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (p - 1) * cexp (-(z * t)) / (1 + t)) U :=
    DifferentiableOn.analyticOnNhd (fun w hw => by
      have hw' : w ∈ slitPlane := Or.inl hw
      exact ((((differentiableAt_id.cpow_const hw').mul (by fun_prop)).div_const _).mul
        (differentiableAt_genExpJ hp hw)).differentiableWithinAt) hUo
  refine eqOn_of_eq_on_pos_reals hF hG (convex_halfSpace_re_gt 0).isPreconnected hUo
    (by simp [hU]) (fun x hx _ => ?_) hz
  show genExpIntE p x = _
  rw [genExpIntE_stieltjes hp (ofReal_mem_slitPlane.2 hx), genExp_stieltjes_scale p hx]
  ring

end Azurite.DLMF
