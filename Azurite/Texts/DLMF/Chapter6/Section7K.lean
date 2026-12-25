/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter6.Section7Aux
public import Azurite.Texts.DLMF.Chapter10.Section32Prod

@[expose] public section

/-!
# DLMF 6.7.15, 6.7.16

`f(z) = 2∫₀^∞ K₀(2√(zt)) cos t dt`, `g(z) = 2∫₀^∞ K₀(2√(zt)) sin t dt`, `|ph z| < π`.

For `z = x > 0`: `2K₀(2√(xt)) = ∫₀^∞ exp(−s − xt/s) ds/s` (10.32.10), Fubini, and the Laplace integrals 6.7.13,
6.7.14. Then continuation, with `|K₀(2√(zt))| ≤ K₀(2√t ℜ√z)`.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- `exp(−s − xt/s)/s`. -/
noncomputable def auxKer (x t s : ℝ) : ℝ := Real.exp (-s - x * t / s) / s

theorem two_mul_besselK_zero_sqrt {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    ∫ s in Ioi (0 : ℝ), ((auxKer x t s : ℝ) : ℂ) = 2 * besselK 0 ((2 * √(x * t) : ℝ) : ℂ) := by
  have hr : 0 < √(x * t) := Real.sqrt_pos.2 (by positivity)
  have hr2 : √(x * t) * √(x * t) = x * t := Real.mul_self_sqrt (by positivity)
  have h := integral_cpow_mul_exp_add_inv (x := 2 * √(x * t)) (by positivity) hr 0
  rw [cpow_zero, mul_one] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hsc : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hs)
  have hrc : ((√(x * t) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have e : ∀ q : ℝ, (q : ℂ) ≠ 0 → -(((2 * q : ℝ) : ℂ) / 2 * (s / (q : ℂ) + (q : ℂ) / s)) =
      ((-s - q * q / s : ℝ) : ℂ) := fun q hq => by push_cast; field_simp; ring
  simp only [auxKer]
  rw [e _ hrc, hr2, zero_sub, cpow_neg_one, ofReal_div, ofReal_exp, div_eq_mul_inv, mul_comm]

theorem integrable_auxKer {x : ℝ} (hx : 0 < x) : Integrable (Function.uncurry fun t s : ℝ => auxKer x t s)
    ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hm : AEStronglyMeasurable (Function.uncurry fun t s : ℝ => auxKer x t s)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    refine Measurable.aestronglyMeasurable ?_
    unfold auxKer Function.uncurry; fun_prop
  have hin : ∀ s ∈ Ioi (0 : ℝ), IntegrableOn (fun t : ℝ => auxKer x t s) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), ‖auxKer x t s‖ = 1 / x * Real.exp (-s) := fun s hs => by
    have hs' : (0 : ℝ) < s := hs
    have hneg : -(x / s) < 0 := by have : 0 < x / s := by positivity
                                   linarith
    have e : ∀ t : ℝ, auxKer x t s = Real.exp (-s) / s * Real.exp (-(x / s) * t) := fun t => by
      rw [auxKer, sub_eq_add_neg, Real.exp_add]
      rw [show -(x * t / s) = -(x / s) * t by ring]; ring
    have hi := (integrableOn_exp_mul_Ioi hneg 0).const_mul (Real.exp (-s) / s)
    constructor
    · exact IntegrableOn.congr_fun hi (fun t _ => (e t).symm) measurableSet_Ioi
    · have e2 : ∀ t : ℝ, ‖auxKer x t s‖ = Real.exp (-s) / s * Real.exp (-(x / s) * t) := fun t => by
        rw [Real.norm_of_nonneg (by unfold auxKer; positivity), e]
      simp only [e2]
      rw [integral_const_mul, integral_exp_mul_Ioi hneg 0, mul_zero, Real.exp_zero]
      field_simp
  rw [integrable_prod_iff' hm]
  refine ⟨(ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => (hin s hs).1), ?_⟩
  have h1 : IntegrableOn (fun s : ℝ => 1 / x * Real.exp (-s)) (Ioi 0) := by
    have h := (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0).const_mul (1 / x)
    exact IntegrableOn.congr_fun h (fun s _ => by simp only [neg_mul, one_mul]) measurableSet_Ioi
  exact IntegrableOn.congr_fun h1 (fun s hs => (hin s hs).2.symm) measurableSet_Ioi

/-- `K₀(2√(xt))` is integrable over `(0, ∞)`. -/
theorem integrableOn_besselK_zero_sqrt {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => besselK 0 ((2 * √(x * t) : ℝ) : ℂ)) (Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ => ∫ s in Ioi (0 : ℝ), ((auxKer x t s : ℝ) : ℂ)) (Ioi 0) := by
    have hi : Integrable (fun p : ℝ × ℝ => ((Function.uncurry (fun t s : ℝ => auxKer x t s) p : ℝ) : ℂ))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := (integrable_auxKer hx).ofReal
    exact hi.integral_prod_left
  refine IntegrableOn.congr_fun (h.const_mul (1 / 2)) (fun t ht => ?_) measurableSet_Ioi
  rw [two_mul_besselK_zero_sqrt hx ht]; ring

theorem integral_exp_mul_cos_sin {p : ℝ} (hp : 0 < p) :
    ∫ t in Ioi (0 : ℝ), cexp (-(p * t)) * Complex.cos t = p / (p ^ 2 + 1) ∧
    ∫ t in Ioi (0 : ℝ), cexp (-(p * t)) * Complex.sin t = 1 / ((p : ℂ) ^ 2 + 1) := by
  have h1re : (-(p : ℂ) + I).re < 0 := by simpa using hp
  have h2re : (-(p : ℂ) - I).re < 0 := by simpa using hp
  have i1 := integrableOn_exp_mul_complex_Ioi h1re 0
  have i2 := integrableOn_exp_mul_complex_Ioi h2re 0
  have v1 := integral_exp_mul_complex_Ioi h1re 0
  have v2 := integral_exp_mul_complex_Ioi h2re 0
  simp only [ofReal_zero, mul_zero, Complex.exp_zero] at v1 v2
  have n1 : -(p : ℂ) + I ≠ 0 := fun h => by rw [h, zero_re] at h1re; exact lt_irrefl _ h1re
  have n2 : -(p : ℂ) - I ≠ 0 := fun h => by rw [h, zero_re] at h2re; exact lt_irrefl _ h2re
  have hprod : (-(p : ℂ) + I) * (-(p : ℂ) - I) = p ^ 2 + 1 := by linear_combination -I_sq
  have n3 : (p : ℂ) ^ 2 + 1 ≠ 0 := by rw [← hprod]; exact mul_ne_zero n1 n2
  have ec : ∀ t : ℝ, cexp (-(p * t)) * Complex.cos t =
      1 / 2 * (cexp ((-(p : ℂ) + I) * t) + cexp ((-(p : ℂ) - I) * t)) := fun t => by
    rw [Complex.cos, show (-(p : ℂ) + I) * t = -(p * t) + t * I by ring,
      show (-(p : ℂ) - I) * t = -(p * t) + -t * I by ring, Complex.exp_add, Complex.exp_add]; ring
  have es : ∀ t : ℝ, cexp (-(p * t)) * Complex.sin t =
      -I / 2 * (cexp ((-(p : ℂ) + I) * t) - cexp ((-(p : ℂ) - I) * t)) := fun t => by
    rw [Complex.sin, show (-(p : ℂ) + I) * t = -(p * t) + t * I by ring,
      show (-(p : ℂ) - I) * t = -(p * t) + -t * I by ring, Complex.exp_add, Complex.exp_add]; ring
  constructor
  · simp only [ec]
    rw [integral_const_mul, integral_add i1 i2, v1, v2, div_add_div _ _ n1 n2, hprod]
    field_simp; ring
  · simp only [es]
    rw [integral_const_mul, integral_sub i1 i2, v1, v2, div_sub_div _ _ n1 n2, hprod]
    field_simp; linear_combination (-2 : ℂ) * I_sq

/-- The case `z = x > 0`, for `cos` and `sin`. -/
theorem auxFG_real {x : ℝ} (hx : 0 < x) :
    auxF x = 2 * ∫ t in Ioi (0 : ℝ), besselK 0 ((2 * √(x * t) : ℝ) : ℂ) * Complex.cos t ∧
    auxG x = 2 * ∫ t in Ioi (0 : ℝ), besselK 0 ((2 * √(x * t) : ℝ) : ℂ) * Complex.sin t := by
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  -- Fubini with a bounded factor
  have key : ∀ (T : ℂ → ℂ), Continuous T → (∀ t : ℝ, ‖T t‖ ≤ 1) → ∀ V : ℝ → ℂ,
      (∀ p : ℝ, 0 < p → ∫ t in Ioi (0 : ℝ), cexp (-(p * t)) * T t = V p) →
      2 * ∫ t in Ioi (0 : ℝ), besselK 0 ((2 * √(x * t) : ℝ) : ℂ) * T t =
        ∫ v in Ioi (0 : ℝ), cexp (-(x * v)) / v * V (1 / v) := fun T hT hT1 V hV => by
    have hi : Integrable (Function.uncurry fun t s : ℝ => ((auxKer x t s : ℝ) : ℂ) * T t)
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
      refine (integrable_auxKer hx).norm.mono' ?_ (Eventually.of_forall fun p => ?_)
      · have := hT.measurable
        refine Measurable.aestronglyMeasurable ?_
        unfold auxKer Function.uncurry; fun_prop
      · simp only [Function.uncurry]
        rw [norm_mul, norm_real]
        exact mul_le_of_le_one_right (norm_nonneg _) (hT1 _)
    have hsw := integral_integral_swap hi
    have hL : ∀ t ∈ Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), ((auxKer x t s : ℝ) : ℂ) * T t =
        2 * (besselK 0 ((2 * √(x * t) : ℝ) : ℂ) * T t) := fun t ht => by
      rw [integral_mul_const, two_mul_besselK_zero_sqrt hx ht]; ring
    have hR : ∀ s ∈ Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), ((auxKer x t s : ℝ) : ℂ) * T t =
        cexp (-s) / s * V (x / s) := fun s hs => by
      have hs' : (0 : ℝ) < s := hs
      rw [← hV (x / s) (by positivity), ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [auxKer]
      rw [ofReal_div, ofReal_exp, show ((-s - x * t / s : ℝ) : ℂ) = -s + -(((x / s : ℝ) : ℂ) * t) by
        push_cast; ring, Complex.exp_add]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hL, setIntegral_congr_fun measurableSet_Ioi hR,
      integral_const_mul] at hsw
    rw [hsw]
    -- `s = xv`
    have hsub := integral_comp_mul_left_Ioi (fun s : ℝ => cexp (-s) / s * V (x / s)) 0 hx
    rw [mul_zero, real_smul] at hsub
    have : ∫ s in Ioi (0 : ℝ), cexp (-s) / s * V (x / s) =
        x * ∫ v in Ioi (0 : ℝ), cexp (-((x * v : ℝ) : ℂ)) / ((x * v : ℝ) : ℂ) * V (x / (x * v)) := by
      rw [hsub]; push_cast; field_simp
    rw [this, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    have hvc : (v : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hv)
    rw [show x / (x * v) = 1 / v by field_simp]
    push_cast; field_simp
  have hc1 : ∀ t : ℝ, ‖Complex.cos t‖ ≤ 1 := fun t => by
    rw [← ofReal_cos, norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one t
  have hs1 : ∀ t : ℝ, ‖Complex.sin t‖ ≤ 1 := fun t => by
    rw [← ofReal_sin, norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one t
  have hpos : ∀ v : ℝ, ((v : ℂ) ^ 2 + 1) ≠ 0 := fun v => by
    have : ((v : ℂ) ^ 2 + 1) = ((v ^ 2 + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [this]; exact ofReal_ne_zero.2 (by positivity)
  constructor
  · rw [key Complex.cos Complex.continuous_cos hc1 _ fun p hp => (integral_exp_mul_cos_sin hp).1,
      ← dlmf_6_7_13_second (z := x) (by simpa using hx.le)]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    have hvc : (v : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hv)
    have h1 := hpos v
    have h2 : (1 : ℂ) + (v : ℂ) ^ 2 ≠ 0 := by rwa [add_comm]
    push_cast
    field_simp
    ring
  · rw [key Complex.sin Complex.continuous_sin hs1 _ fun p hp => (integral_exp_mul_cos_sin hp).2,
      ← (dlmf_6_7_14_second (z := x) (by simpa using hx.le) hxc).2 (by simpa using hx)]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    have hvc : (v : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hv)
    have h1 := hpos v
    have h2 : (1 : ℂ) + (v : ℂ) ^ 2 ≠ 0 := by rwa [add_comm]
    push_cast
    field_simp
    ring

/-! ### Continuation -/

theorem sqrt_mul_ofReal {z : ℂ} (hz : z ≠ 0) {t : ℝ} (ht : 0 < t) :
    2 * (z * t) ^ (1 / 2 : ℂ) = 2 * z ^ (1 / 2 : ℂ) * ((√t : ℝ) : ℂ) := by
  have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have e : ((√t : ℝ) : ℂ) = (t : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow ht.le]; push_cast; rfl
  rw [e, mul_comm z, cpow_def_of_ne_zero (mul_ne_zero htc hz), log_ofReal_mul ht hz,
    cpow_def_of_ne_zero htc, cpow_def_of_ne_zero hz, ofReal_log ht.le, mul_assoc, ← Complex.exp_add]
  congr 2; ring

theorem re_sqrt_pos {z : ℂ} (hz : z ∈ slitPlane) : 0 < (z ^ (1 / 2 : ℂ)).re := by
  have hz0 := slitPlane_ne_zero hz
  have h1 := neg_pi_lt_arg z
  have h2 := arg_le_pi z
  have h3 := (mem_slitPlane_iff_arg.1 hz).1
  have h4 : arg z < π := lt_of_le_of_ne h2 h3
  rw [cpow_def_of_ne_zero hz0, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have : (log z * (1 / 2)).im = arg z / 2 := by
    rw [show log z * (1 / 2) = ((1 / 2 : ℝ) : ℂ) * log z by push_cast; ring, im_ofReal_mul, log_im]; ring
  rw [this]; constructor <;> linarith

theorem differentiableOn_auxK {T : ℂ → ℂ} (hT : Continuous T) (hT1 : ∀ t : ℝ, ‖T t‖ ≤ 1) :
    DifferentiableOn ℂ (fun z : ℂ => ∫ t in Ioi (0 : ℝ),
      besselK 0 (2 * z ^ (1 / 2 : ℂ) * ((√t : ℝ) : ℂ)) * T t) slitPlane := by
  have hTm := hT.measurable
  have hw : ∀ z ∈ slitPlane, ∀ t ∈ Ioi (0 : ℝ), 0 < (2 * z ^ (1 / 2 : ℂ) * ((√t : ℝ) : ℂ)).re :=
    fun z hz t ht => by
      have := re_sqrt_pos hz
      have hst : 0 < √t := Real.sqrt_pos.2 ht
      rw [re_mul_ofReal, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, re_ofReal_mul]
      exact mul_pos (mul_pos two_pos this) hst
  have hmem : ∀ {w : ℂ}, 0 < w.re → w ∈ slitPlane := fun h => by rw [mem_slitPlane_iff]; left; exact h
  have hcomp : ∀ {φ : ℂ → ℂ}, ContinuousOn φ slitPlane → ∀ z ∈ slitPlane,
      ContinuousOn (fun t : ℝ => φ (2 * z ^ (1 / 2 : ℂ) * ((√t : ℝ) : ℂ))) (Ioi 0) := fun hφ z hz =>
    hφ.comp (by fun_prop) fun t ht => hmem (hw z hz t ht)
  have hK := (besselK_analytic 0).continuousOn
  have hK' := (besselK_analytic 0).deriv.continuousOn
  refine differentiableOn_integral_of_holo
    (F := fun z (t : ℝ) => besselK 0 (2 * z ^ (1 / 2 : ℂ) * ((√t : ℝ) : ℂ)) * T t)
    (F' := fun z (t : ℝ) => deriv (besselK 0) (2 * z ^ (1 / 2 : ℂ) * ((√t : ℝ) : ℂ)) *
      (2 * (1 / 2 * z ^ ((1 / 2 : ℂ) - 1)) * ((√t : ℝ) : ℂ)) * T t)
    (fun z hz => ((hcomp hK z hz).mul (by fun_prop)).aestronglyMeasurable measurableSet_Ioi)
    (fun z hz => (((hcomp hK' z hz).mul (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
      measurableSet_Ioi) ?_
  intro z₀ hz₀
  set ρ := (z₀ ^ (1 / 2 : ℂ)).re / 2 with hρ
  have hρ0 : 0 < ρ := half_pos (re_sqrt_pos hz₀)
  have hev : ∀ᶠ z in 𝓝 z₀, z ∈ slitPlane ∧ ρ < (z ^ (1 / 2 : ℂ)).re := by
    have a1 : ∀ᶠ z in 𝓝 z₀, z ∈ slitPlane := isOpen_slitPlane.mem_nhds hz₀
    have a2 : ContinuousAt (fun z : ℂ => (z ^ (1 / 2 : ℂ)).re) z₀ :=
      continuous_re.continuousAt.comp (continuousAt_id.cpow continuousAt_const hz₀)
    exact a1.and (a2.eventually (lt_mem_nhds (half_lt_self (re_sqrt_pos hz₀))))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hin : ∀ z ∈ Metric.closedBall z₀ (2 * (ε / 4)), z ∈ slitPlane ∧ ρ < (z ^ (1 / 2 : ℂ)).re :=
    fun z hz => hball (by rw [Metric.mem_closedBall] at hz; linarith)
  refine ⟨ε / 4, by positivity, fun z hz => (hin z (Metric.ball_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall (by linarith)) hz)).1, _,
    (integrableOn_besselK_zero_sqrt (x := ρ ^ 2) (by positivity)).norm, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have hzs := (hin z hz).1
    have h1 : HasDerivAt (fun z : ℂ => 2 * z ^ (1 / 2 : ℂ) * ((√t : ℝ) : ℂ))
        (2 * (1 / 2 * z ^ ((1 / 2 : ℂ) - 1)) * ((√t : ℝ) : ℂ)) z := by
      have := (hasDerivAt_id z).cpow_const (c := (1 / 2 : ℂ)) hzs
      simp only [id, mul_one] at this
      exact (this.const_mul 2).mul_const _
    have h2 := ((besselK_analytic 0) _ (hmem (hw z hzs t ht))).differentiableAt.hasDerivAt
    exact (h2.comp z h1).mul_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have ht' : (0 : ℝ) < t := ht
    have hst : 0 < √t := Real.sqrt_pos.2 ht'
    have e : 2 * √(ρ ^ 2 * t) = 2 * ρ * √t := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hρ0.le]; ring
    rw [norm_mul, e]
    refine (mul_le_of_le_one_right (norm_nonneg _) (hT1 t)).trans ?_
    have h := norm_besselK_le 0 (w := 2 * z ^ (1 / 2 : ℂ) * ((√t : ℝ) : ℂ)) (ρ := 2 * ρ * √t)
      (by positivity) (by
        rw [re_mul_ofReal, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, re_ofReal_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hin z hz).2.le two_pos.le) hst.le)
    simpa using h

/-- **DLMF 6.7.15, 6.7.16**: for `|ph z| < π`,
`f(z) = 2∫₀^∞ K₀(2√(zt)) cos t dt`, `g(z) = 2∫₀^∞ K₀(2√(zt)) sin t dt`. -/
theorem dlmf_6_7_15_16 {z : ℂ} (hz : z ∈ slitPlane) :
    auxF z = 2 * ∫ t in Ioi (0 : ℝ), besselK 0 (2 * (z * t) ^ (1 / 2 : ℂ)) * Complex.cos t ∧
    auxG z = 2 * ∫ t in Ioi (0 : ℝ), besselK 0 (2 * (z * t) ^ (1 / 2 : ℂ)) * Complex.sin t := by
  have hc1 : ∀ t : ℝ, ‖Complex.cos t‖ ≤ 1 := fun t => by
    rw [← ofReal_cos, norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one t
  have hs1 : ∀ t : ℝ, ‖Complex.sin t‖ ≤ 1 := fun t => by
    rw [← ofReal_sin, norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one t
  have hre : ∀ x : ℝ, 0 < x → ∀ t ∈ Ioi (0 : ℝ),
      ((2 * √(x * t) : ℝ) : ℂ) = 2 * (x : ℂ) ^ (1 / 2 : ℂ) * ((√t : ℝ) : ℂ) := fun x hx t _ => by
    rw [Real.sqrt_mul hx.le, show (x : ℂ) ^ (1 / 2 : ℂ) = ((√x : ℝ) : ℂ) by
      rw [Real.sqrt_eq_rpow, ofReal_cpow hx.le]; push_cast; rfl]
    push_cast; ring
  have key : ∀ {T F : ℂ → ℂ}, Continuous T → (∀ t : ℝ, ‖T t‖ ≤ 1) → DifferentiableOn ℂ F slitPlane →
      (∀ x : ℝ, 0 < x → F x = 2 * ∫ t in Ioi (0 : ℝ), besselK 0 ((2 * √(x * t) : ℝ) : ℂ) * T t) →
      F z = 2 * ∫ t in Ioi (0 : ℝ), besselK 0 (2 * (z * t) ^ (1 / 2 : ℂ)) * T t := fun {T F} hT hT1 hF h => by
    have h1 : F z = 2 * ∫ t in Ioi (0 : ℝ), besselK 0 (2 * z ^ (1 / 2 : ℂ) * ((√t : ℝ) : ℂ)) * T t :=
      AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (hF.analyticOnNhd isOpen_slitPlane)
        (((differentiableOn_auxK hT hT1).const_mul 2).analyticOnNhd isOpen_slitPlane)
        isPreconnected_slitPlane' one_mem_slitPlane (frequently_real_near_one fun x hx => by
          rw [h x hx]
          congr 1
          exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by simp only [hre x hx t ht]) hz
    rw [h1]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [sqrt_mul_ofReal (slitPlane_ne_zero hz) ht]
  exact ⟨key Complex.continuous_cos hc1 differentiableOn_auxF fun x hx => (auxFG_real hx).1,
    key Complex.continuous_sin hs1 differentiableOn_auxG fun x hx => (auxFG_real hx).2⟩

end Azurite.DLMF
