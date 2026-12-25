/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22WSTail
public import Azurite.Texts.DLMF.Chapter10.Section26
public import Azurite.Texts.DLMF.Chapter10.Section32ProdJ

@[expose] public section

/-!
# DLMF §10.43(iii): Fractional integrals — the Bickley functions `Ki_α`

DLMF defines `Ki_α(x)`, `x > 0`, by 10.43.11 for `ℜα > 0` "and by analytic continuation elsewhere". Here
`bickleyKi α x` is the integral **10.43.12**, which converges for all `α ∈ ℂ` and is entire in `α`
(`differentiable_bickleyKi`). **10.43.11** (`dlmf_10_43_11`) is Fubini's theorem, and
`bickleyKi_unique` states that `bickleyKi · x` is the analytic continuation of the right side of 10.43.11.

* **10.43.13**, **10.43.15** from `dKi_α/dx = −Ki_{α−1}`; **10.43.14** is 10.32.9 at `ν = 0`.
* **10.43.16** from 5.12.7 and the duplication formula. `Ki_α(0)` is finite only for `ℜα > 0`
  (`tendsto_bickleyKi_zero`, `tendsto_norm_bickleyKi_atTop`); for other `α ≠ 0, −2, −4, …` the formula is the
  analytic continuation in `α` (`dlmf_10_43_16_continuation`).
* **10.43.17**: the left side is `∫_0^∞ d(sinh t (cosh t)^{−α}e^{−x cosh t})`.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### The integrand -/

/-- `e^{−x cosh t}/(cosh t)^α`. -/
noncomputable def bickleyF (α : ℂ) (x t : ℝ) : ℂ := cexp (-(x * Real.cosh t)) / (Real.cosh t : ℂ) ^ α

/-- The Bickley function `Ki_α(x)`, defined by **DLMF 10.43.12**. -/
noncomputable def bickleyKi (α : ℂ) (x : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), cexp (-(x * Real.cosh t)) / (Real.cosh t : ℂ) ^ α

/-- **DLMF 10.43.12**: `Ki_α(x) = ∫_0^∞ e^{−x cosh t}/(cosh t)^α dt` (the definition here). -/
theorem dlmf_10_43_12 (α : ℂ) (x : ℝ) :
    bickleyKi α x = ∫ t in Ioi (0 : ℝ), cexp (-(x * Real.cosh t)) / (Real.cosh t : ℂ) ^ α := rfl

theorem bickleyKi_eq (α : ℂ) (x : ℝ) : bickleyKi α x = ∫ t in Ioi (0 : ℝ), bickleyF α x t := rfl

theorem cosh_ofReal_ne_zero (t : ℝ) : (Real.cosh t : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.cosh_pos t).ne'

theorem norm_bickleyF (α : ℂ) (x t : ℝ) :
    ‖bickleyF α x t‖ = Real.exp (-(x * Real.cosh t)) * Real.cosh t ^ (-α.re) := by
  rw [bickleyF, norm_div, norm_cpow_ofReal_pos (Real.cosh_pos t), Real.rpow_neg (Real.cosh_pos t).le,
    div_eq_mul_inv, show -((x : ℂ) * Real.cosh t) = ((-(x * Real.cosh t) : ℝ) : ℂ) by push_cast; rfl,
    norm_exp_ofReal]

theorem continuous_bickleyF (α : ℂ) (x : ℝ) : Continuous (bickleyF α x) := by
  have hc : Continuous fun t : ℝ => (Real.cosh t : ℂ) := continuous_ofReal.comp Real.continuous_cosh
  refine (by fun_prop : Continuous fun t : ℝ => cexp (-(x * Real.cosh t))).div
    (hc.cpow continuous_const fun t => ofReal_mem_slitPlane (Real.cosh_pos t)) fun t => ?_
  exact (cpow_ne_zero_iff.2 (Or.inl (cosh_ofReal_ne_zero t)))

/-- `cosh t · F_α = F_{α−1}`. -/
theorem cosh_mul_bickleyF (α : ℂ) (x t : ℝ) : (Real.cosh t : ℂ) * bickleyF α x t = bickleyF (α - 1) x t := by
  have h := cosh_ofReal_ne_zero t
  have h2 : (Real.cosh t : ℂ) ^ α ≠ 0 := cpow_ne_zero_iff.2 (Or.inl h)
  rw [bickleyF, bickleyF, cpow_sub _ _ h, cpow_one]
  field_simp

theorem inv_cosh_le (t : ℝ) : (Real.cosh t)⁻¹ ≤ 2 * Real.exp (-t) := by
  rw [Real.exp_neg, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (Real.cosh_pos t) (Real.exp_pos t),
    Real.cosh_eq]
  linarith [Real.exp_pos (-t)]

/-- `|F_α(y, t)| ≤ Ce^{−t}`, uniformly for `y ≥ x > 0`, `ℜα ≥ −B`. -/
theorem exists_norm_bickleyF_le {x : ℝ} (hx : 0 < x) (B : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ α : ℂ, -B ≤ α.re → ∀ y : ℝ, x ≤ y → ∀ t : ℝ, ‖bickleyF α y t‖ ≤ C * Real.exp (-t) := by
  set p := |B| + 1 with hp
  have hp0 : 0 < p := by positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ c : ℝ, 1 ≤ c → c ^ p * Real.exp (-(x * c)) ≤ K := by
    have hc : ContinuousOn (fun c : ℝ => c ^ p * Real.exp (-(x * c))) (Ici 1) := fun c hc =>
      ((Real.continuousAt_rpow_const c p (Or.inr hp0.le)).mul (by fun_prop)).continuousWithinAt
    have hl : Tendsto (fun c : ℝ => c ^ p * Real.exp (-(x * c))) atTop (𝓝 0) := by
      simpa only [neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p x hx
    obtain ⟨R, hR⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds one_pos))
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := R)).exists_bound_of_continuousOn
      (hc.mono Icc_subset_Ici_self)
    refine ⟨max K 1, fun c h1 => ?_⟩
    rcases le_total c R with h | h
    · exact (le_abs_self _).trans ((hK c ⟨h1, h⟩).trans (le_max_left _ _))
    · exact (hR c h).le.trans (le_max_right _ _)
  have hK0 : 0 ≤ K := (by positivity : (0 : ℝ) ≤ 1 ^ p * Real.exp (-(x * 1))).trans (hK 1 le_rfl)
  refine ⟨2 * K, by positivity, fun α hα y hy t => ?_⟩
  have h1 := Real.one_le_cosh t
  have h0 := Real.cosh_pos t
  rw [norm_bickleyF]
  calc _ ≤ Real.exp (-(x * Real.cosh t)) * Real.cosh t ^ (p - 1) := by
        refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le h1 ?_) (by positivity) (by positivity)
        · gcongr
        · rw [hp]; linarith [le_abs_self B]
    _ = Real.cosh t ^ p * Real.exp (-(x * Real.cosh t)) * (Real.cosh t)⁻¹ := by
        rw [Real.rpow_sub_one h0.ne']; ring
    _ ≤ K * (2 * Real.exp (-t)) := by
        gcongr
        · exact hK _ h1
        · exact inv_cosh_le t
    _ = _ := by ring

theorem integrableOn_const_mul_exp_neg (C : ℝ) : IntegrableOn (fun t : ℝ => C * Real.exp (-t)) (Ioi 0) :=
  (integrableOn_exp_neg_Ioi 0).const_mul C

theorem integrableOn_bickleyF (α : ℂ) {x : ℝ} (hx : 0 < x) : IntegrableOn (bickleyF α x) (Ioi 0) := by
  obtain ⟨C, _, hC⟩ := exists_norm_bickleyF_le hx (-α.re)
  exact (integrableOn_const_mul_exp_neg C).mono' (continuous_bickleyF α x).aestronglyMeasurable
    (Eventually.of_forall fun t => hC α (by simp) x le_rfl t)

/-! ### Dependence on `α` -/

/-- `Ki_α(x)` is entire in `α`, `x > 0`. -/
theorem differentiable_bickleyKi {x : ℝ} (hx : 0 < x) : Differentiable ℂ fun α => bickleyKi α x := by
  rw [← differentiableOn_univ]
  refine differentiableOn_param_integral (F := fun α t => bickleyF α x t) measurableSet_Ioi isOpen_univ
    (fun α => (continuous_bickleyF α x).aestronglyMeasurable) (fun t _ α => ?_) fun α₀ _ => ?_
  · have h := cosh_ofReal_ne_zero t
    exact ((differentiableAt_const _).div (differentiableAt_id.const_cpow (Or.inl h))
      (cpow_ne_zero_iff.2 (Or.inl h)))
  · obtain ⟨C, _, hC⟩ := exists_norm_bickleyF_le hx (1 - α₀.re)
    refine ⟨1, one_pos, fun t => C * Real.exp (-t), integrableOn_const_mul_exp_neg C, fun α hα t _ => ?_⟩
    refine hC α ?_ x le_rfl t
    have := (abs_le.1 ((abs_re_le_norm (α - α₀)).trans hα)).1
    rw [sub_re] at this
    linarith

/-! ### Dependence on `x` -/

/-- `d/dx Ki_α(x) = −Ki_{α−1}(x)`. -/
theorem hasDerivAt_bickleyKi (α : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (bickleyKi α) (-bickleyKi (α - 1) x) x := by
  obtain ⟨C, _, hC⟩ := exists_norm_bickleyF_le (half_pos hx) (-(α - 1).re)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun x t => bickleyF α x t) (F' := fun x t => -bickleyF (α - 1) x t) (x₀ := x)
    (s := Ioi (x / 2)) (bound := fun t => C * Real.exp (-t)) (Ioi_mem_nhds (by linarith))
    (Eventually.of_forall fun y => (continuous_bickleyF α y).aestronglyMeasurable)
    (integrableOn_bickleyF α hx) (continuous_bickleyF (α - 1) x).neg.aestronglyMeasurable
    (Eventually.of_forall fun t y hy => by
      rw [norm_neg]; exact hC (α - 1) (by simp) y (le_of_lt hy) t)
    (integrableOn_const_mul_exp_neg C) (Eventually.of_forall fun t y _ => ?_)).2
  · refine h.congr_deriv ?_
    rw [integral_neg, bickleyKi_eq]
  · have h1 : HasDerivAt (fun z : ℂ => -(z * (Real.cosh t : ℂ))) (-(Real.cosh t : ℂ)) (y : ℂ) := by
      have h2 := ((hasDerivAt_id (y : ℂ)).mul_const (Real.cosh t : ℂ)).neg
      rw [one_mul] at h2
      exact h2
    refine ((h1.cexp.comp_ofReal).div_const _).congr_deriv ?_
    rw [← cosh_mul_bickleyF, bickleyF]; ring

/-- `|Ki_α(y)| ≤ Me^{−(y−x)}` for `y ≥ x > 0`. -/
theorem norm_bickleyKi_le (α : ℂ) {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    ‖bickleyKi α y‖ ≤ Real.exp (-(y - x)) * ∫ t in Ioi (0 : ℝ), ‖bickleyF α x t‖ := by
  rw [bickleyKi_eq, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrableOn_bickleyF α hx).norm.const_mul _)
    (Eventually.of_forall fun t => ?_)
  rw [norm_bickleyF, norm_bickleyF, ← mul_assoc, ← Real.exp_add]
  have h1 := Real.one_le_cosh t
  have := Real.cosh_pos t
  gcongr
  nlinarith

theorem tendsto_bickleyKi_atTop (α : ℂ) : Tendsto (bickleyKi α) atTop (𝓝 0) := by
  have h : Tendsto (fun y : ℝ => Real.exp (-(y - 1)) * ∫ t in Ioi (0 : ℝ), ‖bickleyF α 1 t‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => y - 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).mul_const _
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ge_atTop 1] with y hy
  exact norm_bickleyKi_le α one_pos hy

theorem continuousOn_bickleyKi (α : ℂ) : ContinuousOn (bickleyKi α) (Ioi 0) := fun _ hx =>
  (hasDerivAt_bickleyKi α hx).continuousAt.continuousWithinAt

theorem integrableOn_bickleyKi (α : ℂ) {x : ℝ} (hx : 0 < x) : IntegrableOn (bickleyKi α) (Ioi x) := by
  have h1 : IntegrableOn (fun y : ℝ => Real.exp (-(y - x)) * ∫ t in Ioi (0 : ℝ), ‖bickleyF α x t‖) (Ioi x) := by
    refine Integrable.mul_const ?_ _
    refine ((exp_neg_integrableOn_Ioi x one_pos).const_mul (Real.exp x)).congr
      (Eventually.of_forall fun y => ?_)
    simp only
    rw [← Real.exp_add]; congr 1; ring
  refine h1.mono' (((continuousOn_bickleyKi α).mono (Ioi_subset_Ioi hx.le)).aestronglyMeasurable
    measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact norm_bickleyKi_le α hx (le_of_lt hy)

/-- **DLMF 10.43.13**: `Ki_α(x) = ∫_x^∞ Ki_{α−1}(t)dt`, `x > 0`, `α ∈ ℂ` (with integrability). -/
theorem dlmf_10_43_13 (α : ℂ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (bickleyKi (α - 1)) (Ioi x) ∧ bickleyKi α x = ∫ t in Ioi x, bickleyKi (α - 1) t := by
  have hi := integrableOn_bickleyKi (α - 1) hx
  refine ⟨hi, ?_⟩
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := x)
    (fun t ht => hasDerivAt_bickleyKi α (hx.trans_le ht)) hi.neg (tendsto_bickleyKi_atTop α)
  rw [integral_neg, zero_sub] at h
  exact (neg_injective h).symm

/-- **DLMF 10.43.14**: `Ki_0(x) = K_0(x)`, `x > 0`. -/
theorem dlmf_10_43_14 {x : ℝ} (hx : 0 < x) : bickleyKi 0 x = besselK 0 x := by
  have hx' : 0 < (x : ℂ).re := by simpa using hx
  have hi := integrable_besselK_integrand 0 hx'
  have e : (fun t : ℝ => cexp (-((x : ℂ) * Real.cosh t) - 0 * t)) = bickleyF 0 x := by
    funext t; rw [bickleyF, cpow_zero, div_one, zero_mul, sub_zero]
  rw [e] at hi
  have hneg : ∫ t in Iic (0 : ℝ), bickleyF 0 x t = bickleyKi 0 x := by
    have h := integral_comp_neg_Ioi (0 : ℝ) (bickleyF 0 x)
    rw [neg_zero] at h
    rw [← h, bickleyKi_eq]
    congr 1; funext t
    rw [bickleyF, bickleyF, Real.cosh_neg]
  rw [besselK_eq_integral 0 hx', e, ← intervalIntegral.integral_Iic_add_Ioi hi.integrableOn hi.integrableOn,
    hneg, ← bickleyKi_eq]
  ring

theorem iteratedDeriv_bickleyKi (α : ℂ) (n : ℕ) : ∀ {x : ℝ}, 0 < x →
    iteratedDeriv n (bickleyKi α) x = (-1) ^ n * bickleyKi (α - n) x := by
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv n (bickleyKi α) =ᶠ[𝓝 x] fun y => (-1) ^ n * bickleyKi (α - n) y := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using ih hy
    rw [he.deriv_eq, ((hasDerivAt_bickleyKi (α - n) hx).const_mul _).deriv, sub_sub]
    push_cast; ring

/-- **DLMF 10.43.15**: `Ki_{−n}(x) = (−1)ⁿ dⁿK_0(x)/dxⁿ`, `x > 0` (`n ≥ 1` in DLMF; `n = 0` is 10.43.14). -/
theorem dlmf_10_43_15 (n : ℕ) {x : ℝ} (hx : 0 < x) :
    bickleyKi (-n) x = (-1) ^ n * iteratedDeriv n (fun t : ℝ => besselK 0 t) x := by
  have he : (fun t : ℝ => besselK 0 t) =ᶠ[𝓝 x] bickleyKi 0 := by
    filter_upwards [Ioi_mem_nhds hx] with t ht using (dlmf_10_43_14 ht).symm
  rw [he.iteratedDeriv_eq, iteratedDeriv_bickleyKi 0 n hx, zero_sub, ← mul_assoc, ← mul_pow]
  norm_num

/-! ### DLMF 10.43.11 -/

/-- `∫_x^∞ (t − x)^{α−1}e^{−ct}dt = e^{−cx}Γ(α)/c^α`. -/
theorem integral_sub_cpow_mul_exp_neg {α : ℂ} (hα : 0 < α.re) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    IntegrableOn (fun t : ℝ => ((t - x : ℝ) : ℂ) ^ (α - 1) * cexp (-(t * c))) (Ioi x) ∧
    ∫ t in Ioi x, ((t - x : ℝ) : ℂ) ^ (α - 1) * cexp (-(t * c)) =
      Gamma α * (cexp (-(x * c)) / (c : ℂ) ^ α) := by
  have hc0 : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  have hv := Complex.integral_cpow_mul_exp_neg_mul_Ioi hα hc
  have hne : Gamma α * (cexp (-(x * c)) / (c : ℂ) ^ α) ≠ 0 := mul_ne_zero (Gamma_ne_zero_of_re_pos hα)
    (div_ne_zero (Complex.exp_ne_zero _) (cpow_ne_zero_iff.2 (Or.inl hc0)))
  have key : ∫ t in Ioi x, ((t - x : ℝ) : ℂ) ^ (α - 1) * cexp (-(t * c)) =
      Gamma α * (cexp (-(x * c)) / (c : ℂ) ^ α) := by
    have h := integral_Ioi_comp_add_real (fun t : ℝ => ((t - x : ℝ) : ℂ) ^ (α - 1) * cexp (-(t * c))) 0 x
    rw [zero_add] at h
    rw [← h]
    have e : (fun t : ℝ => ((t + x - x : ℝ) : ℂ) ^ (α - 1) * cexp (-(((t + x : ℝ) : ℂ) * c))) =
        fun t : ℝ => cexp (-(x * c)) * ((t : ℂ) ^ (α - 1) * cexp (-(c * t))) := by
      funext t
      rw [add_sub_cancel_right, show -(((t + x : ℝ) : ℂ) * c) = -(x * c) + -(c * t) by push_cast; ring,
        Complex.exp_add]
      ring
    rw [e, integral_const_mul, hv, one_div, inv_cpow _ _ (by
      rw [arg_ofReal_of_nonneg hc.le]; exact Real.pi_pos.ne)]
    ring
  refine ⟨?_, key⟩
  by_contra hn
  exact hne (key.symm.trans (integral_undef hn))

/-- **DLMF 10.43.11**: for `ℜα > 0`, `x > 0`, `Ki_α(x) = (1/Γ(α))∫_x^∞ (t − x)^{α−1}K_0(t)dt`
(with integrability). -/
theorem dlmf_10_43_11 {α : ℂ} (hα : 0 < α.re) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => ((t - x : ℝ) : ℂ) ^ (α - 1) * besselK 0 t) (Ioi x) ∧
    bickleyKi α x = 1 / Gamma α * ∫ t in Ioi x, ((t - x : ℝ) : ℂ) ^ (α - 1) * besselK 0 t := by
  set f : ℝ → ℝ → ℂ := fun u t => ((t - x : ℝ) : ℂ) ^ (α - 1) * cexp (-(t * Real.cosh u)) with hf
  have hm : Measurable (Function.uncurry f) := by
    have h1 : Measurable fun p : ℝ × ℝ => ((p.2 - x : ℝ) : ℂ) ^ (α - 1) :=
      (by fun_prop : Measurable fun p : ℝ × ℝ => ((p.2 - x : ℝ) : ℂ)).pow_const _
    have h2 : Measurable fun p : ℝ × ℝ => cexp (-((p.2 : ℂ) * Real.cosh p.1)) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ => cexp (-((p.2 : ℂ) * Real.cosh p.1))).measurable
    exact h1.mul h2
  have hre : 0 < ((α.re : ℝ) : ℂ).re := by simpa using hα
  have hn : ∀ u : ℝ, ∫ t in Ioi x, ‖f u t‖ = Real.Gamma α.re * ‖bickleyF α x u‖ := fun u => by
    have h := (integral_sub_cpow_mul_exp_neg hre (Real.cosh_pos u) x).2
    have e : ∫ t in Ioi x, ((t - x : ℝ) : ℂ) ^ (((α.re : ℝ) : ℂ) - 1) * cexp (-(t * Real.cosh u)) =
        ((∫ t in Ioi x, ‖f u t‖ : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t - x := sub_pos.2 ht
      simp only [hf]
      rw [norm_mul, norm_cpow_ofReal_pos ht0, sub_re, one_re,
        show -((t : ℂ) * Real.cosh u) = ((-(t * Real.cosh u) : ℝ) : ℂ) by push_cast; rfl, norm_exp_ofReal,
        ofReal_mul, ofReal_cpow ht0.le, ofReal_exp]
      push_cast; rfl
    rw [e, Complex.Gamma_ofReal] at h
    refine ofReal_injective (h.trans ?_)
    rw [norm_bickleyF, ofReal_mul, ofReal_mul, Real.rpow_neg (Real.cosh_pos u).le, ofReal_inv,
      ofReal_cpow (Real.cosh_pos u).le, ofReal_exp]
    push_cast; rw [div_eq_mul_inv]
  have hi : Integrable (Function.uncurry f) ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi x))) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨Eventually.of_forall fun u =>
      (integral_sub_cpow_mul_exp_neg hα (Real.cosh_pos u) x).1, ?_⟩
    simp only [Function.uncurry_apply_pair, hn]
    exact (integrableOn_bickleyF α hx).norm.const_mul _
  have hK : ∀ t ∈ Ioi x, ∫ u in Ioi (0 : ℝ), f u t = ((t - x : ℝ) : ℂ) ^ (α - 1) * besselK 0 t := fun t ht => by
    rw [← dlmf_10_43_14 (hx.trans ht), bickleyKi_eq, ← integral_const_mul]
    simp only [hf, bickleyF, cpow_zero, div_one]
  have hsw := integral_integral_swap hi
  rw [setIntegral_congr_fun measurableSet_Ioi hK] at hsw
  refine ⟨IntegrableOn.congr_fun (f := fun t => ∫ u in Ioi (0 : ℝ), f u t) hi.integral_prod_right hK
    measurableSet_Ioi, ?_⟩
  rw [← hsw]
  have e : ∀ u : ℝ, ∫ t in Ioi x, f u t = Gamma α * bickleyF α x u := fun u =>
    (integral_sub_cpow_mul_exp_neg hα (Real.cosh_pos u) x).2
  simp only [e]
  rw [integral_const_mul, ← bickleyKi_eq, one_div, inv_mul_cancel_left₀ (Gamma_ne_zero_of_re_pos hα)]

/-- `Ki_α(x)` is "10.43.11 for `ℜα > 0` and by analytic continuation elsewhere": an entire function of `α` that is
the right side of 10.43.11 for `ℜα > 0` is `Ki_α(x)`. -/
theorem bickleyKi_unique {x : ℝ} (hx : 0 < x) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (h : ∀ α : ℂ, 0 < α.re →
      g α = 1 / Gamma α * ∫ t in Ioi x, ((t - x : ℝ) : ℂ) ^ (α - 1) * besselK 0 t) :
    g = fun α => bickleyKi α x := by
  refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 1) (hg.differentiableOn.analyticOnNhd isOpen_univ)
    ((differentiable_bickleyKi hx).differentiableOn.analyticOnNhd isOpen_univ) ?_
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re)]
    with α hα
  rw [h α hα, (dlmf_10_43_11 hα hx).2]

/-! ### DLMF 10.43.16 -/

/-- **DLMF 10.43.16**: `Ki_α(0) = √π Γ(½α)/(2Γ(½α + ½))`, `ℜα > 0`. -/
theorem dlmf_10_43_16 {α : ℂ} (hα : 0 < α.re) :
    bickleyKi α 0 = (√π : ℝ) * Gamma (α / 2) / (2 * Gamma (α / 2 + 1 / 2)) := by
  have hre : (α / 2).re = α.re / 2 := by
    rw [show α / 2 = ((1 / 2 : ℝ) : ℂ) * α by push_cast; ring, re_ofReal_mul]; ring
  have h := dlmf_5_12_7 (a := α / 2) (b := 0) (by rw [hre]; simpa using hα)
  have e : ∀ t : ℝ, Complex.cosh (2 * 0 * t) / (Real.cosh t : ℂ) ^ (2 * (α / 2)) = bickleyF α 0 t := fun t => by
    rw [bickleyF, mul_zero, zero_mul, Complex.cosh_zero, ofReal_zero, zero_mul, neg_zero, Complex.exp_zero,
      mul_div_cancel₀ α two_ne_zero]
  simp only [e] at h
  rw [bickleyKi_eq, h, dlmfBeta, add_zero, sub_zero, add_halves]
  have hG1 : Gamma (α / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by rw [hre]; linarith)
  have hG2 : Gamma (α / 2 + 1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    rw [add_re, hre, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ofReal_re]; linarith)
  have hG := Gamma_ne_zero_of_re_pos hα
  have hd := Gamma_mul_Gamma_add_half (α / 2)
  rw [mul_div_cancel₀ α two_ne_zero] at hd
  have hp : (4 : ℂ) ^ (α / 2 - 1) = 2 ^ α / 4 := by
    rw [cpow_sub _ _ (by norm_num), cpow_one, show (4 : ℂ) = ((2 : ℝ) : ℂ) * ((2 : ℝ) : ℂ) by push_cast; norm_num,
      mul_cpow_ofReal_nonneg two_pos.le two_pos.le, ← cpow_add _ _ (by norm_num), add_halves]
    norm_num
  have hq : (2 : ℂ) ^ (1 - α) = 2 / 2 ^ α := by rw [cpow_sub _ _ two_ne_zero, cpow_one]
  have h2 : (2 : ℂ) ^ α ≠ 0 := cpow_ne_zero_iff.2 (Or.inl two_ne_zero)
  rw [hq] at hd
  rw [hp]
  generalize Gamma (α / 2 + 1 / 2) = k at hd hG2 ⊢
  generalize Gamma (α / 2) = g at hd hG1 ⊢
  generalize Gamma α = G at hd hG ⊢
  generalize (2 : ℂ) ^ α = P at hd h2 ⊢
  field_simp at hd ⊢
  linear_combination 2 * hd

/-- **DLMF 10.43.16** for `α ≠ 0, −2, −4, …`: the right side is analytic there, and is the only analytic function
there that equals `Ki_α(0)` for `ℜα > 0`. -/
theorem dlmf_10_43_16_continuation :
    DifferentiableOn ℂ (fun α : ℂ => (√π : ℝ) * Gamma (α / 2) / (2 * Gamma (α / 2 + 1 / 2)))
      {α : ℂ | ∀ n : ℕ, α ≠ -(2 * n)} ∧
    ∀ g : ℂ → ℂ, DifferentiableOn ℂ g {α : ℂ | ∀ n : ℕ, α ≠ -(2 * n)} →
      (∀ α : ℂ, 0 < α.re → g α = bickleyKi α 0) → ∀ α : ℂ, (∀ n : ℕ, α ≠ -(2 * n)) →
        g α = (√π : ℝ) * Gamma (α / 2) / (2 * Gamma (α / 2 + 1 / 2)) := by
  set U : Set ℂ := {α : ℂ | ∀ n : ℕ, α ≠ -(2 * n)} with hU
  have hUp : U = (fun α : ℂ => α / 2) ⁻¹' gammaPolesᶜ := by
    ext α
    simp only [hU, mem_ofPred_eq, mem_preimage, mem_compl_iff, not_mem_gammaPoles]
    refine forall_congr' fun n => not_congr ⟨fun h => by rw [h]; ring, fun h => by linear_combination 2 * h⟩
  have hUo : IsOpen U := by
    rw [hUp]; exact isClosed_gammaPoles.isOpen_compl.preimage (by fun_prop)
  have hUc : IsPreconnected U := by
    have : U = (range fun n : ℕ => -(2 * (n : ℂ)))ᶜ := by
      ext α; simp [hU, eq_comm]
    rw [this]
    exact ((countable_range _).isPathConnected_compl_of_one_lt_rank (by
      rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)).isConnected.isPreconnected
  have hd : DifferentiableOn ℂ (fun α : ℂ => (√π : ℝ) * Gamma (α / 2) / (2 * Gamma (α / 2 + 1 / 2))) U := by
    intro α hα
    have h1 : DifferentiableAt ℂ (fun α : ℂ => Gamma (α / 2)) α :=
      (differentiableAt_Gamma (α / 2) fun m e => hα m (by linear_combination 2 * e)).comp α
        (by fun_prop : DifferentiableAt ℂ (fun α : ℂ => α / 2) α)
    have h2 : Differentiable ℂ (fun α : ℂ => (Gamma (α / 2 + 1 / 2))⁻¹) :=
      differentiable_one_div_Gamma.comp (by fun_prop : Differentiable ℂ fun α : ℂ => α / 2 + 1 / 2)
    have e : (fun α : ℂ => (√π : ℝ) * Gamma (α / 2) / (2 * Gamma (α / 2 + 1 / 2))) =
        fun α : ℂ => (√π : ℝ) / 2 * Gamma (α / 2) * (Gamma (α / 2 + 1 / 2))⁻¹ := by
      funext α; rw [div_eq_mul_inv, mul_inv]; ring
    rw [e]
    exact ((h1.const_mul _).mul (h2 α)).differentiableWithinAt
  refine ⟨hd, fun g hg h α hα => ?_⟩
  have h1U : (1 : ℂ) ∈ U := fun n e => by
    have := congrArg re e
    simp at this
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine (hg.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq (hd.analyticOnNhd hUo) hUc h1U ?_ hα
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re)]
    with β hβ
  rw [h β hβ, dlmf_10_43_16 hβ]

/-- `Ki_α(x) → Ki_α(0)` as `x → 0+`, `ℜα > 0`. -/
theorem tendsto_bickleyKi_zero {α : ℂ} (hα : 0 < α.re) :
    Tendsto (bickleyKi α) (𝓝[>] 0) (𝓝 (bickleyKi α 0)) := by
  have hg : IntegrableOn (fun t : ℝ => 2 ^ α.re * Real.exp (-α.re * t)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hα).const_mul _
  refine tendsto_integral_filter_of_dominated_convergence (F := fun x t => bickleyF α x t) _
    (Eventually.of_forall fun x => (continuous_bickleyF α x).aestronglyMeasurable) ?_ hg
    (Eventually.of_forall fun t => ?_)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    refine Eventually.of_forall fun t => ?_
    have h0 := Real.cosh_pos t
    rw [norm_bickleyF]
    calc _ ≤ 1 * ((Real.cosh t)⁻¹) ^ α.re := by
          rw [Real.rpow_neg h0.le, Real.inv_rpow h0.le]
          gcongr
          exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_pos hx h0).le)
      _ ≤ 1 * (2 * Real.exp (-t)) ^ α.re := by gcongr; exact inv_cosh_le t
      _ = _ := by
          rw [one_mul, Real.mul_rpow two_pos.le (Real.exp_pos _).le, ← Real.exp_mul]
          congr 2; ring
  · have : Continuous fun x : ℝ => bickleyF α x t := by unfold bickleyF; fun_prop
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds

/-- For real `α ≤ 0`, `Ki_α(x) → ∞` as `x → 0+`: 10.43.16 is then not a value or limit of `Ki_α`. -/
theorem tendsto_norm_bickleyKi_atTop {a : ℝ} (ha : a ≤ 0) :
    Tendsto (fun x : ℝ => ‖bickleyKi a x‖) (𝓝[>] 0) atTop := by
  have hr : ∀ (b : ℝ) (x : ℝ), bickleyKi b x = ((∫ t in Ioi (0 : ℝ), ‖bickleyF b x t‖ : ℝ) : ℂ) := fun b x => by
    rw [← integral_complex_ofReal, bickleyKi_eq]
    congr 1; funext t
    rw [norm_bickleyF, bickleyF, ofReal_re, Real.rpow_neg (Real.cosh_pos t).le, ofReal_mul, ofReal_inv,
      ofReal_cpow (Real.cosh_pos t).le, ofReal_exp, div_eq_mul_inv]
    push_cast; rfl
  refine tendsto_atTop_mono' _ ?_ (tendsto_besselKr_zero 0)
  filter_upwards [self_mem_nhdsWithin] with x hx
  have h0 : besselKr 0 x = ∫ t in Ioi (0 : ℝ), ‖bickleyF (0 : ℝ) x t‖ := by
    refine ofReal_injective ?_
    rw [← hr, besselKr_eq 0 hx, ofReal_zero, dlmf_10_43_14 hx]
  rw [h0, hr a, norm_real]
  refine le_trans ?_ (le_abs_self _)
  refine integral_mono (integrableOn_bickleyF _ hx).norm (integrableOn_bickleyF _ hx).norm fun t => ?_
  simp only [norm_bickleyF, ofReal_re]
  gcongr
  exact Real.one_le_cosh t

/-! ### DLMF 10.43.17 -/

theorem hasDerivAt_sinh_mul_bickleyF (α : ℂ) (x t : ℝ) :
    HasDerivAt (fun t : ℝ => (Real.sinh t : ℂ) * bickleyF α x t)
      (α * bickleyF (α + 1) x t + x * bickleyF α x t + (1 - α) * bickleyF (α - 1) x t -
        x * bickleyF (α - 2) x t) t := by
  have h := cosh_ofReal_ne_zero t
  have hP : (Real.cosh t : ℂ) ^ α ≠ 0 := cpow_ne_zero_iff.2 (Or.inl h)
  have hs := (Real.hasDerivAt_sinh t).ofReal_comp
  have hc := (Real.hasDerivAt_cosh t).ofReal_comp
  have hE : HasDerivAt (fun t : ℝ => cexp (-(x * Real.cosh t)))
      (cexp (-(x * Real.cosh t)) * -(x * (Real.sinh t : ℂ))) t := (hc.const_mul (x : ℂ)).neg.cexp
  have hp : HasDerivAt (fun t : ℝ => (Real.cosh t : ℂ) ^ α)
      (α * (Real.cosh t : ℂ) ^ (α - 1) * (Real.sinh t : ℂ)) t :=
    ((hasDerivAt_cpow_ofReal α (Real.cosh_pos t)).scomp t (Real.hasDerivAt_cosh t)).congr_deriv
      (by rw [real_smul, mul_comm])
  have hF : HasDerivAt (bickleyF α x) _ t := hE.div hp hP
  refine (hs.mul hF).congr_deriv ?_
  have hsq : (Real.sinh t : ℂ) ^ 2 = (Real.cosh t : ℂ) ^ 2 - 1 := by exact_mod_cast Real.sinh_sq t
  simp only [bickleyF]
  rw [cpow_add _ _ h, cpow_sub _ _ h, cpow_sub _ _ h, cpow_one, cpow_ofNat]
  generalize (Real.cosh t : ℂ) ^ α = P at hP ⊢
  generalize cexp (-((x : ℂ) * Real.cosh t)) = E
  generalize (Real.cosh t : ℂ) = c at h hsq ⊢
  generalize (Real.sinh t : ℂ) = s at hsq ⊢
  field_simp
  linear_combination (-(E * (α + x * c))) * hsq

/-- **DLMF 10.43.17**: `αKi_{α+1}(x) + xKi_α(x) + (1 − α)Ki_{α−1}(x) − xKi_{α−2}(x) = 0`, `x > 0`. -/
theorem dlmf_10_43_17 (α : ℂ) {x : ℝ} (hx : 0 < x) :
    α * bickleyKi (α + 1) x + x * bickleyKi α x + (1 - α) * bickleyKi (α - 1) x -
      x * bickleyKi (α - 2) x = 0 := by
  have i := fun β : ℂ => integrableOn_bickleyF β hx
  have i1 := (i (α + 1)).const_mul α
  have i2 := (i α).const_mul (x : ℂ)
  have i3 := (i (α - 1)).const_mul (1 - α)
  have i4 := (i (α - 2)).const_mul (x : ℂ)
  have hl : Tendsto (fun t : ℝ => (Real.sinh t : ℂ) * bickleyF α x t) atTop (𝓝 0) := by
    obtain ⟨C, _, hC⟩ := exists_norm_bickleyF_le hx (-(α - 1).re)
    refine squeeze_zero_norm (fun t => ?_)
      (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C)
    refine le_trans ?_ (hC (α - 1) (by simp) x le_rfl t)
    rw [← cosh_mul_bickleyF, norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.cosh_pos t)]
    gcongr
    exact abs_le.2 ⟨by linarith [Real.sinh_lt_cosh (-t), Real.sinh_neg t, Real.cosh_neg t],
      (Real.sinh_lt_cosh t).le⟩
  have i12 : IntegrableOn (fun t => α * bickleyF (α + 1) x t + x * bickleyF α x t) (Ioi 0) := i1.add i2
  have i123 : IntegrableOn (fun t => α * bickleyF (α + 1) x t + x * bickleyF α x t +
    (1 - α) * bickleyF (α - 1) x t) (Ioi 0) := i12.add i3
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (fun t _ => hasDerivAt_sinh_mul_bickleyF α x t) (i123.sub i4) hl
  rw [Real.sinh_zero, ofReal_zero, zero_mul, sub_zero, integral_sub i123 i4, integral_add i12 i3,
    integral_add i1 i2] at h
  simpa only [integral_const_mul, ← bickleyKi_eq] using h

end Azurite.DLMF
