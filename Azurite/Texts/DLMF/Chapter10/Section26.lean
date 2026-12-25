/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section25

@[expose] public section

/-!
# DLMF §10.26: Graphics

§10.26 consists of figures. Formalized here is what they display.

* Figures 10.26.1, 10.26.3–10.26.6 (`x > 0`, real order): `I_ν > 0`, `I_ν′ > 0`, `K_ν > 0`, `K_ν′ < 0`;
  for `0 ≤ ν < μ`, `I_μ < I_ν` and `K_ν < K_μ`; `I_0(0) = 1`, `I_ν(0) = 0`; `K_ν → ∞` as `x → 0+`,
  `I_ν → ∞`, `K_ν → 0` as `x → ∞`.
* Figure 10.26.2: `e^{−x}I_0(x)` and `e^xK_ν(x)` decrease, and
  `(2πx)^{1/2}e^{−x}I_ν(x) → 1`, `(2x/π)^{1/2}e^xK_ν(x) → 1`.
* §10.26(ii): `|I_ν(z)| = |J_ν(iz)|`, `|K_ν(z)| = ½π|H^{(1)}_ν(iz)|` for real `ν`, `−π < ph z ≤ ½π`
  (10.27.6, 10.27.8), so §10.3(ii) applies.

Figures 10.26.7–10.26.10 (`Ĩ_ν`, `K̃_ν`) belong to §10.45. The monotonicity in `ν` of `I_ν`: with
`W = x(I_ν′I_μ − I_νI_μ′)`, `W′ = (ν² − μ²)I_νI_μ/x < 0`, `W(0+) = 0`, so `I_μ/I_ν` increases, to its limit `1`
at `∞`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### (ii) Complex variable -/

theorem log_I_mul_of_arg {z : ℂ} (hz : z ≠ 0) (h : arg z ≤ π / 2) : log (I * z) = log z + π / 2 * I := by
  have h1 := neg_pi_lt_arg z
  rw [Complex.log_mul I_ne_zero hz ⟨by rw [arg_I]; linarith, by rw [arg_I]; linarith⟩, log_I]
  ring

/-- **DLMF 10.27.6** (upper signs): `I_ν(z) = e^{−½νπi}J_ν(iz)`, `−π < ph z ≤ ½π`. -/
theorem besselI_eq_besselJ (ν : ℂ) {z : ℂ} (hz : z ≠ 0) (h : arg z ≤ π / 2) :
    besselI ν z = cexp (-(ν * π * I / 2)) * besselJ ν (I * z) := by
  rw [← besselIL_log ν hz, besselIL_eq_JL, ← log_I_mul_of_arg hz h, besselJL_log ν (mul_ne_zero I_ne_zero hz)]

/-- **DLMF 10.27.8** (first form): `K_ν(z) = ½πi e^{½νπi}H^{(1)}_ν(iz)`, `−π < ph z ≤ ½π`. -/
theorem besselK_eq_hankelH1_of_arg (ν : ℂ) {z : ℂ} (hz : z ≠ 0) (h : arg z ≤ π / 2) :
    besselK ν z = π * I / 2 * cexp (ν * π * I / 2) * hankelH1 ν (I * z) := by
  rw [← besselKL_log ν hz, besselKL_eq_hankel, ← log_I_mul_of_arg hz h, hankelH1L_log ν (mul_ne_zero I_ne_zero hz)]

/-- **§10.26(ii)**: the moduli of `I_ν`, `K_ν` (`ν` real) are those of `J_ν`, `½πH^{(1)}_ν` at `iz`. -/
theorem norm_besselI_besselK (ν : ℝ) {z : ℂ} (hz : z ≠ 0) (h : arg z ≤ π / 2) :
    ‖besselI ν z‖ = ‖besselJ ν (I * z)‖ ∧ ‖besselK ν z‖ = π / 2 * ‖hankelH1 ν (I * z)‖ := by
  constructor
  · rw [besselI_eq_besselJ ν hz h, norm_mul, show -((ν : ℂ) * π * I / 2) = ((-(ν * π / 2) : ℝ) : ℂ) * I by
      push_cast; ring, norm_exp_ofReal_mul_I, one_mul]
  · rw [besselK_eq_hankelH1_of_arg ν hz h, norm_mul, norm_mul, show (ν : ℂ) * π * I / 2 =
      ((ν * π / 2 : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I, mul_one, norm_div, norm_mul,
      norm_I, mul_one, norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_two]

/-! ### Real functions -/

/-- `I_ν(x)`, `K_ν(x)` as real functions. -/
noncomputable def besselIr (ν x : ℝ) : ℝ := (besselI ν x).re
noncomputable def besselKr (ν x : ℝ) : ℝ := (besselK ν x).re

theorem besselIr_eq (ν : ℝ) {x : ℝ} (hx : 0 < x) : (besselIr ν x : ℂ) = besselI ν x :=
  Complex.ext (ofReal_re _) (by rw [ofReal_im, (besselI_besselK_ofReal_im ν hx).1])

theorem besselKr_eq (ν : ℝ) {x : ℝ} (hx : 0 < x) : (besselKr ν x : ℂ) = besselK ν x :=
  Complex.ext (ofReal_re _) (by rw [ofReal_im, (besselI_besselK_ofReal_im ν hx).2])

/-- `I_0(0) = 1`, `I_ν(0) = 0` for `ν ≠ 0`. -/
theorem dlmf_figure_10_26_1_zero : besselI 0 0 = 1 ∧ ∀ ν : ℂ, ν ≠ 0 → besselI ν 0 = 0 := by
  refine ⟨?_, fun ν hν => ?_⟩
  · rw [besselI_eq_mul_besselE, cpow_zero, mul_zero, besselE_zero, zero_add, Complex.Gamma_one, inv_one,
      one_mul]
  · rw [besselI_eq_mul_besselE, mul_zero, zero_cpow hν, zero_mul]

/-- `I_ν(x) > 0`, `ν > −1`. -/
theorem besselIr_pos {ν : ℝ} (hν : -1 < ν) {x : ℝ} (hx : 0 < x) : 0 < besselIr ν x := besselI_pos hν hx

/-! ### Derivatives -/

theorem hasDerivAt_besselI (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (besselI ν) (besselI (ν + 1) z + ν / z * besselI ν z) z ∧
    HasDerivAt (besselI (ν + 1)) (besselI ν z - (ν + 1) / z * besselI (ν + 1) z) z := by
  have hs := I_mul_mem_slit hz
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; exact lt_irrefl _ hz
  have hH : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hE : ∀ μ : ℂ, cexp (-(μ * π * I / 2)) * cexp (μ * π * I / 2) = 1 := fun μ => by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hE1 : cexp ((ν + 1) * π * I / 2) = I * cexp (ν * π * I / 2) := by
    rw [show (ν + 1) * π * I / 2 = π / 2 * I + ν * π * I / 2 by ring, Complex.exp_add,
      Complex.exp_pi_div_two_mul_I]
  have hrep : ∀ μ : ℂ, besselI μ =ᶠ[𝓝 z] fun z => cexp (-(μ * π * I / 2)) * besselJ μ (I * z) := fun μ => by
    filter_upwards [hH.mem_nhds hz] with y hy
    rw [besselJ_I_mul hy, ← mul_assoc, hE, one_mul]
  have h3 : HasDerivAt (fun z : ℂ => I * z) I z := by simpa using (hasDerivAt_id z).const_mul I
  have hJ : ∀ μ, HasDerivAt (besselJ μ) (deriv (besselJ μ) (I * z)) (I * z) := fun μ =>
    (hasDerivAt_besselJ μ hs).differentiableAt.hasDerivAt
  have hcyl : ∀ μ, besselJ μ = cylinderC 1 0 μ := fun μ => funext fun z => cylinderC_besselJ μ z
  have d1 := (dlmf_10_6_2 1 0 ν hs).2
  have d2 := (dlmf_10_6_2 1 0 (ν + 1) hs).1
  rw [← hcyl, ← hcyl] at d1
  rw [add_sub_cancel_right, ← hcyl, ← hcyl] at d2
  rw [besselJ_I_mul hz, besselJ_I_mul hz, hE1] at d1 d2
  have hinv : ∀ a : ℂ, a / (I * z) = -I * (a / z) := fun a => by
    rw [div_mul_eq_div_div, div_I]; ring
  rw [hinv] at d1 d2
  constructor
  · refine ((((hJ ν).comp z h3).const_mul _).congr_of_eventuallyEq (hrep ν)).congr_deriv ?_
    rw [d1]
    linear_combination (-(I ^ 2) * (besselI (ν + 1) z + ν / z * besselI ν z)) * hE ν -
      (besselI (ν + 1) z + ν / z * besselI ν z) * I_sq
  · refine ((((hJ (ν + 1)).comp z h3).const_mul _).congr_of_eventuallyEq (hrep (ν + 1))).congr_deriv ?_
    have h5 := hE (ν + 1)
    rw [hE1] at h5
    rw [d2]
    linear_combination (besselI ν z + I ^ 2 * ((ν + 1) / z * besselI (ν + 1) z)) * h5 +
      ((ν + 1) / z * besselI (ν + 1) z) * I_sq

/-- `K_ν′ = −½(K_{ν−1} + K_{ν+1})`. -/
theorem hasDerivAt_besselK (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (besselK ν) (-(1 / 2 * (besselK (ν - 1) z + besselK (ν + 1) z))) z := by
  have hs := I_mul_mem_slit hz
  have hH : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hrep : besselK ν =ᶠ[𝓝 z] fun z => π * I / 2 * cexp (ν * π * I / 2) * hankelH1 ν (I * z) := by
    filter_upwards [hH.mem_nhds hz] with y hy using besselK_eq_hankelH1 ν hy
  have h3 : HasDerivAt (fun z : ℂ => I * z) I z := by simpa using (hasDerivAt_id z).const_mul I
  have hcyl : ∀ μ, hankelH1 μ = cylinderC 1 I μ := fun μ => funext fun z => cylinderC_hankelH1 μ z
  have hd : HasDerivAt (hankelH1 ν) (deriv (hankelH1 ν) (I * z)) (I * z) := by
    rw [hcyl]; exact (hasDerivAt_cylinderC 1 I ν hs).differentiableAt.hasDerivAt
  have d1 := (dlmf_10_6_1 1 I ν hs).2
  rw [← hcyl, ← hcyl, ← hcyl] at d1
  refine (((hd.comp z h3).const_mul _).congr_of_eventuallyEq hrep).congr_deriv ?_
  have e1 : cexp ((ν + 1) * π * I / 2) = I * cexp (ν * π * I / 2) := by
    rw [show (ν + 1) * π * I / 2 = π / 2 * I + ν * π * I / 2 by ring, Complex.exp_add,
      Complex.exp_pi_div_two_mul_I]
  have e2 : cexp ((ν - 1) * π * I / 2) = -I * cexp (ν * π * I / 2) := by
    rw [show (ν - 1) * π * I / 2 = -(π / 2 * I) + ν * π * I / 2 by ring, Complex.exp_add, Complex.exp_neg,
      Complex.exp_pi_div_two_mul_I, inv_I]
  rw [besselK_eq_hankelH1 _ hz, besselK_eq_hankelH1 _ hz, e1, e2]
  linear_combination (-(π * I ^ 2 / 4 * cexp (ν * π * I / 2))) * d1

theorem hasDerivAt_besselIr (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselIr ν) (besselIr (ν + 1) x + ν / x * besselIr ν x) x ∧
    HasDerivAt (besselIr (ν + 1)) (besselIr ν x - (ν + 1) / x * besselIr (ν + 1) x) x := by
  obtain ⟨h1, h2⟩ := hasDerivAt_besselI (ν : ℂ) (z := (x : ℂ)) (by simpa using hx)
  have e : (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [e, ← besselIr_eq ν hx, ← besselIr_eq (ν + 1) hx] at h1 h2
  constructor
  · refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1.comp_ofReal).congr_deriv ?_
    rw [reCLM_apply, ← ofReal_div, ← ofReal_mul, ← ofReal_add, ofReal_re]
  · refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h2.comp_ofReal).congr_deriv ?_
    rw [reCLM_apply, ← ofReal_div, ← ofReal_mul, ← ofReal_sub, ofReal_re]

theorem hasDerivAt_besselKr (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselKr ν) (-(1 / 2 * (besselKr (ν - 1) x + besselKr (ν + 1) x))) x := by
  have h1 := hasDerivAt_besselK (ν : ℂ) (z := (x : ℂ)) (by simpa using hx)
  rw [show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; rfl,
    show (ν : ℂ) - 1 = ((ν - 1 : ℝ) : ℂ) by push_cast; rfl, ← besselKr_eq _ hx, ← besselKr_eq _ hx] at h1
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1.comp_ofReal).congr_deriv ?_
  rw [reCLM_apply, show -(1 / 2 * ((besselKr (ν - 1) x : ℂ) + besselKr (ν + 1) x)) =
    ((-(1 / 2 * (besselKr (ν - 1) x + besselKr (ν + 1) x)) : ℝ) : ℂ) by push_cast; ring, ofReal_re]

/-! ### `K_ν` -/

/-- `K_ν(x) = ½∫_{−∞}^∞ e^{−x cosh t}cosh(νt)dt`. -/
theorem besselKr_integral (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    Integrable (fun t : ℝ => Real.exp (-(x * Real.cosh t)) * Real.cosh (ν * t)) ∧
    besselKr ν x = 1 / 2 * ∫ t : ℝ, Real.exp (-(x * Real.cosh t)) * Real.cosh (ν * t) := by
  have hxr : 0 < (x : ℂ).re := by simpa using hx
  have key : ∀ μ : ℝ, Integrable (fun t : ℝ => Real.exp (-(x * Real.cosh t) - μ * t)) ∧
      besselKr μ x = 1 / 2 * ∫ t : ℝ, Real.exp (-(x * Real.cosh t) - μ * t) := fun μ => by
    have hr : ∀ t : ℝ, cexp (-((x : ℂ) * Real.cosh t) - (μ : ℂ) * t) =
        ((Real.exp (-(x * Real.cosh t) - μ * t) : ℝ) : ℂ) := fun t => by push_cast; rfl
    have h1 := integrable_besselK_integrand (μ : ℂ) hxr
    have h2 := besselK_eq_integral (μ : ℂ) hxr
    simp only [hr] at h1 h2
    refine ⟨h1.re.congr (Eventually.of_forall fun t => ofReal_re _), ?_⟩
    rw [integral_complex_ofReal, ← besselKr_eq μ hx] at h2
    refine ofReal_inj.1 ?_
    rw [h2, ofReal_mul, ofReal_div, ofReal_one, ofReal_ofNat]
  obtain ⟨i1, k1⟩ := key ν
  obtain ⟨i2, k2⟩ := key (-ν)
  have h3 : besselKr (-ν) x = besselKr ν x := by
    have := besselK_neg (ν : ℂ) hxr
    rw [besselKr, besselKr, ← this]; push_cast; rfl
  have e : ∀ t : ℝ, Real.exp (-(x * Real.cosh t)) * Real.cosh (ν * t) =
      1 / 2 * (Real.exp (-(x * Real.cosh t) - ν * t) + Real.exp (-(x * Real.cosh t) - -ν * t)) := fun t => by
    rw [Real.cosh_eq (ν * t), sub_eq_add_neg, sub_eq_add_neg, Real.exp_add, Real.exp_add, neg_mul, neg_neg]; ring
  simp only [e]
  refine ⟨(i1.add i2).const_mul _, ?_⟩
  rw [integral_const_mul, integral_add i1 i2]
  linarith

theorem besselKr_lt_of {f : ℝ → ℝ} {ν x : ℝ} (hx : 0 < x) (hc : Continuous f)
    (hf : Integrable f)
    (hle : ∀ t, Real.exp (-(x * Real.cosh t)) * Real.cosh (ν * t) ≤ f t) {t₀ : ℝ}
    (hlt : Real.exp (-(x * Real.cosh t₀)) * Real.cosh (ν * t₀) < f t₀) :
    besselKr ν x < 1 / 2 * ∫ t, f t := by
  obtain ⟨i1, k1⟩ := besselKr_integral ν hx
  have hcs : Continuous fun t : ℝ => Real.exp (-(x * Real.cosh t)) * Real.cosh (ν * t) := by
    have := Real.continuous_cosh; fun_prop
  have h := integral_pos_of_integrable_nonneg_nonzero (μ := volume) (x := t₀) (hc.sub hcs) (hf.sub i1)
    (fun t => sub_nonneg.2 (hle t)) (sub_pos.2 hlt).ne'
  simp only [Pi.sub_apply] at h
  rw [integral_sub hf i1] at h
  rw [k1]; linarith

/-- `K_ν(x) > 0`. -/
theorem besselKr_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) : 0 < besselKr ν x := by
  obtain ⟨i1, k1⟩ := besselKr_integral ν hx
  have hcs : Continuous fun t : ℝ => Real.exp (-(x * Real.cosh t)) * Real.cosh (ν * t) := by
    have := Real.continuous_cosh; fun_prop
  have hp : ∀ t : ℝ, 0 < Real.exp (-(x * Real.cosh t)) * Real.cosh (ν * t) := fun t =>
    mul_pos (Real.exp_pos _) (Real.cosh_pos _)
  have := integral_pos_of_integrable_nonneg_nonzero (μ := volume) (x := 0) hcs i1 (fun t => (hp t).le) (hp 0).ne'
  rw [k1]; positivity

/-- `K_ν(x)` increases with `ν ≥ 0`. -/
theorem besselKr_lt_order {ν μ : ℝ} (hν : 0 ≤ ν) (h : ν < μ) {x : ℝ} (hx : 0 < x) :
    besselKr ν x < besselKr μ x := by
  obtain ⟨i2, k2⟩ := besselKr_integral μ hx
  rw [k2]
  refine besselKr_lt_of (t₀ := 1) hx (by have := Real.continuous_cosh; fun_prop) i2 (fun t => ?_) ?_
  · refine mul_le_mul_of_nonneg_left (Real.cosh_le_cosh.2 ?_) (Real.exp_pos _).le
    rw [abs_mul, abs_mul, abs_of_nonneg hν, abs_of_nonneg (hν.trans h.le)]
    gcongr
  · refine mul_lt_mul_of_pos_left (Real.cosh_lt_cosh.2 ?_) (Real.exp_pos _)
    rw [mul_one, mul_one, abs_of_nonneg hν, abs_of_nonneg (hν.trans h.le)]
    exact h

/-- `K_ν′(x) < 0` (Figure 10.26.6), and `K_ν` decreases. -/
theorem deriv_besselKr_neg (ν : ℝ) {x : ℝ} (hx : 0 < x) : deriv (besselKr ν) x < 0 := by
  rw [(hasDerivAt_besselKr ν hx).deriv]
  have := besselKr_pos (ν - 1) hx
  have := besselKr_pos (ν + 1) hx
  linarith

theorem strictAntiOn_of_deriv_Ioi {f f' : ℝ → ℝ} (h : ∀ x, 0 < x → HasDerivAt f (f' x) x)
    (h' : ∀ x, 0 < x → f' x < 0) : StrictAntiOn f (Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    fun x hx => by rw [interior_Ioi] at hx; rw [(h x hx).deriv]; exact h' x hx

theorem strictMonoOn_of_deriv_Ioi {f f' : ℝ → ℝ} (h : ∀ x, 0 < x → HasDerivAt f (f' x) x)
    (h' : ∀ x, 0 < x → 0 < f' x) : StrictMonoOn f (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    fun x hx => by rw [interior_Ioi] at hx; rw [(h x hx).deriv]; exact h' x hx

theorem besselKr_strictAntiOn (ν : ℝ) : StrictAntiOn (besselKr ν) (Ioi 0) :=
  strictAntiOn_of_deriv_Ioi (fun _ hx => hasDerivAt_besselKr ν hx) fun x hx => by
    rw [← (hasDerivAt_besselKr ν hx).deriv]; exact deriv_besselKr_neg ν hx

/-- **Figure 10.26.2**: `e^xK_ν(x)` decreases. -/
theorem exp_mul_besselKr_strictAntiOn (ν : ℝ) :
    StrictAntiOn (fun x => Real.exp x * besselKr ν x) (Ioi 0) := by
  refine strictAntiOn_of_deriv_Ioi (fun x hx => (Real.hasDerivAt_exp x).mul (hasDerivAt_besselKr ν hx))
    fun x hx => ?_
  obtain ⟨i1, k1⟩ := besselKr_integral (ν - 1) hx
  obtain ⟨i2, k2⟩ := besselKr_integral (ν + 1) hx
  have hsum : ∀ t : ℝ, 1 / 2 * (Real.exp (-(x * Real.cosh t)) * Real.cosh ((ν - 1) * t) +
      Real.exp (-(x * Real.cosh t)) * Real.cosh ((ν + 1) * t)) =
      Real.exp (-(x * Real.cosh t)) * Real.cosh (ν * t) * Real.cosh t := fun t => by
    rw [show (ν - 1) * t = ν * t - t by ring, show (ν + 1) * t = ν * t + t by ring, Real.cosh_sub,
      Real.cosh_add]; ring
  have hp : ∀ t : ℝ, 0 < Real.exp (-(x * Real.cosh t)) * Real.cosh (ν * t) := fun t =>
    mul_pos (Real.exp_pos _) (Real.cosh_pos _)
  have h := besselKr_lt_of (ν := ν) (t₀ := 1) (f := fun t => 1 / 2 * (Real.exp (-(x * Real.cosh t)) *
      Real.cosh ((ν - 1) * t) + Real.exp (-(x * Real.cosh t)) * Real.cosh ((ν + 1) * t))) hx
    (by have := Real.continuous_cosh; fun_prop) ((i1.add i2).const_mul _)
    (fun t => by beta_reduce; rw [hsum]; exact le_mul_of_one_le_right (hp t).le (Real.one_le_cosh t))
    (by beta_reduce; rw [hsum]; exact lt_mul_of_one_lt_right (hp 1) (Real.one_lt_cosh.2 one_ne_zero))
  rw [integral_const_mul, integral_add i1 i2] at h
  have h2 : besselKr ν x < 1 / 2 * (besselKr (ν - 1) x + besselKr (ν + 1) x) := by rw [k1, k2]; linarith
  have := Real.exp_pos x
  nlinarith

/-- `K_ν(x) → ∞` as `x → 0+`. -/
theorem tendsto_besselKr_zero (ν : ℝ) : Tendsto (besselKr ν) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro M
  set T : ℝ := |M| * Real.exp 1 + 1 with hT
  have hT0 : 0 < T := by positivity
  have hc := Real.cosh_pos T
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / Real.cosh T by positivity)] with x hx
  obtain ⟨i1, k1⟩ := besselKr_integral ν hx.1
  have hxT : x * Real.cosh T ≤ 1 := ((lt_div_iff₀ hc).1 hx.2).le
  have h1 : ∫ t in Icc (-T) T, Real.exp (-1) ≤
      ∫ t : ℝ, Real.exp (-(x * Real.cosh t)) * Real.cosh (ν * t) := by
    refine le_trans (setIntegral_mono_on (by simp) i1.integrableOn measurableSet_Icc fun t ht => ?_)
      (setIntegral_le_integral i1 (Eventually.of_forall fun t => by
        have := Real.cosh_pos (ν * t); positivity))
    have h2 : Real.cosh t ≤ Real.cosh T := Real.cosh_le_cosh.2 (by
      rw [abs_of_pos hT0]; exact abs_le.2 ht)
    have h3 : x * Real.cosh t ≤ 1 := (mul_le_mul_of_nonneg_left h2 hx.1.le).trans hxT
    calc Real.exp (-1) ≤ Real.exp (-(x * Real.cosh t)) * 1 := by
          rw [mul_one]; exact Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := by gcongr; exact Real.one_le_cosh _
  have h4 : ∫ t in Icc (-T) T, Real.exp (-1) = 2 * T * Real.exp (-1) := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring
  rw [h4] at h1
  rw [k1]
  have h5 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
  have h6 : |M| ≤ T * Real.exp (-1) := by
    rw [hT, add_mul, mul_assoc, h5]; have := Real.exp_pos (-1); linarith
  linarith [le_abs_self M]

/-! ### Large `x` -/

/-- `(2x/π)^{1/2}e^xK_ν(x) → 1`. -/
theorem tendsto_besselKr_scaled (ν : ℝ) :
    Tendsto (fun x : ℝ => √(2 / π) * √x * Real.exp x * besselKr ν x) atTop (𝓝 1) := by
  have hcob : Tendsto (fun x : ℝ => (x : ℂ)) atTop (Bornology.cobounded ℂ) :=
    tendsto_norm_atTop_iff_cobounded.1 (tendsto_abs_atTop_atTop.congr fun x => by
      rw [norm_real, Real.norm_eq_abs])
  have h := (Complex.continuous_re.tendsto _).comp ((dlmf_10_25_3_principal ν).comp hcob)
  rw [one_re] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have e : (x : ℂ) ^ (1 / 2 : ℂ) = ((√x : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow hx.le]; push_cast; rfl
  simp only [Function.comp_apply]
  rw [e, ← besselKr_eq ν hx, ← ofReal_exp, ← ofReal_mul, ← ofReal_mul, ← ofReal_mul, ofReal_re]

/-- `(2πx)^{1/2}e^{−x}I_ν(x) → 1`. -/
theorem tendsto_besselIr_scaled (ν : ℝ) :
    Tendsto (fun x : ℝ => √(2 * π) * √x * Real.exp (-x) * besselIr ν x) atTop (𝓝 1) := by
  have hπ := Real.pi_pos
  have h2 := tendsto_hankelH2_I_mul (ν : ℂ)
  -- the `H^{(1)}` part
  have hdec : Tendsto (fun x : ℝ => ((Real.exp (-(2 * x)) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.exp (-(2 * x))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)
    have := (continuous_ofReal.tendsto 0).comp h1
    rwa [ofReal_zero] at this
  have hK := ((continuous_ofReal.tendsto _).comp (tendsto_besselKr_scaled ν)).mul hdec
  rw [ofReal_one, one_mul] at hK
  have hsum := h2.add (hK.const_mul (((√(π / 2) : ℝ) : ℂ) * cexp (-(ν * π * I / 2)) /
    (((√(2 / π) : ℝ) : ℂ) * (π * I / 2 * cexp (ν * π * I / 2)))))
  rw [mul_zero, add_zero] at hsum
  have h3 := (Complex.continuous_re.tendsto _).comp hsum
  rw [one_re] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hxr : 0 < (x : ℂ).re := by simpa using hx
  have hc1 : ((√(2 / π) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have hc2 : π * I / 2 * cexp (ν * π * I / 2) ≠ 0 := mul_ne_zero (div_ne_zero (mul_ne_zero
    (ofReal_ne_zero.2 hπ.ne') I_ne_zero) two_ne_zero) (Complex.exp_ne_zero _)
  have hs : √(2 * π) = 2 * √(π / 2) := by
    rw [show 2 * π = 2 ^ 2 * (π / 2) by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hJ : besselI ν x = cexp (-(ν * π * I / 2)) * (1 / 2 * (hankelH1 ν (I * x) + hankelH2 ν (I * x))) := by
    rw [← dlmf_10_4_4_J, besselJ_I_mul hxr, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
      one_mul]
  have hexp : ((Real.exp x : ℝ) : ℂ) * ((Real.exp (-(2 * x)) : ℝ) : ℂ) = cexp (-(x : ℂ)) := by
    rw [← ofReal_mul, ← Real.exp_add, show x + -(2 * x) = -x by ring]; push_cast; rfl
  simp only [Function.comp_apply]
  have hval : ((√(2 * π) * √x * Real.exp (-x) * besselIr ν x : ℝ) : ℂ) =
      ((√(π / 2) : ℝ) : ℂ) * cexp (-(ν * π * I / 2)) * ((√x : ℝ) : ℂ) * cexp (-(x : ℂ)) * hankelH2 ν (I * x) +
      ((√(π / 2) : ℝ) : ℂ) * cexp (-(ν * π * I / 2)) /
        (((√(2 / π) : ℝ) : ℂ) * (π * I / 2 * cexp (ν * π * I / 2))) *
        (((√(2 / π) * √x * Real.exp x * besselKr ν x : ℝ) : ℂ) * ((Real.exp (-(2 * x)) : ℝ) : ℂ)) := by
    have e1 : (((√(2 / π) * √x * Real.exp x * besselKr ν x : ℝ) : ℂ) * ((Real.exp (-(2 * x)) : ℝ) : ℂ)) =
        ((√(2 / π) : ℝ) : ℂ) * (π * I / 2 * cexp (ν * π * I / 2)) *
          (((√x : ℝ) : ℂ) * cexp (-(x : ℂ)) * hankelH1 ν (I * x)) := by
      rw [ofReal_mul, ofReal_mul, ofReal_mul, besselKr_eq ν hx, besselK_eq_hankelH1 _ hxr, ← hexp]; ring
    rw [e1, ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hc1 hc2), hs]
    rw [ofReal_mul, ofReal_mul, ofReal_mul, besselIr_eq ν hx, hJ]
    push_cast; ring
  rw [← hval, ofReal_re]

theorem tendsto_exp_div_sqrt : Tendsto (fun x : ℝ => Real.exp x / √x) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (Real.tendsto_exp_div_pow_atTop 1)
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [pow_one]
  have : √x ≤ x := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have : 0 < √x := Real.sqrt_pos.2 (by linarith)
  gcongr

/-- `I_ν(x) → ∞`, `K_ν(x) → 0` as `x → ∞`. -/
theorem tendsto_besselIr_besselKr_atTop (ν : ℝ) :
    Tendsto (besselIr ν) atTop atTop ∧ Tendsto (besselKr ν) atTop (𝓝 0) := by
  have hπ := Real.pi_pos
  constructor
  · have h1 := (tendsto_besselIr_scaled ν).pos_mul_atTop one_pos
      (tendsto_exp_div_sqrt.atTop_mul_const (show (0 : ℝ) < (√(2 * π))⁻¹ by positivity))
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have a1 : √x ≠ 0 := (Real.sqrt_pos.2 hx).ne'
    have a2 : √(2 * π) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have a3 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc _ = Real.exp (-x) * Real.exp x * besselIr ν x * (√(2 * π) * (√(2 * π))⁻¹) * (√x * (√x)⁻¹) := by
          ring
      _ = _ := by rw [a3, mul_inv_cancel₀ a1, mul_inv_cancel₀ a2]; ring
  · have h0 : Tendsto (fun x : ℝ => (Real.exp x)⁻¹) atTop (𝓝 0) := Real.tendsto_exp_atTop.inv_tendsto_atTop
    have h1 := ((tendsto_besselKr_scaled ν).mul h0).mul_const ((√(2 / π))⁻¹)
    rw [mul_zero, zero_mul] at h1
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_gt_atTop 0] with x hx using (besselKr_pos ν hx).le
    · filter_upwards [eventually_ge_atTop 1] with x hx
      have hx0 : 0 < x := by linarith
      have a1 : √(2 / π) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
      have hK := besselKr_pos ν hx0
      calc besselKr ν x ≤ √x * besselKr ν x := le_mul_of_one_le_left hK.le (Real.one_le_sqrt.2 hx)
        _ = _ := by have := (Real.exp_pos x).ne'; field_simp

/-! ### `I_ν` -/

/-- `I_ν′(x) > 0` (Figure 10.26.5), `ν ≥ 0`, and `I_ν` increases. -/
theorem deriv_besselIr_pos {ν : ℝ} (hν : 0 ≤ ν) {x : ℝ} (hx : 0 < x) : 0 < deriv (besselIr ν) x := by
  rw [(hasDerivAt_besselIr ν hx).1.deriv]
  have := besselIr_pos (by linarith : -1 < ν) hx
  have := besselIr_pos (by linarith : -1 < ν + 1) hx
  positivity

theorem besselIr_strictMonoOn {ν : ℝ} (hν : 0 ≤ ν) : StrictMonoOn (besselIr ν) (Ioi 0) :=
  strictMonoOn_of_deriv_Ioi (fun _ hx => (hasDerivAt_besselIr ν hx).1) fun x hx => by
    rw [← (hasDerivAt_besselIr ν hx).1.deriv]; exact deriv_besselIr_pos hν hx

/-- Limits at `0`. -/
theorem tendsto_besselIr_zero {ν : ℝ} (hν : 0 ≤ ν) :
    Tendsto (besselIr ν) (𝓝[>] 0) (𝓝 (if ν = 0 then 1 else 0)) := by
  have h1 : Tendsto (fun x : ℝ => (((1 / 2 * x) ^ ν : ℝ) : ℂ) * besselE ν (I * x)) (𝓝[>] 0)
      (𝓝 ((((1 / 2 * 0) ^ ν : ℝ) : ℂ) * besselE ν (I * (0 : ℝ)))) := by
    have hc : ContinuousAt (fun x : ℝ => (((1 / 2 * x) ^ ν : ℝ) : ℂ) * besselE ν (I * x)) 0 := by
      refine ContinuousAt.mul (continuous_ofReal.continuousAt.comp
        (ContinuousAt.rpow_const (by fun_prop) (Or.inr hν))) ?_
      exact ((differentiable_besselE_z (ν : ℂ)).continuous.comp (by fun_prop :
        Continuous fun x : ℝ => I * (x : ℂ))).continuousAt
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hv : (((((1 / 2 * 0) ^ ν : ℝ) : ℂ) * besselE ν (I * (0 : ℝ)))).re = if ν = 0 then 1 else 0 := by
    rw [mul_zero, ofReal_zero, mul_zero, besselE_zero]
    split_ifs with h
    · subst h; simp [Complex.Gamma_one]
    · rw [Real.zero_rpow h]; simp
  have h2 := (Complex.continuous_re.tendsto _).comp h1
  rw [hv] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : (0 : ℝ) < x := hx
  simp only [Function.comp_apply]
  rw [besselIr, besselI_eq_mul_besselE, ofReal_cpow (by positivity : (0 : ℝ) ≤ 1 / 2 * x)]
  push_cast; rfl

/-- `W = x(I_ν′I_μ − I_νI_μ′)`. -/
noncomputable def besselIW (ν μ x : ℝ) : ℝ :=
  x * (besselIr (ν + 1) x * besselIr μ x - besselIr ν x * besselIr (μ + 1) x) +
    (ν - μ) * (besselIr ν x * besselIr μ x)

theorem hasDerivAt_besselIW (ν μ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselIW ν μ) ((ν ^ 2 - μ ^ 2) / x * (besselIr ν x * besselIr μ x)) x := by
  obtain ⟨a1, a2⟩ := hasDerivAt_besselIr ν hx
  obtain ⟨b1, b2⟩ := hasDerivAt_besselIr μ hx
  refine (((hasDerivAt_id x).mul ((a2.mul b1).sub (a1.mul b2))).add ((a1.mul b1).const_mul (ν - μ))).congr_deriv ?_
  simp only [id, Pi.sub_apply, Pi.mul_apply]
  field_simp
  ring

theorem besselIW_neg {ν μ : ℝ} (hν : 0 ≤ ν) (h : ν < μ) {x : ℝ} (hx : 0 < x) : besselIW ν μ x < 0 := by
  have hμ : 0 < μ := hν.trans_lt h
  have hanti : StrictAntiOn (besselIW ν μ) (Ioi 0) :=
    strictAntiOn_of_deriv_Ioi (fun _ hx => hasDerivAt_besselIW ν μ hx) fun y hy => by
      have := besselIr_pos (by linarith : -1 < ν) hy
      have := besselIr_pos (by linarith : -1 < μ) hy
      have h1 : (ν ^ 2 - μ ^ 2) / y < 0 := div_neg_of_neg_of_pos (by nlinarith) hy
      exact mul_neg_of_neg_of_pos h1 (by positivity)
  have h0 : Tendsto (besselIW ν μ) (𝓝[>] 0) (𝓝 0) := by
    have t0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have a := tendsto_besselIr_zero hν
    have a1 := tendsto_besselIr_zero (by linarith : 0 ≤ ν + 1)
    have b := tendsto_besselIr_zero hμ.le
    have b1 := tendsto_besselIr_zero (by linarith : 0 ≤ μ + 1)
    rw [ite_eq_right hμ.ne'] at b
    have := (t0.mul ((a1.mul b).sub (a.mul b1))).add ((a.mul b).const_mul (ν - μ))
    simp only [mul_zero, zero_mul, add_zero] at this
    exact this
  have h1 : besselIW ν μ (x / 2) ≤ 0 := by
    refine ge_of_tendsto h0 ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hx)] with y hy
    exact (hanti hy.1 (half_pos hx) hy.2).le
  exact (hanti (half_pos hx) hx (half_lt_self hx)).trans_le h1

/-- `I_ν(x)` decreases with `ν ≥ 0`. -/
theorem besselIr_lt_order {ν μ : ℝ} (hν : 0 ≤ ν) (h : ν < μ) {x : ℝ} (hx : 0 < x) :
    besselIr μ x < besselIr ν x := by
  have hπ := Real.pi_pos
  have hpν : ∀ y, 0 < y → 0 < besselIr ν y := fun y hy => besselIr_pos (by linarith) hy
  have hmono : StrictMonoOn (fun y => besselIr μ y / besselIr ν y) (Ioi 0) := by
    refine strictMonoOn_of_deriv_Ioi (fun y hy => (hasDerivAt_besselIr μ hy).1.div
      (hasDerivAt_besselIr ν hy).1 (hpν y hy).ne') fun y hy => ?_
    have hy0 : 0 < y := hy
    have h1 := besselIW_neg hν h hy
    refine div_pos ?_ (pow_pos (hpν y hy) 2)
    have e : (besselIr (μ + 1) y + μ / y * besselIr μ y) * besselIr ν y -
        besselIr μ y * (besselIr (ν + 1) y + ν / y * besselIr ν y) = -besselIW ν μ y / y := by
      rw [besselIW]; field_simp; ring
    rw [e]
    exact div_pos (by linarith) hy0
  have hlim : Tendsto (fun y => besselIr μ y / besselIr ν y) atTop (𝓝 1) := by
    have h1 := (tendsto_besselIr_scaled μ).div (tendsto_besselIr_scaled ν) one_ne_zero
    rw [div_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    have a1 : 0 < √y := Real.sqrt_pos.2 hy
    simp only [Pi.div_apply]
    exact mul_div_mul_left _ _ (by positivity)
  have hx1 : x + 1 ∈ Ioi (0 : ℝ) := by show 0 < x + 1; linarith
  have h2 : besselIr μ (x + 1) / besselIr ν (x + 1) ≤ 1 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (x + 1)] with y hy
    exact hmono.monotoneOn hx1 (lt_of_lt_of_le hx1 hy) hy
  have h3 := (hmono hx hx1 (by linarith)).trans_le h2
  exact (div_lt_one (hpν x hx)).1 h3

/-- **Figure 10.26.2**: `e^{−x}I_0(x)` decreases. -/
theorem exp_neg_mul_besselIr_zero_strictAntiOn :
    StrictAntiOn (fun x => Real.exp (-x) * besselIr 0 x) (Ioi 0) := by
  refine strictAntiOn_of_deriv_Ioi (fun x hx =>
    ((hasDerivAt_neg x).exp).mul (hasDerivAt_besselIr 0 hx).1) fun x hx => ?_
  have h1 := besselIr_lt_order le_rfl (zero_lt_one' ℝ) hx
  have h2 := Real.exp_pos (-x)
  rw [zero_div, zero_mul, add_zero, zero_add]
  nlinarith

end Azurite.DLMF
