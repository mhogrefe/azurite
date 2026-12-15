/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section2

@[expose] public section

/-!
# §8.2(ii): analytic continuation of the incomplete gamma functions

**General values.** DLMF's general values are integrals 8.2.1–8.2.2 along arbitrary paths, which
live on the Riemann surface of the logarithm. Here a point of that surface is a logarithm `w`
(`z = e^w`):
* `incGammaLowerGen a w` is 8.2.1 along the ray `t = e^w s`, with `t^{a−1} = e^{(a−1)(w + ln s)}`
  continued along it (`ℜa > 0`). It equals `e^{aw} J_{a−1}(e^w)` (`incGammaLowerGen_eq`) and the
  principal value at `w = ln z` (`incGammaLowerGen_log`).
* `incGammaUpperGen a w = Γ(a) − γ(a, e^w)`, the principal `Γ(a, z)` at `w = ln z` by 8.2.3.

8.2.8–8.2.11 then follow; 8.2.10 uses the reflection formula.

**Continuation in `a`.**
* `Γ(a, z)` is entire in `a` for `z ∉ (−∞, 0]` (`differentiable_incGammaUpper_param`), by
  differentiation under the integral.
* `γ(a, z)` continues to `Γ(a) − Γ(a, z)` (`incGammaLowerCont`). It is meromorphic in `a`, with
  simple poles at `a = −n` of residue `(−1)ⁿ/n!` (`residue_incGammaLowerCont`).
* "`γ*(a, z)` is entire in `z`" is `differentiable_incGammaStar_integral` (Section2) for `ℜa > 0`.
  Entireness in `a` needs the continuation of `γ*` to `ℜa ≤ 0`, which DLMF gives by the series
  8.7.1. It is deferred to §8.7.

**§7.16** (deferred there to this chapter):
* `∫₀ˣ e^{−tᵖ} dt = (1/p) γ(1/p, xᵖ)`;
* `∫₀ˣ e^{tᵖ} dt = (1/p) e^{−πi/p} γ(1/p, −xᵖ)`;

for `p > 0`, `x ≥ 0` (`generalizedErf_eq_incGammaLower`, `generalizedDawson_eq_incGammaLower`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### General values in logarithmic coordinates -/

/-- The general value of `γ(a, z)` at the point `z = e^w` of the Riemann surface of the
logarithm: the integral 8.2.1 along the ray from `0` to `e^w`, `t = e^w s`, with `t^{a−1}`
continued along it, `t^{a−1} = e^{(a−1)(w + ln s)}`.  (`ℜa > 0`.) -/
noncomputable def incGammaLowerGen (a w : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, cexp ((a - 1) * (w + Real.log s)) * cexp (-(cexp w * s)) * cexp w

theorem incGammaLowerGen_eq (a w : ℂ) :
    incGammaLowerGen a w = cexp (a * w) * incGammaJ (a - 1) (cexp w) := by
  rw [incGammaLowerGen, incGammaJ, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs => ?_)
  rw [uIoc_of_le zero_le_one] at hs
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.1.ne'
  rw [cpow_def_of_ne_zero hs0, ← ofReal_log hs.1.le]
  have : cexp ((a - 1) * (w + Real.log s)) * cexp w =
      cexp (a * w) * cexp (Real.log s * (a - 1)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  linear_combination cexp (-(cexp w * s)) * this

/-- On the principal sheet (`w = ln z`) the general value is the principal value. -/
theorem incGammaLowerGen_log (a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    incGammaLowerGen a (log z) = incGammaLower a z := by
  rw [incGammaLowerGen_eq, exp_log hz, incGammaLower_eq_cpow_mul hz, cpow_def_of_ne_zero hz,
    mul_comm a]

/-- The general value of `Γ(a, z)` at `z = e^w`: `Γ(a) − γ(a, z)` (8.2.3 on every sheet). -/
noncomputable def incGammaUpperGen (a w : ℂ) : ℂ := Gamma a - incGammaLowerGen a w

theorem incGammaUpperGen_log {a : ℂ} (ha : 0 < a.re) {z : ℂ} (hz : z ∈ slitPlane) :
    incGammaUpperGen a (log z) = incGammaUpper a z := by
  rw [incGammaUpperGen, incGammaLowerGen_log a (slitPlane_ne_zero hz), ← dlmf_8_2_3 ha hz]
  ring

theorem cexp_two_pi_mul_I_int (m : ℤ) : cexp (2 * π * m * I) = 1 := by
  rw [Complex.exp_eq_one_iff]; exact ⟨m, by ring⟩

/-- **DLMF 8.2.8**: `γ(a, z e^{2πmi}) = e^{2πmia} γ(a, z)`. -/
theorem dlmf_8_2_8 (a w : ℂ) (m : ℤ) :
    incGammaLowerGen a (w + 2 * π * m * I) = cexp (2 * π * m * I * a) * incGammaLowerGen a w := by
  rw [incGammaLowerGen_eq, incGammaLowerGen_eq, Complex.exp_add w, cexp_two_pi_mul_I_int, mul_one,
    show a * (w + 2 * π * m * I) = a * w + 2 * π * m * I * a by ring, Complex.exp_add]
  ring

/-- **DLMF 8.2.8** at a point of the principal sheet: `γ(a, z e^{2πmi}) = e^{2πmia} γ(a, z)` with
`γ(a, z)` the principal value (`z ≠ 0`). -/
theorem dlmf_8_2_8_principal (a : ℂ) {z : ℂ} (hz : z ≠ 0) (m : ℤ) :
    incGammaLowerGen a (log z + 2 * π * m * I) = cexp (2 * π * m * I * a) * incGammaLower a z := by
  rw [dlmf_8_2_8, incGammaLowerGen_log a hz]

/-- **DLMF 8.2.9**: `Γ(a, z e^{2πmi}) = e^{2πmia} Γ(a, z) + (1 − e^{2πmia}) Γ(a)`. -/
theorem dlmf_8_2_9 (a w : ℂ) (m : ℤ) :
    incGammaUpperGen a (w + 2 * π * m * I) =
      cexp (2 * π * m * I * a) * incGammaUpperGen a w +
        (1 - cexp (2 * π * m * I * a)) * Gamma a := by
  rw [incGammaUpperGen, incGammaUpperGen, dlmf_8_2_8]; ring

/-- **DLMF 8.2.9** at a point of the principal sheet (`ℜa > 0`, `z ∉ (−∞, 0]`). -/
theorem dlmf_8_2_9_principal {a : ℂ} (ha : 0 < a.re) {z : ℂ} (hz : z ∈ slitPlane) (m : ℤ) :
    incGammaUpperGen a (log z + 2 * π * m * I) =
      cexp (2 * π * m * I * a) * incGammaUpper a z + (1 - cexp (2 * π * m * I * a)) * Gamma a := by
  rw [dlmf_8_2_9, incGammaUpperGen_log ha hz]

/-- `Γ(a)(e^{−πia} − e^{πia}) = −2πi/Γ(1 − a)` for `ℜa > 0` (both sides `0` at the positive
integers, where `Γ(1 − a)` has a pole and `1/Γ(1 − a) = 0`). -/
theorem Gamma_mul_exp_sub {a : ℂ} (ha : 0 < a.re) :
    Gamma a * (cexp (-(π * I * a)) - cexp (π * I * a)) = -(2 * π * I) / Gamma (1 - a) := by
  have hs : cexp (-(π * I * a)) - cexp (π * I * a) = -(2 * I) * Complex.sin (π * a) := by
    rw [Complex.sin]; ring_nf; rw [I_sq]; ring_nf
  rw [hs]
  have hr := Complex.Gamma_mul_Gamma_one_sub a
  by_cases hsin : Complex.sin (π * a) = 0
  · rw [hsin, div_zero] at hr
    have hG : Gamma (1 - a) = 0 ∨ Gamma a = 0 := by
      rcases mul_eq_zero.1 hr with h | h
      · exact Or.inr h
      · exact Or.inl h
    rcases hG with h | h
    · rw [hsin, h, div_zero]; ring
    · exact absurd h (Gamma_ne_zero_of_re_pos ha)
  · have hG1 : Gamma (1 - a) ≠ 0 := by
      intro h; rw [h, mul_zero] at hr
      exact (div_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) hsin) hr.symm
    rw [eq_div_iff hG1]
    have hpi : (π : ℂ) = Gamma a * Gamma (1 - a) * Complex.sin (π * a) := by
      rw [hr]; field_simp
    linear_combination (2 * I) * hpi

/-- **DLMF 8.2.10**: `e^{−πia} Γ(a, z e^{πi}) − e^{πia} Γ(a, z e^{−πi}) = −2πi/Γ(1 − a)` (the
general values on either side of the principal sheet; `ℜa > 0`, where `γ` is given by 8.2.1, and
any `w`). -/
theorem dlmf_8_2_10 {a : ℂ} (ha : 0 < a.re) (w : ℂ) :
    cexp (-(π * I * a)) * incGammaUpperGen a (w + π * I) -
        cexp (π * I * a) * incGammaUpperGen a (w - π * I) = -(2 * π * I) / Gamma (1 - a) := by
  rw [← Gamma_mul_exp_sub ha, incGammaUpperGen, incGammaUpperGen, incGammaLowerGen_eq,
    incGammaLowerGen_eq]
  have e1 : cexp (w + π * I) = cexp (w - π * I) := by
    rw [Complex.exp_add, Complex.exp_sub, Complex.exp_pi_mul_I]; field_simp
  rw [e1]
  have e2 : cexp (-(π * I * a)) * cexp (a * (w + π * I)) =
      cexp (π * I * a) * cexp (a * (w - π * I)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  linear_combination (-incGammaJ (a - 1) (cexp (w - π * I))) * e2

/-- **DLMF 8.2.11**: `Γ(a, z e^{±πi}) = Γ(a)(1 − z^a e^{±πia} γ*(a, −z))` (`ℜa > 0`, `z ≠ 0`,
principal `z^a`). -/
theorem dlmf_8_2_11 {a : ℂ} (ha : 0 < a.re) {z : ℂ} (hz : z ≠ 0) :
    incGammaUpperGen a (log z + π * I) =
        Gamma a * (1 - z ^ a * cexp (π * I * a) * incGammaStar a (-z)) ∧
      incGammaUpperGen a (log z - π * I) =
        Gamma a * (1 - z ^ a * cexp (-(π * I * a)) * incGammaStar a (-z)) := by
  have hG := Gamma_ne_zero_of_re_pos ha
  have hz' : -z ≠ 0 := neg_ne_zero.2 hz
  have hst : incGammaStar a (-z) = 1 / Gamma a * incGammaJ (a - 1) (-z) := by
    rw [dlmf_8_2_7 hz', incGammaJ]
  have hm : cexp (log z + π * I) = -z := by
    rw [Complex.exp_add, exp_log hz, Complex.exp_pi_mul_I]; ring
  have hm' : cexp (log z - π * I) = -z := by
    rw [Complex.exp_sub, exp_log hz, Complex.exp_pi_mul_I]; field_simp
  have hza : z ^ a = cexp (a * log z) := by rw [cpow_def_of_ne_zero hz, mul_comm]
  refine ⟨?_, ?_⟩
  · rw [incGammaUpperGen, incGammaLowerGen_eq, hm, hst, hza,
      show a * (log z + π * I) = a * log z + π * I * a by ring, Complex.exp_add]
    field_simp
  · rw [incGammaUpperGen, incGammaLowerGen_eq, hm', hst, hza,
      show a * (log z - π * I) = a * log z + -(π * I * a) by ring, Complex.exp_add]
    field_simp

/-! ### `Γ(a, z)` is entire in `a` -/

theorem norm_clog_le_abs_log (w : ℂ) : ‖log w‖ ≤ |Real.log ‖w‖| + π := by
  have h := norm_le_abs_re_add_abs_im (log w)
  rw [log_re, log_im] at h
  have : |arg w| ≤ π := abs_le.2 ⟨(neg_pi_lt_arg w).le, arg_le_pi w⟩
  linarith

theorem abs_rlog_le_add_inv {x : ℝ} (hx : 0 < x) : |Real.log x| ≤ x + 1 / x := by
  have h1 := Real.log_le_sub_one_of_pos hx
  have h2 := Real.log_le_sub_one_of_pos (one_div_pos.2 hx)
  rw [Real.log_div one_ne_zero hx.ne', Real.log_one, zero_sub] at h2
  have : 0 < 1 / x := one_div_pos.2 hx
  rw [abs_le]; constructor <;> linarith

/-- `xᵠ ≤ x^{q₁} + x^{q₂}` for `x > 0`, `q₁ ≤ q ≤ q₂`. -/
theorem rpow_le_rpow_add_rpow {x q q₁ q₂ : ℝ} (hx : 0 < x) (h1 : q₁ ≤ q) (h2 : q ≤ q₂) :
    x ^ q ≤ x ^ q₁ + x ^ q₂ := by
  rcases le_or_gt 1 x with hx1 | hx1
  · have := Real.rpow_le_rpow_of_exponent_le hx1 h2
    linarith [Real.rpow_nonneg hx.le q₁]
  · have := Real.rpow_le_rpow_of_exponent_ge hx hx1.le h1
    linarith [Real.rpow_nonneg hx.le q₂]

theorem integrableOn_poly_bound {R : ℝ} (hR : 0 < R) (A B q₁ q₂ : ℝ) :
    IntegrableOn (fun s : ℝ => (A + (R + s)) * (B + (R + s) ^ q₁ + (R + s) ^ q₂) * Real.exp (-s))
      (Ioi 0) := by
  have h0 : IntegrableOn (fun s : ℝ => Real.exp (-s)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 one_pos).congr_fun (fun s _ => by simp) measurableSet_Ioi
  have hp := integrableOn_add_rpow_mul_exp_neg hR
  have hsum : IntegrableOn (fun s : ℝ => A * B * Real.exp (-s) +
      A * ((R + s) ^ q₁ * Real.exp (-s)) + A * ((R + s) ^ q₂ * Real.exp (-s)) +
      B * ((R + s) ^ (1 : ℝ) * Real.exp (-s)) + (R + s) ^ (q₁ + 1) * Real.exp (-s) +
      (R + s) ^ (q₂ + 1) * Real.exp (-s)) (Ioi 0) :=
    (((((h0.const_mul (A * B) : IntegrableOn (fun s : ℝ => A * B * Real.exp (-s)) (Ioi 0)
      volume).add
      ((hp q₁).const_mul A)).add ((hp q₂).const_mul A)).add ((hp 1).const_mul B)).add
      (hp (q₁ + 1))).add (hp (q₂ + 1))
  refine hsum.congr_fun (fun s hs => ?_) measurableSet_Ioi
  have hs : (0 : ℝ) < s := hs
  have hRs : (0 : ℝ) < R + s := by linarith
  simp only
  rw [Real.rpow_one, Real.rpow_add_one hRs.ne', Real.rpow_add_one hRs.ne']
  ring

/-- **DLMF §8.2(ii)**: "when `z ≠ 0`, `Γ(a, z)` is an entire function of `a`" (for the principal
value, `z ∉ (−∞, 0]`). -/
theorem differentiable_incGammaUpper_param {z : ℂ} (hz : z ∈ slitPlane) :
    Differentiable ℂ fun a => incGammaUpper a z := by
  intro a₀
  have hc := slitScale_pos hz
  set m := slitScale z / 2 with hm
  have hm0 : 0 < m := by rw [hm]; positivity
  set R := ‖z‖ + m with hR
  have hR0 : 0 < R := by positivity
  have hzb : z ∈ Metric.ball z m := Metric.mem_ball_self hm0
  set F : ℂ → ℝ → ℂ := fun a s => (z + s) ^ (a - 1) * cexp (-(z + s)) with hF
  set F' : ℂ → ℝ → ℂ := fun a s => (z + s) ^ (a - 1) * log (z + s) * cexp (-(z + s)) with hF'
  set q₁ := a₀.re - 2
  set q₂ := a₀.re
  set E := Real.exp (π * (|a₀.im| + 1)) * Real.exp (‖z‖ + m)
  set B := m ^ q₁ + m ^ q₂
  set bound : ℝ → ℝ := fun s =>
    E * ((1 / m + π + (R + s)) * (B + (R + s) ^ q₁ + (R + s) ^ q₂) * Real.exp (-s)) with hbound
  have hwmem : ∀ s : ℝ, 0 ≤ s → z + s ∈ slitPlane ∧ m ≤ ‖z + s‖ := fun s hs => by
    rw [hm]; exact slit_shift hz hzb hs
  have hwle : ∀ s : ℝ, 0 ≤ s → ‖z + s‖ ≤ R + s := fun s hs => by
    calc ‖z + s‖ ≤ ‖z‖ + ‖(s : ℂ)‖ := norm_add_le _ _
      _ = R + s - m := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs, hR]; ring
      _ ≤ R + s := by linarith
  have hderiv : ∀ a : ℂ, ∀ s : ℝ, 0 ≤ s → HasDerivAt (fun a => F a s) (F' a s) a := by
    intro a s hs
    have hw0 : z + s ≠ 0 := slitPlane_ne_zero (hwmem s hs).1
    have h := ((hasDerivAt_id a).sub_const 1).const_cpow (c := z + s) (Or.inl hw0)
    exact (h.mul_const (cexp (-(z + s)))).congr_deriv (by simp only [hF', id]; ring)
  have hbnd : ∀ᵐ s ∂(volume.restrict (Ioi 0)), ∀ a ∈ Metric.ball a₀ 1, ‖F' a s‖ ≤ bound s := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs a ha => ?_
    have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
    obtain ⟨-, hmw⟩ := hwmem s hs0
    have hMw := hwle s hs0
    have hw0 : 0 < ‖z + s‖ := lt_of_lt_of_le hm0 hmw
    rw [Metric.mem_ball, dist_eq_norm] at ha
    have hre : |(a - a₀).re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm _) ha
    have him : |(a - a₀).im| < 1 := lt_of_le_of_lt (Complex.abs_im_le_norm _) ha
    simp only [sub_re, sub_im] at hre him
    rw [abs_lt] at hre
    have h1 := norm_cpow_le_exp (z + s) (a - 1)
    have h2 : ‖z + s‖ ^ (a - 1).re ≤ B + (R + s) ^ q₁ + (R + s) ^ q₂ := by
      have := rpow_le_rpow_add_rpow hw0 (q₁ := q₁) (q₂ := q₂) (q := (a - 1).re)
        (by simp [q₁]; linarith) (by simp [q₂]; linarith)
      have e1 := rpow_le_add_rpow (q := q₁) hm0 hmw hMw
      have e2 := rpow_le_add_rpow (q := q₂) hm0 hmw hMw
      simp only [B]; linarith
    have h3 : Real.exp (π * |(a - 1).im|) ≤ Real.exp (π * (|a₀.im| + 1)) := by
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
      simp only [sub_im, one_im, sub_zero]
      have := abs_sub_abs_le_abs_sub a.im a₀.im
      linarith
    have h4 : ‖log (z + s)‖ ≤ 1 / m + π + (R + s) := by
      have := norm_clog_le_abs_log (z + s)
      have := abs_rlog_le_add_inv hw0
      have : 1 / ‖z + s‖ ≤ 1 / m := one_div_le_one_div_of_le hm0 hmw
      linarith
    have h5 : ‖cexp (-(z + s))‖ ≤ Real.exp (‖z‖ + m) * Real.exp (-s) := by
      rw [Complex.norm_exp, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      simp only [neg_re, add_re, ofReal_re]
      linarith [neg_abs_le z.re, Complex.abs_re_le_norm z, hm0]
    simp only [hF', hbound, E]
    rw [norm_mul, norm_mul]
    have hp1 : 0 ≤ ‖z + s‖ ^ (a - 1).re := Real.rpow_nonneg (norm_nonneg _) _
    calc ‖(z + s) ^ (a - 1)‖ * ‖log (z + s)‖ * ‖cexp (-(z + s))‖
        ≤ ((B + (R + s) ^ q₁ + (R + s) ^ q₂) * Real.exp (π * (|a₀.im| + 1))) *
            (1 / m + π + (R + s)) * (Real.exp (‖z‖ + m) * Real.exp (-s)) := by
          gcongr
          exact h1.trans (mul_le_mul h2 h3 (Real.exp_pos _).le (by positivity))
      _ = _ := by ring
  have hbint : IntegrableOn bound (Ioi 0) := by
    have : IntegrableOn (fun s : ℝ => E * ((1 / m + π + (R + s)) * (B + (R + s) ^ q₁ +
        (R + s) ^ q₂) * Real.exp (-s))) (Ioi 0) :=
      (integrableOn_poly_bound hR0 (1 / m + π) B q₁ q₂).const_mul E
    exact this.congr_fun (fun s _ => by simp only [hbound]) measurableSet_Ioi
  have hmeas : ∀ a, AEStronglyMeasurable (F a) (volume.restrict (Ioi 0)) := fun a =>
    ((continuousOn_cpow_mul_exp_shift (fun s hs => (hwmem s hs).1) (a - 1)).mono
      Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hmeas' : AEStronglyMeasurable (F' a₀) (volume.restrict (Ioi 0)) := by
    have hlog : ContinuousOn (fun s : ℝ => log (z + s)) (Ici 0) := fun s hs =>
      (ContinuousAt.comp (f := fun s : ℝ => z + (s : ℂ)) (g := log)
        (continuousAt_clog (hwmem s hs).1) (by fun_prop)).continuousWithinAt
    have h3 : ContinuousOn (F' a₀) (Ici 0) :=
      ((continuousOn_cpow_shift (fun s hs => (hwmem s hs).1) (a₀ - 1)).mul hlog).mul
        (by fun_prop : Continuous fun s : ℝ => cexp (-(z + s))).continuousOn
    exact (h3.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := F) (F' := F') (bound := bound) (x₀ := a₀) (Metric.ball_mem_nhds a₀ one_pos)
    (Eventually.of_forall hmeas) (integrableOn_cpow_mul_exp_shift hz (a₀ - 1)) hmeas' hbnd hbint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs a _ => hderiv a s (le_of_lt hs))
  exact hmain.2.differentiableAt

/-! ### The continuation of `γ(a, z)` in `a` -/

/-- The continuation of `γ(a, z)` to all `a` (`z ∉ (−∞, 0]`): `Γ(a) − Γ(a, z)`. -/
noncomputable def incGammaLowerCont (a z : ℂ) : ℂ := Gamma a - incGammaUpper a z

theorem incGammaLowerCont_eq {a : ℂ} (ha : 0 < a.re) {z : ℂ} (hz : z ∈ slitPlane) :
    incGammaLowerCont a z = incGammaLower a z := by
  rw [incGammaLowerCont, ← dlmf_8_2_3 ha hz]; ring

/-- **DLMF §8.2(ii)**: `γ(a, z)` is meromorphic in `a` (`z ∉ (−∞, 0]`). -/
theorem meromorphic_incGammaLowerCont {z : ℂ} (hz : z ∈ slitPlane) :
    Meromorphic fun a => incGammaLowerCont a z := by
  intro a
  have h1 : MeromorphicAt Gamma a := Meromorphic.Gamma a
  have h2 : MeromorphicAt (fun a => incGammaUpper a z) a :=
    ((differentiable_incGammaUpper_param hz).analyticAt a).meromorphicAt
  exact h1.sub h2

/-- `γ(a, z)` is analytic in `a` away from `a = 0, −1, −2, …`. -/
theorem differentiableAt_incGammaLowerCont {z : ℂ} (hz : z ∈ slitPlane) {a : ℂ}
    (ha : ∀ n : ℕ, a ≠ -n) : DifferentiableAt ℂ (fun a => incGammaLowerCont a z) a :=
  (differentiableAt_Gamma a ha).sub (differentiable_incGammaUpper_param hz a)

/-- **DLMF §8.2(ii)**: the poles of `γ(a, z)` at `a = −n` are simple with residue `(−1)ⁿ/n!`. -/
theorem residue_incGammaLowerCont {z : ℂ} (hz : z ∈ slitPlane) (n : ℕ) :
    Tendsto (fun a => (a + n) * incGammaLowerCont a z) (𝓝[≠] (-(n : ℂ)))
      (𝓝 ((-1) ^ n / n !)) := by
  have h1 := dlmf_5_2_i_residue n
  have hc : Tendsto (fun a => (a + n) * incGammaUpper a z) (𝓝[≠] (-(n : ℂ))) (𝓝 0) := by
    have := ((continuous_id.add (continuous_const (y := (n : ℂ)))).mul
      (differentiable_incGammaUpper_param hz).continuous).tendsto (-(n : ℂ))
    simp only [Pi.mul_apply, Pi.add_apply, id, neg_add_cancel, zero_mul] at this
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  have := h1.sub hc
  rw [sub_zero] at this
  refine this.congr fun a => ?_
  rw [incGammaLowerCont]; ring

/-! ### §7.16: the generalized error functions through `γ(a, z)` -/

/-- `G(x) = (x/p) J_{1/p−1}(c xᵖ)`: the common form of both generalized functions (`c = ±1`). -/
theorem hasDerivAt_genErfAux {p : ℝ} (hp : 0 < p) (c : ℂ) (hc : c = 1 ∨ c = -1) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt
      (fun t : ℝ => ((t / p : ℝ) : ℂ) * incGammaJ ((1 / p : ℝ) - 1) (c * ((t ^ p : ℝ) : ℂ)))
      (cexp (-(c * ((t ^ p : ℝ) : ℂ)))) t := by
  set a : ℂ := ((1 / p : ℝ) : ℂ) with ha
  have hare : 0 < a.re := by simp [ha]; positivity
  have hb : -1 < (a - 1).re := by simp only [sub_re, one_re]; linarith
  have h1 : HasDerivAt (fun t : ℝ => ((t / p : ℝ) : ℂ)) ((1 / p : ℝ) : ℂ) t := by
    have := ((hasDerivAt_id t).div_const p).ofReal_comp
    simpa [one_div] using this
  have h2 : HasDerivAt (fun t : ℝ => c * ((t ^ p : ℝ) : ℂ)) (c * ((p * t ^ (p - 1) : ℝ) : ℂ)) t :=
    ((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).ofReal_comp).const_mul c
  have h3 := (hasDerivAt_incGammaJ' hb (c * ((t ^ p : ℝ) : ℂ))).comp t h2
  have hibp := incGammaJ_ibp hare (c * ((t ^ p : ℝ) : ℂ))
  simp only [sub_add_cancel] at h3
  refine (h1.mul h3).congr_deriv ?_
  have hpow : t * t ^ (p - 1) = t ^ p := by
    rw [Real.rpow_sub_one ht.ne']; field_simp
  have hc2 : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hp0 : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 hp.ne'
  rw [← hibp, ha]
  have e : ((t / p : ℝ) : ℂ) * (c * ((p * t ^ (p - 1) : ℝ) : ℂ)) = c * ((t ^ p : ℝ) : ℂ) := by
    rw [← hpow]; push_cast; field_simp
  simp only [Function.comp_def]
  linear_combination (-incGammaJ ((1 / p : ℝ) : ℂ) (c * ((t ^ p : ℝ) : ℂ))) * e

theorem genErfAux_eq {p : ℝ} (hp : 0 < p) (c : ℂ) (hc : c = 1 ∨ c = -1) {x : ℝ} (hx : 0 ≤ x) :
    ((x / p : ℝ) : ℂ) * incGammaJ ((1 / p : ℝ) - 1) (c * ((x ^ p : ℝ) : ℂ)) =
      ∫ t in (0 : ℝ)..x, cexp (-(c * ((t ^ p : ℝ) : ℂ))) := by
  have hcont : ∀ s : Set ℝ, ContinuousOn (fun t : ℝ =>
      ((t / p : ℝ) : ℂ) * incGammaJ ((1 / p : ℝ) - 1) (c * ((t ^ p : ℝ) : ℂ))) s := by
    intro s
    have hJ := differentiable_incGammaJ (b := ((1 / p : ℝ) : ℂ) - 1)
      (by simp only [sub_re, one_re, ofReal_re]; have : 0 < 1 / p := by positivity
          linarith)
    refine Continuous.continuousOn ?_
    have hr : Continuous fun t : ℝ => t ^ p :=
      continuous_iff_continuousAt.2 fun t => Real.continuousAt_rpow_const t p (Or.inr hp.le)
    exact (continuous_ofReal.comp (continuous_id.div_const p)).mul
      (hJ.continuous.comp (continuous_const.mul (continuous_ofReal.comp hr)))
  have hint : IntervalIntegrable (fun t : ℝ => cexp (-(c * ((t ^ p : ℝ) : ℂ)))) volume 0 x := by
    have hr : Continuous fun t : ℝ => t ^ p :=
      continuous_iff_continuousAt.2 fun t => Real.continuousAt_rpow_const t p (Or.inr hp.le)
    exact (Continuous.cexp (continuous_const.mul (continuous_ofReal.comp hr)).neg)
      |>.intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx (hcont _)
    (fun t ht => hasDerivAt_genErfAux hp c hc ht.1) hint
  rw [h]; simp

/-- **DLMF §7.16** (deferred there to Chapter 8): `∫₀ˣ e^{−tᵖ} dt = (1/p) γ(1/p, xᵖ)`, `p > 0`,
`x ≥ 0`. -/
theorem generalizedErf_eq_incGammaLower {p : ℝ} (hp : 0 < p) {x : ℝ} (hx : 0 ≤ x) :
    (generalizedErf p x : ℂ) = 1 / p * incGammaLower (1 / p : ℝ) (x ^ p : ℝ) := by
  rcases eq_or_lt_of_le hx with rfl | hx0
  · rw [generalizedErf_zero, Real.zero_rpow hp.ne']
    simp [incGammaLower]
  have hX : ((x ^ p : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.rpow_pos_of_pos hx0 p).ne'
  rw [incGammaLower_eq_cpow_mul hX, ← ofReal_cpow (Real.rpow_nonneg hx p),
    ← Real.rpow_mul hx, mul_one_div_cancel hp.ne', Real.rpow_one]
  have h := genErfAux_eq hp 1 (Or.inl rfl) hx
  simp only [one_mul] at h
  have e : ∫ t in (0 : ℝ)..x, ((Real.exp (-t ^ p) : ℝ) : ℂ) =
      ∫ t in (0 : ℝ)..x, cexp (-((t ^ p : ℝ) : ℂ)) :=
    intervalIntegral.integral_congr fun t _ => by push_cast; ring_nf
  rw [generalizedErf, ← intervalIntegral.integral_ofReal, e, ← h, ofReal_div]
  ring

/-- **DLMF §7.16**: `∫₀ˣ e^{tᵖ} dt = (1/p) e^{−πi/p} γ(1/p, −xᵖ)` (principal value of `γ` on
the cut, i.e. `γ(1/p, xᵖ e^{πi})`), `p > 0`, `x ≥ 0`. -/
theorem generalizedDawson_eq_incGammaLower {p : ℝ} (hp : 0 < p) {x : ℝ} (hx : 0 ≤ x) :
    (generalizedDawson p x : ℂ) =
      1 / p * cexp (-(π * I / p)) * incGammaLower (1 / p : ℝ) (-(x ^ p : ℝ)) := by
  rcases eq_or_lt_of_le hx with rfl | hx0
  · rw [generalizedDawson_zero, Real.zero_rpow hp.ne']
    simp [incGammaLower]
  have hXp : 0 < x ^ p := Real.rpow_pos_of_pos hx0 p
  have hX : -((x ^ p : ℝ) : ℂ) ≠ 0 := neg_ne_zero.2 (ofReal_ne_zero.2 hXp.ne')
  have hp0 : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 hp.ne'
  have hneg : (-((x ^ p : ℝ) : ℂ)) ^ ((1 / p : ℝ) : ℂ) = x * cexp (π * I / p) := by
    rw [cpow_def_of_ne_zero hX, show -((x ^ p : ℝ) : ℂ) = (-1) * ((x ^ p : ℝ) : ℂ) by ring,
      log_mul_ofReal _ hXp _ (by norm_num), log_neg_one]
    have e : (((Real.log (x ^ p) : ℝ) : ℂ) + π * I) * ((1 / p : ℝ) : ℂ) =
        π * I / p + ((Real.log x : ℝ) : ℂ) := by
      rw [Real.log_rpow hx0]; push_cast; field_simp; ring
    rw [e, Complex.exp_add, ← ofReal_exp, Real.exp_log hx0]
    ring
  rw [incGammaLower_eq_cpow_mul hX, hneg]
  have h := genErfAux_eq hp (-1) (Or.inr rfl) hx
  simp only [neg_one_mul, neg_neg] at h
  have e : ∫ t in (0 : ℝ)..x, ((Real.exp (t ^ p) : ℝ) : ℂ) =
      ∫ t in (0 : ℝ)..x, cexp ((t ^ p : ℝ) : ℂ) :=
    intervalIntegral.integral_congr fun t _ => by push_cast; ring_nf
  rw [generalizedDawson, ← intervalIntegral.integral_ofReal, e, ← h, ofReal_div]
  have he : cexp (-(π * I / p)) * cexp (π * I / p) = 1 := by
    rw [← Complex.exp_add]; simp
  linear_combination (-(x : ℂ) / p * incGammaJ (((1 / p : ℝ) : ℂ) - 1) (-((x ^ p : ℝ) : ℂ))) * he

end Azurite.DLMF
