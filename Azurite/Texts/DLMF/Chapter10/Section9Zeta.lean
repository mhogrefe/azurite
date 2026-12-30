/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section9Sommerfeld

@[expose] public section

/-!
# DLMF §10.9: the `ζ`-generalized Schläfli integrals 10.9.13–10.9.14

With `a = z + ζ`, `b = z − ζ` we have `z sinh w + ζ cosh w = ½(a eʷ − b e⁻ʷ)`. The right side of
10.9.13 is `(2πi)⁻¹` times the Schläfli loop integral (`zetaLoop`) of the entire function
`G(w) = exp(½a eʷ − ½b e⁻ʷ − νw)` along `∞ − πi → −πi → πi → ∞ + πi`. Moving the loop by a real
`α` (Cauchy's theorem on a rectangle) turns the case `a = r b`, `r > 0`, into 10.9.6 at `ζ = 0`;
analytic continuation in `a` and then in `b` gives the general case.
-/

open Complex Filter Topology Set MeasureTheory intervalIntegral
open scoped Real

namespace Azurite.DLMF

/-- `G(w) = exp(½a eʷ − ½b e⁻ʷ − νw)`. -/
noncomputable def zetaG (ν a b w : ℂ) : ℂ := cexp (a / 2 * cexp w - b / 2 * cexp (-w) - ν * w)

theorem differentiable_zetaG (ν a b : ℂ) : Differentiable ℂ (zetaG ν a b) := by
  unfold zetaG; fun_prop

theorem continuous_zetaG (ν a b : ℂ) : Continuous (zetaG ν a b) :=
  (differentiable_zetaG ν a b).continuous

/-- The integrand on the rays: `e^{−½a eᵗ + ½b e⁻ᵗ − νt}`. -/
noncomputable def zetaH (ν a b : ℂ) (t : ℝ) : ℂ :=
  cexp (-(a / 2 * Real.exp t) + b / 2 * Real.exp (-t) - ν * t)

theorem continuous_zetaH (ν a b : ℂ) : Continuous (zetaH ν a b) := by
  unfold zetaH; fun_prop

theorem cexp_neg_pi_mul_I : cexp (-(π * I)) = -1 := by
  rw [Complex.exp_neg, exp_pi_mul_I]; norm_num

theorem zetaG_add_pi (ν a b : ℂ) (t : ℝ) :
    zetaG ν a b (t + π * I) = cexp (-(ν * π * I)) * zetaH ν a b t := by
  have e1 : cexp (t + π * I) = -(Real.exp t : ℂ) := by
    rw [Complex.exp_add, exp_pi_mul_I, ofReal_exp]; ring
  have e2 : cexp (-(t + π * I)) = -(Real.exp (-t) : ℂ) := by
    rw [neg_add, Complex.exp_add, cexp_neg_pi_mul_I, ofReal_exp]; push_cast; ring
  rw [zetaG, zetaH, ← Complex.exp_add, e1, e2]
  congr 1; ring

theorem zetaG_sub_pi (ν a b : ℂ) (t : ℝ) :
    zetaG ν a b (t - π * I) = cexp (ν * π * I) * zetaH ν a b t := by
  have e1 : cexp (t - π * I) = -(Real.exp t : ℂ) := by
    rw [sub_eq_add_neg, Complex.exp_add, cexp_neg_pi_mul_I, ofReal_exp]; ring
  have e2 : cexp (-(t - π * I)) = -(Real.exp (-t) : ℂ) := by
    rw [neg_sub, sub_eq_add_neg, add_comm, Complex.exp_add, exp_pi_mul_I, ofReal_exp]
    push_cast; ring
  rw [zetaG, zetaH, ← Complex.exp_add, e1, e2]
  congr 1; ring

theorem norm_zetaH (ν a b : ℂ) (t : ℝ) :
    ‖zetaH ν a b t‖ = Real.exp (-(a.re / 2 * Real.exp t) + b.re / 2 * Real.exp (-t) - ν.re * t) := by
  rw [zetaH, Complex.norm_exp]; congr 1
  simp only [sub_re, add_re, neg_re, mul_re, div_re, ofReal_re, ofReal_im]
  norm_num; ring

/-- The bound on `t ≥ 0`, uniform for `ℜa ≥ 2ε`, `|ℜb| ≤ B`. -/
theorem norm_zetaH_le (ν a b : ℂ) {ε B : ℝ} (hε : 0 ≤ ε) (ha : 2 * ε ≤ a.re) (hb : |b.re| ≤ B)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖zetaH ν a b t‖ ≤ Real.exp (B / 2) * Real.exp (|ν.re| * t - ε * Real.sinh t) := by
  rw [norm_zetaH, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have h1 : Real.sinh t ≤ Real.exp t := by
    rw [Real.sinh_eq]; linarith [Real.exp_pos (-t), Real.exp_pos t]
  have h2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h3 : -(ν.re * t) ≤ |ν.re| * t := by
    have := neg_abs_le ν.re; nlinarith
  have h4 : b.re * Real.exp (-t) ≤ B := by
    have := le_abs_self b.re
    have := neg_abs_le b.re
    have hp := Real.exp_pos (-t)
    nlinarith
  have h5 : 2 * ε * Real.sinh t ≤ a.re * Real.exp t := by
    have hs : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.2 ht
    nlinarith [Real.exp_pos t]
  nlinarith

theorem integrableOn_zetaH (ν : ℂ) {a : ℂ} (ha : 0 < a.re) (b : ℂ) (c : ℝ) :
    IntegrableOn (zetaH ν a b) (Ioi c) := by
  have h0 : IntegrableOn (zetaH ν a b) (Ioi 0) :=
    (((integrableOn_exp_mul_sub_sinh |ν.re| (by positivity : 0 < a.re / 2)).const_mul
      (Real.exp (|b.re| / 2)))).mono' ((continuous_zetaH ν a b).aestronglyMeasurable.restrict)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) =>
        norm_zetaH_le ν a b (by positivity) (by linarith) le_rfl ht.le))
  have hI : IntegrableOn (zetaH ν a b) (Icc (min c 0) 0) :=
    (continuous_zetaH ν a b).integrableOn_Icc
  refine (hI.union h0).mono_set fun t (ht : c < t) => ?_
  by_cases h : t ≤ 0
  · left; exact ⟨(min_le_left _ _).trans ht.le, h⟩
  · right; exact lt_of_not_ge h

theorem setIntegral_Ioi_comp_add (f : ℝ → ℂ) (α c : ℝ) :
    ∫ t in Ioi c, f (t + α) = ∫ s in Ioi (c + α), f s := by
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← MeasureTheory.integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self (fun s => (Ioi (c + α)).indicator f s) α]
  congr 1; funext t
  simp only [indicator_apply, mem_Ioi, add_lt_add_iff_right]

/-- The Schläfli loop through `α ± πi`:
`i ∫_{−π}^{π} G(α + iθ) dθ + ∫_α^∞ (G(t + πi) − G(t − πi)) dt`. -/
noncomputable def zetaLoop (ν a b : ℂ) (α : ℝ) : ℂ :=
  I * (∫ θ in (-π)..π, zetaG ν a b (α + θ * I)) +
    ∫ t in Ioi α, (zetaG ν a b (t + π * I) - zetaG ν a b (t - π * I))

theorem zetaLoop_rays (ν a b : ℂ) (α : ℝ) :
    ∫ t in Ioi α, (zetaG ν a b (t + π * I) - zetaG ν a b (t - π * I)) =
      (cexp (-(ν * π * I)) - cexp (ν * π * I)) * ∫ t in Ioi α, zetaH ν a b t := by
  rw [← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [zetaG_add_pi, zetaG_sub_pi]; ring

/-- Moving the loop: `zetaLoop α = zetaLoop 0` (Cauchy's theorem on `[0, α] × [−π, π]`). -/
theorem zetaLoop_eq (ν : ℂ) {a : ℂ} (ha : 0 < a.re) (b : ℂ) (α : ℝ) :
    zetaLoop ν a b α = zetaLoop ν a b 0 := by
  have hC := integral_boundary_rect_eq_zero_of_differentiableOn (zetaG ν a b)
    (((-π : ℝ) : ℂ) * I) ((α : ℂ) + ((π : ℝ) : ℂ) * I) (differentiable_zetaG ν a b).differentiableOn
  simp only [ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, add_re, add_im, mul_zero,
    mul_one, add_zero, smul_eq_mul, sub_self] at hC
  have hm : ∀ x : ℝ, zetaG ν a b (x + ((-π : ℝ) : ℂ) * I) = zetaG ν a b (x - π * I) := fun x => by
    congr 1; push_cast; ring
  simp only [hm, zero_add, ofReal_zero] at hC
  have hD : IntegrableOn (fun t : ℝ => zetaG ν a b (t + π * I) - zetaG ν a b (t - π * I))
      (Ioi 0) := by
    have := (integrableOn_zetaH ν ha b 0).const_mul (cexp (-(ν * π * I)) - cexp (ν * π * I))
    refine IntegrableOn.congr_fun this (fun t _ => ?_) measurableSet_Ioi
    rw [zetaG_add_pi, zetaG_sub_pi]; ring
  have hD' : IntegrableOn (fun t : ℝ => zetaG ν a b (t + π * I) - zetaG ν a b (t - π * I))
      (Ioi α) := by
    have := (integrableOn_zetaH ν ha b α).const_mul (cexp (-(ν * π * I)) - cexp (ν * π * I))
    refine IntegrableOn.congr_fun this (fun t _ => ?_) measurableSet_Ioi
    rw [zetaG_add_pi, zetaG_sub_pi]; ring
  have hsplit := integral_interval_add_Ioi hD hD'
  have hc : ∀ c : ℂ, Continuous fun x : ℝ => zetaG ν a b (x + c) := fun c =>
    (continuous_zetaG ν a b).comp (continuous_ofReal.add continuous_const)
  have hc' : ∀ c : ℂ, Continuous fun x : ℝ => zetaG ν a b (x - c) := fun c =>
    (continuous_zetaG ν a b).comp (continuous_ofReal.sub continuous_const)
  rw [integral_sub ((hc _).intervalIntegrable _ _) ((hc' _).intervalIntegrable _ _)] at hsplit
  simp only [zetaLoop, ofReal_zero, zero_add]
  linear_combination hC + hsplit


/-! ### The loop at `α = 0` is `2πi` times the right side of 10.9.13 -/

theorem zetaG_mul_I (ν z ζ : ℂ) (θ : ℝ) :
    zetaG ν (z + ζ) (z - ζ) ((0 : ℝ) + θ * I) =
      cexp (ζ * Real.cos θ) * cexp ((z * Real.sin θ - ν * θ) * I) := by
  have e1 : cexp (θ * I) = Real.cos θ + Real.sin θ * I := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  have e2 : cexp (-(θ * I)) = Real.cos θ - Real.sin θ * I := by
    rw [← neg_mul, ← ofReal_neg, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg,
      Real.sin_neg]; push_cast; ring
  rw [zetaG, ofReal_zero, zero_add, e1, e2, ← Complex.exp_add]
  congr 1; ring

theorem zetaH_zeta (ν z ζ : ℂ) (t : ℝ) :
    zetaH ν (z + ζ) (z - ζ) t = cexp (-(ζ * Real.cosh t) - z * Real.sinh t - ν * t) := by
  rw [zetaH, Real.cosh_eq, Real.sinh_eq]; push_cast; ring_nf

theorem exp_neg_sub_exp (x : ℂ) : cexp (-(x * I)) - cexp (x * I) = -2 * I * sin x := by
  have h := two_sin (x := x)
  rw [neg_mul] at h
  linear_combination I * h + (cexp (-(x * I)) - cexp (x * I)) * I_sq

/-- The value of the loop: `zetaLoop 0 = 2πi · [(1/π) ∫₀^π e^{ζ cos θ} cos(z sin θ − νθ) dθ
− (sin νπ/π) ∫₀^∞ e^{−ζ cosh t − z sinh t − νt} dt]`. -/
theorem zetaLoop_zero (ν z ζ : ℂ) :
    zetaLoop ν (z + ζ) (z - ζ) 0 = 2 * π * I *
      (1 / π * (∫ θ in (0 : ℝ)..π, cexp (ζ * Real.cos θ) * cos (z * Real.sin θ - ν * θ)) -
        sin (ν * π) / π * ∫ t in Ioi (0 : ℝ),
          cexp (-(ζ * Real.cosh t) - z * Real.sinh t - ν * t)) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  -- the circle part
  have hcirc : ∫ θ in (-π)..π, zetaG ν (z + ζ) (z - ζ) ((0 : ℝ) + θ * I) =
      2 * ∫ θ in (0 : ℝ)..π, cexp (ζ * Real.cos θ) * cos (z * Real.sin θ - ν * θ) := by
    simp_rw [zetaG_mul_I]
    have hc : Continuous fun θ : ℝ => cexp (ζ * Real.cos θ) * cexp ((z * Real.sin θ - ν * θ) * I) :=
      by fun_prop
    rw [← integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
    have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := π)
      (fun θ : ℝ => cexp (ζ * Real.cos θ) * cexp ((z * Real.sin θ - ν * θ) * I))
    rw [neg_zero] at hneg
    rw [← hneg, ← intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (hc.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [Real.cos_neg, Real.sin_neg]
    rw [cos_eq_half_exp]; simp only [ofReal_neg]
    rw [show (z * -(Real.sin θ : ℂ) - ν * -(θ : ℂ)) * I = -(I * (z * Real.sin θ - ν * θ)) by ring,
      show (z * (Real.sin θ : ℂ) - ν * θ) * I = I * (z * Real.sin θ - ν * θ) by ring]
    ring
  simp only [zetaLoop, zetaLoop_rays, exp_neg_sub_exp]
  rw [hcirc]
  simp_rw [zetaH_zeta]
  field_simp
  ring

/-! ### The ray `a = r b` -/

theorem zetaG_shift (ν b w : ℂ) (α : ℝ) :
    zetaG ν (Real.exp (2 * α) * b) b w =
      cexp (ν * α) * zetaG ν (Real.exp α * b) (Real.exp α * b) (w + α) := by
  rw [zetaG, zetaG, ← Complex.exp_add]
  congr 1
  have h1 : cexp (w + α) = cexp w * Real.exp α := by rw [Complex.exp_add, ofReal_exp]
  have h2 : cexp (-(w + α)) = cexp (-w) / Real.exp α := by
    rw [neg_add, Complex.exp_add, Complex.exp_neg (α : ℂ), ofReal_exp, div_eq_mul_inv]
  have h3 : Real.exp (2 * α) = Real.exp α * Real.exp α := by rw [← Real.exp_add]; ring_nf
  have h0 : (Real.exp α : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos α).ne'
  rw [h1, h2, h3]; push_cast
  field_simp
  ring

theorem zetaLoop_shift (ν : ℂ) {b : ℂ} (hb : 0 < b.re) (α : ℝ) :
    zetaLoop ν (Real.exp (2 * α) * b) b 0 =
      cexp (ν * α) * zetaLoop ν (Real.exp α * b) (Real.exp α * b) 0 := by
  have hpos : 0 < (Real.exp α * b).re := by
    rw [re_ofReal_mul]; exact mul_pos (Real.exp_pos α) hb
  rw [← zetaLoop_eq ν hpos _ α]
  simp only [zetaLoop, ofReal_zero, zero_add]
  simp_rw [zetaG_shift ν b _ α]
  rw [intervalIntegral.integral_const_mul, MeasureTheory.integral_congr_ae (g := fun t : ℝ =>
    cexp (ν * α) * (zetaG ν (Real.exp α * b) (Real.exp α * b) (((t + α : ℝ) : ℂ) + π * I) -
      zetaG ν (Real.exp α * b) (Real.exp α * b) (((t + α : ℝ) : ℂ) - π * I)))
    (Eventually.of_forall fun t => by
      simp only; push_cast; rw [mul_sub]; congr 2 <;> ring_nf)]
  rw [MeasureTheory.integral_const_mul, setIntegral_Ioi_comp_add (fun s : ℝ =>
    zetaG ν (Real.exp α * b) (Real.exp α * b) (s + π * I) -
      zetaG ν (Real.exp α * b) (Real.exp α * b) (s - π * I)) α 0, zero_add]
  have e : ∀ θ : ℝ, (θ : ℂ) * I + α = α + θ * I := fun θ => by ring
  simp_rw [e]
  ring


theorem cpow_ofReal_mul_of_pos {c : ℝ} (hc : 0 < c) {x : ℂ} (hx : x ≠ 0) (ν : ℂ) :
    ((c : ℂ) * x) ^ ν = cexp (ν * Real.log c) * x ^ ν := by
  rw [cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hc.ne') hx), log_ofReal_mul hc hx,
    cpow_def_of_ne_zero hx, ← Complex.exp_add]
  congr 1; ring

/-- The loop on the ray `a = r b`. -/
theorem zetaLoop_ray (ν : ℂ) {b : ℂ} (hb : 0 < b.re) {r : ℝ} (hr : 0 < r) :
    zetaLoop ν (r * b) b 0 =
      2 * π * I * ((1 / 2 * (r * b)) ^ ν * pseries (besselC ν) (1 / 4 * (r * b * b))) := by
  have hb0 : b ≠ 0 := fun h => by rw [h, zero_re] at hb; exact lt_irrefl 0 hb
  set α := Real.log r / 2
  have hα : Real.exp (2 * α) = r := by
    rw [show 2 * α = Real.log r by ring, Real.exp_log hr]
  set c := Real.exp α
  have hc : 0 < c := Real.exp_pos α
  have hcr : (r : ℂ) = c * c := by rw [← hα, show 2 * α = α + α by ring, Real.exp_add]; push_cast; simp only [c, ofReal_exp]
  have hpos : 0 < ((c : ℂ) * b).re := by rw [re_ofReal_mul]; exact mul_pos hc hb
  rw [← hα, zetaLoop_shift ν hb α]
  have h0 := zetaLoop_zero ν (c * b) 0
  simp only [add_zero, sub_zero, zero_mul, Complex.exp_zero, one_mul, neg_zero, zero_sub] at h0
  rw [h0, ← dlmf_10_9_6 ν hpos, besselJ_eq_G, hα, hcr]
  have hx : (1 / 2 * ((c : ℂ) * b)) ≠ 0 := by
    have : ((c : ℂ) * b) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hc.ne') hb0
    exact mul_ne_zero (by norm_num) this
  rw [show (1 / 2 * ((c : ℂ) * c * b)) = c * (1 / 2 * (c * b)) by ring,
    cpow_ofReal_mul_of_pos hc hx, Real.log_exp]
  ring_nf

/-! ### Analyticity of the loop -/

theorem norm_zetaG_circle_le (ν a b : ℂ) {θ : ℝ} (hθ : |θ| ≤ π) :
    ‖zetaG ν a b ((0 : ℝ) + θ * I)‖ ≤ Real.exp (‖a‖ / 2 + ‖b‖ / 2 + ‖ν‖ * π) := by
  rw [zetaG, Complex.norm_exp]
  apply Real.exp_le_exp.2
  refine (re_le_norm _).trans ?_
  rw [ofReal_zero, zero_add]
  have e1 : ‖cexp (θ * I)‖ = 1 := norm_exp_ofReal_mul_I θ
  have e2 : ‖cexp (-(θ * I))‖ = 1 := by rw [← neg_mul, ← ofReal_neg]; exact norm_exp_ofReal_mul_I _
  have e3 : ‖ν * (θ * I)‖ ≤ ‖ν‖ * π := by
    rw [norm_mul, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hθ (norm_nonneg _)
  calc ‖a / 2 * cexp (θ * I) - b / 2 * cexp (-(θ * I)) - ν * (θ * I)‖
      ≤ ‖a / 2 * cexp (θ * I)‖ + ‖b / 2 * cexp (-(θ * I))‖ + ‖ν * (θ * I)‖ := by
        have h1 := norm_sub_le (a / 2 * cexp (θ * I) - b / 2 * cexp (-(θ * I))) (ν * (θ * I))
        have h2 := norm_sub_le (a / 2 * cexp (θ * I)) (b / 2 * cexp (-(θ * I)))
        linarith
    _ ≤ ‖a‖ / 2 + ‖b‖ / 2 + ‖ν‖ * π := by
        rw [norm_mul, norm_mul, e1, e2, norm_div, norm_div, RCLike.norm_ofNat]
        linarith

theorem abs_le_pi_of_mem_uIoc {θ : ℝ} (h : θ ∈ Set.uIoc (-π) π) : |θ| ≤ π := by
  rw [uIoc_of_le (by linarith [Real.pi_pos])] at h
  exact abs_le.2 ⟨h.1.le, h.2⟩

/-- The circle part is entire in `a` (for fixed `b`) and in `b` (for fixed `a`). -/
theorem differentiable_zetaCircle_a (ν b : ℂ) :
    Differentiable ℂ fun a => ∫ θ in (-π)..π, zetaG ν a b ((0 : ℝ) + θ * I) := by
  intro a₀
  have hd := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := -π) (b := π) (x₀ := a₀)
    (F := fun a θ => zetaG ν a b ((0 : ℝ) + θ * I))
    (F' := fun a θ => cexp ((0 : ℝ) + θ * I) / 2 * zetaG ν a b ((0 : ℝ) + θ * I))
    (bound := fun _ => Real.exp ((‖a₀‖ + 1) / 2 + ‖b‖ / 2 + ‖ν‖ * π))
    (Metric.ball_mem_nhds a₀ one_pos)
    (Eventually.of_forall fun a => ((continuous_zetaG ν a b).comp
      (continuous_const.add (continuous_ofReal.mul continuous_const))).aestronglyMeasurable)
    (((continuous_zetaG ν a₀ b).comp
      (continuous_const.add (continuous_ofReal.mul continuous_const))).intervalIntegrable _ _)
    ((by unfold zetaG; fun_prop : Continuous fun θ : ℝ =>
      cexp ((0 : ℝ) + θ * I) / 2 * zetaG ν a₀ b ((0 : ℝ) + θ * I)).aestronglyMeasurable)
    (Eventually.of_forall fun θ hθ a ha => by
      have hθ' := abs_le_pi_of_mem_uIoc hθ
      have hn : ‖a‖ ≤ ‖a₀‖ + 1 := by
        have := norm_sub_norm_le a a₀
        rw [Metric.mem_ball, dist_eq_norm] at ha; linarith
      rw [norm_mul, norm_div, ofReal_zero, zero_add, norm_exp_ofReal_mul_I, RCLike.norm_ofNat]
      have := norm_zetaG_circle_le ν a b hθ'
      rw [ofReal_zero, zero_add] at this
      calc 1 / 2 * ‖zetaG ν a b (θ * I)‖ ≤ 1 * Real.exp (‖a‖ / 2 + ‖b‖ / 2 + ‖ν‖ * π) := by
            gcongr; norm_num
        _ ≤ _ := by rw [one_mul]; gcongr)
    intervalIntegrable_const
    (Eventually.of_forall fun θ _ a _ => by
      have := ((((hasDerivAt_id a).div_const 2).mul_const (cexp ((0 : ℝ) + θ * I))).sub_const
        (b / 2 * cexp (-((0 : ℝ) + θ * I)))).sub_const (ν * ((0 : ℝ) + θ * I)) |>.cexp
      exact this.congr_deriv (by simp only [id, zetaG]; ring))
  exact hd.2.differentiableAt

theorem differentiable_zetaCircle_b (ν a : ℂ) :
    Differentiable ℂ fun b => ∫ θ in (-π)..π, zetaG ν a b ((0 : ℝ) + θ * I) := by
  intro b₀
  have hd := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := -π) (b := π) (x₀ := b₀)
    (F := fun b θ => zetaG ν a b ((0 : ℝ) + θ * I))
    (F' := fun b θ => -(cexp (-((0 : ℝ) + θ * I)) / 2) * zetaG ν a b ((0 : ℝ) + θ * I))
    (bound := fun _ => Real.exp (‖a‖ / 2 + (‖b₀‖ + 1) / 2 + ‖ν‖ * π))
    (Metric.ball_mem_nhds b₀ one_pos)
    (Eventually.of_forall fun b => ((continuous_zetaG ν a b).comp
      (continuous_const.add (continuous_ofReal.mul continuous_const))).aestronglyMeasurable)
    (((continuous_zetaG ν a b₀).comp
      (continuous_const.add (continuous_ofReal.mul continuous_const))).intervalIntegrable _ _)
    ((by unfold zetaG; fun_prop : Continuous fun θ : ℝ =>
      -(cexp (-((0 : ℝ) + θ * I)) / 2) * zetaG ν a b₀ ((0 : ℝ) + θ * I)).aestronglyMeasurable)
    (Eventually.of_forall fun θ hθ b hb => by
      have hθ' := abs_le_pi_of_mem_uIoc hθ
      have hn : ‖b‖ ≤ ‖b₀‖ + 1 := by
        have := norm_sub_norm_le b b₀
        rw [Metric.mem_ball, dist_eq_norm] at hb; linarith
      rw [norm_mul, norm_neg, norm_div, ofReal_zero, zero_add, ← neg_mul, ← ofReal_neg,
        norm_exp_ofReal_mul_I, RCLike.norm_ofNat]
      have := norm_zetaG_circle_le ν a b hθ'
      rw [ofReal_zero, zero_add] at this
      calc 1 / 2 * ‖zetaG ν a b (θ * I)‖ ≤ 1 * Real.exp (‖a‖ / 2 + ‖b‖ / 2 + ‖ν‖ * π) := by
            gcongr; norm_num
        _ ≤ _ := by rw [one_mul]; gcongr)
    intervalIntegrable_const
    (Eventually.of_forall fun θ _ b _ => by
      have := (((((hasDerivAt_id b).div_const 2).mul_const (cexp (-((0 : ℝ) + θ * I)))).const_sub
        (a / 2 * cexp ((0 : ℝ) + θ * I))).sub_const (ν * ((0 : ℝ) + θ * I))).cexp
      exact this.congr_deriv (by simp only [id, zetaG]; ring))
  exact hd.2.differentiableAt

theorem differentiableOn_zetaRay_a (ν b : ℂ) :
    DifferentiableOn ℂ (fun a => ∫ t in Ioi (0 : ℝ), zetaH ν a b t) {a | 0 < a.re} := by
  intro a₀ ha₀
  have ha₀' : 0 < a₀.re := ha₀
  set ε := a₀.re / 4
  have hε : 0 < ε := by positivity
  have hre : ∀ a ∈ Metric.ball a₀ (a₀.re / 2), 2 * ε ≤ a.re := fun a ha => by
    have := (Complex.abs_re_le_norm (a - a₀)).trans_lt (by rwa [← dist_eq_norm])
    rw [sub_re, abs_lt] at this; simp only [ε]; linarith [this.1]
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (x₀ := a₀)
    (F := fun a t => zetaH ν a b t)
    (F' := fun a t => -((Real.exp t : ℂ) / 2) * zetaH ν a b t)
    (bound := fun t => Real.exp (|b.re| / 2) * Real.exp ((|ν.re| + 1) * t - ε * Real.sinh t))
    (Metric.ball_mem_nhds a₀ (by positivity : 0 < a₀.re / 2))
    (Eventually.of_forall fun a => (continuous_zetaH ν a b).aestronglyMeasurable)
    (integrableOn_zetaH ν ha₀' b 0)
    ((by unfold zetaH; fun_prop : Continuous fun t : ℝ =>
      -((Real.exp t : ℂ) / 2) * zetaH ν a₀ b t).aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) a ha => by
      rw [norm_mul, norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos t), RCLike.norm_ofNat]
      have hB := norm_zetaH_le ν a b hε.le (hre a ha) le_rfl ht.le
      calc Real.exp t / 2 * ‖zetaH ν a b t‖
          ≤ Real.exp t * (Real.exp (|b.re| / 2) * Real.exp (|ν.re| * t - ε * Real.sinh t)) := by
            have := Real.exp_pos t
            nlinarith [norm_nonneg (zetaH ν a b t)]
        _ = _ := by rw [mul_left_comm, ← Real.exp_add]; ring_nf))
    ((integrableOn_exp_mul_sub_sinh (|ν.re| + 1) hε).const_mul _)
    (Eventually.of_forall fun t a _ => by
      have := ((((hasDerivAt_id a).mul_const (-(Real.exp t : ℂ) / 2)).add_const
        (b / 2 * Real.exp (-t))).sub_const (ν * t)).cexp
      convert this using 1
      · funext x; simp only [zetaH, id]; ring_nf
      · simp only [zetaH, id]; ring_nf)
  exact hd.2.differentiableAt.differentiableWithinAt

theorem differentiable_zetaRay_b (ν : ℂ) {a : ℂ} (ha : 0 < a.re) :
    Differentiable ℂ fun b => ∫ t in Ioi (0 : ℝ), zetaH ν a b t := by
  intro b₀
  set ε := a.re / 2
  have hε : 0 < ε := by positivity
  have hB : ∀ b ∈ Metric.ball b₀ 1, |b.re| ≤ |b₀.re| + 1 := fun b hb => by
    have h1 := (Complex.abs_re_le_norm (b - b₀)).trans_lt (by rwa [← dist_eq_norm])
    rw [sub_re] at h1
    have := abs_sub_abs_le_abs_sub b.re b₀.re
    linarith
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (x₀ := b₀)
    (F := fun b t => zetaH ν a b t)
    (F' := fun b t => (Real.exp (-t) : ℂ) / 2 * zetaH ν a b t)
    (bound := fun t => Real.exp ((|b₀.re| + 1) / 2) * Real.exp (|ν.re| * t - ε * Real.sinh t))
    (Metric.ball_mem_nhds b₀ one_pos)
    (Eventually.of_forall fun b => (continuous_zetaH ν a b).aestronglyMeasurable)
    (integrableOn_zetaH ν ha b₀ 0)
    ((by unfold zetaH; fun_prop : Continuous fun t : ℝ =>
      (Real.exp (-t) : ℂ) / 2 * zetaH ν a b₀ t).aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) b hb => by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), RCLike.norm_ofNat]
      have hH := norm_zetaH_le ν a b hε.le (by simp only [ε]; linarith) (hB b hb) ht.le
      have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      calc Real.exp (-t) / 2 * ‖zetaH ν a b t‖ ≤ 1 * ‖zetaH ν a b t‖ := by
            gcongr; linarith [Real.exp_pos (-t)]
        _ ≤ _ := by rw [one_mul]; exact hH))
    ((integrableOn_exp_mul_sub_sinh |ν.re| hε).const_mul _)
    (Eventually.of_forall fun t b _ => by
      have := (((((hasDerivAt_id b).div_const 2).mul_const (Real.exp (-t) : ℂ)).const_add
        (-(a / 2 * Real.exp t))).sub_const (ν * t)).cexp
      exact this.congr_deriv (by simp only [id, zetaH]; ring))
  exact hd.2.differentiableAt

theorem zetaLoop_zero_eq (ν a b : ℂ) :
    zetaLoop ν a b 0 = I * (∫ θ in (-π)..π, zetaG ν a b ((0 : ℝ) + θ * I)) +
      (cexp (-(ν * π * I)) - cexp (ν * π * I)) * ∫ t in Ioi (0 : ℝ), zetaH ν a b t := by
  rw [zetaLoop, zetaLoop_rays]

/-! ### Analytic continuation -/

/-- The series side `(½a)^ν Σ_k (−¼ab)^k / (k! Γ(ν+k+1))`. -/
noncomputable def zetaSer (ν a b : ℂ) : ℂ := (1 / 2 * a) ^ ν * pseries (besselC ν) (1 / 4 * (a * b))

theorem differentiable_pseries_besselC (ν : ℂ) : Differentiable ℂ (pseries (besselC ν)) :=
  fun u => ((besselC_entire ν).hasDerivAt u).differentiableAt

/-- For `ℜa, ℜb > 0`: `zetaLoop 0 = 2πi · zetaSer`. -/
theorem zetaLoop_eq_ser_of_re_pos (ν : ℂ) {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    zetaLoop ν a b 0 = 2 * π * I * zetaSer ν a b := by
  have hb0 : b ≠ 0 := fun h => by rw [h, zero_re] at hb; exact lt_irrefl 0 hb
  set U : Set ℂ := {a | 0 < a.re}
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hf : AnalyticOnNhd ℂ (fun a => zetaLoop ν a b 0) U := by
    simp_rw [zetaLoop_zero_eq]
    exact ((((differentiable_zetaCircle_a ν b).const_mul I).differentiableOn).add
      ((differentiableOn_zetaRay_a ν b).const_mul _)).analyticOnNhd hUo
  have hg : AnalyticOnNhd ℂ (fun a => 2 * π * I * zetaSer ν a b) U := by
    refine DifferentiableOn.analyticOnNhd (fun a (ha : 0 < a.re) => ?_) hUo
    refine (DifferentiableAt.const_mul (DifferentiableAt.mul ?_ ?_) _).differentiableWithinAt
    · have hs : 1 / 2 * a ∈ slitPlane := by
        rw [mem_slitPlane_iff]; left; simp; linarith
      exact ((differentiableAt_id.const_mul _).cpow (differentiableAt_const _) hs)
    · exact (differentiable_pseries_besselC ν).differentiableAt.comp a
        ((differentiableAt_id.mul_const b).const_mul _)
  have hφ : Tendsto (fun r : ℝ => (r : ℂ) * b) (𝓝[≠] 1) (𝓝[≠] b) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous fun r : ℝ => (r : ℂ) * b := continuous_ofReal.mul continuous_const
      exact (hc.tendsto' 1 b (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      intro h
      apply hr
      have : ((r : ℂ) - 1) * b = 0 := by rw [sub_mul, h, one_mul, sub_self]
      have := (mul_eq_zero.1 this).resolve_right hb0
      exact_mod_cast sub_eq_zero.1 this
  have hfreq : ∃ᶠ a in 𝓝[≠] b, (fun a => zetaLoop ν a b 0) a =
      (fun a => 2 * π * I * zetaSer ν a b) a := by
    refine hφ.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr
    rw [zetaLoop_ray ν hb hr, zetaSer]
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hUc hb hfreq ha

/-- For `ℜa > 0` and every `b`: `zetaLoop 0 = 2πi · zetaSer`. -/
theorem zetaLoop_eq_ser (ν : ℂ) {a : ℂ} (ha : 0 < a.re) (b : ℂ) :
    zetaLoop ν a b 0 = 2 * π * I * zetaSer ν a b := by
  have hf : AnalyticOnNhd ℂ (fun b => zetaLoop ν a b 0) univ := by
    simp_rw [zetaLoop_zero_eq]
    exact ((((differentiable_zetaCircle_b ν a).const_mul I)).add
      ((differentiable_zetaRay_b ν ha).const_mul _)).differentiableOn.analyticOnNhd isOpen_univ
  have hg : AnalyticOnNhd ℂ (fun b => 2 * π * I * zetaSer ν a b) univ := by
    refine Differentiable.differentiableOn (fun b => ?_) |>.analyticOnNhd isOpen_univ
    have : DifferentiableAt ℂ (fun b => pseries (besselC ν) (1 / 4 * (a * b))) b :=
      (differentiable_pseries_besselC ν).differentiableAt.comp b
        ((differentiableAt_id.const_mul a).const_mul _)
    exact (this.const_mul ((1 / 2 * a) ^ ν)).const_mul (2 * π * I)
  have hopen : IsOpen {b : ℂ | 0 < b.re} := isOpen_lt continuous_const continuous_re
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_univ (mem_univ (1 : ℂ)) ?_
    (mem_univ b)
  filter_upwards [hopen.mem_nhds (show (0 : ℝ) < (1 : ℂ).re by simp)] with b hb
  exact zetaLoop_eq_ser_of_re_pos ν ha hb


/-! ### 10.9.13 -/

/-- **DLMF 10.9.13**, general form: for `ℜ(z + ζ) > 0`, with the left side written as the entire
continuation `(½(z+ζ))^ν Σ_k (−¼(z²−ζ²))^k / (k! Γ(ν+k+1))` of
`((z+ζ)/(z−ζ))^{ν/2} J_ν((z²−ζ²)^{1/2})` (see `dlmf_10_9_13` for that form),
`= (1/π) ∫₀^π e^{ζ cos θ} cos(z sin θ − νθ) dθ − (sin νπ/π) ∫₀^∞ e^{−ζ cosh t − z sinh t − νt} dt`. -/
theorem dlmf_10_9_13_ser (ν z ζ : ℂ) (h : 0 < (z + ζ).re) :
    (1 / 2 * (z + ζ)) ^ ν * pseries (besselC ν) (1 / 4 * (z ^ 2 - ζ ^ 2)) =
      1 / π * (∫ θ in (0 : ℝ)..π, cexp (ζ * Real.cos θ) * cos (z * Real.sin θ - ν * θ)) -
        sin (ν * π) / π * ∫ t in Ioi (0 : ℝ),
          cexp (-(ζ * Real.cosh t) - z * Real.sinh t - ν * t) := by
  have h1 := zetaLoop_eq_ser ν h (z - ζ)
  rw [zetaLoop_zero, zetaSer, show (z + ζ) * (z - ζ) = z ^ 2 - ζ ^ 2 by ring] at h1
  have h0 : (2 * π * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) I_ne_zero
  exact (mul_left_cancel₀ h0 h1).symm

/-- The branch identity: for `ℜa, ℜb > 0`,
`(a/b)^{ν/2} J_ν(a^{1/2} b^{1/2}) = (½a)^ν Σ_k (−¼ab)^k / (k! Γ(ν+k+1))`. -/
theorem cpow_div_mul_besselJ (ν : ℂ) {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    (a / b) ^ (ν / 2) * besselJ ν (a ^ (1 / 2 : ℂ) * b ^ (1 / 2 : ℂ)) = zetaSer ν a b := by
  have ha0 : a ≠ 0 := fun h => by rw [h, zero_re] at ha; exact lt_irrefl 0 ha
  have hb0 : b ≠ 0 := fun h => by rw [h, zero_re] at hb; exact lt_irrefl 0 hb
  have hA := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl ha))
  have hB := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hb))
  have hπ := Real.pi_pos
  set la := log a
  set lb := log b
  have hla : la.im = a.arg := log_im a
  have hlb : lb.im = b.arg := log_im b
  have hw : a ^ (1 / 2 : ℂ) * b ^ (1 / 2 : ℂ) = cexp (la / 2 + lb / 2) := by
    rw [cpow_def_of_ne_zero ha0, cpow_def_of_ne_zero hb0, ← Complex.exp_add]; congr 1; ring
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hw, besselJ_eq_G, zetaSer]
  have hsq : cexp (la / 2 + lb / 2) ^ 2 = a * b := by
    rw [← Complex.exp_natCast_mul, show ((2 : ℕ) : ℂ) * (la / 2 + lb / 2) = la + lb by push_cast; ring,
      Complex.exp_add, Complex.exp_log ha0, Complex.exp_log hb0]
  rw [hsq, ← mul_assoc]
  congr 1
  have e1 : (a / b) ^ (ν / 2) = cexp ((la - lb) * (ν / 2)) := by
    rw [cpow_def_of_ne_zero (div_ne_zero ha0 hb0)]
    congr 2
    rw [← Complex.exp_log ha0, ← Complex.exp_log hb0, ← Complex.exp_sub]
    apply log_exp <;> rw [sub_im, hla, hlb] <;> linarith
  have e2 : (1 / 2 * cexp (la / 2 + lb / 2)) ^ ν = cexp ((Real.log (1 / 2) + (la / 2 + lb / 2)) * ν) := by
    rw [hhalf, cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 (by norm_num))
      (Complex.exp_ne_zero _)), log_ofReal_mul (by norm_num) (Complex.exp_ne_zero _)]
    congr 3
    apply log_exp <;> simp only [add_im, div_im, hla, hlb] <;> norm_num <;> linarith
  have e3 : (1 / 2 * a) ^ ν = cexp ((Real.log (1 / 2) + la) * ν) := by
    rw [hhalf, cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 (by norm_num)) ha0),
      log_ofReal_mul (by norm_num) ha0]
  rw [e1, e2, e3, ← Complex.exp_add]
  congr 1; ring

/-- **DLMF 10.9.13**: for `ℜ(z ± ζ) > 0`,
`((z+ζ)/(z−ζ))^{ν/2} J_ν((z²−ζ²)^{1/2}) = (1/π) ∫₀^π e^{ζ cos θ} cos(z sin θ − νθ) dθ
− (sin νπ/π) ∫₀^∞ e^{−ζ cosh t − z sinh t − νt} dt`, with
`(z²−ζ²)^{1/2} = (z+ζ)^{1/2}(z−ζ)^{1/2}` (here equal to the principal branch). DLMF only asks
`ℜ(z + ζ) > 0`; that case is `dlmf_10_9_13_ser`. -/
theorem dlmf_10_9_13 (ν z ζ : ℂ) (h₁ : 0 < (z + ζ).re) (h₂ : 0 < (z - ζ).re) :
    ((z + ζ) / (z - ζ)) ^ (ν / 2) * besselJ ν ((z + ζ) ^ (1 / 2 : ℂ) * (z - ζ) ^ (1 / 2 : ℂ)) =
      1 / π * (∫ θ in (0 : ℝ)..π, cexp (ζ * Real.cos θ) * cos (z * Real.sin θ - ν * θ)) -
        sin (ν * π) / π * ∫ t in Ioi (0 : ℝ),
          cexp (-(ζ * Real.cosh t) - z * Real.sinh t - ν * t) := by
  rw [cpow_div_mul_besselJ ν h₁ h₂, zetaSer, ← dlmf_10_9_13_ser ν z ζ h₁,
    show (z + ζ) * (z - ζ) = z ^ 2 - ζ ^ 2 by ring]


/-! ### 10.9.14 -/

theorem cpow_div_eq_exp {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) (μ : ℂ) :
    (a / b) ^ μ = cexp ((log a - log b) * μ) := by
  have ha0 : a ≠ 0 := fun h => by rw [h, zero_re] at ha; exact lt_irrefl 0 ha
  have hb0 : b ≠ 0 := fun h => by rw [h, zero_re] at hb; exact lt_irrefl 0 hb
  have hA := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl ha))
  have hB := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hb))
  have hπ := Real.pi_pos
  rw [cpow_def_of_ne_zero (div_ne_zero ha0 hb0)]
  congr 2
  have e : a / b = cexp (log a - log b) := by
    rw [Complex.exp_sub, Complex.exp_log ha0, Complex.exp_log hb0]
  rw [e]
  apply log_exp <;> rw [sub_im, log_im, log_im] <;> linarith

/-- `ν ↦ ∫₀^∞ e^{−½a eᵗ + ½b e⁻ᵗ − νt} dt` is continuous (`ℜa > 0`). -/
theorem continuous_zetaRay_nu {a : ℂ} (ha : 0 < a.re) (b : ℂ) :
    Continuous fun ν => ∫ t in Ioi (0 : ℝ), zetaH ν a b t := by
  refine continuous_iff_continuousAt.2 fun ν₀ => ?_
  set ε := a.re / 2
  have hε : 0 < ε := by positivity
  refine MeasureTheory.continuousAt_of_dominated
    (bound := fun t => Real.exp (|b.re| / 2) * Real.exp ((|ν₀.re| + 1) * t - ε * Real.sinh t))
    (Eventually.of_forall fun ν => (continuous_zetaH ν a b).aestronglyMeasurable)
    ?_ ((integrableOn_exp_mul_sub_sinh (|ν₀.re| + 1) hε).const_mul _)
    (Eventually.of_forall fun t => by unfold zetaH; fun_prop)
  filter_upwards [Metric.ball_mem_nhds ν₀ one_pos] with ν hν
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) => ?_)
  have hH := norm_zetaH_le ν a b hε.le (by simp only [ε]; linarith) le_rfl ht.le
  refine hH.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le)
  have h1 := (Complex.abs_re_le_norm (ν - ν₀)).trans_lt (by rwa [← dist_eq_norm])
  rw [sub_re] at h1
  have := abs_sub_abs_le_abs_sub ν.re ν₀.re
  nlinarith

theorem zetaY_integrand (ν z ζ : ℂ) (t : ℝ) :
    (cexp (ν * t + ζ * Real.cosh t) + cexp (-(ν * t) - ζ * Real.cosh t) * cos (ν * π)) *
        cexp (-(z * Real.sinh t)) =
      zetaH (-ν) (z - ζ) (z + ζ) t + cos (ν * π) * zetaH ν (z + ζ) (z - ζ) t := by
  have h1 : zetaH (-ν) (z - ζ) (z + ζ) t = cexp (ν * t + ζ * Real.cosh t) * cexp (-(z * Real.sinh t)) := by
    rw [show z - ζ = z + -ζ by ring, show z + ζ = z - -ζ by ring, zetaH_zeta, ← Complex.exp_add]
    congr 1; ring
  have h2 : zetaH ν (z + ζ) (z - ζ) t =
      cexp (-(ν * t) - ζ * Real.cosh t) * cexp (-(z * Real.sinh t)) := by
    rw [zetaH_zeta, ← Complex.exp_add]; congr 1; ring
  rw [h1, h2]; ring

/-- **DLMF 10.9.14**: for `ℜ(z ± ζ) > 0`,
`((z+ζ)/(z−ζ))^{ν/2} Y_ν((z²−ζ²)^{1/2}) = (1/π) ∫₀^π e^{ζ cos θ} sin(z sin θ − νθ) dθ
− (1/π) ∫₀^∞ (e^{νt + ζ cosh t} + e^{−νt − ζ cosh t} cos νπ) e^{−z sinh t} dt`, with
`(z²−ζ²)^{1/2} = (z+ζ)^{1/2}(z−ζ)^{1/2}`. -/
theorem dlmf_10_9_14 (ν z ζ : ℂ) (h₁ : 0 < (z + ζ).re) (h₂ : 0 < (z - ζ).re) :
    ((z + ζ) / (z - ζ)) ^ (ν / 2) * besselY ν ((z + ζ) ^ (1 / 2 : ℂ) * (z - ζ) ^ (1 / 2 : ℂ)) =
      1 / π * (∫ θ in (0 : ℝ)..π, cexp (ζ * Real.cos θ) * sin (z * Real.sin θ - ν * θ)) -
        1 / π * ∫ t in Ioi (0 : ℝ), (cexp (ν * t + ζ * Real.cosh t) +
          cexp (-(ν * t) - ζ * Real.cosh t) * cos (ν * π)) * cexp (-(z * Real.sinh t)) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  set w := (z + ζ) ^ (1 / 2 : ℂ) * (z - ζ) ^ (1 / 2 : ℂ)
  have hw0 : w ≠ 0 := mul_ne_zero
    (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num) |>.2 fun h => by
      rw [h, zero_re] at h₁; exact lt_irrefl 0 h₁)
    (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num) |>.2 fun h => by
      rw [h, zero_re] at h₂; exact lt_irrefl 0 h₂)
  -- the right side in terms of `S`, `T`
  have hT : ∀ μ : ℂ, ∫ t in Ioi (0 : ℝ), (cexp (μ * t + ζ * Real.cosh t) +
      cexp (-(μ * t) - ζ * Real.cosh t) * cos (μ * π)) * cexp (-(z * Real.sinh t)) =
      (∫ t in Ioi (0 : ℝ), zetaH (-μ) (z - ζ) (z + ζ) t) +
        cos (μ * π) * ∫ t in Ioi (0 : ℝ), zetaH μ (z + ζ) (z - ζ) t := by
    intro μ
    simp_rw [zetaY_integrand]
    rw [integral_add (integrableOn_zetaH _ h₂ _ 0) ((integrableOn_zetaH _ h₁ _ 0).const_mul _),
      MeasureTheory.integral_const_mul]
  simp_rw [hT]
  set F : ℂ → ℂ := fun μ => ((z + ζ) / (z - ζ)) ^ (μ / 2) * besselY μ w -
    (1 / π * (∫ θ in (0 : ℝ)..π, cexp (ζ * Real.cos θ) * sin (z * Real.sin θ - μ * θ)) -
      1 / π * ((∫ t in Ioi (0 : ℝ), zetaH (-μ) (z - ζ) (z + ζ) t) +
        cos (μ * π) * ∫ t in Ioi (0 : ℝ), zetaH μ (z + ζ) (z - ζ) t))
  have hF0 : ∀ μ : ℂ, (∀ m : ℤ, μ ≠ m) → F μ = 0 := by
    intro μ hμ
    have hs : sin (μ * π) ≠ 0 := (sin_mul_pi_ne_zero_iff μ).2 hμ
    -- `J_μ` and `J_{−μ}`
    have hJ := dlmf_10_9_13 μ z ζ h₁ h₂
    have hJ' := dlmf_10_9_13 (-μ) z (-ζ) (by rwa [← sub_eq_add_neg]) (by rwa [sub_neg_eq_add])
    rw [← sub_eq_add_neg, sub_neg_eq_add, show (z - ζ) ^ (1 / 2 : ℂ) * (z + ζ) ^ (1 / 2 : ℂ) = w
      by simp only [w]; ring, cpow_div_eq_exp h₂ h₁,
      ← show ((z + ζ) / (z - ζ)) ^ (μ / 2) = cexp ((log (z - ζ) - log (z + ζ)) * (-μ / 2)) by
        rw [cpow_div_eq_exp h₁ h₂]; congr 1; ring] at hJ'
    -- the `θ`-integral of `J_{−μ}` by `θ ↦ π − θ`
    have hθ : ∫ θ in (0 : ℝ)..π, cexp (-ζ * Real.cos θ) * cos (z * Real.sin θ - -μ * θ) =
        cos (μ * π) * (∫ θ in (0 : ℝ)..π, cexp (ζ * Real.cos θ) * cos (z * Real.sin θ - μ * θ)) -
          sin (μ * π) * ∫ θ in (0 : ℝ)..π, cexp (ζ * Real.cos θ) * sin (z * Real.sin θ - μ * θ) := by
      have e := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := π)
        (fun θ : ℝ => cexp (-ζ * Real.cos θ) * cos (z * Real.sin θ - -μ * θ)) π
      rw [sub_zero, sub_self] at e
      rw [← e, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
          (by apply Continuous.intervalIntegrable; fun_prop)]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [Real.cos_pi_sub, Real.sin_pi_sub]
      push_cast
      rw [show z * sin (θ : ℂ) - -μ * (π - θ) = (z * sin θ - μ * θ) + μ * π by ring, cos_add]
      ring_nf
    rw [hθ] at hJ'
    simp only [F]
    rw [dlmf_10_2_3 hμ, mul_div_assoc', mul_sub, mul_comm (((z + ζ) / (z - ζ)) ^ (μ / 2))
      (besselJ μ w * cos (μ * π)), mul_assoc, mul_comm (cos (μ * π)), ← mul_assoc,
      mul_comm (besselJ μ w), hJ, hJ', show -μ * (π : ℂ) = -(μ * π) by ring, Complex.sin_neg]
    have hE1 : ∫ t in Ioi (0 : ℝ), zetaH μ (z + ζ) (z - ζ) t =
        ∫ t in Ioi (0 : ℝ), cexp (-(ζ * Real.cosh t) - z * Real.sinh t - μ * t) := by
      simp_rw [zetaH_zeta]
    rw [hE1]
    simp only [zetaH_zeta, show z - ζ = z + -ζ by ring, show z + ζ = z - -ζ by ring]
    simp only [neg_neg, neg_mul]
    generalize ∫ θ in (0 : ℝ)..π, cexp (ζ * Real.cos θ) * cos (z * Real.sin θ - μ * θ) = C
    generalize ∫ θ in (0 : ℝ)..π, cexp (ζ * Real.cos θ) * sin (z * Real.sin θ - μ * θ) = S
    generalize cos (μ * π) = cs
    generalize sin (μ * π) = sn at hs ⊢
    field_simp
    ring_nf
  have hq : (z + ζ) / (z - ζ) ≠ 0 := div_ne_zero
    (fun h => by rw [h, zero_re] at h₁; exact lt_irrefl 0 h₁)
    (fun h => by rw [h, zero_re] at h₂; exact lt_irrefl 0 h₂)
  have hFc : Continuous F := by
    simp only [F]
    have hY := (dlmf_10_2_3_entire_nu hw0).continuous
    have hS := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun μ θ => cexp (ζ * Real.cos θ) * sin (z * Real.sin θ - μ * θ))
      (by fun_prop) 0 π
    have hT1 := (continuous_zetaRay_nu h₂ (z + ζ)).comp continuous_neg
    have hT2 := continuous_zetaRay_nu h₁ (z - ζ)
    exact ((continuous_id.div_const 2).const_cpow (Or.inl hq)).mul hY |>.sub
      ((continuous_const.mul hS).sub (continuous_const.mul (hT1.add
        ((Complex.continuous_cos.comp (continuous_id.mul continuous_const)).mul hT2))))
  have h0 : F ν = 0 := by
    by_cases hi : ∃ n : ℤ, ν = n
    · obtain ⟨n, rfl⟩ := hi; exact eq_of_eq_off_int hFc hF0 n
    · push Not at hi; exact hF0 ν hi
  exact sub_eq_zero.1 h0

end Azurite.DLMF
