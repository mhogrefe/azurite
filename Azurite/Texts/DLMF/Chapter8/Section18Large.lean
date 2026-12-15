/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section18
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.TaylorSeries
public import Azurite.Texts.DLMF.Chapter8.Section10

@[expose] public section

/-!
# DLMF §8.18(ii): large `a`, fixed `b` (8.18.2–8.18.7)

With `ξ = −ln x` (8.18.2) and `t = e^{−s}`,
`I_x(a, b) = Γ(a + b)/(Γ(a)Γ(b)) ∫_ξ^∞ e^{−as} s^{b−1} f(s) ds`, with `f(s) = ((1 − e^{−s})/s)^{b−1}`
(`regIncBeta_eq_laplace`). Expanding `f` at `s = ξ` gives 8.18.3.

* `f` extends to `F(z) = G(z)^{b−1}`, `G(z) = ∫₀¹ e^{−zu} du`. `ℜG > 0` on the strip `|ℑz| < 1/2`,
  so `F` is holomorphic there (`differentiableOn_lgF`).
* `|F′| ≤ M` on `ℜz ≥ −1/4`, `|ℑz| ≤ 1/4` (`exists_bound_deriv_lgF`, via `G ≍ 1/(1 + ℜz)`,
  `|G′| ≲ 1/(1 + ℜz)²`). Cauchy's estimate on disks of radius `1/4` then bounds every `F⁽ⁿ⁺¹⁾`
  uniformly on `[0, ∞)` (`exists_bound_iteratedDeriv_lgF`).
* `taylor_remainder_strip_le`: `|F(s) − ∑_{k<n} F⁽ᵏ⁾(ξ)(s − ξ)ᵏ/k!| ≤ K (s − ξ)ⁿ`, uniformly in
  `0 ≤ ξ ≤ s`.
* `integral_shift_pow_le`: `∫_ξ^∞ e^{−as}s^{b−1}(s − ξ)ⁿ ≤ Cₙ a^{−n} ∫_ξ^∞ e^{−as}s^{b−1}`, uniformly
  in `ξ ≥ 0`.
* **`dlmf_8_18_3`** (`n + 1 ≥ 1` terms, uniform in `x ∈ (0, 1]`), **`dlmf_8_18_4`**,
  **`dlmf_8_18_5_F0`**, **`dlmf_8_18_5_F1`**, **`dlmf_8_18_6`**, **`dlmf_8_18_7`**.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The real integrals `J₀(x) = ∫₀¹ e^{−xu} du`, `J₁(x) = ∫₀¹ u e^{−xu} du` -/

noncomputable def lgJ0 (x : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, Real.exp (-(x * u))
noncomputable def lgJ1 (x : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, u * Real.exp (-(x * u))

theorem lgJ0_eq {x : ℝ} (hx : x ≠ 0) : lgJ0 x = (1 - Real.exp (-x)) / x := by
  have hd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ => -Real.exp (-(x * u)) / x)
      (Real.exp (-(x * u))) u := fun u _ => by
    have := ((((hasDerivAt_id u).const_mul x).neg).exp.neg).div_const x
    refine this.congr_deriv ?_
    simp only [id, Pi.neg_apply]; field_simp
  rw [lgJ0, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [mul_one, mul_zero, neg_zero, Real.exp_zero]
  ring

theorem lgJ1_eq {x : ℝ} (hx : x ≠ 0) :
    lgJ1 x = (1 - Real.exp (-x) * (1 + x)) / x ^ 2 := by
  have hd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun u : ℝ => -(u / x + 1 / x ^ 2) * Real.exp (-(x * u)))
      (u * Real.exp (-(x * u))) u := fun u _ => by
    have h1 := ((hasDerivAt_id u).div_const x).add_const (1 / x ^ 2)
    have h2 := (((hasDerivAt_id u).const_mul x).neg).exp
    refine (h1.neg.mul h2).congr_deriv ?_
    simp only [id, Pi.neg_apply]; field_simp; ring
  rw [lgJ1, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [mul_one, mul_zero, neg_zero, Real.exp_zero]
  field_simp
  ring

theorem lgJ0_pos (x : ℝ) : 0 < lgJ0 x :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (Continuous.intervalIntegrable (by fun_prop) _ _) (fun _ _ => Real.exp_pos _)
    zero_lt_one

theorem lgJ1_nonneg (x : ℝ) : 0 ≤ lgJ1 x :=
  intervalIntegral.integral_nonneg zero_le_one fun _ hu =>
    mul_nonneg hu.1 (Real.exp_pos _).le

theorem lgJ0_le {x : ℝ} (hx : -1 / 4 ≤ x) : lgJ0 x ≤ Real.exp (1 / 4) := by
  have : lgJ0 x ≤ ∫ _ in (0 : ℝ)..1, Real.exp (1 / 4) :=
    intervalIntegral.integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      fun u hu => Real.exp_le_exp.2 (by nlinarith [hu.1, hu.2])
  simpa using this

theorem lgJ0_ge {x : ℝ} (hx : -1 / 4 ≤ x) : (1 - Real.exp (-1)) / 2 / (1 + x) ≤ lgJ0 x := by
  have h1x : 0 < 1 + x := by linarith
  have he : 0 < 1 - Real.exp (-1) := by
    have := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num); rw [Real.exp_zero] at this; linarith
  rcases le_or_gt x 1 with h | h
  · have hlow : lgJ0 1 ≤ lgJ0 x :=
      intervalIntegral.integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
        fun u hu => Real.exp_le_exp.2 (by nlinarith [hu.1, hu.2])
    rw [lgJ0_eq one_ne_zero, div_one] at hlow
    calc (1 - Real.exp (-1)) / 2 / (1 + x) ≤ 1 - Real.exp (-1) := by
          rw [div_le_iff₀ h1x]; nlinarith
      _ ≤ lgJ0 x := hlow
  · rw [lgJ0_eq (by linarith)]
    have hex : Real.exp (-x) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    rw [div_le_div_iff₀ h1x (by linarith)]
    nlinarith

theorem lgJ1_le {x : ℝ} (hx : -1 / 4 ≤ x) : lgJ1 x ≤ 4 * Real.exp (1 / 4) / (1 + x) ^ 2 := by
  have h1x : 0 < 1 + x := by linarith
  have he : 1 ≤ Real.exp (1 / 4) := Real.one_le_exp (by norm_num)
  rcases le_or_gt x 1 with h | h
  · have : lgJ1 x ≤ ∫ _ in (0 : ℝ)..1, Real.exp (1 / 4) :=
      intervalIntegral.integral_mono_on zero_le_one (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
        fun u hu => by
          have := Real.exp_le_exp.2 (show -(x * u) ≤ 1 / 4 by nlinarith [hu.1, hu.2])
          nlinarith [hu.1, hu.2, Real.exp_pos (-(x * u))]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at this
    refine this.trans ?_
    have h4 : (1 + x) ^ 2 ≤ 4 := by nlinarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · rw [lgJ1_eq (by linarith)]
    have hpos : 0 ≤ Real.exp (-x) * (1 + x) := by positivity
    calc (1 - Real.exp (-x) * (1 + x)) / x ^ 2 ≤ 1 / x ^ 2 := by
          gcongr; linarith
      _ ≤ 4 * Real.exp (1 / 4) / (1 + x) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith

/-! ### `G(z) = ∫₀¹ e^{−zu} du = (1 − e^{−z})/z` and `F(z) = G(z)^{b−1}` -/

noncomputable def lgG (z : ℂ) : ℂ := ∫ u in (0 : ℝ)..1, cexp (-(z * u))
noncomputable def lgGd (z : ℂ) : ℂ := ∫ u in (0 : ℝ)..1, -(u : ℂ) * cexp (-(z * u))

theorem norm_cexp_neg_mul_unit_le (z : ℂ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ‖cexp (-(z * u))‖ ≤ Real.exp ‖z‖ := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  have : (-(z * (u : ℂ))).re = -(z.re * u) := by simp
  rw [this]
  have := abs_re_le_norm z
  have h1 : |z.re * u| ≤ ‖z‖ := by
    rw [abs_mul, abs_of_nonneg hu.1]; nlinarith [abs_nonneg z.re, hu.2]
  linarith [neg_abs_le (z.re * u)]

theorem hasDerivAt_lgG (z₀ : ℂ) : HasDerivAt lgG (lgGd z₀) z₀ := by
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := 1) (x₀ := z₀) (s := Metric.ball z₀ 1)
    (F := fun z (u : ℝ) => cexp (-(z * u))) (F' := fun z (u : ℝ) => -(u : ℂ) * cexp (-(z * u)))
    (bound := fun _ => Real.exp (‖z₀‖ + 1)) (Metric.ball_mem_nhds z₀ one_pos)
    (Filter.Eventually.of_forall fun z => (by fun_prop : Continuous fun u : ℝ =>
      cexp (-(z * u))).aestronglyMeasurable)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    ((by fun_prop : Continuous fun u : ℝ => -(u : ℂ) * cexp (-(z₀ * u))).aestronglyMeasurable)
    (ae_of_all _ fun u hu z hz => by
      rw [uIoc_of_le zero_le_one] at hu
      have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu'.1]
      have h1 := norm_cexp_neg_mul_unit_le z hu'
      have h2 : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have := norm_sub_norm_le z z₀
        rw [Metric.mem_ball, dist_eq_norm] at hz; linarith
      calc u * ‖cexp (-(z * u))‖ ≤ 1 * Real.exp ‖z‖ :=
            mul_le_mul hu'.2 h1 (norm_nonneg _) zero_le_one
        _ ≤ Real.exp (‖z₀‖ + 1) := by rw [one_mul]; exact Real.exp_le_exp.2 h2)
    intervalIntegrable_const
    (ae_of_all _ fun u _ z _ => by
      have := ((hasDerivAt_id z).mul_const (u : ℂ)).neg.cexp
      refine this.congr_deriv ?_
      simp only [id, one_mul, Pi.neg_apply]; ring)
  exact h.2

theorem differentiable_lgG : Differentiable ℂ lgG := fun z => (hasDerivAt_lgG z).differentiableAt

theorem norm_lgG_le (z : ℂ) : ‖lgG z‖ ≤ lgJ0 z.re := by
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    (le_of_eq (intervalIntegral.integral_congr fun u _ => ?_))
  rw [Complex.norm_exp]; congr 1; simp

theorem norm_lgGd_le (z : ℂ) : ‖lgGd z‖ ≤ lgJ1 z.re := by
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans
    (le_of_eq (intervalIntegral.integral_congr fun u hu => ?_))
  rw [uIcc_of_le zero_le_one] at hu
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu.1,
    Complex.norm_exp]
  congr 2; simp

theorem re_lgG_ge {z : ℂ} (hy : |z.im| ≤ 1 / 2) : Real.cos (1 / 2) * lgJ0 z.re ≤ (lgG z).re := by
  have hre : (lgG z).re = ∫ u in (0 : ℝ)..1, Real.exp (-(z.re * u)) * Real.cos (z.im * u) := by
    rw [lgG, ← Complex.reCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm _
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [Complex.reCLM_apply, Complex.exp_re, neg_re, mul_re, ofReal_re, ofReal_im,
      mul_zero, sub_zero, neg_im, mul_im, zero_add, Real.cos_neg]
  rw [hre, lgJ0, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu => ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [← Real.cos_abs (z.im * u)]
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_gt_three])
  rw [abs_mul, abs_of_nonneg hu.1]; nlinarith [abs_nonneg z.im, hu.2]

theorem cos_half_pos : 0 < Real.cos (1 / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩

theorem lgG_mem_slitPlane {z : ℂ} (hy : |z.im| ≤ 1 / 2) : lgG z ∈ slitPlane :=
  mem_slitPlane_of_re_pos (lt_of_lt_of_le (mul_pos cos_half_pos (lgJ0_pos _)) (re_lgG_ge hy))

/-- `F(z) = G(z)^{b−1}`, the holomorphic extension of `((1 − e^{−t})/t)^{b−1}`. -/
noncomputable def lgF (b : ℝ) (z : ℂ) : ℂ := lgG z ^ ((b : ℂ) - 1)

/-- The open strip `|ℑz| < 1/2` where `F` is holomorphic. -/
def lgStrip : Set ℂ := {z | |z.im| < 1 / 2}

theorem isOpen_lgStrip : IsOpen lgStrip :=
  isOpen_lt (continuous_abs.comp continuous_im) continuous_const

theorem hasDerivAt_lgF (b : ℝ) {z : ℂ} (hz : z ∈ lgStrip) :
    HasDerivAt (lgF b) (((b : ℂ) - 1) * lgG z ^ ((b : ℂ) - 1 - 1) * lgGd z) z :=
  (hasDerivAt_lgG z).cpow_const (lgG_mem_slitPlane (le_of_lt hz))

theorem differentiableOn_lgF (b : ℝ) : DifferentiableOn ℂ (lgF b) lgStrip := fun _ hz =>
  (hasDerivAt_lgF b hz).differentiableAt.differentiableWithinAt

/-- `|F′| ≤ M` on `ℜz ≥ −1/4`, `|ℑz| ≤ 1/4`. -/
theorem exists_bound_deriv_lgF {b : ℝ} (hb : 0 < b) : ∃ M : ℝ, ∀ z : ℂ, -1 / 4 ≤ z.re →
    |z.im| ≤ 1 / 4 → ‖deriv (lgF b) z‖ ≤ M := by
  set c0 := (1 - Real.exp (-1)) / 2 with hc0
  have hc0p : 0 < c0 := by
    have := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num); rw [Real.exp_zero] at this
    rw [hc0]; linarith
  have hcos := cos_half_pos
  set E := Real.exp (1 / 4)
  have hE : 0 < E := Real.exp_pos _
  rcases le_or_gt 2 b with hb2 | hb2
  · refine ⟨|b - 1| * E ^ (b - 2) * (4 * E / (3 / 4) ^ 2), fun z hx hy => ?_⟩
    have hz : z ∈ lgStrip := by show |z.im| < 1 / 2; linarith
    have h1x : 3 / 4 ≤ 1 + z.re := by linarith
    have hG0 := slitPlane_ne_zero (lgG_mem_slitPlane (show |z.im| ≤ 1 / 2 by linarith))
    rw [(hasDerivAt_lgF b hz).deriv, norm_mul, norm_mul, norm_cpow_of_ne_zero hG0]
    simp only [sub_re, ofReal_re, one_re, sub_im, ofReal_im, one_im, sub_zero, mul_zero,
      Real.exp_zero, div_one]
    have hb1 : ‖(b : ℂ) - 1‖ = |b - 1| := by
      rw [← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hb1]
    have hGle : ‖lgG z‖ ^ (b - 1 - 1) ≤ E ^ (b - 2) := by
      rw [show b - 1 - 1 = b - 2 by ring]
      exact Real.rpow_le_rpow (norm_nonneg _) ((norm_lgG_le z).trans (lgJ0_le hx)) (by linarith)
    have hJ1 : ‖lgGd z‖ ≤ 4 * E / (3 / 4) ^ 2 :=
      (norm_lgGd_le z).trans ((lgJ1_le hx).trans (by gcongr))
    have := Real.rpow_nonneg (norm_nonneg (lgG z)) (b - 1 - 1)
    calc |b - 1| * ‖lgG z‖ ^ (b - 1 - 1) * ‖lgGd z‖
        ≤ |b - 1| * E ^ (b - 2) * (4 * E / (3 / 4) ^ 2) := by gcongr
      _ = _ := rfl
  · refine ⟨|b - 1| * ((Real.cos (1 / 2) * c0) ^ (b - 2) * (4 * E) * (3 / 4) ^ (-b)),
      fun z hx hy => ?_⟩
    have hz : z ∈ lgStrip := by show |z.im| < 1 / 2; linarith
    have h1x : 3 / 4 ≤ 1 + z.re := by linarith
    have hy' : |z.im| ≤ 1 / 2 := by linarith
    have hG0 := slitPlane_ne_zero (lgG_mem_slitPlane hy')
    rw [(hasDerivAt_lgF b hz).deriv, norm_mul, norm_mul, norm_cpow_of_ne_zero hG0]
    simp only [sub_re, ofReal_re, one_re, sub_im, ofReal_im, one_im, sub_zero, mul_zero,
      Real.exp_zero, div_one]
    have hb1 : ‖(b : ℂ) - 1‖ = |b - 1| := by
      rw [← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hb1, show b - 1 - 1 = b - 2 by ring]
    have hlow : Real.cos (1 / 2) * c0 / (1 + z.re) ≤ ‖lgG z‖ := by
      have h1 := re_lgG_ge hy'
      have h2 := lgJ0_ge hx
      calc Real.cos (1 / 2) * c0 / (1 + z.re) = Real.cos (1 / 2) * (c0 / (1 + z.re)) := by ring
        _ ≤ Real.cos (1 / 2) * lgJ0 z.re := by gcongr
        _ ≤ (lgG z).re := h1
        _ ≤ ‖lgG z‖ := re_le_norm _
    have hGle : ‖lgG z‖ ^ (b - 2) ≤ (Real.cos (1 / 2) * c0 / (1 + z.re)) ^ (b - 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by linarith)
    have hJ1 : ‖lgGd z‖ ≤ 4 * E / (1 + z.re) ^ 2 := (norm_lgGd_le z).trans (lgJ1_le hx)
    have hpos : 0 < 1 + z.re := by linarith
    have key : (Real.cos (1 / 2) * c0 / (1 + z.re)) ^ (b - 2) * (4 * E / (1 + z.re) ^ 2) =
        (Real.cos (1 / 2) * c0) ^ (b - 2) * (4 * E) * (1 + z.re) ^ (-b) := by
      rw [Real.div_rpow (by positivity) hpos.le, Real.rpow_neg hpos.le,
        show (1 + z.re) ^ 2 = (1 + z.re) ^ (2 : ℝ) by norm_cast,
        show b = (b - 2) + 2 by ring, Real.rpow_add hpos]
      ring_nf
    have hmono : (1 + z.re) ^ (-b) ≤ (3 / 4) ^ (-b) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) h1x (by linarith)
    have := Real.rpow_nonneg (norm_nonneg (lgG z)) (b - 2)
    calc |b - 1| * ‖lgG z‖ ^ (b - 2) * ‖lgGd z‖
        ≤ |b - 1| * ((Real.cos (1 / 2) * c0 / (1 + z.re)) ^ (b - 2) *
          (4 * E / (1 + z.re) ^ 2)) := by
          rw [mul_assoc]; gcongr
      _ = |b - 1| * ((Real.cos (1 / 2) * c0) ^ (b - 2) * (4 * E) * (1 + z.re) ^ (-b)) := by
          rw [key]
      _ ≤ _ := by gcongr

/-- **Uniform bounds on the derivatives**: for each `n ≥ 1`, `F⁽ⁿ⁾` is bounded on `[0, ∞)`. -/
theorem exists_bound_iteratedDeriv_lgF {b : ℝ} (hb : 0 < b) (n : ℕ) :
    ∃ K : ℝ, ∀ c : ℝ, 0 ≤ c → ‖iteratedDeriv (n + 1) (lgF b) c‖ ≤ K := by
  obtain ⟨M, hM⟩ := exists_bound_deriv_lgF hb
  refine ⟨n ! * M / (1 / 4) ^ n, fun c hc => ?_⟩
  rw [iteratedDeriv_succ']
  have hU : DifferentiableOn ℂ (deriv (lgF b)) lgStrip :=
    (differentiableOn_lgF b).deriv isOpen_lgStrip
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by norm_num) ?_ ?_
  · refine hU.diffContOnCl_ball ?_
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    show |z.im| < 1 / 2
    have := abs_im_le_norm (z - c)
    simp only [sub_im, ofReal_im, sub_zero] at this
    linarith
  · intro z hz
    rw [mem_sphere_iff_norm] at hz
    have h1 := abs_re_le_norm (z - c)
    have h2 := abs_im_le_norm (z - c)
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero] at h1 h2
    exact hM z (by linarith [neg_abs_le (z.re - c)]) (by linarith)

/-! ### Taylor remainders along `[0, ∞)` -/

/-- The Taylor polynomial `∑_{k<n} G⁽ᵏ⁾(ξ)/k! (z − ξ)ᵏ`. -/
noncomputable def taylorPoly (G : ℂ → ℂ) (ξ : ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range n, iteratedDeriv k G ξ / k ! * (z - ξ) ^ k

theorem hasDerivAt_taylorPoly (G : ℂ → ℂ) (ξ : ℂ) (n : ℕ) (z : ℂ) :
    HasDerivAt (taylorPoly G ξ (n + 1)) (taylorPoly (deriv G) ξ n z) z := by
  have h : HasDerivAt (taylorPoly G ξ (n + 1))
      (∑ k ∈ Finset.range (n + 1), iteratedDeriv k G ξ / k ! * (k * (z - ξ) ^ (k - 1))) z := by
    unfold taylorPoly
    refine HasDerivAt.fun_sum fun k _ => ?_
    have := (((hasDerivAt_id z).sub_const ξ).pow k).const_mul (iteratedDeriv k G ξ / k !)
    refine this.congr_deriv ?_
    simp only [id, mul_one]
  refine h.congr_deriv ?_
  rw [Finset.sum_range_succ', taylorPoly]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.cast_add, Nat.cast_one,
    add_tsub_cancel_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedDeriv_succ', Nat.factorial_succ]
  have : (j ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  push_cast
  field_simp

theorem mem_lgStrip_ofReal (t : ℝ) : (t : ℂ) ∈ lgStrip := by simp [lgStrip]

/-- **Taylor remainder bound**: if `G` is holomorphic on the strip and `|G⁽ⁿ⁾| ≤ K` on `[0, ∞)`,
then `|G(s) − ∑_{k<n} G⁽ᵏ⁾(ξ)(s − ξ)ᵏ/k!| ≤ K (s − ξ)ⁿ` for `0 ≤ ξ ≤ s`. -/
theorem taylor_remainder_strip_le : ∀ (n : ℕ) (G : ℂ → ℂ), DifferentiableOn ℂ G lgStrip →
    ∀ K : ℝ, (∀ c : ℝ, 0 ≤ c → ‖iteratedDeriv n G c‖ ≤ K) →
    ∀ ξ s : ℝ, 0 ≤ ξ → ξ ≤ s → ‖G s - taylorPoly G ξ n s‖ ≤ K * (s - ξ) ^ n := by
  intro n
  induction n with
  | zero =>
    intro G _ K hK ξ s hξ hs
    simpa [taylorPoly] using hK s (hξ.trans hs)
  | succ n ih =>
    intro G hG K hK ξ s hξ hs
    have hG' : DifferentiableOn ℂ (deriv G) lgStrip := hG.deriv isOpen_lgStrip
    have hK' : ∀ c : ℝ, 0 ≤ c → ‖iteratedDeriv n (deriv G) c‖ ≤ K := fun c hc => by
      rw [← iteratedDeriv_succ']; exact hK c hc
    set R : ℝ → ℂ := fun t => G t - taylorPoly G ξ (n + 1) t with hR
    have hd : ∀ t ∈ Icc ξ s, HasDerivWithinAt R (deriv G t - taylorPoly (deriv G) ξ n t)
        (Icc ξ s) t := fun t _ => by
      have h1 := ((hG.differentiableAt (isOpen_lgStrip.mem_nhds (mem_lgStrip_ofReal t))).hasDerivAt)
      exact ((h1.sub (hasDerivAt_taylorPoly G ξ n t)).comp_ofReal).hasDerivWithinAt
    have hb : ∀ t ∈ Ico ξ s, ‖deriv G t - taylorPoly (deriv G) ξ n t‖ ≤ K * (s - ξ) ^ n := by
      intro t ht
      refine (ih (deriv G) hG' K hK' ξ t hξ ht.1).trans ?_
      have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK ξ hξ)
      gcongr
      · linarith [ht.1]
      · linarith [ht.2]
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hd hb s ⟨hs, le_rfl⟩
    have hR0 : R ξ = 0 := by
      simp only [R, taylorPoly, Finset.sum_range_succ', sub_self]
      simp
    rw [hR0, sub_zero] at hmv
    calc ‖G s - taylorPoly G ξ (n + 1) s‖ = ‖R s‖ := rfl
      _ ≤ K * (s - ξ) ^ n * (s - ξ) := hmv
      _ = K * (s - ξ) ^ (n + 1) := by ring

/-! ### An integral comparison -/

theorem integrableOn_exp_mul_rpow {c b ξ : ℝ} (hc : 0 < c) (hb : 0 < b) (hξ : 0 ≤ ξ) :
    IntegrableOn (fun s : ℝ => Real.exp (-(c * s)) * s ^ (b - 1)) (Ioi ξ) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := b - 1) (p := 1) (b := c)
    (by linarith) one_pos hc
  refine (h.mono_set (Ioi_subset_Ioi hξ)).congr_fun (fun s _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_one]; ring_nf

/-- `∫_ξ^∞ e^{−as} s^{b−1}(s − ξ)ⁿ ds ≤ n! (2/a)ⁿ · 2 max(1, 2^{b−1}) · ∫_ξ^∞ e^{−as} s^{b−1} ds`,
uniformly in `ξ ≥ 0`. -/
theorem integral_shift_pow_le {a b ξ : ℝ} (ha : 0 < a) (hb : 0 < b) (hξ : 0 ≤ ξ) (n : ℕ) :
    ∫ s in Ioi ξ, Real.exp (-(a * s)) * s ^ (b - 1) * (s - ξ) ^ n ≤
      n ! * (2 / a) ^ n * (2 * max 1 (2 ^ (b - 1))) *
        ∫ s in Ioi ξ, Real.exp (-(a * s)) * s ^ (b - 1) := by
  set C := max (1 : ℝ) (2 ^ (b - 1))
  have hC : 0 < C := lt_of_lt_of_le one_pos (le_max_left _ _)
  set A := (n ! : ℝ) * (2 / a) ^ n * Real.exp (-(a * ξ) / 2)
  have hA : 0 ≤ A := by positivity
  -- step 1: `(s − ξ)ⁿ ≤ n! (2/a)ⁿ e^{a(s−ξ)/2}`
  have h1 : ∫ s in Ioi ξ, Real.exp (-(a * s)) * s ^ (b - 1) * (s - ξ) ^ n ≤
      ∫ s in Ioi ξ, A * (Real.exp (-((a / 2) * s)) * s ^ (b - 1)) := by
    refine integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_)
      ((integrableOn_exp_mul_rpow (c := a / 2) (by positivity) hb hξ).const_mul A)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_)
    · have : ξ < s := hs
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith) _))
        (pow_nonneg (by linarith) _)
    · have hs' : ξ < s := hs
      have hp := Real.pow_div_factorial_le_exp (x := a * (s - ξ) / 2) (by
        have : 0 < a * (s - ξ) := mul_pos ha (by linarith); positivity) n
      have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
      have hpow : (s - ξ) ^ n ≤ n ! * (2 / a) ^ n * Real.exp (a * (s - ξ) / 2) := by
        rw [div_le_iff₀ hf, div_pow, mul_pow] at hp
        have h2 : (0 : ℝ) < a ^ n := by positivity
        have h3 : (0 : ℝ) < 2 ^ n := by positivity
        rw [div_le_iff₀ h3] at hp
        rw [div_pow, show (n ! : ℝ) * (2 ^ n / a ^ n) * Real.exp (a * (s - ξ) / 2) =
          n ! * 2 ^ n * Real.exp (a * (s - ξ) / 2) / a ^ n by ring, le_div_iff₀ h2]
        linarith
      have hsb : 0 ≤ s ^ (b - 1) := Real.rpow_nonneg (by linarith) _
      have he : Real.exp (-(a * s)) * Real.exp (a * (s - ξ) / 2) =
          Real.exp (-(a * ξ) / 2) * Real.exp (-((a / 2) * s)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      calc Real.exp (-(a * s)) * s ^ (b - 1) * (s - ξ) ^ n
          ≤ Real.exp (-(a * s)) * s ^ (b - 1) * (n ! * (2 / a) ^ n * Real.exp (a * (s - ξ) / 2)) :=
            mul_le_mul_of_nonneg_left hpow (mul_nonneg (Real.exp_pos _).le hsb)
        _ = A * (Real.exp (-((a / 2) * s)) * s ^ (b - 1)) := by
            simp only [A]
            linear_combination (n ! * (2 / a) ^ n * s ^ (b - 1)) * he
  -- step 2: the substitution `s = 2t − ξ`
  have himg : (fun t : ℝ => 2 * t - ξ) '' Ioi ξ = Ioi ξ := by
    ext s; constructor
    · rintro ⟨t, ht, rfl⟩; show ξ < 2 * t - ξ; have : ξ < t := ht; linarith
    · intro hs; refine ⟨(s + ξ) / 2, ?_, by ring⟩; show ξ < (s + ξ) / 2; have : ξ < s := hs; linarith
  have h2 : ∫ s in Ioi ξ, Real.exp (-((a / 2) * s)) * s ^ (b - 1) =
      ∫ t in Ioi ξ, 2 * (Real.exp (-((a / 2) * (2 * t - ξ))) * (2 * t - ξ) ^ (b - 1)) := by
    have h := integral_image_eq_integral_abs_deriv_smul (s := Ioi ξ)
      (f := fun t : ℝ => 2 * t - ξ) (f' := fun _ => 2) measurableSet_Ioi
      (fun t _ => ((((hasDerivAt_id t).const_mul 2).sub_const ξ).congr_deriv (by simp)
        ).hasDerivWithinAt)
      (fun x _ y _ h => by simp only at h; linarith)
      (fun s : ℝ => Real.exp (-((a / 2) * s)) * s ^ (b - 1))
    rw [himg] at h
    rw [h]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [abs_two, smul_eq_mul]
  -- step 3: `(2t − ξ)^{b−1} ≤ C t^{b−1}`
  have h3 : ∫ t in Ioi ξ, 2 * (Real.exp (-((a / 2) * (2 * t - ξ))) * (2 * t - ξ) ^ (b - 1)) ≤
      ∫ t in Ioi ξ, 2 * C * Real.exp (a * ξ / 2) * (Real.exp (-(a * t)) * t ^ (b - 1)) := by
    refine integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
      ((integrableOn_exp_mul_rpow ha hb hξ).const_mul _)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    · have : ξ < t := ht
      exact mul_nonneg zero_le_two (mul_nonneg (Real.exp_pos _).le
        (Real.rpow_nonneg (by linarith) _))
    · have ht' : ξ < t := ht
      have ht0 : 0 < t := by linarith
      have hpow : (2 * t - ξ) ^ (b - 1) ≤ C * t ^ (b - 1) := by
        rcases le_or_gt 1 b with hb1 | hb1
        · calc (2 * t - ξ) ^ (b - 1) ≤ (2 * t) ^ (b - 1) :=
                Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
            _ = 2 ^ (b - 1) * t ^ (b - 1) := Real.mul_rpow (by norm_num) ht0.le
            _ ≤ C * t ^ (b - 1) := by gcongr; exact le_max_right _ _
        · calc (2 * t - ξ) ^ (b - 1) ≤ t ^ (b - 1) :=
                Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (by linarith)
            _ ≤ C * t ^ (b - 1) := le_mul_of_one_le_left (Real.rpow_nonneg ht0.le _)
                (le_max_left _ _)
      have he : Real.exp (-((a / 2) * (2 * t - ξ))) = Real.exp (a * ξ / 2) * Real.exp (-(a * t)) := by
        rw [← Real.exp_add]; ring_nf
      simp only
      rw [he]
      have := Real.exp_pos (a * ξ / 2)
      have := Real.exp_pos (-(a * t))
      calc 2 * (Real.exp (a * ξ / 2) * Real.exp (-(a * t)) * (2 * t - ξ) ^ (b - 1))
          ≤ 2 * (Real.exp (a * ξ / 2) * Real.exp (-(a * t)) * (C * t ^ (b - 1))) := by gcongr
        _ = _ := by ring
  calc ∫ s in Ioi ξ, Real.exp (-(a * s)) * s ^ (b - 1) * (s - ξ) ^ n
      ≤ ∫ s in Ioi ξ, A * (Real.exp (-((a / 2) * s)) * s ^ (b - 1)) := h1
    _ = A * ∫ t in Ioi ξ, 2 * (Real.exp (-((a / 2) * (2 * t - ξ))) * (2 * t - ξ) ^ (b - 1)) := by
        rw [integral_const_mul, h2]
    _ ≤ A * ∫ t in Ioi ξ, 2 * C * Real.exp (a * ξ / 2) * (Real.exp (-(a * t)) * t ^ (b - 1)) :=
        mul_le_mul_of_nonneg_left h3 hA
    _ = _ := by
        rw [integral_const_mul]
        simp only [A]
        rw [show n ! * (2 / a) ^ n * Real.exp (-(a * ξ) / 2) * (2 * C * Real.exp (a * ξ / 2) *
          ∫ t in Ioi ξ, Real.exp (-(a * t)) * t ^ (b - 1)) = n ! * (2 / a) ^ n * (2 * C) *
          (Real.exp (-(a * ξ) / 2) * Real.exp (a * ξ / 2)) *
          ∫ t in Ioi ξ, Real.exp (-(a * t)) * t ^ (b - 1) by ring, ← Real.exp_add]
        ring_nf
        simp

/-! ### The real integrand and the Laplace form of `I_x(a, b)` -/

theorem lgG_ofReal (s : ℝ) : lgG s = (lgJ0 s : ℂ) := by
  rw [lgG, lgJ0, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [← ofReal_mul, ← ofReal_neg, ← ofReal_exp]

theorem lgF_ofReal (b s : ℝ) : lgF b s = ((lgJ0 s ^ (b - 1) : ℝ) : ℂ) := by
  rw [lgF, lgG_ofReal, ofReal_cpow (lgJ0_pos s).le]; push_cast; rfl

/-- `(1 − e^{−s})^{b−1} = s^{b−1} f(s)`, `f(s) = ((1 − e^{−s})/s)^{b−1} = J₀(s)^{b−1}` (`s > 0`). -/
theorem one_sub_exp_rpow_eq {b s : ℝ} (hs : 0 < s) :
    (1 - Real.exp (-s)) ^ (b - 1) = s ^ (b - 1) * lgJ0 s ^ (b - 1) := by
  have he : Real.exp (-s) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  rw [lgJ0_eq hs.ne', ← Real.mul_rpow hs.le (div_nonneg (by linarith) hs.le)]
  congr 1; field_simp

/-- **The Laplace form**: with `ξ = −ln x` (`0 < x ≤ 1`),
`I_x(a, b) = Γ(a + b)/(Γ(a)Γ(b)) ∫_ξ^∞ e^{−as} (1 − e^{−s})^{b−1} ds`. -/
theorem regIncBeta_eq_laplace {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx0 : 0 < x) :
    regIncBeta a b x = Real.Gamma (a + b) / (Real.Gamma a * Real.Gamma b) *
      ∫ s in Ioi (-Real.log x), Real.exp (-(a * s)) * (1 - Real.exp (-s)) ^ (b - 1) := by
  set ξ := -Real.log x with hξ
  have himg : (fun s : ℝ => Real.exp (-s)) '' Ioi ξ = Ioo 0 x := by
    ext t; constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨Real.exp_pos _, ?_⟩
      have : ξ < s := hs
      calc Real.exp (-s) < Real.exp (-ξ) := Real.exp_lt_exp.2 (by linarith)
        _ = x := by rw [hξ, neg_neg, Real.exp_log hx0]
    · rintro ⟨h0, h1⟩
      refine ⟨-Real.log t, ?_, by simp [Real.exp_log h0]⟩
      show -Real.log x < -Real.log t
      exact neg_lt_neg (Real.log_lt_log h0 h1)
  have h := integral_image_eq_integral_abs_deriv_smul (s := Ioi ξ)
    (f := fun s : ℝ => Real.exp (-s)) (f' := fun s => -Real.exp (-s)) measurableSet_Ioi
    (fun s _ => (((hasDerivAt_id s).neg.exp).congr_deriv (by simp)).hasDerivWithinAt)
    (fun s₁ _ s₂ _ h => by simpa using h)
    (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1))
  rw [himg] at h
  have hI : ∫ s in Ioi ξ, |(-Real.exp (-s))| • (Real.exp (-s) ^ (a - 1) *
      (1 - Real.exp (-s)) ^ (b - 1)) =
      ∫ s in Ioi ξ, Real.exp (-(a * s)) * (1 - Real.exp (-s)) ^ (b - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    simp only [smul_eq_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    rw [← Real.exp_mul, ← mul_assoc, ← Real.exp_add]
    ring_nf
  rw [regIncBeta, betaR, incBeta_eq_setIntegral _ _ hx0.le, h, hI]
  have := (Real.Gamma_pos_of_pos (show 0 < a + b by linarith)).ne'
  have := (Real.Gamma_pos_of_pos ha).ne'
  have := (Real.Gamma_pos_of_pos hb).ne'
  field_simp

/-! ### The functions `F_k` (8.18.4, 8.18.5) -/

/-- `F_k = Γ(b)⁻¹ ∫_ξ^∞ e^{−as} s^{b−1} (s − ξ)ᵏ ds`. -/
noncomputable def lgFk (a b ξ : ℝ) (k : ℕ) : ℝ :=
  (Real.Gamma b)⁻¹ * ∫ s in Ioi ξ, Real.exp (-(a * s)) * s ^ (b - 1) * (s - ξ) ^ k

theorem continuousOn_lgFk_integrand {a b ξ : ℝ} (hξ : 0 ≤ ξ) (k : ℕ) :
    ContinuousOn (fun s : ℝ => Real.exp (-(a * s)) * s ^ (b - 1) * (s - ξ) ^ k) (Ioi ξ) :=
  fun s hs => (((by fun_prop : Continuous fun s : ℝ => Real.exp (-(a * s))).continuousAt.mul
    (continuousAt_id.rpow_const (Or.inl (ne_of_gt (lt_of_le_of_lt hξ hs))))).mul
    (by fun_prop)).continuousWithinAt

theorem integrableOn_lgFk {a b ξ : ℝ} (ha : 0 < a) (hb : 0 < b) (hξ : 0 ≤ ξ) (k : ℕ) :
    IntegrableOn (fun s : ℝ => Real.exp (-(a * s)) * s ^ (b - 1) * (s - ξ) ^ k) (Ioi ξ) := by
  refine ((integrableOn_exp_mul_rpow (c := a / 2) (by positivity) hb hξ).const_mul
    (k ! * (2 / a) ^ k * Real.exp (-(a * ξ) / 2))).mono'
    ((continuousOn_lgFk_integrand hξ k).aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_)
  have hs' : ξ < s := hs
  have hp := Real.pow_div_factorial_le_exp (x := a * (s - ξ) / 2) (by
    have : 0 < a * (s - ξ) := mul_pos ha (by linarith); positivity) k
  have hf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have hpow : (s - ξ) ^ k ≤ k ! * (2 / a) ^ k * Real.exp (a * (s - ξ) / 2) := by
    rw [div_le_iff₀ hf, div_pow, mul_pow] at hp
    have h2 : (0 : ℝ) < a ^ k := by positivity
    have h3 : (0 : ℝ) < 2 ^ k := by positivity
    rw [div_le_iff₀ h3] at hp
    rw [div_pow, show (k ! : ℝ) * (2 ^ k / a ^ k) * Real.exp (a * (s - ξ) / 2) =
      k ! * 2 ^ k * Real.exp (a * (s - ξ) / 2) / a ^ k by ring, le_div_iff₀ h2]
    linarith
  have hsb : 0 ≤ s ^ (b - 1) := Real.rpow_nonneg (by linarith) _
  have he : Real.exp (-(a * s)) * Real.exp (a * (s - ξ) / 2) =
      Real.exp (-(a * ξ) / 2) * Real.exp (-((a / 2) * s)) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hsb)
    (pow_nonneg (by linarith) _))]
  calc Real.exp (-(a * s)) * s ^ (b - 1) * (s - ξ) ^ k
      ≤ Real.exp (-(a * s)) * s ^ (b - 1) * (k ! * (2 / a) ^ k * Real.exp (a * (s - ξ) / 2)) :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg (Real.exp_pos _).le hsb)
    _ = _ := by linear_combination (k ! * (2 / a) ^ k * s ^ (b - 1)) * he

/-- `Gₖ = ∫_ξ^∞ e^{−as} s^{b−1}(s − ξ)ᵏ ds`. -/
noncomputable def lgGk (a b ξ : ℝ) (k : ℕ) : ℝ :=
  ∫ s in Ioi ξ, Real.exp (-(a * s)) * s ^ (b - 1) * (s - ξ) ^ k

/-- Integration by parts: `a(G_{k+1} + ξ Gₖ) = b Gₖ + k(Gₖ + ξ G_{k−1})` (`k ≥ 1`) and
`a(G₁ + ξ G₀) = b G₀ + e^{−aξ} ξ^b`. -/
theorem lgGk_parts {a b ξ : ℝ} (ha : 0 < a) (hb : 0 < b) (hξ : 0 ≤ ξ) (k : ℕ) :
    a * lgGk a b ξ (k + 1) + a * ξ * lgGk a b ξ k =
      b * lgGk a b ξ k + k * lgGk a b ξ k + k * ξ * lgGk a b ξ (k - 1) +
        (if k = 0 then Real.exp (-(a * ξ)) * ξ ^ b else 0) := by
  set f : ℕ → ℝ → ℝ := fun j s => Real.exp (-(a * s)) * s ^ (b - 1) * (s - ξ) ^ j with hf
  set Φ : ℝ → ℝ := fun s => Real.exp (-(a * s)) * s ^ b * (s - ξ) ^ k with hΦ
  have hI : ∀ j, IntegrableOn (f j) (Ioi ξ) := integrableOn_lgFk (a := a) ha hb hξ
  set φ' : ℝ → ℝ := fun s => b * f k s + k * f k s + k * ξ * f (k - 1) s - a * f (k + 1) s -
    a * ξ * f k s with hφ'
  have hsb : ∀ s : ℝ, 0 < s → s ^ b = s ^ (b - 1) * s := fun s hs => by
    rw [← Real.rpow_add_one hs.ne']; ring_nf
  have hd : ∀ s ∈ Ioi ξ, HasDerivAt Φ (φ' s) s := by
    intro s hs
    have hs' : ξ < s := hs
    have hs0 : 0 < s := by linarith
    have h1 := ((hasDerivAt_id s).const_mul a).neg.exp
    have h2 := (hasDerivAt_id s).rpow_const (p := b) (Or.inl hs0.ne')
    have h3 := ((hasDerivAt_id s).sub_const ξ).pow k
    refine ((h1.mul h2).mul h3).congr_deriv ?_
    simp only [id, φ', f, Pi.neg_apply, Pi.pow_apply, Pi.mul_apply]
    rw [hsb s hs0]
    rcases k with _ | k
    · simp; ring
    · simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right, pow_succ]
      ring
  have hi1 : IntegrableOn (fun s => b * f k s + k * f k s) (Ioi ξ) :=
    ((hI k).const_mul b).add ((hI k).const_mul (k : ℝ))
  have hi2 : IntegrableOn (fun s => b * f k s + k * f k s + k * ξ * f (k - 1) s) (Ioi ξ) :=
    hi1.add ((hI (k - 1)).const_mul (k * ξ))
  have hi3 : IntegrableOn (fun s => b * f k s + k * f k s + k * ξ * f (k - 1) s -
      a * f (k + 1) s) (Ioi ξ) := hi2.sub ((hI (k + 1)).const_mul a)
  have hint : IntegrableOn φ' (Ioi ξ) := hi3.sub ((hI k).const_mul (a * ξ))
  have hφ : ∫ s in Ioi ξ, φ' s = b * lgGk a b ξ k + k * lgGk a b ξ k + k * ξ * lgGk a b ξ (k - 1) -
      a * lgGk a b ξ (k + 1) - a * ξ * lgGk a b ξ k := by
    simp only [φ']
    rw [integral_sub hi3 ((hI k).const_mul (a * ξ)), integral_sub hi2 ((hI (k + 1)).const_mul a),
      integral_add hi1 ((hI (k - 1)).const_mul (k * ξ)),
      integral_add ((hI k).const_mul b) ((hI k).const_mul (k : ℝ)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul]
    rfl
  have hcont : ContinuousWithinAt Φ (Ici ξ) ξ :=
    (((by fun_prop : Continuous fun s : ℝ => Real.exp (-(a * s))).continuousAt.mul
      (Real.continuousAt_rpow_const _ _ (Or.inr hb.le))).mul (by fun_prop)).continuousWithinAt
  have hlim : Tendsto Φ atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (b + k) a ha
    refine squeeze_zero_norm' ?_ h
    filter_upwards [eventually_gt_atTop (ξ + 1)] with s hs
    have hs0 : 0 < s := by linarith
    simp only [Φ]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (Real.rpow_nonneg hs0.le _)) (pow_nonneg (by linarith) _)), Real.rpow_add hs0,
      Real.rpow_natCast, show -a * s = -(a * s) by ring]
    have hle : (s - ξ) ^ k ≤ s ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
    calc Real.exp (-(a * s)) * s ^ b * (s - ξ) ^ k ≤ Real.exp (-(a * s)) * s ^ b * s ^ k :=
          mul_le_mul_of_nonneg_left hle (mul_nonneg (Real.exp_pos _).le
            (Real.rpow_nonneg hs0.le _))
      _ = s ^ b * s ^ k * Real.exp (-(a * s)) := by ring
  have hmain := integral_Ioi_of_hasDerivAt_of_tendsto hcont hd hint hlim
  rw [hφ] at hmain
  simp only [Φ, sub_self] at hmain
  rcases k with _ | k
  · simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, add_zero, ↓reduceIte] at hmain ⊢
    linarith
  · simp only [zero_pow (Nat.succ_ne_zero k), mul_zero, Nat.succ_ne_zero, ↓reduceIte,
      add_zero] at hmain ⊢
    linarith

theorem lgFk_eq (a b ξ : ℝ) (k : ℕ) : lgFk a b ξ k = (Real.Gamma b)⁻¹ * lgGk a b ξ k := rfl

/-- **DLMF 8.18.4**: `a F_{k+1} = (k + b − aξ) F_k + k ξ F_{k−1}` (`k ≥ 1`). -/
theorem dlmf_8_18_4 {a b ξ : ℝ} (ha : 0 < a) (hb : 0 < b) (hξ : 0 ≤ ξ) {k : ℕ} (hk : 1 ≤ k) :
    a * lgFk a b ξ (k + 1) = (k + b - a * ξ) * lgFk a b ξ k + k * ξ * lgFk a b ξ (k - 1) := by
  have h := lgGk_parts ha hb hξ k
  simp only [show k ≠ 0 by omega, ↓reduceIte, add_zero] at h
  simp only [lgFk_eq]
  linear_combination (Real.Gamma b)⁻¹ * h

/-- **DLMF 8.18.5** (second formula): `F₁ = ((b − aξ)/a) F₀ + ξ^b e^{−aξ}/(a Γ(b))`. -/
theorem dlmf_8_18_5_F1 {a b ξ : ℝ} (ha : 0 < a) (hb : 0 < b) (hξ : 0 ≤ ξ) :
    lgFk a b ξ 1 = (b - a * ξ) / a * lgFk a b ξ 0 +
      ξ ^ b * Real.exp (-(a * ξ)) / (a * Real.Gamma b) := by
  have h := lgGk_parts ha hb hξ 0
  simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, ↓reduceIte] at h
  simp only [lgFk_eq]
  have := (Real.Gamma_pos_of_pos hb).ne'
  field_simp
  linear_combination h

/-- **DLMF 8.18.5** (first formula): `F₀ = a^{−b} Q(b, aξ)`, `Q(b, z) = Γ(b, z)/Γ(b)`. -/
theorem dlmf_8_18_5_F0 {a b ξ : ℝ} (ha : 0 < a) (hξ : 0 ≤ ξ) :
    lgFk a b ξ 0 = a ^ (-b) * (incGammaUpperR b (a * ξ) / Real.Gamma b) := by
  have himg : (fun u : ℝ => (a * ξ + u) / a) '' Ioi 0 = Ioi ξ := by
    ext s; constructor
    · rintro ⟨u, hu, rfl⟩
      show ξ < (a * ξ + u) / a
      rw [lt_div_iff₀ ha]; have : (0 : ℝ) < u := hu; linarith
    · intro hs
      refine ⟨a * s - a * ξ, ?_, by field_simp; ring⟩
      show 0 < a * s - a * ξ
      have : ξ < s := hs; nlinarith
  have h := integral_image_eq_integral_abs_deriv_smul (s := Ioi 0)
    (f := fun u : ℝ => (a * ξ + u) / a) (f' := fun _ => 1 / a) measurableSet_Ioi
    (fun u _ => ((((hasDerivAt_id u).const_add (a * ξ)).div_const a).congr_deriv
      (by simp)).hasDerivWithinAt)
    (fun u₁ _ u₂ _ h => by simp only at h; field_simp at h; linarith)
    (fun s : ℝ => Real.exp (-(a * s)) * s ^ (b - 1))
  rw [himg] at h
  have e : ∫ u in Ioi (0 : ℝ), |1 / a| • (fun s : ℝ => Real.exp (-(a * s)) * s ^ (b - 1))
      ((a * ξ + u) / a) = a ^ (-b) * ∫ u in Ioi (0 : ℝ), (a * ξ + u) ^ (b - 1) *
        Real.exp (-(a * ξ + u)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu' : (0 : ℝ) < u := hu
    have hpos : 0 < a * ξ + u := by positivity
    simp only [smul_eq_mul, abs_of_pos (one_div_pos.2 ha)]
    rw [Real.div_rpow hpos.le ha.le, show a * ((a * ξ + u) / a) = a * ξ + u by field_simp,
      Real.rpow_neg ha.le, Real.rpow_sub ha, Real.rpow_one]
    have := Real.rpow_pos_of_pos ha b
    have := Real.rpow_pos_of_pos hpos (b - 1)
    field_simp
  rw [lgFk_eq, lgGk]
  simp only [pow_zero, mul_one]
  rw [h, e, incGammaUpperR]
  ring

/-! ### The coefficients `d_k` (8.18.6, 8.18.7) and the expansion 8.18.3 -/

/-- **DLMF 8.18.6**: `d_k`, the Taylor coefficients at `t = ξ` of `((1 − e^{−t})/t)^{b−1}`. -/
noncomputable def lgDk (b ξ : ℝ) (k : ℕ) : ℝ := (iteratedDeriv k (lgF b) ξ).re / k !

theorem re_taylorPoly (b ξ s : ℝ) (n : ℕ) :
    (taylorPoly (lgF b) ξ n s).re = ∑ k ∈ Finset.range n, lgDk b ξ k * (s - ξ) ^ k := by
  rw [taylorPoly, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show ((s : ℂ) - ξ) ^ k = (((s - ξ) ^ k : ℝ) : ℂ) by push_cast; ring, mul_comm,
    re_ofReal_mul, lgDk]
  have : (k ! : ℂ) = ((k ! : ℝ) : ℂ) := by push_cast; rfl
  rw [this, div_ofReal_re]
  ring

/-- **DLMF 8.18.3**: as `a → ∞` with `b > 0` fixed, uniformly for `x ∈ (0, 1]` (`ξ = −ln x`),
`I_x(a, b) = Γ(a + b)/Γ(a) (∑_{k<n} d_k F_k + O(a^{−n}) F₀)` for `n ≥ 1`: the remainder is at most
`K a^{−n} F₀` for all `a > 0` and `x ∈ (0, 1]`, with `K` depending on `b`, `n` only. -/
theorem dlmf_8_18_3 {b : ℝ} (hb : 0 < b) (n : ℕ) :
    ∃ K : ℝ, ∀ a : ℝ, 0 < a → ∀ x : ℝ, x ∈ Ioc (0 : ℝ) 1 →
      |regIncBeta a b x - Real.Gamma (a + b) / Real.Gamma a *
          ∑ k ∈ Finset.range (n + 1), lgDk b (-Real.log x) k * lgFk a b (-Real.log x) k| ≤
        K * a ^ (-((n : ℝ) + 1)) * (Real.Gamma (a + b) / Real.Gamma a * lgFk a b (-Real.log x) 0) := by
  obtain ⟨K1, hK1⟩ := exists_bound_iteratedDeriv_lgF hb n
  set C : ℝ := ((n + 1)! : ℝ) * 2 ^ (n + 1) * (2 * max 1 (2 ^ (b - 1)))
  refine ⟨K1 * C, fun a ha x hx => ?_⟩
  set ξ := -Real.log x with hξdef
  have hξ : 0 ≤ ξ := by
    rw [hξdef, neg_nonneg]; exact Real.log_nonpos hx.1.le hx.2
  have hK1' : 0 ≤ K1 := (norm_nonneg _).trans (hK1 0 le_rfl)
  have hGb := Real.Gamma_pos_of_pos hb
  have hGa := Real.Gamma_pos_of_pos ha
  have hGab := Real.Gamma_pos_of_pos (show 0 < a + b by linarith)
  -- the remainder function
  set r : ℝ → ℝ := fun s => lgJ0 s ^ (b - 1) - ∑ k ∈ Finset.range (n + 1), lgDk b ξ k * (s - ξ) ^ k
    with hr
  have hrb : ∀ s, ξ ≤ s → |r s| ≤ K1 * (s - ξ) ^ (n + 1) := by
    intro s hs
    have h := taylor_remainder_strip_le (n + 1) (lgF b) (differentiableOn_lgF b) K1 hK1 ξ s hξ hs
    calc |r s| = |(lgF b s - taylorPoly (lgF b) ξ (n + 1) s).re| := by
          rw [sub_re, lgF_ofReal, ofReal_re, re_taylorPoly]
      _ ≤ ‖lgF b s - taylorPoly (lgF b) ξ (n + 1) s‖ := abs_re_le_norm _
      _ ≤ K1 * (s - ξ) ^ (n + 1) := h
  have hI : ∀ j, IntegrableOn (fun s : ℝ => Real.exp (-(a * s)) * s ^ (b - 1) * (s - ξ) ^ j)
      (Ioi ξ) := integrableOn_lgFk (a := a) ha hb hξ
  have hcontJ : Continuous fun s : ℝ => lgJ0 s ^ (b - 1) := by
    have : (fun s : ℝ => lgJ0 s ^ (b - 1)) = fun s : ℝ => (lgF b s).re := by
      funext s; rw [lgF_ofReal, ofReal_re]
    rw [this]
    exact Complex.continuous_re.comp ((differentiableOn_lgF b).continuousOn.comp_continuous
      continuous_ofReal fun s => mem_lgStrip_ofReal s)
  -- the remainder integrand is integrable
  have hIr : IntegrableOn (fun s : ℝ => Real.exp (-(a * s)) * s ^ (b - 1) * r s) (Ioi ξ) := by
    refine ((hI (n + 1)).const_mul K1).mono' ?_
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_)
    · refine ContinuousOn.aestronglyMeasurable (fun s hs => ?_) measurableSet_Ioi
      have hs0 : 0 < s := lt_of_le_of_lt hξ hs
      exact (((by fun_prop : Continuous fun s : ℝ => Real.exp (-(a * s))).continuousAt.mul
        (continuousAt_id.rpow_const (Or.inl hs0.ne'))).mul
        ((hcontJ.continuousAt).sub (by fun_prop))).continuousWithinAt
    · have hs' : ξ < s := hs
      have hs0 : 0 < s := lt_of_le_of_lt hξ hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
        (Real.rpow_nonneg hs0.le _))]
      calc Real.exp (-(a * s)) * s ^ (b - 1) * |r s|
          ≤ Real.exp (-(a * s)) * s ^ (b - 1) * (K1 * (s - ξ) ^ (n + 1)) :=
            mul_le_mul_of_nonneg_left (hrb s hs'.le) (mul_nonneg (Real.exp_pos _).le
              (Real.rpow_nonneg hs0.le _))
        _ = K1 * (Real.exp (-(a * s)) * s ^ (b - 1) * (s - ξ) ^ (n + 1)) := by ring
  -- the Laplace form, split into the Taylor polynomial and the remainder
  have hsplit : regIncBeta a b x = Real.Gamma (a + b) / Real.Gamma a *
      (∑ k ∈ Finset.range (n + 1), lgDk b ξ k * lgFk a b ξ k +
        (Real.Gamma b)⁻¹ * ∫ s in Ioi ξ, Real.exp (-(a * s)) * s ^ (b - 1) * r s) := by
    rw [regIncBeta_eq_laplace ha hb hx.1]
    have hpt : ∀ s ∈ Ioi ξ, Real.exp (-(a * s)) * (1 - Real.exp (-s)) ^ (b - 1) =
        ∑ k ∈ Finset.range (n + 1), lgDk b ξ k * (Real.exp (-(a * s)) * s ^ (b - 1) * (s - ξ) ^ k) +
          Real.exp (-(a * s)) * s ^ (b - 1) * r s := by
      intro s hs
      have hs0 : 0 < s := lt_of_le_of_lt hξ hs
      rw [one_sub_exp_rpow_eq hs0, hr]
      rw [show (∑ k ∈ Finset.range (n + 1), lgDk b ξ k * (Real.exp (-(a * s)) * s ^ (b - 1) *
        (s - ξ) ^ k)) = Real.exp (-(a * s)) * s ^ (b - 1) *
        ∑ k ∈ Finset.range (n + 1), lgDk b ξ k * (s - ξ) ^ k by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_add (integrable_finsetSum _
      fun k _ => (hI k).const_mul _) hIr, integral_finsetSum _ fun k _ => (hI k).const_mul _]
    simp only [integral_const_mul, lgFk]
    have := hGa.ne'; have := hGb.ne'
    have e1 : ∑ k ∈ Finset.range (n + 1), lgDk b ξ k * ((Real.Gamma b)⁻¹ *
        ∫ s in Ioi ξ, Real.exp (-(a * s)) * s ^ (b - 1) * (s - ξ) ^ k) = (Real.Gamma b)⁻¹ *
        ∑ k ∈ Finset.range (n + 1), lgDk b ξ k *
          ∫ s in Ioi ξ, Real.exp (-(a * s)) * s ^ (b - 1) * (s - ξ) ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [e1]
    field_simp
  -- the bound
  have hcmp := integral_shift_pow_le ha hb hξ (n + 1)
  have hrint : |∫ s in Ioi ξ, Real.exp (-(a * s)) * s ^ (b - 1) * r s| ≤
      K1 * ∫ s in Ioi ξ, Real.exp (-(a * s)) * s ^ (b - 1) * (s - ξ) ^ (n + 1) := by
    rw [← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (setIntegral_mono_on hIr.abs
      ((hI (n + 1)).const_mul K1) measurableSet_Ioi fun s hs => ?_)
    have hs' : ξ < s := hs
    have hs0 : 0 < s := lt_of_le_of_lt hξ hs
    rw [abs_mul, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hs0.le _))]
    calc Real.exp (-(a * s)) * s ^ (b - 1) * |r s|
        ≤ Real.exp (-(a * s)) * s ^ (b - 1) * (K1 * (s - ξ) ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left (hrb s hs'.le) (mul_nonneg (Real.exp_pos _).le
            (Real.rpow_nonneg hs0.le _))
      _ = K1 * (Real.exp (-(a * s)) * s ^ (b - 1) * (s - ξ) ^ (n + 1)) := by ring
  rw [hsplit, mul_add, add_sub_cancel_left, abs_mul, abs_of_pos (div_pos hGab hGa),
    abs_mul, abs_of_pos (inv_pos.2 hGb)]
  have hpow : (2 / a) ^ (n + 1) = 2 ^ (n + 1) * a ^ (-((n : ℝ) + 1)) := by
    rw [div_pow, Real.rpow_neg ha.le, show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]; ring
  rw [hpow] at hcmp
  have hF0 : lgFk a b ξ 0 = (Real.Gamma b)⁻¹ * ∫ s in Ioi ξ, Real.exp (-(a * s)) * s ^ (b - 1) := by
    rw [lgFk]; simp
  rw [hF0]
  calc Real.Gamma (a + b) / Real.Gamma a * ((Real.Gamma b)⁻¹ *
        |∫ s in Ioi ξ, Real.exp (-(a * s)) * s ^ (b - 1) * r s|)
      ≤ Real.Gamma (a + b) / Real.Gamma a * ((Real.Gamma b)⁻¹ *
        (K1 * ((n + 1)! * (2 ^ (n + 1) * a ^ (-((n : ℝ) + 1))) * (2 * max 1 (2 ^ (b - 1))) *
          ∫ s in Ioi ξ, Real.exp (-(a * s)) * s ^ (b - 1)))) := by
        gcongr
        exact hrint.trans (mul_le_mul_of_nonneg_left hcmp hK1')
    _ = _ := by simp only [C]; ring

/-- **DLMF 8.18.6**: the `d_k` are the coefficients of the expansion
`((1 − e^{−t})/t)^{b−1} = ∑ d_k (t − ξ)ᵏ`; here proved for real `t` with `|t − ξ| < 1/2`
(the series converges further, up to the nearest zero `t = ±2πi` of `(1 − e^{−t})/t`). -/
theorem dlmf_8_18_6 (b ξ : ℝ) {t : ℝ} (ht : |t - ξ| < 1 / 2) (ht0 : t ≠ 0) :
    HasSum (fun k : ℕ => lgDk b ξ k * (t - ξ) ^ k) (((1 - Real.exp (-t)) / t) ^ (b - 1)) := by
  have hball : DifferentiableOn ℂ (lgF b) (Metric.ball (ξ : ℂ) (1 / 2)) := by
    refine (differentiableOn_lgF b).mono fun z hz => ?_
    rw [Metric.mem_ball, dist_eq_norm] at hz
    show |z.im| < 1 / 2
    have := abs_im_le_norm (z - ξ)
    simp only [sub_im, ofReal_im, sub_zero] at this
    linarith
  have hz : (t : ℂ) ∈ Metric.ball (ξ : ℂ) (1 / 2) := by
    rw [Metric.mem_ball, dist_eq_norm, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact ht
  have h := Complex.reCLM.hasSum (Complex.hasSum_taylorSeries_on_ball hball hz)
  rw [Complex.reCLM_apply, lgF_ofReal, ofReal_re, lgJ0_eq ht0] at h
  convert h using 1
  funext k
  rw [Complex.reCLM_apply, smul_eq_mul, smul_eq_mul, show ((t : ℂ) - ξ) ^ k = (((t - ξ) ^ k : ℝ) : ℂ)
    by push_cast; ring, lgDk]
  have : ((k ! : ℂ))⁻¹ = (((k ! : ℝ))⁻¹ : ℝ) := by push_cast; rfl
  rw [this, re_ofReal_mul, re_ofReal_mul]
  ring

theorem lgGd_ofReal (s : ℝ) : lgGd s = ((-lgJ1 s : ℝ) : ℂ) := by
  rw [lgGd, lgJ1, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun u _ => ?_
  push_cast
  ring

/-- **DLMF 8.18.7**: `d₀ = ((1 − x)/ξ)^{b−1}`, `d₁ = ((xξ + x − 1)/((1 − x)ξ)) (b − 1) d₀`
(`0 < x < 1`, `ξ = −ln x`). -/
theorem dlmf_8_18_7 (b : ℝ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    lgDk b (-Real.log x) 0 = ((1 - x) / (-Real.log x)) ^ (b - 1) ∧
      lgDk b (-Real.log x) 1 = (x * (-Real.log x) + x - 1) / ((1 - x) * (-Real.log x)) * (b - 1) *
        lgDk b (-Real.log x) 0 := by
  set ξ := -Real.log x with hξ
  have hξ0 : 0 < ξ := by rw [hξ, neg_pos]; exact Real.log_neg hx.1 hx.2
  have hex : Real.exp (-ξ) = x := by rw [hξ, neg_neg, Real.exp_log hx.1]
  have hJ0 : lgJ0 ξ = (1 - x) / ξ := by rw [lgJ0_eq hξ0.ne', hex]
  have hJ1 : lgJ1 ξ = (1 - x * (1 + ξ)) / ξ ^ 2 := by rw [lgJ1_eq hξ0.ne', hex]
  have hd0 : lgDk b ξ 0 = ((1 - x) / ξ) ^ (b - 1) := by
    simp [lgDk, lgF_ofReal, hJ0]
  refine ⟨hd0, ?_⟩
  have hJ0p : 0 < lgJ0 ξ := lgJ0_pos ξ
  have hderiv : deriv (lgF b) ξ = ((((b - 1) * (lgJ0 ξ ^ (b - 1 - 1) * -lgJ1 ξ)) : ℝ) : ℂ) := by
    rw [(hasDerivAt_lgF b (mem_lgStrip_ofReal ξ)).deriv, lgG_ofReal, lgGd_ofReal,
      show (b : ℂ) - 1 - 1 = ((b - 1 - 1 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow hJ0p.le]
    push_cast; ring
  rw [hd0, lgDk, iteratedDeriv_one, hderiv, ofReal_re, Nat.factorial_one, Nat.cast_one, div_one,
    ← hJ0, hJ1]
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hsplit : lgJ0 ξ ^ (b - 1) = lgJ0 ξ ^ (b - 1 - 1) * lgJ0 ξ := by
    rw [← Real.rpow_add_one hJ0p.ne']; ring_nf
  rw [hsplit, hJ0]
  field_simp
  ring

end Azurite.DLMF
