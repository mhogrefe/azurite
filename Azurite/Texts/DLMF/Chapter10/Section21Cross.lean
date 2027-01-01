/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section9Nicholson
public import Azurite.Texts.DLMF.Chapter10.Section26
public import Azurite.Texts.DLMF.Chapter10.Section18Identities
public import Azurite.Texts.DLMF.Chapter10.Section20H

@[expose] public section

/-!
# Cross-products `J_μY_ν − Y_μJ_ν` as `K`-Bessel integrals

For real `μ`, `ν` with `|μ − ν| < 1` and `x > 0`, the two-order form of Nicholson's integral
(`besselK_mul_boundary`) gives
`J_μ(x)Y_ν(x) − Y_μ(x)J_ν(x) = (4/π²) sin((μ−ν)π) ∫₀^∞ K_{μ−ν}(2x sinh t)e^{−(μ+ν)t} dt`
(`besselCross_eq`), and, by Bessel's equation (differentiating twice under the integral sign, with
`y²K″ + yK′ = (y² + δ²)K`),
`x²(J′_μ(x)Y′_ν(x) − Y′_μ(x)J′_ν(x)) = (4/π²) sin((μ−ν)π) ∫₀^∞ (x² cosh 2t − μν)K_{μ−ν}(2x sinh t)e^{−(μ+ν)t} dt`
(`besselCrossD_eq`). The integrals are jointly continuous in `(μ, x)` at `μ = ν`
(`tendsto_crossInt`), so after division by `μ − ν` these give the derivatives with respect to `ν` used in
10.21.17–10.21.18.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### Real `K_δ` -/

theorem besselKr_neg (δ : ℝ) {y : ℝ} (hy : 0 < y) : besselKr (-δ) y = besselKr δ y := by
  rw [(besselKr_integral _ hy).2, (besselKr_integral _ hy).2]
  simp only [neg_mul, Real.cosh_neg]

theorem besselKr_abs (δ : ℝ) {y : ℝ} (hy : 0 < y) : besselKr |δ| y = besselKr δ y := by
  rcases abs_choice δ with h | h <;> rw [h]
  exact besselKr_neg δ hy

theorem besselKr_le_of_abs_le {δ ε : ℝ} (h : |δ| ≤ ε) {y : ℝ} (hy : 0 < y) :
    besselKr δ y ≤ besselKr ε y := by
  rw [← besselKr_abs δ hy]
  rcases h.lt_or_eq with h | h
  · exact (besselKr_lt_order (abs_nonneg δ) h hy).le
  · rw [h]

/-- `(δ, y) ↦ K_δ(y)` is continuous on `ℝ × (0, ∞)`. -/
theorem continuousAt_besselKr₂ (δ₀ : ℝ) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ContinuousAt (fun p : ℝ × ℝ => besselKr p.1 p.2) (δ₀, y₀) := by
  have hy2 : 0 < y₀ / 2 := by linarith
  have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (δ₀, y₀), y₀ / 2 < p.2 :=
    continuous_snd.continuousAt.eventually (eventually_gt_nhds (by linarith))
  have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (δ₀, y₀), |p.1| < |δ₀| + 1 :=
    (continuous_fst.abs.continuousAt (x := (δ₀, y₀))).eventually (eventually_lt_nhds (by simp))
  have hT : Tendsto (fun p : ℝ × ℝ => ∫ t : ℝ, Real.exp (-(p.2 * Real.cosh t)) * Real.cosh (p.1 * t))
      (𝓝 (δ₀, y₀)) (𝓝 (∫ t : ℝ, Real.exp (-(y₀ * Real.cosh t)) * Real.cosh (δ₀ * t))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun p => ?_) ?_
      (besselKr_integral (|δ₀| + 1) hy2).1 (Eventually.of_forall fun t => ?_)
    · have := Real.continuous_cosh
      exact (by fun_prop : Continuous fun t : ℝ =>
        Real.exp (-(p.2 * Real.cosh t)) * Real.cosh (p.1 * t)).aestronglyMeasurable
    · filter_upwards [h1, h2] with p hp1 hp2
      refine Eventually.of_forall fun t => ?_
      have hc := Real.cosh_pos t
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.cosh_pos _).le)]
      refine mul_le_mul (Real.exp_le_exp.2 ?_) ?_ (Real.cosh_pos _).le (Real.exp_pos _).le
      · nlinarith
      · rw [Real.cosh_le_cosh, abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (hp2.le.trans (le_abs_self _)) (abs_nonneg _)
    · have := Real.continuous_cosh
      exact (by fun_prop : Continuous fun p : ℝ × ℝ =>
        Real.exp (-(p.2 * Real.cosh t)) * Real.cosh (p.1 * t)).tendsto (δ₀, y₀)
  have h3 := hT.const_mul (1 / 2)
  rw [← (besselKr_integral δ₀ hy₀).2] at h3
  refine Tendsto.congr' ?_ h3
  filter_upwards [h1] with p hp
  exact ((besselKr_integral p.1 (hy2.trans hp)).2).symm

theorem continuousOn_besselKr (δ : ℝ) : ContinuousOn (besselKr δ) (Ioi 0) := fun _ hy =>
  (hasDerivAt_besselKr δ hy).continuousAt.continuousWithinAt

/-- `K_δ′` as a function. -/
noncomputable def besselKrD (δ y : ℝ) : ℝ := -(1 / 2 * (besselKr (δ - 1) y + besselKr (δ + 1) y))

theorem hasDerivAt_besselKr' (δ : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (besselKr δ) (besselKrD δ y) y := hasDerivAt_besselKr δ hy

theorem besselKrD_neg (δ : ℝ) {y : ℝ} (hy : 0 < y) : besselKrD δ y < 0 := by
  have h1 := besselKr_pos (δ - 1) hy
  have h2 := besselKr_pos (δ + 1) hy
  rw [besselKrD]; linarith

theorem continuousOn_besselKrD (δ : ℝ) : ContinuousOn (besselKrD δ) (Ioi 0) :=
  (((continuousOn_besselKr _).add (continuousOn_besselKr _)).const_mul _).neg

/-- `(yK_δ′(y))′ = (y² + δ²)K_δ(y)/y`. -/
theorem hasDerivAt_mul_besselKrD (δ : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y => y * besselKrD δ y) ((y ^ 2 + δ ^ 2) * besselKr δ y / y) y := by
  have hs : (y : ℂ) ∈ slitPlane := Complex.ofReal_mem_slitPlane.2 hy
  have hre : ∀ {u : ℝ}, 0 < u → deriv (besselK δ) u = ((besselKrD δ u : ℝ) : ℂ) := fun {u} hu => by
    have h := hasDerivAt_besselK (δ : ℂ) (z := (u : ℂ)) (by simpa using hu)
    rw [show (δ : ℂ) + 1 = ((δ + 1 : ℝ) : ℂ) by push_cast; rfl,
      show (δ : ℂ) - 1 = ((δ - 1 : ℝ) : ℂ) by push_cast; rfl, ← besselKr_eq _ hu, ← besselKr_eq _ hu] at h
    rw [h.deriv, besselKrD]; push_cast; ring
  have h2 : HasDerivAt (fun u : ℝ => (deriv (besselK δ) (u : ℂ)).re)
      (deriv (deriv (besselK δ)) (y : ℂ)).re y :=
    hasDerivAt_re_comp ((besselK_analytic δ).deriv y hs).differentiableAt.hasDerivAt
  have h3 : HasDerivAt (besselKrD δ) (deriv (deriv (besselK δ)) (y : ℂ)).re y := by
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hy] with u hu
    rw [hre hu, ofReal_re]
  have hode := congrArg Complex.re (dlmf_10_25_1 (δ : ℂ) hs).2
  rw [hre hy, ← besselKr_eq δ hy, ← ofReal_pow, ← ofReal_pow, ← ofReal_add, sub_re, add_re, re_ofReal_mul,
    ← ofReal_mul, ← ofReal_mul, ofReal_re, ofReal_re, zero_re] at hode
  refine ((hasDerivAt_id' y).mul h3).congr_deriv ?_
  field_simp
  linear_combination hode

/-- `y|K_δ′(y)| ≤ 2K_δ(y/2)` (`K_δ` is decreasing and convex). -/
theorem mul_abs_besselKrD_le (δ : ℝ) {y : ℝ} (hy : 0 < y) :
    y * |besselKrD δ y| ≤ 2 * besselKr δ (y / 2) := by
  have hy2 : 0 < y / 2 := by linarith
  obtain ⟨c, ⟨hc1, hc2⟩, hc⟩ := exists_hasDerivAt_eq_slope (besselKr δ) (besselKrD δ)
    (show y / 2 < y by linarith)
    ((continuousOn_besselKr δ).mono fun u hu => mem_Ioi.2 (hy2.trans_le hu.1))
    fun u hu => hasDerivAt_besselKr' δ (hy2.trans hu.1)
  have hc0 : 0 < c := hy2.trans hc1
  have hm : besselKrD δ c ≤ besselKrD δ y := by
    have h1 := (besselKr_strictAntiOn (δ - 1)) (mem_Ioi.2 hc0) (mem_Ioi.2 hy) hc2
    have h2 := (besselKr_strictAntiOn (δ + 1)) (mem_Ioi.2 hc0) (mem_Ioi.2 hy) hc2
    rw [besselKrD, besselKrD]; linarith
  have hp := besselKr_pos δ hy
  rw [abs_of_neg (besselKrD_neg δ hy)]
  rw [hc, show y - y / 2 = y / 2 by ring, div_le_iff₀ hy2] at hm
  linarith

/-! ### The integrals `∫₀^∞ e^{−κt}K_δ(2x sinh t) dt` -/

theorem two_mul_sinh_pos {x t : ℝ} (hx : 0 < x) (ht : t ∈ Ioi (0 : ℝ)) : 0 < 2 * x * Real.sinh t := by
  have := Real.sinh_pos_iff.2 ht; positivity

theorem integrableOn_exp_besselKr {δ : ℝ} (hδ : |δ| < 1) {x : ℝ} (hx : 0 < x) (κ : ℝ) :
    IntegrableOn (fun t => Real.exp (κ * t) * besselKr δ (2 * x * Real.sinh t)) (Ioi 0) := by
  refine ((integrable_nich (ν := (δ : ℂ)) (by simpa using hδ) hx κ).integrableOn (s := Ioi 0)).congr_fun
    (fun t ht => ?_) measurableSet_Ioi
  have hs := Real.sinh_pos_iff.2 (mem_Ioi.1 ht)
  have hy := two_mul_sinh_pos hx ht
  simp only [abs_of_pos (mem_Ioi.1 ht), abs_of_pos hs]
  rw [← besselKr_eq δ hy, norm_real, Real.norm_of_nonneg (besselKr_pos δ hy).le]

theorem continuousOn_comp_sinh {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    ContinuousOn (fun t => f (2 * x * Real.sinh t)) (Ioi 0) :=
  hf.comp (by have := Real.continuous_sinh; fun_prop) fun _ ht => two_mul_sinh_pos hx ht

/-- `∫₀^∞ e^{−κt}K_δ(2x sinh t) dt`. -/
noncomputable def crossA (δ κ x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-(κ * t)) * besselKr δ (2 * x * Real.sinh t)

/-- `∫₀^∞ e^{−κt}yK_δ′(y) dt`, `y = 2x sinh t`; this is `x ∂_x` of `crossA`. -/
noncomputable def crossB (δ κ x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-(κ * t)) *
    (2 * x * Real.sinh t * besselKrD δ (2 * x * Real.sinh t))

/-- `∫₀^∞ e^{−κt}(y² + δ²)K_δ(y) dt`, `y = 2x sinh t`. -/
noncomputable def crossC (δ κ x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-(κ * t)) *
    (((2 * x * Real.sinh t) ^ 2 + δ ^ 2) * besselKr δ (2 * x * Real.sinh t))

theorem hasDerivAt_two_mul_sinh (x t : ℝ) :
    HasDerivAt (fun x => 2 * x * Real.sinh t) (2 * Real.sinh t) x := by
  simpa using ((hasDerivAt_id x).const_mul 2).mul_const (Real.sinh t)

theorem integrableOn_crossB {δ : ℝ} (hδ : |δ| < 1) (κ : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => Real.exp (-(κ * t)) *
      (2 * x * Real.sinh t * besselKrD δ (2 * x * Real.sinh t))) (Ioi 0) := by
  refine ((integrableOn_exp_besselKr hδ (x := x / 2) (by linarith) (-κ)).const_mul 2).mono'
    (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi) ?_
  · exact ContinuousOn.mul (by fun_prop) (continuousOn_comp_sinh (f := fun y => y * besselKrD δ y)
      (continuousOn_id.mul (continuousOn_besselKrD δ)) hx)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hy := two_mul_sinh_pos hx ht
    have h := mul_abs_besselKrD_le δ hy
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_mul, Real.norm_of_nonneg hy.le,
      Real.norm_eq_abs, neg_mul, show 2 * (x / 2) * Real.sinh t = 2 * x * Real.sinh t / 2 by ring]
    nlinarith [Real.exp_pos (-(κ * t))]

theorem sinh_sq_le_exp {t : ℝ} (ht : 0 ≤ t) : Real.sinh t ^ 2 ≤ Real.exp (2 * t) := by
  have h1 : Real.sinh t ≤ Real.exp t := by
    rw [Real.sinh_eq]; linarith [Real.exp_pos t, Real.exp_pos (-t)]
  calc Real.sinh t ^ 2 ≤ Real.exp t ^ 2 := pow_le_pow_left₀ (Real.sinh_nonneg_iff.2 ht) h1 2
    _ = _ := by rw [← Real.exp_natCast_mul]; norm_num

theorem hasDerivAt_crossA {δ : ℝ} (hδ : |δ| < 1) (κ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (crossA δ κ) (crossB δ κ x / x) x := by
  have hx2 : 0 < x / 2 := by linarith
  have hx4 : 0 < x / 4 := by linarith
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun x t => Real.exp (-(κ * t)) * besselKr δ (2 * x * Real.sinh t))
    (F' := fun x t => Real.exp (-(κ * t)) * (besselKrD δ (2 * x * Real.sinh t) * (2 * Real.sinh t)))
    (x₀ := x) (s := Ioi (x / 2)) (bound := fun t => 4 / x * (Real.exp (-κ * t) *
      besselKr δ (2 * (x / 4) * Real.sinh t))) (Ioi_mem_nhds (by linarith)) ?_ ?_ ?_ ?_
      ((integrableOn_exp_besselKr hδ hx4 (-κ)).const_mul _) ?_).2
  · refine h.congr_deriv ?_
    rw [crossB, ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only; field_simp
  · filter_upwards [eventually_gt_nhds hx] with u hu
    exact (ContinuousOn.mul (by fun_prop) (continuousOn_comp_sinh (continuousOn_besselKr δ) hu)).aestronglyMeasurable
      measurableSet_Ioi
  · have h0 := integrableOn_exp_besselKr hδ hx (-κ)
    simp only [neg_mul] at h0; exact h0
  · have := Real.continuous_sinh
    exact (ContinuousOn.mul (by fun_prop) ((continuousOn_comp_sinh (continuousOn_besselKrD δ) hx).mul
      (by fun_prop))).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht u hu
    have hu0 : 0 < u := hx2.trans hu
    have hs := Real.sinh_pos_iff.2 (mem_Ioi.1 ht)
    have hy := two_mul_sinh_pos hu0 ht
    have h1 := mul_abs_besselKrD_le δ hy
    have h2 : besselKr δ (2 * u * Real.sinh t / 2) ≤ besselKr δ (2 * (x / 4) * Real.sinh t) :=
      (besselKr_strictAntiOn δ).antitoneOn (mem_Ioi.2 (two_mul_sinh_pos hx4 ht))
        (mem_Ioi.2 (by linarith)) (by
          have : x / 2 < u := hu
          nlinarith)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_mul, Real.norm_eq_abs,
      Real.norm_of_nonneg (by positivity), neg_mul]
    have h3 : |besselKrD δ (2 * u * Real.sinh t)| * (2 * Real.sinh t) ≤
        4 / x * besselKr δ (2 * (x / 4) * Real.sinh t) := by
      have hK := (besselKr_pos δ (two_mul_sinh_pos hx4 ht)).le
      rw [show |besselKrD δ (2 * u * Real.sinh t)| * (2 * Real.sinh t) =
        (2 * u * Real.sinh t * |besselKrD δ (2 * u * Real.sinh t)|) / u by field_simp]
      calc _ ≤ 2 * besselKr δ (2 * (x / 4) * Real.sinh t) / u :=
            div_le_div_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2 zero_le_two)) hu0.le
        _ ≤ 2 * besselKr δ (2 * (x / 4) * Real.sinh t) / (x / 2) := by
            have : x / 2 < u := hu
            gcongr
        _ = _ := by field_simp; ring
    calc _ ≤ Real.exp (-(κ * t)) * (4 / x * besselKr δ (2 * (x / 4) * Real.sinh t)) := by gcongr
      _ = _ := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht u hu
    have hu0 : 0 < u := hx2.trans hu
    exact ((hasDerivAt_besselKr' δ (two_mul_sinh_pos hu0 ht)).comp u
      (hasDerivAt_two_mul_sinh u t)).const_mul _

theorem hasDerivAt_crossB {δ : ℝ} (hδ : |δ| < 1) (κ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (crossB δ κ) (crossC δ κ x / x) x := by
  have hx2 : 0 < x / 2 := by linarith
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun x t => Real.exp (-(κ * t)) * (2 * x * Real.sinh t * besselKrD δ (2 * x * Real.sinh t)))
    (F' := fun x t => Real.exp (-(κ * t)) * (((2 * x * Real.sinh t) ^ 2 + δ ^ 2) *
      besselKr δ (2 * x * Real.sinh t) / (2 * x * Real.sinh t) * (2 * Real.sinh t)))
    (x₀ := x) (s := Ioo (x / 2) (2 * x)) (bound := fun t => 2 / x * (16 * x ^ 2 + 1) *
      (Real.exp ((2 - κ) * t) * besselKr δ (2 * (x / 2) * Real.sinh t)))
      (Ioo_mem_nhds (by linarith) (by linarith)) ?_ (integrableOn_crossB hδ κ hx) ?_ ?_
      ((integrableOn_exp_besselKr hδ hx2 (2 - κ)).const_mul _) ?_).2
  · refine h.congr_deriv ?_
    rw [crossC, ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have hs := Real.sinh_pos_iff.2 (mem_Ioi.1 ht)
    field_simp
  · filter_upwards [eventually_gt_nhds hx] with u hu
    exact (integrableOn_crossB hδ κ hu).aestronglyMeasurable
  · have := Real.continuous_sinh
    refine (ContinuousOn.mul (by fun_prop) ((((ContinuousOn.mul (by fun_prop)
      (continuousOn_comp_sinh (continuousOn_besselKr δ) hx))).div (by fun_prop) fun t ht =>
        (two_mul_sinh_pos hx ht).ne').mul (by fun_prop))).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht u hu
    have hu0 : 0 < u := hx2.trans hu.1
    have hs := Real.sinh_pos_iff.2 (mem_Ioi.1 ht)
    have ht0 : (0 : ℝ) < t := ht
    have hy := two_mul_sinh_pos hu0 ht
    have hK := (besselKr_pos δ hy).le
    have h2 : besselKr δ (2 * u * Real.sinh t) ≤ besselKr δ (2 * (x / 2) * Real.sinh t) :=
      (besselKr_strictAntiOn δ).antitoneOn (mem_Ioi.2 (two_mul_sinh_pos hx2 ht))
        (mem_Ioi.2 hy) (by nlinarith [hu.1])
    have h4 : (2 * u * Real.sinh t) ^ 2 + δ ^ 2 ≤ (16 * x ^ 2 + 1) * Real.exp (2 * t) := by
      have e1 := sinh_sq_le_exp ht0.le
      have e2 : δ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg δ]
      have e3 : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
      have e4 : u ^ 2 ≤ 4 * x ^ 2 := by nlinarith [hu.2]
      calc _ = 4 * u ^ 2 * Real.sinh t ^ 2 + δ ^ 2 := by ring
        _ ≤ 4 * (4 * x ^ 2) * Real.exp (2 * t) + 1 := by gcongr
        _ ≤ _ := by linarith
    rw [show ((2 * u * Real.sinh t) ^ 2 + δ ^ 2) * besselKr δ (2 * u * Real.sinh t) /
      (2 * u * Real.sinh t) * (2 * Real.sinh t) =
      ((2 * u * Real.sinh t) ^ 2 + δ ^ 2) * besselKr δ (2 * u * Real.sinh t) / u by field_simp,
      Real.norm_of_nonneg (by positivity)]
    have h5 : ((2 * u * Real.sinh t) ^ 2 + δ ^ 2) * besselKr δ (2 * u * Real.sinh t) / u ≤
        (16 * x ^ 2 + 1) * Real.exp (2 * t) * besselKr δ (2 * (x / 2) * Real.sinh t) / (x / 2) := by
      have : 0 ≤ besselKr δ (2 * (x / 2) * Real.sinh t) := hK.trans h2
      have := hu.1.le
      gcongr
    calc _ ≤ Real.exp (-(κ * t)) * ((16 * x ^ 2 + 1) * Real.exp (2 * t) *
          besselKr δ (2 * (x / 2) * Real.sinh t) / (x / 2)) := by gcongr
      _ = _ := by rw [show (2 - κ) * t = -(κ * t) + 2 * t by ring, Real.exp_add]; field_simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht u hu
    have hu0 : 0 < u := hx2.trans hu.1
    exact ((hasDerivAt_mul_besselKrD δ (two_mul_sinh_pos hu0 ht)).comp u
      (hasDerivAt_two_mul_sinh u t)).const_mul _

/-! ### The weighted integral `∫₀^∞ (a cosh 2t + b)e^{−κt}K_δ(2x sinh t) dt` -/

/-- `∫₀^∞ (a cosh 2t + b)K_δ(2x sinh t)e^{−κt} dt`. -/
noncomputable def crossInt (a b δ κ x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), (a * Real.cosh (2 * t) + b) * besselKr δ (2 * x * Real.sinh t) * Real.exp (-(κ * t))

theorem abs_weight_le (a b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |a * Real.cosh (2 * t) + b| ≤ (|a| + |b|) * Real.exp (2 * t) := by
  have h1 : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
  have h2 : Real.cosh (2 * t) ≤ Real.exp (2 * t) := by
    rw [Real.cosh_eq]; linarith [Real.exp_le_exp.2 (show -(2 * t) ≤ 2 * t by linarith)]
  calc _ ≤ |a| * Real.cosh (2 * t) + |b| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_pos (Real.cosh_pos _)]
    _ ≤ |a| * Real.exp (2 * t) + |b| * Real.exp (2 * t) := by
        have := abs_nonneg a; have := abs_nonneg b; gcongr; nlinarith
    _ = _ := by ring

theorem continuousOn_crossInt (a b δ κ : ℝ) {x : ℝ} (hx : 0 < x) : ContinuousOn (fun t =>
    (a * Real.cosh (2 * t) + b) * besselKr δ (2 * x * Real.sinh t) * Real.exp (-(κ * t))) (Ioi 0) := by
  have := Real.continuous_cosh
  exact (ContinuousOn.mul (by fun_prop) (continuousOn_comp_sinh (continuousOn_besselKr δ) hx)).mul
    (by fun_prop)

theorem integrableOn_crossInt (a b : ℝ) {δ : ℝ} (hδ : |δ| < 1) (κ : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => (a * Real.cosh (2 * t) + b) * besselKr δ (2 * x * Real.sinh t) *
      Real.exp (-(κ * t))) (Ioi 0) := by
  refine ((integrableOn_exp_besselKr hδ hx (2 - κ)).const_mul (|a| + |b|)).mono'
    ((continuousOn_crossInt a b δ κ hx).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hK := (besselKr_pos δ (two_mul_sinh_pos hx ht)).le
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hK, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc _ ≤ (|a| + |b|) * Real.exp (2 * t) * besselKr δ (2 * x * Real.sinh t) * Real.exp (-(κ * t)) := by
        gcongr; exact abs_weight_le a b (le_of_lt ht)
    _ = _ := by rw [show (2 - κ) * t = 2 * t + -(κ * t) by ring, Real.exp_add]; ring

theorem crossA_eq_crossInt (δ κ x : ℝ) : crossA δ κ x = crossInt 0 1 δ κ x := by
  rw [crossA, crossInt]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only; ring

theorem crossC_eq_crossInt (δ κ x : ℝ) :
    crossC δ κ x = crossInt (2 * x ^ 2) (δ ^ 2 - 2 * x ^ 2) δ κ x := by
  rw [crossC, crossInt]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  rw [Real.cosh_two_mul, Real.cosh_sq]; ring

theorem crossInt_pos {a b : ℝ} (hab : ∀ t : ℝ, 0 < t → 0 < a * Real.cosh (2 * t) + b) {δ : ℝ}
    (hδ : |δ| < 1) (κ : ℝ) {x : ℝ} (hx : 0 < x) : 0 < crossInt a b δ κ x := by
  have hp : ∀ t ∈ Ioi (0 : ℝ), 0 < (a * Real.cosh (2 * t) + b) * besselKr δ (2 * x * Real.sinh t) *
      Real.exp (-(κ * t)) := fun t ht =>
    mul_pos (mul_pos (hab t ht) (besselKr_pos δ (two_mul_sinh_pos hx ht))) (Real.exp_pos _)
  rw [crossInt, setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => (hp t ht).le)
    (integrableOn_crossInt a b hδ κ hx)]
  refine lt_of_lt_of_le ?_ (measure_mono (show Ioi (0 : ℝ) ⊆ _ from fun t ht => ⟨(hp t ht).ne', ht⟩))
  simp

/-- Joint continuity at `μ = ν`. -/
theorem tendsto_crossInt {a b : ℝ × ℝ → ℝ} (ν : ℝ) {x : ℝ} (hx : 0 < x)
    (ha : ContinuousAt a (ν, x)) (hb : ContinuousAt b (ν, x)) :
    Tendsto (fun p : ℝ × ℝ => crossInt (a p) (b p) (p.1 - ν) (p.1 + ν) p.2) (𝓝 (ν, x))
      (𝓝 (crossInt (a (ν, x)) (b (ν, x)) 0 (2 * ν) x)) := by
  have hx2 : 0 < x / 2 := by linarith
  set A := |a (ν, x)| + 1 with hA
  set B := |b (ν, x)| + 1 with hB
  have h1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (ν, x), x / 2 < p.2 :=
    continuous_snd.continuousAt.eventually (eventually_gt_nhds (by linarith))
  have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (ν, x), |p.1 - ν| < 1 / 2 :=
    ((by fun_prop : Continuous fun p : ℝ × ℝ => |p.1 - ν|).continuousAt (x := (ν, x))).eventually
      (eventually_lt_nhds (by simp))
  have h3 : ∀ᶠ p in 𝓝 (ν, x), |a p| < A := ha.abs.eventually (eventually_lt_nhds (by simp [hA]))
  have h4 : ∀ᶠ p in 𝓝 (ν, x), |b p| < B := hb.abs.eventually (eventually_lt_nhds (by simp [hB]))
  refine tendsto_integral_filter_of_dominated_convergence (fun t => (A + B) *
    (Real.exp ((2 * |ν| + 3) * t) * besselKr (1 / 2) (2 * (x / 2) * Real.sinh t))) ?_ ?_
    ((integrableOn_exp_besselKr (by rw [abs_of_pos] <;> norm_num) hx2 _).const_mul _) ?_
  · filter_upwards [h1] with p hp1
    exact (continuousOn_crossInt _ _ _ _ (hx2.trans hp1)).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [h1, h2, h3, h4] with p hp1 hp2 hp3 hp4
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := ht
    have hs := Real.sinh_pos_iff.2 ht0
    have hy := two_mul_sinh_pos (hx2.trans hp1) ht
    have hK := (besselKr_pos (p.1 - ν) hy).le
    have hK2 : besselKr (p.1 - ν) (2 * p.2 * Real.sinh t) ≤
        besselKr (1 / 2) (2 * (x / 2) * Real.sinh t) :=
      (besselKr_le_of_abs_le hp2.le hy).trans ((besselKr_strictAntiOn _).antitoneOn
        (mem_Ioi.2 (two_mul_sinh_pos hx2 ht)) (mem_Ioi.2 hy) (by nlinarith))
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hK,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have e1 : |a p * Real.cosh (2 * t) + b p| ≤ (A + B) * Real.exp (2 * t) :=
      (abs_weight_le _ _ ht0.le).trans (by gcongr)
    have e2 : Real.exp (-((p.1 + ν) * t)) ≤ Real.exp ((2 * |ν| + 1) * t) := by
      refine Real.exp_le_exp.2 ?_
      have := (abs_lt.1 hp2).1
      have := neg_abs_le ν
      nlinarith
    calc _ ≤ (A + B) * Real.exp (2 * t) * besselKr (1 / 2) (2 * (x / 2) * Real.sinh t) *
          Real.exp ((2 * |ν| + 1) * t) := by
          have hAB : 0 ≤ A + B := by positivity
          have := hK.trans hK2
          gcongr
      _ = _ := by rw [show (2 * |ν| + 3) * t = 2 * t + (2 * |ν| + 1) * t by ring, Real.exp_add]; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hy := two_mul_sinh_pos hx ht
    have hk : Tendsto (fun p : ℝ × ℝ => besselKr (p.1 - ν) (2 * p.2 * Real.sinh t)) (𝓝 (ν, x))
        (𝓝 (besselKr 0 (2 * x * Real.sinh t))) := by
      have hc : Tendsto (fun p : ℝ × ℝ => (p.1 - ν, 2 * p.2 * Real.sinh t)) (𝓝 (ν, x))
          (𝓝 (0, 2 * x * Real.sinh t)) := by
        have := (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 - ν, 2 * p.2 * Real.sinh t)).tendsto (ν, x)
        simpa using this
      exact (continuousAt_besselKr₂ 0 hy).tendsto.comp hc
    have he : Tendsto (fun p : ℝ × ℝ => Real.exp (-((p.1 + ν) * t))) (𝓝 (ν, x))
        (𝓝 (Real.exp (-(2 * ν * t)))) := by
      have := (by fun_prop : Continuous fun p : ℝ × ℝ => Real.exp (-((p.1 + ν) * t))).tendsto (ν, x)
      simpa [two_mul] using this
    exact (((ha.tendsto.mul_const _).add hb.tendsto).mul hk).mul he

/-! ### The cross-products -/

/-- `J_μ(x)Y_ν(x) − Y_μ(x)J_ν(x)`. -/
noncomputable def besselCross (μ ν x : ℝ) : ℝ :=
  besselJr μ x * besselYr ν x - besselYr μ x * besselJr ν x

/-- `J′_μ(x)Y′_ν(x) − Y′_μ(x)J′_ν(x)`. -/
noncomputable def besselCrossD (μ ν x : ℝ) : ℝ :=
  besselJrD μ x * besselYrD ν x - besselYrD μ x * besselJrD ν x

/-- **`J_μY_ν − Y_μJ_ν = (4/π²) sin((μ−ν)π) ∫₀^∞ K_{μ−ν}(2x sinh t)e^{−(μ+ν)t} dt`**,
`|μ − ν| < 1`, `x > 0`. -/
theorem besselCross_eq {μ ν : ℝ} (h : |μ - ν| < 1) {x : ℝ} (hx : 0 < x) :
    besselCross μ ν x = 4 / π ^ 2 * Real.sin ((μ - ν) * π) * crossA (μ - ν) (μ + ν) x := by
  set δ := μ - ν with hδ
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hb := besselK_mul_boundary (μ := (μ : ℂ)) (ν := (ν : ℂ)) (by simpa using h) hx
  obtain ⟨k1, k2⟩ := besselK_I_mul_pair (μ : ℂ) (ν : ℂ) hx
  set A := crossA δ (μ + ν) x with hAdef
  set B := crossA δ (-(μ + ν)) x with hBdef
  have hK : ∀ t ∈ Ioi (0 : ℝ), besselK ((μ : ℂ) - ν) ((2 * x * Real.sinh t : ℝ) : ℂ) =
      (besselKr δ (2 * x * Real.sinh t) : ℂ) := fun t ht => by
    rw [besselKr_eq δ (two_mul_sinh_pos hx ht), hδ, ofReal_sub]
  have hp : ∀ t ∈ Ioi (0 : ℝ), nichF μ ν x t = cexp (I * δ * (π / 2)) *
      ((Real.exp (-((μ + ν) * t)) * besselKr δ (2 * x * Real.sinh t) : ℝ) : ℂ) := fun t ht => by
    have hs := Real.sinh_pos_iff.2 (mem_Ioi.1 ht)
    rw [nichF, ite_eq_left (mem_Ioi.1 ht), abs_of_pos hs, hK t ht, hδ]
    push_cast; ring_nf
  have hn : ∀ t ∈ Ioi (0 : ℝ), nichF μ ν x (-t) = cexp (-(I * δ * (π / 2))) *
      ((Real.exp (-(-(μ + ν) * t)) * besselKr δ (2 * x * Real.sinh t) : ℝ) : ℂ) := fun t ht => by
    have hs := Real.sinh_pos_iff.2 (mem_Ioi.1 ht)
    rw [nichF, ite_eq_right (by have := mem_Ioi.1 ht; linarith), Real.sinh_neg, abs_neg, abs_of_pos hs,
      hK t ht, hδ]
    push_cast; ring_nf
  have iA : IntegrableOn (fun t => Real.exp (-((μ + ν) * t)) * besselKr δ (2 * x * Real.sinh t)) (Ioi 0) := by
    simpa only [neg_mul] using integrableOn_exp_besselKr h hx (-(μ + ν))
  have iB : IntegrableOn (fun t => Real.exp (-(-(μ + ν) * t)) * besselKr δ (2 * x * Real.sinh t)) (Ioi 0) := by
    simpa only [neg_mul, neg_neg] using integrableOn_exp_besselKr h hx (μ + ν)
  have jA : IntegrableOn (fun t => nichF μ ν x t) (Ioi 0) :=
    (IntegrableOn.congr_fun (iA.ofReal.const_mul _) (fun t ht => (hp t ht).symm) measurableSet_Ioi)
  have jB : IntegrableOn (fun t => nichF μ ν x (-t)) (Ioi 0) :=
    (IntegrableOn.congr_fun (iB.ofReal.const_mul _) (fun t ht => (hn t ht).symm) measurableSet_Ioi)
  have e : ∫ t : ℝ, nichF μ ν x t = cexp (I * δ * (π / 2)) * A + cexp (-(I * δ * (π / 2))) * B := by
    rw [integral_eq_integral_Ioi_add_neg (integrable_of_halves jA jB), integral_add jA jB,
      setIntegral_congr_fun measurableSet_Ioi hp, setIntegral_congr_fun measurableSet_Ioi hn,
      integral_const_mul, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal]
    rfl
  rw [e, k1, k2] at hb
  have hE1 : cexp (-(μ * π * I / 2)) * cexp (ν * π * I / 2) = cexp (-(I * δ * (π / 2))) := by
    rw [← Complex.exp_add, hδ]; push_cast; ring_nf
  have hE2 : cexp (I * δ * (π / 2)) * cexp (-(I * δ * (π / 2))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hE3 : cexp (I * δ * (π / 2)) * cexp (I * δ * (π / 2)) = cexp ((δ * π : ℝ) * I) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  have key : π ^ 2 / 4 * (hankelH2 μ x * hankelH1 ν x) = cexp ((δ * π : ℝ) * I) * A + B := by
    generalize hankelH2 (μ : ℂ) (x : ℂ) = H₂ at hb ⊢
    generalize hankelH1 (ν : ℂ) (x : ℂ) = H₁ at hb ⊢
    rw [← hE3]
    have hb' : π ^ 2 / 4 * cexp (-(I * δ * (π / 2))) * (H₂ * H₁) =
        cexp (I * δ * (π / 2)) * A + cexp (-(I * δ * (π / 2))) * B := by
      linear_combination hb - (π ^ 2 / 4 * (H₂ * H₁)) * hE1 + (π ^ 2 / 4 * (cexp (-(μ * π * I / 2)) * cexp (ν * π * I / 2)) * (H₂ * H₁)) * I_sq
    linear_combination cexp (I * δ * (π / 2)) * hb' + (B - π ^ 2 / 4 * (H₂ * H₁)) * hE2
  have him := congrArg Complex.im key
  have hl : (π ^ 2 / 4 * (hankelH2 μ x * hankelH1 ν x) : ℂ) =
      ((π ^ 2 / 4 : ℝ) : ℂ) * (((besselJr μ x : ℂ) - I * besselYr μ x) * ((besselJr ν x : ℂ) + I * besselYr ν x)) := by
    rw [hankelH1, hankelH2, ← besselJR_eq hx, ← besselJR_eq hx, ← besselYr_eq _ hx, ← besselYr_eq _ hx]
    push_cast; rfl
  rw [hl, im_ofReal_mul, add_im, ofReal_im, add_zero, mul_comm (cexp _), im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im] at him
  have hl2 : (((besselJr μ x : ℂ) - I * besselYr μ x) * ((besselJr ν x : ℂ) + I * besselYr ν x)).im =
      besselCross μ ν x := by
    simp [besselCross]; ring
  rw [hl2] at him
  have hπr := Real.pi_pos
  rw [show besselCross μ ν x = 4 / π ^ 2 * (π ^ 2 / 4 * besselCross μ ν x) by field_simp, him]; ring

/-- **`x²(J′_μY′_ν − Y′_μJ′_ν) = (4/π²) sin((μ−ν)π) ∫₀^∞ (x² cosh 2t − μν)K_{μ−ν}(2x sinh t)e^{−(μ+ν)t} dt`**,
`|μ − ν| < 1`, `x > 0`. -/
theorem besselCrossD_eq {μ ν : ℝ} (h : |μ - ν| < 1) {x : ℝ} (hx : 0 < x) :
    x ^ 2 * besselCrossD μ ν x = 4 / π ^ 2 * Real.sin ((μ - ν) * π) *
      crossInt (x ^ 2) (-(μ * ν)) (μ - ν) (μ + ν) x := by
  set c := 4 / π ^ 2 * Real.sin ((μ - ν) * π) with hc
  set r : ℝ → ℝ := fun x => besselJrD μ x * besselYr ν x + besselJr μ x * besselYrD ν x -
    (besselYrD μ x * besselJr ν x + besselYr μ x * besselJrD ν x) with hr
  have hs : ∀ u : ℝ, 0 < u → HasDerivAt (besselCross μ ν) (r u) u := fun u hu =>
    ((hasDerivAt_besselJr μ hu).mul (hasDerivAt_besselYr ν hu)).sub
      ((hasDerivAt_besselYr μ hu).mul (hasDerivAt_besselJr ν hu))
  have h1 : ∀ u : ℝ, 0 < u → u * r u = c * crossB (μ - ν) (μ + ν) u := fun u hu => by
    have e : HasDerivAt (besselCross μ ν) (c * (crossB (μ - ν) (μ + ν) u / u)) u := by
      refine ((hasDerivAt_crossA h (μ + ν) hu).const_mul c).congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hu] with v hv using besselCross_eq h hv
    rw [(hs u hu).unique e]; field_simp
  have h2 : HasDerivAt (fun u => u * r u) (c * (crossC (μ - ν) (μ + ν) x / x)) x := by
    refine ((hasDerivAt_crossB h (μ + ν) hx).const_mul c).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hx] with v hv using h1 v hv
  have h3 := (hasDerivAt_id' x).mul (((((hasDerivAt_besselJrD μ hx).mul (hasDerivAt_besselYr ν hx)).add
    ((hasDerivAt_besselJr μ hx).mul (hasDerivAt_besselYrD ν hx)))).sub
      (((hasDerivAt_besselYrD μ hx).mul (hasDerivAt_besselJr ν hx)).add
        ((hasDerivAt_besselYr μ hx).mul (hasDerivAt_besselJrD ν hx))))
  have h4 := h2.unique h3
  have h5 := besselCross_eq h hx
  rw [← hc] at h5
  have h6 : crossInt (x ^ 2) (-(μ * ν)) (μ - ν) (μ + ν) x = 1 / 2 * (crossC (μ - ν) (μ + ν) x +
      (2 * x ^ 2 - μ ^ 2 - ν ^ 2) * crossA (μ - ν) (μ + ν) x) := by
    rw [crossC_eq_crossInt, crossA_eq_crossInt, crossInt, crossInt, crossInt, ← integral_const_mul,
      ← integral_add (integrableOn_crossInt _ _ h _ hx) ((integrableOn_crossInt _ _ h _ hx).const_mul _),
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only; ring
  rw [h6]
  have h7 : c * crossC (μ - ν) (μ + ν) x = 2 * (x ^ 2 * besselCrossD μ ν x) -
      (2 * x ^ 2 - μ ^ 2 - ν ^ 2) * besselCross μ ν x := by
    have h4' := congrArg (fun y => y * x) h4
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply] at h4'
    rw [show c * (crossC (μ - ν) (μ + ν) x / x) * x = c * crossC (μ - ν) (μ + ν) x by field_simp] at h4'
    rw [h4', besselCrossD, besselCross]
    field_simp; ring
  linear_combination (-1 / 2 : ℝ) * h7 + (2 * x ^ 2 - μ ^ 2 - ν ^ 2) / 2 * h5

/-! ### Difference quotients in the order -/

theorem tendsto_sin_div (ν : ℝ) :
    Tendsto (fun μ : ℝ => Real.sin ((μ - ν) * π) / (μ - ν)) (𝓝[≠] ν) (𝓝 π) := by
  have h : HasDerivAt (fun μ : ℝ => Real.sin ((μ - ν) * π)) π ν := by
    have h1 : HasDerivAt (fun μ : ℝ => (μ - ν) * π) π ν := by
      simpa using ((hasDerivAt_id' ν).sub_const ν).mul_const π
    have h2 := h1.sin
    simpa using h2
  refine (hasDerivAt_iff_tendsto_slope.1 h).congr fun μ => ?_
  rw [slope_def_field, sub_self, zero_mul, Real.sin_zero, sub_zero]

/-- `(J_μY_ν − Y_μJ_ν)(c(μ))/(μ − ν) → (4/π)∫₀^∞ K₀(2c sinh t)e^{−2νt} dt` as `μ → ν`, `c(μ) → c`. -/
theorem tendsto_besselCross_div {ν x : ℝ} (hx : 0 < x) {c : ℝ → ℝ} (hc : Tendsto c (𝓝[≠] ν) (𝓝 x)) :
    Tendsto (fun μ => besselCross μ ν (c μ) / (μ - ν)) (𝓝[≠] ν)
      (𝓝 (4 / π * crossInt 0 1 0 (2 * ν) x)) := by
  have hid : Tendsto (fun μ : ℝ => μ) (𝓝[≠] ν) (𝓝 ν) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h1 := (tendsto_crossInt (a := fun _ => 0) (b := fun _ => 1) ν hx continuousAt_const
    continuousAt_const).comp (hid.prodMk_nhds hc)
  have h2 := ((tendsto_sin_div ν).const_mul (4 / π ^ 2)).mul h1
  rw [show 4 / π ^ 2 * π = 4 / π by field_simp] at h2
  refine h2.congr' ?_
  filter_upwards [hc.eventually (eventually_gt_nhds hx), hid.eventually (eventually_abs_sub_lt ν one_pos)]
    with μ h3 h4
  rw [besselCross_eq h4 h3, crossA_eq_crossInt]
  simp only [Function.comp]; ring

/-- The analogue for `J′_μY′_ν − Y′_μJ′_ν`. -/
theorem tendsto_besselCrossD_div {ν x : ℝ} (hx : 0 < x) {c : ℝ → ℝ} (hc : Tendsto c (𝓝[≠] ν) (𝓝 x)) :
    Tendsto (fun μ => besselCrossD μ ν (c μ) / (μ - ν)) (𝓝[≠] ν)
      (𝓝 (4 / π * crossInt (x ^ 2) (-ν ^ 2) 0 (2 * ν) x / x ^ 2)) := by
  have hid : Tendsto (fun μ : ℝ => μ) (𝓝[≠] ν) (𝓝 ν) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h1 := (tendsto_crossInt (a := fun p => p.2 ^ 2) (b := fun p => -(p.1 * ν)) ν hx
    (by fun_prop) (by fun_prop)).comp (hid.prodMk_nhds hc)
  have h2 := (((tendsto_sin_div ν).const_mul (4 / π ^ 2)).mul h1).div (hc.pow 2) (by positivity)
  rw [show 4 / π ^ 2 * π = 4 / π by field_simp, show -(ν * ν) = -ν ^ 2 by ring] at h2
  refine h2.congr' ?_
  filter_upwards [hc.eventually (eventually_gt_nhds hx), hid.eventually (eventually_abs_sub_lt ν one_pos)]
    with μ h3 h4
  have h5 := besselCrossD_eq h4 h3
  simp only [Function.comp, Pi.div_apply]
  rw [show besselCrossD μ ν (c μ) = c μ ^ 2 * besselCrossD μ ν (c μ) / c μ ^ 2 by field_simp, h5]; ring

end Azurite.DLMF
