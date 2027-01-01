/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter1.Section17Bessel
public import Azurite.Texts.DLMF.Chapter1.Section18Schrodinger
public import Azurite.Texts.DLMF.Chapter10.Section13

@[expose] public section

/-!
# DLMF §1.18(vi), Example 1: the Bessel–Hankel transform

* **1.18.55** (`dlmf_1_18_55`): `√x J_ν(x√λ)`, `λ > 0`, is an eigenfunction of `−d²/dx² + (ν² − ¼)/x²` with the eigenvalue `λ`.
* **1.18.56** (`dlmf_1_18_56`): the completeness relation, read as 1.17.13 (integrals interchanged). DLMF: `ℜν > −1`; here `ν` is real.
* **1.18.57** with the conditions **1.18.58** (`dlmf_1_18_57`): as printed, with the integral over `y` outside. These conditions are weaker
  than `∫_0^∞|f| < ∞` in 10.22.77. The part `y ≤ N` is 10.22.77; for the rest, the kernel is `≤ C/y`, with the same `C` for all large `R`
  (`exists_htK_le`). "Piecewise continuously differentiable" is used only for the bounded variation of `f` near `x` and for `f(x±)`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### 1.18.55 -/

/-- **DLMF 1.18.55**: `√x J_ν(x√λ)` is an eigenfunction of the Bessel operator with the eigenvalue `λ > 0`. -/
theorem dlmf_1_18_55 (ν : ℝ) {lam : ℝ} (hl : 0 < lam) {x : ℝ} (hx : 0 < x) :
    schrodingerOp (fun x => (ν ^ 2 - 1 / 4) / x ^ 2) (fun x : ℝ => ((√x : ℝ) : ℂ) * besselJ ν (x * (√lam : ℝ))) x =
      lam * (((√x : ℝ) : ℂ) * besselJ ν (x * (√lam : ℝ))) := by
  have hs : 0 < √lam := Real.sqrt_pos.2 hl
  set F : ℂ → ℂ := fun z => z ^ (1 / 2 : ℂ) * cylinderC 1 0 ν ((√lam : ℝ) * z) with hF
  have hmem : ∀ y : ℝ, 0 < y → (y : ℂ) ∈ slitPlane := fun y hy => Complex.ofReal_mem_slitPlane.2 hy
  have hmem2 : ∀ {z : ℂ}, z ∈ slitPlane → ((√lam : ℝ) : ℂ) * z ∈ slitPlane := fun {z} hz => by
    rw [mem_slitPlane_iff_arg, arg_ofReal_mul hs z]
    exact ⟨(mem_slitPlane_iff_arg.1 hz).1, mul_ne_zero (ofReal_ne_zero.2 hs.ne') (slitPlane_ne_zero hz)⟩
  have hFd : DifferentiableOn ℂ F slitPlane := fun z hz => by
    have h1 : DifferentiableAt ℂ (fun z : ℂ => z ^ (1 / 2 : ℂ)) z := (hasDerivAt_id z).cpow_const hz |>.differentiableAt
    have h2 : DifferentiableAt ℂ (fun z : ℂ => besselJ ν ((√lam : ℝ) * z)) z :=
      ((hasDerivAt_besselJ ν (hmem2 hz)).comp z ((hasDerivAt_id z).const_mul _)).differentiableAt
    have e : F = fun z => z ^ (1 / 2 : ℂ) * besselJ ν ((√lam : ℝ) * z) := by funext z; simp [hF, cylinderC]
    rw [e]
    exact (h1.mul h2).differentiableWithinAt
  have e1 : ∀ y : ℝ, 0 < y → ((√y : ℝ) : ℂ) * besselJ ν (y * (√lam : ℝ)) = F y := fun y hy => by
    simp only [hF, cylinderC, one_mul, zero_mul, add_zero]
    rw [ofReal_cpow_half_sqrt hy.le, mul_comm (y : ℂ)]
  have d1 : ∀ y : ℝ, 0 < y → deriv (fun x : ℝ => ((√x : ℝ) : ℂ) * besselJ ν (x * (√lam : ℝ))) y = deriv F y := fun y hy => by
    have h := (hFd.differentiableAt (isOpen_slitPlane.mem_nhds (hmem y hy))).hasDerivAt.comp_ofReal
    exact (h.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hy) e1)).deriv
  have d2 : deriv (deriv fun x : ℝ => ((√x : ℝ) : ℂ) * besselJ ν (x * (√lam : ℝ))) x = deriv (deriv F) x := by
    have h := ((hFd.deriv isOpen_slitPlane).differentiableAt (isOpen_slitPlane.mem_nhds (hmem x hx))).hasDerivAt.comp_ofReal
    exact (h.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hx) d1)).deriv
  have h := dlmf_10_13_1 1 0 ν (√lam : ℝ) (hmem x hx) (hmem2 (hmem x hx))
  have hl2 : ((√lam : ℝ) : ℂ) ^ 2 = lam := by rw [← ofReal_pow, Real.sq_sqrt hl.le]
  rw [schrodingerOp, d2, e1 x hx]
  rw [hl2] at h
  push_cast
  linear_combination -h

/-! ### 1.18.56 -/

/-- **DLMF 1.18.56**, real `ν > −1`: `∫_0^∞ √(yt)J_ν(yt)(∫_0^∞ √(xt)J_ν(xt)f(x)dx)dt = f(y)` under the conditions of 10.22.77, `f`
continuous at `y > 0`. -/
theorem dlmf_1_18_56 {ν : ℝ} (hν : -1 < ν) {f : ℝ → ℂ} (hf : IntegrableOn f (Ioi 0))
    (hf1 : ν < -(1 / 2) → IntegrableOn (fun x => x ^ (ν + 1 / 2) * ‖f x‖) (Ioc 0 1)) {y δ : ℝ} (hδ : 0 < δ) (hδy : δ < y)
    (hbv : BoundedVariationOn f (Icc (y - δ) (y + δ))) (hc : ContinuousAt f y) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, ((√(y * t) : ℝ) : ℂ) * besselJ ν (y * t) *
      ∫ x in Ioi (0 : ℝ), ((√(x * t) : ℝ) : ℂ) * besselJ ν (x * t) * f x) atTop (𝓝 (f y)) := by
  refine (dlmf_10_22_77_continuousAt hν hf hf1 hδ hδy hbv hc).congr fun R => intervalIntegral.integral_congr fun t _ => ?_
  have e : hankelTransform ν f t = ∫ x in Ioi (0 : ℝ), ((√(x * t) : ℝ) : ℂ) * besselJ ν (x * t) * f x :=
    integral_congr_ae (Eventually.of_forall fun x => by beta_reduce; ring)
  rw [e, mul_comm t y, mul_comm (t : ℂ) y]
  ring

/-! ### 1.18.57 -/

/-- For `y ≥ 2x` the truncated kernel is `≤ C/y`, uniformly for large `R`. -/
theorem exists_htK_le {ν : ℝ} (hν : -1 < ν) {x : ℝ} (hx : 0 < x) :
    ∃ C R₀ : ℝ, 0 ≤ C ∧ 0 ≤ R₀ ∧ ∀ R ≥ R₀, ∀ y ≥ 2 * x, |htK ν R x y| ≤ C / y := by
  obtain ⟨C, r, hC, hr, h⟩ := hankel_kernel_near hν
  have hπ := Real.pi_gt_three
  refine ⟨2 + 2 * π * C / x, max 1 (r / x), by positivity, by positivity, fun R hR y hy => ?_⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR0 : 0 < R := by linarith
  have hR2 : r ≤ x * R := by have := (le_max_right _ _).trans hR; rwa [div_le_iff₀ hx, mul_comm] at this
  have hy0 : 0 < y := by linarith
  have hxy : 0 < y - x := by linarith
  have h0 := h x y R hx (by linarith) hR0 hR2
  have a1 : |1 / π * (Real.sin (R * (y - x)) / (y - x))| ≤ 1 / 3 * (2 / y) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / π), abs_div, abs_of_pos hxy]
    refine mul_le_mul (one_div_le_one_div_of_le (by norm_num) hπ.le) ?_ (by positivity) (by norm_num)
    rw [div_le_div_iff₀ hxy hy0]
    nlinarith [Real.abs_sin_le_one (R * (y - x))]
  have a2 : |htOsc (htPh ν / π) R (x + y)| ≤ 1 / 3 * (1 / y) := by
    refine (norm_osc_le R (by linarith : 0 < x + y)).trans ?_
    rw [norm_div, norm_hankPh, norm_real, Real.norm_of_nonneg (by linarith), div_eq_mul_one_div]
    exact mul_le_mul (one_div_le_one_div_of_le (by norm_num) hπ.le) (one_div_le_one_div_of_le hy0 (by linarith)) (by positivity)
      (by norm_num)
  have a3 : Real.exp (-(R * (x + y))) / (x + y) ≤ 1 / y :=
    div_le_div₀ zero_le_one (Real.exp_le_one_iff.2 (by have : 0 ≤ R * (x + y) := by positivity
                                                       linarith)) hy0 (by linarith)
  have a4 : min (C * (1 / x + 1 / y) * (π / 2)) (C * (1 / x + 1 / y) * (π / (2 * ((y - x) * R)))) ≤ 2 * π * C / x * (1 / y) := by
    refine (min_le_right _ _).trans ?_
    have b1 : 1 / y ≤ 1 / x := one_div_le_one_div_of_le hx (by linarith)
    have b2 : π / (2 * ((y - x) * R)) ≤ π * (1 / y) := by
      rw [div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hy0 ?_) (by linarith)
      nlinarith
    calc C * (1 / x + 1 / y) * (π / (2 * ((y - x) * R))) ≤ C * (1 / x + 1 / x) * (π * (1 / y)) := by gcongr
      _ = _ := by ring
  have e : (2 + 2 * π * C / x) / y = 2 * (1 / y) + 2 * π * C / x * (1 / y) := by ring
  have hy1 : 0 < 1 / y := by positivity
  rw [e, htK]
  obtain ⟨c1, c2⟩ := abs_le.1 (h0.trans (add_le_add a3 a4))
  obtain ⟨c3, c4⟩ := abs_le.1 a1
  obtain ⟨c5, c6⟩ := abs_le.1 a2
  have e2 : 1 / 3 * (2 / y) = 2 / 3 * (1 / y) := by ring
  rw [e2] at c3 c4
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **DLMF 1.18.57** under the conditions **1.18.58**, for real `ν > −1`, `x > 0` and `f` of bounded variation near `x`, with `Lp = f(x+)`,
`Lm = f(x−)`. -/
theorem dlmf_1_18_57 {ν : ℝ} (hν : -1 < ν) {f : ℝ → ℂ} (hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (h1 : IntegrableOn (fun y => y⁻¹ * ‖f y‖) (Ioi 1)) (h2 : IntegrableOn (fun y => (1 + y ^ (ν + 1 / 2)) * ‖f y‖) (Ioc 0 1))
    {x δ : ℝ} (hδ : 0 < δ) (hδx : δ < x) (hbv : BoundedVariationOn f (Icc (x - δ) (x + δ))) {Lp Lm : ℂ}
    (hp : Tendsto f (𝓝[>] x) (𝓝 Lp)) (hm : Tendsto f (𝓝[<] x) (𝓝 Lm)) :
    Tendsto (fun R : ℝ => ∫ y in Ioi (0 : ℝ), f y * ∫ t in (0 : ℝ)..R,
      ((√(x * t) : ℝ) : ℂ) * besselJ ν (x * t) * (((√(y * t) : ℝ) : ℂ) * besselJ ν (y * t))) atTop (𝓝 ((Lp + Lm) / 2)) := by
  have hx : 0 < x := hδ.trans hδx
  have hker : ∀ R : ℝ, 0 ≤ R → ∀ y ∈ Ioi (0 : ℝ), ∫ t in (0 : ℝ)..R,
      ((√(x * t) : ℝ) : ℂ) * besselJ ν (x * t) * (((√(y * t) : ℝ) : ℂ) * besselJ ν (y * t)) = (htK ν R x y : ℂ) := fun R hR y hy => by
    rw [htK, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le hR] at ht
    rw [ofReal_mul, jr_mul_ofReal ν hx ht.1, jr_mul_ofReal ν hy ht.1]; ring
  -- the cut-off function
  have hloc : ∀ N : ℝ, IntegrableOn f (Ioc 0 N) := fun N => by
    have i1 : IntegrableOn f (Ioc 0 1) := by
      refine Integrable.mono' h2 (hfm.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (Real.rpow_nonneg hy.1.le _))
    have i2 : IntegrableOn f (Ioc 1 N) := by
      refine Integrable.mono' ((h1.mono_set (Ioc_subset_Ioi_self : Ioc 1 N ⊆ Ioi 1)).const_mul N)
        (hfm.mono_measure (Measure.restrict_mono (fun y (hy : y ∈ Ioc 1 N) => zero_lt_one.trans hy.1) le_rfl)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hy0 : 0 < y := zero_lt_one.trans hy.1
      rw [← mul_assoc, ← div_eq_mul_inv]
      exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_div hy0).2 hy.2)
    exact (i1.union i2).mono_set fun y hy => (le_or_gt y 1).imp (fun h => ⟨hy.1, h⟩) fun h => ⟨h, hy.2⟩
  have hcut : ∀ N : ℝ, IntegrableOn ((Ioc 0 N).indicator f) (Ioi 0) := fun N =>
    ((integrable_indicator_iff measurableSet_Ioc).2 (hloc N)).integrableOn
  have hcutw : ∀ N : ℝ, IntegrableOn (fun y => htWeight ν y * ‖(Ioc 0 N).indicator f y‖) (Ioi 0) := fun N =>
    integrableOn_htWeight_mul (hcut N) fun _ => by
      refine Integrable.mono' h2 ?_ ?_
      · refine AEStronglyMeasurable.mul ?_ ((hcut N).mono_set Ioc_subset_Ioi_self).aestronglyMeasurable.norm
        exact (Measurable.pow_const measurable_id _).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        have hr := Real.rpow_nonneg hy.1.le (ν + 1 / 2)
        rw [norm_mul, Real.norm_of_nonneg hr, norm_norm]
        exact mul_le_mul (by linarith) (norm_indicator_le_norm_self f y) (norm_nonneg _) (by linarith)
  have hmain : ∀ N : ℝ, x + δ ≤ N → Tendsto (fun R : ℝ => ∫ y in Ioi (0 : ℝ), (Ioc 0 N).indicator f y * (htK ν R x y : ℂ)) atTop
      (𝓝 ((Lp + Lm) / 2)) := fun N hN => by
    have hE : EqOn ((Ioc 0 N).indicator f) f (Icc (x - δ) (x + δ)) := fun y hy =>
      indicator_of_mem (⟨by linarith [hy.1], hy.2.trans hN⟩ : y ∈ Ioc 0 N) f
    have hev : f =ᶠ[𝓝 x] (Ioc 0 N).indicator f :=
      Filter.eventually_of_mem (Icc_mem_nhds (by linarith : x - δ < x) (by linarith : x < x + δ)) fun y hy => (hE hy).symm
    obtain ⟨i1, t1⟩ := tendsto_dirichlet hδ (by linarith : (0 : ℝ) < x - δ) (hcut N)
      (by unfold BoundedVariationOn; rw [eVariationOn.congr hE]; exact hbv)
      (hp.congr' (hev.filter_mono nhdsWithin_le_nhds)) (hm.congr' (hev.filter_mono nhdsWithin_le_nhds))
    have h := (tendsto_hankel_error hν le_rfl hδ (by linarith : (0 : ℝ) < x - δ) (hcut N) (hcutw N)).add t1
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with R hR
    have i2 := integrableOn_hankK hν le_rfl hx (hcut N) (hcutw N) hR
    have h3 : ∫ y in Ioi (0 : ℝ), (Ioc 0 N).indicator f y * ((htK ν R x y - 1 / π * (Real.sin (R * (y - x)) / (y - x)) : ℝ) : ℂ) =
        (∫ y in Ioi (0 : ℝ), (Ioc 0 N).indicator f y * (htK ν R x y : ℂ)) -
          ∫ y in Ioi (0 : ℝ), (Ioc 0 N).indicator f y * ((1 / π * (Real.sin (R * (y - x)) / (y - x)) : ℝ) : ℂ) := by
      rw [← integral_sub i2 (i1 R)]
      exact integral_congr_ae (Eventually.of_forall fun y => by push_cast; ring)
    rw [h3, sub_add_cancel]
  -- the tail
  obtain ⟨C, R₀, hC, hR₀, hK⟩ := exists_htK_le hν hx
  have hKm : ∀ R : ℝ, 0 ≤ R → AEStronglyMeasurable (fun y => (htK ν R x y : ℂ)) (volume.restrict (Ioi 0)) := fun R hR => by
    have g1 : IntegrableOn (fun y : ℝ => ((Real.exp (-y) : ℝ) : ℂ)) (Ioi 0) := (integrableOn_exp_neg_Ioi 0).ofReal
    have g2 := integrableOn_hankK hν le_rfl hx g1 (integrableOn_htWeight_mul g1 fun _ => by
      refine Integrable.mono' (g := fun y => y ^ (ν + 1 / 2)) ?_ (by
        exact ((Measurable.pow_const measurable_id _).mul (by fun_prop)).aestronglyMeasurable) ?_
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        have hr := Real.rpow_nonneg hy.1.le (ν + 1 / 2)
        rw [norm_mul, Real.norm_of_nonneg hr, norm_norm, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_right hr (Real.exp_le_one_iff.2 (by linarith [hy.1]))) hR
    refine ((by fun_prop : Continuous fun y : ℝ => ((Real.exp y : ℝ) : ℂ)).aestronglyMeasurable.mul g2.aestronglyMeasurable).congr
      (Eventually.of_forall fun y => ?_)
    rw [Pi.mul_apply, ← mul_assoc, ← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one, one_mul]
  have htail : ∀ N : ℝ, 1 ≤ N → 2 * x ≤ N → ∀ R ≥ R₀, IntegrableOn (fun y => f y * (htK ν R x y : ℂ)) (Ioi N) ∧
      ‖∫ y in Ioi N, f y * (htK ν R x y : ℂ)‖ ≤ C * ∫ y in Ioi N, y⁻¹ * ‖f y‖ := fun N hN hNx R hR => by
    have hsub : Ioi N ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (by linarith)
    have hb : ∀ᵐ y ∂volume.restrict (Ioi N), ‖f y * (htK ν R x y : ℂ)‖ ≤ C * (y⁻¹ * ‖f y‖) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have h3 := hK R hR y (hNx.trans (le_of_lt hy))
      rw [norm_mul, norm_real, Real.norm_eq_abs]
      calc ‖f y‖ * |htK ν R x y| ≤ ‖f y‖ * (C / y) := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
        _ = _ := by ring
    have hi := (h1.mono_set (Ioi_subset_Ioi hN)).const_mul C
    refine ⟨Integrable.mono' hi ((hfm.mul (hKm R (hR₀.trans hR))).mono_measure (Measure.restrict_mono hsub le_rfl)) hb, ?_⟩
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le hi hb
  have hlim : Tendsto (fun N : ℝ => C * ∫ y in Ioi N, y⁻¹ * ‖f y‖) atTop (𝓝 0) := by
    have h3 := (intervalIntegral_tendsto_integral_Ioi 1 h1 tendsto_id).const_sub (∫ y in Ioi (1 : ℝ), y⁻¹ * ‖f y‖)
    rw [sub_self] at h3
    have h4 := h3.const_mul C
    rw [mul_zero] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [id, ← intervalIntegral.integral_Ioi_sub_Ioi h1 hN, sub_sub_cancel]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN, hN1, hN2, hN3⟩ := ((hlim.eventually (gt_mem_nhds (half_pos hε))).and ((eventually_ge_atTop 1).and
    ((eventually_ge_atTop (2 * x)).and (eventually_ge_atTop (x + δ))))).exists
  filter_upwards [Metric.tendsto_nhds.1 (hmain N hN3) _ (half_pos hε), eventually_ge_atTop R₀] with R hR1 hR2
  have hR0 : 0 ≤ R := hR₀.trans hR2
  obtain ⟨t1, t2⟩ := htail N hN1 hN2 R hR2
  have i2 := integrableOn_hankK hν le_rfl hx (hcut N) (hcutw N) hR0
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have i3 : IntegrableOn (fun y => f y * (htK ν R x y : ℂ)) (Ioc 0 N) :=
    (i2.mono_set Ioc_subset_Ioi_self).congr_fun (fun y hy => by beta_reduce; rw [indicator_of_mem hy]) measurableSet_Ioc
  have e1 : ∫ y in Ioi (0 : ℝ), (Ioc 0 N).indicator f y * (htK ν R x y : ℂ) = ∫ y in Ioc 0 N, f y * (htK ν R x y : ℂ) := by
    have e : (fun y => (Ioc 0 N).indicator f y * (htK ν R x y : ℂ)) = (Ioc 0 N).indicator fun y => f y * (htK ν R x y : ℂ) := by
      funext y
      by_cases hy : y ∈ Ioc 0 N
      · rw [indicator_of_mem hy, indicator_of_mem hy]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, zero_mul]
    rw [e, setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self]
  have e2 : ∫ y in Ioi (0 : ℝ), f y * ∫ t in (0 : ℝ)..R,
      ((√(x * t) : ℝ) : ℂ) * besselJ ν (x * t) * (((√(y * t) : ℝ) : ℂ) * besselJ ν (y * t)) =
      (∫ y in Ioc 0 N, f y * (htK ν R x y : ℂ)) + ∫ y in Ioi N, f y * (htK ν R x y : ℂ) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun y hy => by rw [hker R hR0 y hy], ← Ioc_union_Ioi_eq_Ioi hN0,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i3 t1]
  rw [e1, dist_eq_norm] at hR1
  rw [e2, dist_eq_norm, add_sub_right_comm]
  calc _ ≤ _ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hR1 (t2.trans_lt hN)
    _ = ε := add_halves ε

end Azurite.DLMF
