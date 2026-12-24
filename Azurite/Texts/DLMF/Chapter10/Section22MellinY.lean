/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Mellin
public import Azurite.Texts.DLMF.Chapter10.Section22SonineY

@[expose] public section

/-!
# DLMF §10.22(iv): Mellin transforms of `Y_ν`

**10.22.44** for `ν ∉ ℤ` is 10.22.43 and 10.2.3. For `ν = n ∈ ℤ` both sides are continuous in `ν`:
two integrations by parts on `(1, ∞)` turn the conditionally convergent integral into
`mellinYValue`, whose integrals converge absolutely, and the maximum modulus principle in `ν`
bounds `Y_ν(t)` by `Kt^{−|n|−δ}` on `(0, 1]` and by `K` on `[1, ∞)`, uniformly for `|ν − n| ≤ δ`
(`exists_besselY_near_int_bound`). **10.22.42** is `μ = 0`.
-/

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

namespace Azurite.DLMF

/-! ### `Y_ν` on the positive axis -/

theorem hasDerivAt_besselY_ofReal_sub (μ : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => besselY μ (t : ℂ))
      (besselY (μ - 1) t - μ / t * besselY μ t) t := by
  have h := (hasDerivAt_cylinderC_sub 0 1 μ (z := (t : ℂ))
    (Complex.ofReal_mem_slitPlane.2 ht)).comp_ofReal
  simpa only [← cylinderC_besselY] using h

theorem continuousAt_besselY_ofReal (μ : ℂ) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun t : ℝ => besselY μ (t : ℂ)) t :=
  (hasDerivAt_besselY_ofReal_sub μ ht).continuousAt

theorem continuousOn_cpow_mul_besselY (μ ν : ℂ) :
    ContinuousOn (fun t : ℝ => (t : ℂ) ^ μ * besselY ν t) (Ioi 0) := fun _ ht =>
  ((hasDerivAt_cpow_ofReal μ ht).continuousAt.mul
    (continuousAt_besselY_ofReal ν ht)).continuousWithinAt

/-- `‖Y_μ(t)‖ ≤ Kt^{−1/2}` for `t ≥ 1`. -/
theorem exists_norm_besselY_le_rpow (μ : ℂ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 1 ≤ t →
    ‖besselY μ (t : ℂ)‖ ≤ K * t ^ (-(1 / 2) : ℝ) := by
  have h1 : ∀ᶠ x : ℝ in atTop, ‖((√(π / 2) : ℝ) : ℂ) * (x : ℂ) ^ (1 / 2 : ℂ) * besselY μ x -
      Complex.sin (hankelOmega μ x)‖ < 1 := by
    have h := (dlmf_10_7_8 μ).2.mul_const (Real.exp |μ.im|)
    rw [zero_mul] at h
    filter_upwards [h.eventually_lt_const one_pos] with x hx
    rwa [div_mul_cancel₀ _ (Real.exp_pos _).ne'] at hx
  obtain ⟨T, hT⟩ := eventually_atTop.1 h1
  set K := 1 + Real.exp (π / 2 * |μ.im|) with hK
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := max T 1)).exists_bound_of_continuousOn
    (f := fun t : ℝ => besselY μ (t : ℂ)) (fun t ht =>
      (continuousAt_besselY_ofReal μ (one_pos.trans_le ht.1)).continuousWithinAt)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 ⟨le_rfl, le_max_right _ _⟩)
  have hsq : 1 ≤ √(π / 2) := by
    rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]
  refine ⟨K + M * (max T 1) ^ (1 / 2 : ℝ), by positivity, fun t ht => ?_⟩
  have ht0 : 0 < t := one_pos.trans_le ht
  have hpos : 0 < t ^ (1 / 2 : ℝ) := by positivity
  rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv, le_div_iff₀ hpos]
  rcases le_total t (max T 1) with h | h
  · have h2 : t ^ (1 / 2 : ℝ) ≤ (max T 1) ^ (1 / 2 : ℝ) := by gcongr
    calc _ ≤ M * (max T 1) ^ (1 / 2 : ℝ) := by gcongr; exact hM t ⟨ht, h⟩
      _ ≤ _ := by have : 0 ≤ K := by positivity
                  linarith
  · set A := ((√(π / 2) : ℝ) : ℂ) * (t : ℂ) ^ (1 / 2 : ℂ) * besselY μ t with hA
    have h2 : ‖A‖ ≤ K := by
      have a := hT t ((le_max_left _ _).trans h)
      have b := (norm_sin_cos_omega_le μ t).1
      have c := norm_add_le (A - Complex.sin (hankelOmega μ t)) (Complex.sin (hankelOmega μ t))
      rw [sub_add_cancel] at c
      linarith
    have h3 : ‖A‖ = √(π / 2) * t ^ (1 / 2 : ℝ) * ‖besselY μ t‖ := by
      rw [hA, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by positivity),
        norm_cpow_eq_rpow_re_of_pos ht0]
      norm_num
    rw [h3] at h2
    have h4 : 0 ≤ t ^ (1 / 2 : ℝ) * ‖besselY μ t‖ := by positivity
    have h5 : 0 ≤ M * (max T 1) ^ (1 / 2 : ℝ) := by positivity
    nlinarith

/-! ### Bounds uniform in the order -/

/-- `J_l` is bounded on `[1, ∞)` uniformly for `‖l‖ ≤ M` (Schläfli's integral 10.9.6). -/
theorem exists_norm_besselJ_order_le {M : ℝ} (hM : 0 ≤ M) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ l : ℂ, ‖l‖ ≤ M → ∀ x : ℝ, 1 ≤ x → ‖besselJ l (x : ℂ)‖ ≤ B := by
  set E := Real.exp (M * π)
  set A := ∫ t in Ioi (0 : ℝ), Real.exp (M * t - 1 * Real.sinh t)
  have hA : 0 ≤ A := setIntegral_nonneg measurableSet_Ioi fun _ _ => (Real.exp_pos _).le
  refine ⟨1 / π * (E * π) + E / π * A, by positivity, fun l hl x hx => ?_⟩
  have hx0 : 0 < x := one_pos.trans_le hx
  have him : |l.im| ≤ M := (abs_im_le_norm l).trans hl
  have hre : |l.re| ≤ M := (abs_re_le_norm l).trans hl
  rw [dlmf_10_9_6_real l hx0]
  have h1 : ‖∫ θ in (0 : ℝ)..π, Complex.cos (x * Real.sin θ - l * θ)‖ ≤ E * π := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π) (C := E)
      (f := fun θ : ℝ => Complex.cos (x * Real.sin θ - l * θ)) (fun θ hθ => by
        rw [uIoc_of_le Real.pi_pos.le] at hθ
        refine (norm_sin_cos_le_exp _).2.trans (Real.exp_le_exp.2 ?_)
        have : ((x : ℂ) * Real.sin θ - l * θ).im = -(l.im * θ) := by
          rw [← ofReal_mul]; simp
        rw [this, abs_neg, abs_mul, abs_of_pos hθ.1]
        exact mul_le_mul him hθ.2 hθ.1.le hM)
    rwa [sub_zero, abs_of_pos Real.pi_pos] at this
  have h2 : ‖∫ t in Ioi (0 : ℝ), cexp (-(x * Real.sinh t : ℝ) - l * t)‖ ≤ A := by
    refine norm_integral_le_of_norm_le (integrableOn_exp_mul_sub_sinh M one_pos) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_exp]
    refine Real.exp_le_exp.2 ?_
    have : (-((x * Real.sinh t : ℝ) : ℂ) - l * t).re = -(x * Real.sinh t) - l.re * t := by
      rw [sub_re, neg_re, ofReal_re]; simp
    rw [this]
    have h3 : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.2 (le_of_lt ht)
    have h4 : -l.re * t ≤ M * t :=
      mul_le_mul_of_nonneg_right ((neg_le_abs _).trans hre) (le_of_lt ht)
    nlinarith [mul_le_mul_of_nonneg_right hx h3]
  have h3 : ‖Complex.sin (l * π)‖ ≤ E := by
    refine (norm_sin_cos_le_exp _).1.trans (Real.exp_le_exp.2 ?_)
    rw [im_mul_ofReal, abs_mul, abs_of_pos Real.pi_pos]
    gcongr
  have hπ : ‖(π : ℂ)‖ = π := by rw [norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_div, norm_one, hπ]; gcongr
  · rw [norm_mul, norm_div, hπ]; gcongr

theorem ne_int_of_norm_sub_int {μ : ℂ} {n : ℤ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (h : ‖μ - n‖ = δ) (m : ℤ) : μ ≠ m := by
  intro hm
  rw [hm, ← Int.cast_sub, Complex.norm_intCast] at h
  have h1 : (0 : ℝ) < |((m - n : ℤ) : ℝ)| := h ▸ hδ
  have h2 : |((m - n : ℤ) : ℝ)| < 1 := h ▸ hδ1
  have h3 : |m - n| < 1 := by exact_mod_cast h2
  have h4 : 0 < |m - n| := by exact_mod_cast h1
  omega

/-- The maximum modulus principle in the order: `Y_μ(z)` near `n ∈ ℤ` is bounded by the values of
`J` on the circle `|l ∓ n| = δ`. -/
theorem exists_norm_besselY_le_of_circle (n : ℤ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, z ≠ 0 → ∀ G : ℝ,
      (∀ l : ℂ, ‖l‖ ≤ |(n : ℝ)| + 1 → |l.re| ≤ |(n : ℝ)| + δ → ‖besselJ l z‖ ≤ G) →
      ∀ μ : ℂ, ‖μ - n‖ ≤ δ → ‖besselY μ z‖ ≤ K * G := by
  obtain ⟨μ₀, hμ₀, hmin⟩ := (isCompact_sphere (n : ℂ) δ).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hδ.le) (f := fun μ => ‖Complex.sin (μ * π)‖) (by fun_prop)
  have hsin : ∀ μ : ℂ, ‖μ - n‖ = δ → Complex.sin (μ * π) ≠ 0 := fun μ hμ =>
    (sin_mul_pi_ne_zero_iff μ).2 (ne_int_of_norm_sub_int hδ hδ1 hμ)
  have hμ₀' : ‖μ₀ - n‖ = δ := by simpa [dist_eq_norm] using hμ₀
  set m := ‖Complex.sin (μ₀ * π)‖
  have hm : 0 < m := norm_pos_iff.2 (hsin μ₀ hμ₀')
  set E := Real.exp ((|(n : ℝ)| + 1) * π)
  refine ⟨(E + 1) / m, by positivity, fun z hz G hG μ hμ => ?_⟩
  have hcirc : ∀ μ ∈ frontier (ball (n : ℂ) δ), ‖besselY μ z‖ ≤ (E + 1) / m * G := by
    intro μ hμ
    rw [frontier_ball _ hδ.ne', mem_sphere_iff_norm] at hμ
    have hmle : m ≤ ‖Complex.sin (μ * π)‖ := hmin (by simpa [dist_eq_norm] using hμ)
    have hnorm : ‖μ‖ ≤ |(n : ℝ)| + 1 := by
      have := norm_add_le (μ - n) n
      rw [sub_add_cancel, hμ, Complex.norm_intCast] at this
      linarith
    have hre : |μ.re| ≤ |(n : ℝ)| + δ := by
      have h1 := abs_re_le_norm (μ - n)
      rw [hμ, sub_re, intCast_re] at h1
      have := abs_add_le (μ.re - n) n
      rw [sub_add_cancel] at this
      linarith
    have h1 := hG μ hnorm hre
    have h2 := hG (-μ) (by rwa [norm_neg]) (by rwa [neg_re, abs_neg])
    have hG0 : 0 ≤ G := (norm_nonneg _).trans h1
    have h3 : ‖Complex.cos (μ * π)‖ ≤ E := by
      refine (norm_sin_cos_le_exp _).2.trans (Real.exp_le_exp.2 ?_)
      rw [im_mul_ofReal, abs_mul, abs_of_pos Real.pi_pos]
      gcongr
      exact (abs_im_le_norm μ).trans hnorm
    rw [dlmf_10_2_3 (ne_int_of_norm_sub_int hδ hδ1 hμ), norm_div,
      div_le_iff₀ (hm.trans_le hmle)]
    calc ‖besselJ μ z * Complex.cos (μ * π) - besselJ (-μ) z‖ ≤ G * E + G := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul]
          gcongr
      _ = (E + 1) / m * G * m := by field_simp
      _ ≤ _ := by gcongr
  have hd : Differentiable ℂ fun μ : ℂ => besselY μ z := dlmf_10_2_3_entire_nu hz
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd.diffContOnCl hcirc
    (by rw [closure_ball _ hδ.ne']; simpa [dist_eq_norm] using hμ)

/-- `‖Y_μ(t)‖ ≤ Kt^{−|n|−δ}` on `(0, 1]` and `‖Y_μ(t)‖ ≤ K` on `[1, ∞)`, uniformly for
`‖μ − n‖ ≤ δ`. -/
theorem exists_besselY_near_int_bound (n : ℤ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ μ : ℂ, ‖μ - n‖ ≤ δ →
      (∀ t ∈ Ioc (0 : ℝ) 1, ‖besselY μ (t : ℂ)‖ ≤ K * t ^ (-|(n : ℝ)| - δ)) ∧
      ∀ t : ℝ, 1 ≤ t → ‖besselY μ (t : ℂ)‖ ≤ K := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_besselY_le_of_circle n hδ hδ1
  obtain ⟨A, hA0, hA⟩ := exists_besselJ_mul_ofReal_bound (z := 1) one_ne_zero
    (ρ := |(n : ℝ)| + 1) (by positivity)
  obtain ⟨B, hB0, hB⟩ := exists_norm_besselJ_order_le (M := |(n : ℝ)| + 1) (by positivity)
  refine ⟨K * A + K * B, by positivity, fun μ hμ => ⟨fun t ht => ?_, fun t ht => ?_⟩⟩
  · have hp : 0 < t ^ (-|(n : ℝ)| - δ) := Real.rpow_pos_of_pos ht.1 _
    have h := hK t (ofReal_ne_zero.2 ht.1.ne') (A * t ^ (-|(n : ℝ)| - δ)) (fun l hl hre => by
      have := hA l hl t ht.1 ht.2
      rw [one_mul] at this
      refine this.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 ?_) hA0)
      linarith [neg_abs_le l.re]) μ hμ
    refine h.trans ?_
    nlinarith [mul_nonneg (mul_nonneg hK0 hB0) hp.le]
  · have h := hK t (ofReal_ne_zero.2 (one_pos.trans_le ht).ne') B
      (fun l hl _ => hB l hl t ht) μ hμ
    linarith [mul_nonneg hK0 hA0]

/-! ### Integration by parts on `(1, ∞)` -/

/-- `∫₁^R t^μY_ν = R^μY_{ν+1}(R) − Y_{ν+1}(1) + (ν + 1 − μ)∫₁^R t^{μ−1}Y_{ν+1}`. -/
theorem integral_one_cpow_mul_besselY_by_parts (μ ν : ℂ) {R : ℝ} (hR : 1 ≤ R) :
    ∫ t in (1 : ℝ)..R, (t : ℂ) ^ μ * besselY ν t = (R : ℂ) ^ μ * besselY (ν + 1) R -
      besselY (ν + 1) 1 + (ν + 1 - μ) * ∫ t in (1 : ℝ)..R, (t : ℂ) ^ (μ - 1) * besselY (ν + 1) t := by
  have hpos : ∀ t ∈ uIcc 1 R, 0 < t := fun t ht => by
    rw [uIcc_of_le hR] at ht; exact one_pos.trans_le ht.1
  have hd : ∀ t ∈ uIcc 1 R, HasDerivAt (fun t : ℝ => (t : ℂ) ^ μ * besselY (ν + 1) t)
      ((t : ℂ) ^ μ * besselY ν t - (ν + 1 - μ) * ((t : ℂ) ^ (μ - 1) * besselY (ν + 1) t)) t := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (hpos t ht).ne'
    refine ((hasDerivAt_cpow_ofReal μ (hpos t ht)).mul
      (hasDerivAt_besselY_ofReal_sub (ν + 1) (hpos t ht))).congr_deriv ?_
    rw [cpow_sub _ _ ht0, cpow_one, add_sub_cancel_right]
    field_simp
    ring
  have i1 : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ μ * besselY ν t) volume 1 R :=
    ((continuousOn_cpow_mul_besselY μ ν).mono hpos).intervalIntegrable
  have i2 : IntervalIntegrable (fun t : ℝ => (ν + 1 - μ) * ((t : ℂ) ^ (μ - 1) *
      besselY (ν + 1) t)) volume 1 R :=
    (((continuousOn_cpow_mul_besselY (μ - 1) (ν + 1)).mono hpos).intervalIntegrable).const_mul _
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (i1.sub i2)
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul, ofReal_one,
    one_cpow, one_mul] at this
  linear_combination this

/-- The value of `∫₀^∞ t^μY_ν` after two integrations by parts on `(1, ∞)`. -/
noncomputable def mellinYValue (μ ν : ℂ) : ℂ :=
  (∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ μ * besselY ν t) - besselY (ν + 1) 1 +
    (ν + 1 - μ) * (-besselY (ν + 2) 1 +
      (ν + 3 - μ) * ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (μ - 2) * besselY (ν + 2) t)

theorem tendsto_integral_cpow_mul_besselY {μ ν : ℂ} (hμ : μ.re < 1 / 2)
    (hi : IntegrableOn (fun t : ℝ => (t : ℂ) ^ μ * besselY ν t) (Ioc 0 1)) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, (t : ℂ) ^ μ * besselY ν t) atTop
      (𝓝 (mellinYValue μ ν)) := by
  obtain ⟨K1, -, hK1⟩ := exists_norm_besselY_le_rpow (ν + 1)
  obtain ⟨K2, hK20, hK2⟩ := exists_norm_besselY_le_rpow (ν + 2)
  have hint : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (μ - 2) * besselY (ν + 2) t) (Ioi 1) :=
    integrableOn_Ioi_cpow_mul_of_decay (fun t ht =>
      (continuousAt_besselY_ofReal (ν + 2) ht).continuousWithinAt) hK20 hK2
      (by simp; linarith) one_pos
  have l1 := tendsto_cpow_mul_of_decay hK1 hμ
  have l2 := tendsto_cpow_mul_of_decay hK2 (μ := μ - 1) (by simp; linarith)
  have l3 := intervalIntegral_tendsto_integral_Ioi 1 hint tendsto_id
  have h := ((l1.sub_const (besselY (ν + 1) 1)).add (((l2.sub_const (besselY (ν + 2) 1)).add
    (l3.const_mul (ν + 3 - μ))).const_mul (ν + 1 - μ))).const_add
      (∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ μ * besselY ν t)
  have hval : (∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ μ * besselY ν t) + (0 - besselY (ν + 1) 1 +
      (ν + 1 - μ) * (0 - besselY (ν + 2) 1 +
        (ν + 3 - μ) * ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (μ - 2) * besselY (ν + 2) t)) =
      mellinYValue μ ν := by rw [mellinYValue]; ring
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  have hR0 : (0 : ℝ) < 1 := one_pos
  have i1 : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ μ * besselY ν t) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hi
  have i2 : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ μ * besselY ν t) volume 1 R :=
    ((continuousOn_cpow_mul_besselY μ ν).mono fun t ht => by
      rw [uIcc_of_le hR] at ht; exact one_pos.trans_le ht.1).intervalIntegrable
  have p2 := integral_one_cpow_mul_besselY_by_parts (μ - 1) (ν + 1) hR
  rw [show ν + 1 + 1 = ν + 2 by ring, show ν + 2 - (μ - 1) = ν + 3 - μ by ring,
    show μ - 1 - 1 = μ - 2 by ring] at p2
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_of_le zero_le_one, integral_one_cpow_mul_besselY_by_parts μ ν hR, p2]
  simp only [id]

/-! ### DLMF 10.22.44 and 10.22.42 -/

/-- The right-hand side of 10.22.44. -/
noncomputable def mellinYRhs (μ ν : ℂ) : ℂ :=
  2 ^ μ / π * Gamma (1 / 2 * μ + 1 / 2 * ν + 1 / 2) * Gamma (1 / 2 * μ - 1 / 2 * ν + 1 / 2) *
    Complex.sin ((1 / 2 * μ - 1 / 2 * ν) * π)

theorem re_half_combo (a b : ℂ) : (1 / 2 * a + 1 / 2 * b + 1 / 2).re = (a.re + b.re + 1) / 2 := by
  rw [show 1 / 2 * a + 1 / 2 * b + 1 / 2 = ((1 / 2 : ℝ) : ℂ) * (a + b + 1) by push_cast; ring,
    re_ofReal_mul]
  simp; ring

theorem re_half_combo_sub (a b : ℂ) :
    (1 / 2 * a - 1 / 2 * b + 1 / 2).re = (a.re - b.re + 1) / 2 := by
  have := re_half_combo a (-b)
  rw [mul_neg, ← sub_eq_add_neg, neg_re] at this
  rw [this]; ring

/-- `1/Γ(1 − s) = Γ(s) sin(πs)/π` for `ℜs > 0`. -/
theorem inv_Gamma_one_sub_eq {s : ℂ} (hs : 0 < s.re) :
    (Gamma (1 - s))⁻¹ = Gamma s * Complex.sin (π * s) / π := by
  have h := Complex.Gamma_mul_Gamma_one_sub s
  have hG := Gamma_ne_zero_of_re_pos hs
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  by_cases h0 : Complex.sin (π * s) = 0
  · rw [h0, div_zero] at h
    rw [(mul_eq_zero.1 h).resolve_left hG, h0]; simp
  · have h1 : Gamma (1 - s) ≠ 0 := by
      intro e; rw [e, mul_zero] at h
      exact div_ne_zero hπ h0 h.symm
    rw [inv_eq_one_div, div_eq_div_iff h1 hπ]
    rw [eq_div_iff h0] at h
    linear_combination -h

theorem dlmf_10_22_44_of_not_int {μ ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) (h1 : -1 < (μ + ν).re)
    (h2 : -1 < (μ - ν).re) (hμ : μ.re < 1 / 2) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, (t : ℂ) ^ μ * besselY ν t) atTop
      (𝓝 (mellinYRhs μ ν)) := by
  have h2' : -1 < (μ + -ν).re := by rwa [← sub_eq_add_neg]
  have l1 := (dlmf_10_22_43 h1 hμ).const_mul (Complex.cos (ν * π) / Complex.sin (ν * π))
  have l2 := (dlmf_10_22_43 h2' hμ).const_mul (-1 / Complex.sin (ν * π))
  have hs := (sin_mul_pi_ne_zero_iff ν).2 hν
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hval : Complex.cos (ν * π) / Complex.sin (ν * π) * (2 ^ μ *
      Gamma (1 / 2 * ν + 1 / 2 * μ + 1 / 2) / Gamma (1 / 2 * ν - 1 / 2 * μ + 1 / 2)) +
      -1 / Complex.sin (ν * π) * (2 ^ μ * Gamma (1 / 2 * -ν + 1 / 2 * μ + 1 / 2) /
        Gamma (1 / 2 * -ν - 1 / 2 * μ + 1 / 2)) = mellinYRhs μ ν := by
    set A := 1 / 2 * μ + 1 / 2 * ν + 1 / 2 with hA
    set B := 1 / 2 * μ - 1 / 2 * ν + 1 / 2 with hB
    have hAre : 0 < A.re := by rw [hA, re_half_combo]; rw [add_re] at h1; linarith
    have hBre : 0 < B.re := by rw [hB, re_half_combo_sub]; rw [sub_re] at h2; linarith
    rw [show 1 / 2 * ν + 1 / 2 * μ + 1 / 2 = A by rw [hA]; ring,
      show 1 / 2 * ν - 1 / 2 * μ + 1 / 2 = 1 - B by rw [hB]; ring,
      show 1 / 2 * -ν + 1 / 2 * μ + 1 / 2 = B by rw [hB]; ring,
      show 1 / 2 * -ν - 1 / 2 * μ + 1 / 2 = 1 - A by rw [hA]; ring,
      div_eq_mul_inv _ (Gamma (1 - B)), div_eq_mul_inv _ (Gamma (1 - A)),
      inv_Gamma_one_sub_eq hAre, inv_Gamma_one_sub_eq hBre, mellinYRhs, ← hA, ← hB]
    set y := (1 / 2 * μ - 1 / 2 * ν) * π with hy
    have e1 : Complex.sin (π * B) = Complex.cos y := by
      rw [← Complex.sin_add_pi_div_two]; congr 1; rw [hB, hy]; ring
    have e2 : Complex.sin (π * A) = Complex.cos y * Complex.cos (ν * π) -
        Complex.sin y * Complex.sin (ν * π) := by
      rw [← Complex.cos_add, ← Complex.sin_add_pi_div_two]; congr 1; rw [hA, hy]; ring
    rw [e1, e2]
    field_simp
    ring
  rw [← hval]
  refine (l1.add l2).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((intervalIntegrable_cpow_mul_besselJ h1 hR).const_mul _)
      ((intervalIntegrable_cpow_mul_besselJ h2' hR).const_mul _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [besselY_eq_of_not_int hν]; ring

/-- `t^μY_ν(t)` is integrable on `(0, 1]` for `ℜ(μ ± ν) > −1`. -/
theorem integrableOn_Ioc_cpow_mul_besselY {μ ν : ℂ} (h1 : -1 < (μ + ν).re)
    (h2 : -1 < (μ - ν).re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ μ * besselY ν t) (Ioc 0 1) := by
  by_cases hν : ∃ n : ℤ, ν = n
  · obtain ⟨n, rfl⟩ := hν
    rw [add_re, intCast_re] at h1
    rw [sub_re, intCast_re] at h2
    have hn : -1 < μ.re - |(n : ℝ)| := by
      rcases abs_cases (n : ℝ) with h | h <;> linarith [h.1]
    set δ := min (1 / 2) ((μ.re - |(n : ℝ)| + 1) / 2) with hδd
    have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hδ2 : δ ≤ (μ.re - |(n : ℝ)| + 1) / 2 := min_le_right _ _
    obtain ⟨K, hK0, hK⟩ := exists_besselY_near_int_bound n hδ hδ1
    have hb := (hK n (by simpa using hδ.le)).1
    have hg : IntegrableOn (fun t : ℝ => K * t ^ (μ.re + (-|(n : ℝ)| - δ))) (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
    refine Integrable.mono' hg (((continuousOn_cpow_mul_besselY μ n).mono
      Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 := ht.1
    rw [norm_mul, norm_cpow_ofReal_pos ht.1, Real.rpow_add ht.1]
    calc _ ≤ t ^ μ.re * (K * t ^ (-|(n : ℝ)| - δ)) := by gcongr; exact hb t ht
      _ = _ := by ring
  · push Not at hν
    rw [sub_eq_add_neg] at h2
    have i := ((intervalIntegrable_cpow_mul_besselJ h1 zero_le_one).const_mul
      (Complex.cos (ν * π) / Complex.sin (ν * π))).add
      ((intervalIntegrable_cpow_mul_besselJ h2 zero_le_one).const_mul (-1 / Complex.sin (ν * π)))
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 i).congr_fun
      (fun t _ => ?_) measurableSet_Ioc
    rw [besselY_eq_of_not_int hν]
    simp only [Pi.add_apply]; ring

/-- **DLMF 10.22.44**: `∫₀^∞ t^μY_ν(t)dt = π^{−1}2^μΓ(½μ + ½ν + ½)Γ(½μ − ½ν + ½) sin((½μ − ½ν)π)`
for `ℜ(μ ± ν) > −1`, `ℜμ < ½` (the limit of `∫₀^R`). -/
theorem dlmf_10_22_44 {μ ν : ℂ} (h1 : -1 < (μ + ν).re) (h2 : -1 < (μ - ν).re)
    (hμ : μ.re < 1 / 2) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, (t : ℂ) ^ μ * besselY ν t) atTop
      (𝓝 (2 ^ μ / π * Gamma (1 / 2 * μ + 1 / 2 * ν + 1 / 2) *
        Gamma (1 / 2 * μ - 1 / 2 * ν + 1 / 2) * Complex.sin ((1 / 2 * μ - 1 / 2 * ν) * π))) := by
  by_cases hν : ∃ n : ℤ, ν = n
  swap
  · push Not at hν; exact dlmf_10_22_44_of_not_int hν h1 h2 hμ
  obtain ⟨n, rfl⟩ := hν
  have hi := integrableOn_Ioc_cpow_mul_besselY h1 h2
  have hlim := tendsto_integral_cpow_mul_besselY hμ hi
  suffices hs : mellinYValue μ n = mellinYRhs μ n by rw [hs] at hlim; exact hlim
  rw [add_re, intCast_re] at h1
  rw [sub_re, intCast_re] at h2
  have hn : -1 < μ.re - |(n : ℝ)| := by
    rcases abs_cases (n : ℝ) with h | h <;> linarith [h.1]
  set δ := min (1 / 2) ((μ.re - |(n : ℝ)| + 1) / 2) with hδd
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ2 : δ ≤ (μ.re - |(n : ℝ)| + 1) / 2 := min_le_right _ _
  -- the approximating orders
  set s : ℕ → ℝ := fun k => δ * (1 / ((k : ℝ) + 1)) with hsd
  have hs0 : ∀ k, 0 < s k := fun k => by positivity
  have hs1 : ∀ k, s k ≤ δ := fun k => by
    have : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    exact mul_le_of_le_one_right hδ.le this
  have hs : Tendsto s atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
    rw [mul_zero] at this
    exact this
  set ν : ℕ → ℂ := fun k => n + s k with hνd
  have hνl : Tendsto ν atTop (𝓝 (n : ℂ)) := by
    have := ((continuous_ofReal.tendsto 0).comp hs).const_add (n : ℂ)
    rw [ofReal_zero, add_zero] at this
    exact this
  have hνn : ∀ k, ‖ν k - n‖ = s k := fun k => by
    simp only [hνd]; rw [add_sub_cancel_left, norm_real, Real.norm_of_nonneg (hs0 k).le]
  have hνint : ∀ k, ∀ m : ℤ, ν k ≠ m := fun k =>
    ne_int_of_norm_sub_int (hs0 k) ((hs1 k).trans_lt hδ1) (hνn k)
  have hνre : ∀ k, (ν k).re = n + s k := fun k => by simp [hνd]
  have c1 : ∀ k, -1 < (μ + ν k).re := fun k => by
    rw [add_re, hνre]; linarith [hs0 k]
  have c2 : ∀ k, -1 < (μ - ν k).re := fun k => by
    rw [sub_re, hνre]; linarith [hs1 k, le_abs_self (n : ℝ)]
  have heq : ∀ k, mellinYValue μ (ν k) = mellinYRhs μ (ν k) := fun k =>
    tendsto_nhds_unique (tendsto_integral_cpow_mul_besselY hμ
      (integrableOn_Ioc_cpow_mul_besselY (c1 k) (c2 k)))
      (dlmf_10_22_44_of_not_int (hνint k) (c1 k) (c2 k) hμ)
  have hYc : ∀ (c : ℂ) (t : ℝ), 0 < t →
      Tendsto (fun k => besselY (ν k + c) (t : ℂ)) atTop (𝓝 (besselY (n + c) t)) := fun c t ht =>
    ((dlmf_10_2_3_entire_nu (ofReal_ne_zero.2 ht.ne')).continuous.tendsto _).comp
      (hνl.add_const c)
  -- the right side
  have hR : Tendsto (fun k => mellinYRhs μ (ν k)) atTop (𝓝 (mellinYRhs μ n)) := by
    have hc : ContinuousAt (mellinYRhs μ) n := by
      have g1 : ContinuousAt (fun x : ℂ => Gamma (1 / 2 * μ + 1 / 2 * x + 1 / 2)) n := by
        refine ContinuousAt.comp (g := Gamma) ?_ (by fun_prop)
        refine (Complex.differentiableAt_Gamma _ fun m e => ?_).continuousAt
        have := congrArg re e
        rw [re_half_combo, intCast_re, neg_re, natCast_re] at this
        linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      have g2 : ContinuousAt (fun x : ℂ => Gamma (1 / 2 * μ - 1 / 2 * x + 1 / 2)) n := by
        refine ContinuousAt.comp (g := Gamma) ?_ (by fun_prop)
        refine (Complex.differentiableAt_Gamma _ fun m e => ?_).continuousAt
        have := congrArg re e
        rw [re_half_combo_sub, intCast_re, neg_re, natCast_re] at this
        linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      exact ((continuousAt_const.mul g1).mul g2).mul (by fun_prop)
    exact hc.tendsto.comp hνl
  -- the left side
  have hL : Tendsto (fun k => mellinYValue μ (ν k)) atTop (𝓝 (mellinYValue μ n)) := by
    obtain ⟨K, hK0, hK⟩ := exists_besselY_near_int_bound n hδ hδ1
    obtain ⟨K', hK'0, hK'⟩ := exists_besselY_near_int_bound (n + 2) hδ hδ1
    have t1 : Tendsto (fun k => ∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ μ * besselY (ν k) t) atTop
        (𝓝 (∫ t in Ioc (0 : ℝ) 1, (t : ℂ) ^ μ * besselY n t)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun t : ℝ => K * t ^ (μ.re + (-|(n : ℝ)| - δ))) (fun k =>
          ((continuousOn_cpow_mul_besselY μ (ν k)).mono
            Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _) (fun k => ?_) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have ht0 := ht.1
        rw [norm_mul, norm_cpow_ofReal_pos ht.1, Real.rpow_add ht.1]
        calc _ ≤ t ^ μ.re * (K * t ^ (-|(n : ℝ)| - δ)) := by
              gcongr; exact (hK (ν k) ((hνn k).trans_le (hs1 k))).1 t ht
          _ = _ := by ring
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have := hYc 0 t ht.1
        simp only [add_zero] at this
        exact this.const_mul _
    have t2 : Tendsto (fun k => ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (μ - 2) * besselY (ν k + 2) t) atTop
        (𝓝 (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (μ - 2) * besselY (n + 2) t)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun t : ℝ => K' * t ^ (μ.re - 2)) (fun k =>
          ((continuousOn_cpow_mul_besselY (μ - 2) (ν k + 2)).mono
            (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi)
        ((integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _) (fun k => ?_) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := one_pos.trans ht
        rw [norm_mul, norm_cpow_ofReal_pos ht0, mul_comm, show (μ - 2).re = μ.re - 2 by simp]
        gcongr
        refine (hK' (ν k + 2) ?_).2 t (le_of_lt ht)
        push_cast
        rw [add_sub_add_right_eq_sub]
        exact (hνn k).trans_le (hs1 k)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact (hYc 2 t (one_pos.trans ht)).const_mul _
    have y1 := hYc 1 1 one_pos
    have y2 := hYc 2 1 one_pos
    rw [ofReal_one] at y1 y2
    exact (t1.sub y1).add (((hνl.add_const 1).sub_const μ).mul
      (y2.neg.add (((hνl.add_const 3).sub_const μ).mul t2)))
  exact tendsto_nhds_unique (hL.congr heq) hR

/-- **DLMF 10.22.42**: `∫₀^∞ Y_ν(t)dt = −tan(½νπ)` for `|ℜν| < 1`. -/
theorem dlmf_10_22_42 {ν : ℂ} (hν : |ν.re| < 1) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, besselY ν t) atTop
      (𝓝 (-Complex.tan (1 / 2 * ν * π))) := by
  rw [abs_lt] at hν
  have h := dlmf_10_22_44 (μ := 0) (ν := ν) (by simp; linarith) (by simp; linarith) (by norm_num)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hr := Complex.Gamma_mul_Gamma_one_sub (1 / 2 * ν + 1 / 2)
  rw [show 1 - (1 / 2 * ν + 1 / 2) = 1 / 2 - 1 / 2 * ν by ring,
    show (π : ℂ) * (1 / 2 * ν + 1 / 2) = 1 / 2 * ν * π + π / 2 by ring,
    Complex.sin_add_pi_div_two] at hr
  have hval : (2 : ℂ) ^ (0 : ℂ) / π * Gamma (1 / 2 * 0 + 1 / 2 * ν + 1 / 2) *
      Gamma (1 / 2 * 0 - 1 / 2 * ν + 1 / 2) * Complex.sin ((1 / 2 * 0 - 1 / 2 * ν) * π) =
      -Complex.tan (1 / 2 * ν * π) := by
    rw [cpow_zero, show (1 / 2 : ℂ) * 0 + 1 / 2 * ν + 1 / 2 = 1 / 2 * ν + 1 / 2 by ring,
      show (1 / 2 : ℂ) * 0 - 1 / 2 * ν + 1 / 2 = 1 / 2 - 1 / 2 * ν by ring,
      show ((1 / 2 : ℂ) * 0 - 1 / 2 * ν) * π = -(1 / 2 * ν * π) by ring, Complex.sin_neg,
      mul_assoc (1 / (π : ℂ)), hr, Complex.tan_eq_sin_div_cos]
    field_simp
  rw [hval] at h
  simpa only [cpow_zero, one_mul] using h

end Azurite.DLMF
