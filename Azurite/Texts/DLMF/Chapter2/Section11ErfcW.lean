/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter2.Section11ErfcStokes

@[expose] public section

/-!
# The quadratic change of variable `½w² = τ − ln τ − 1`

Olver (1991a, (3.1)–(3.2)). Here `w(τ) = (τ − 1)(2Q(τ))^{1/2}` with
`Q = (τ − ln τ − 1)/(τ − 1)²` extended analytically to `τ = 1` (`stokesQ1`, built with `dslope`),
so that `w` is analytic near the positive axis, `w² = 2(τ − ln τ − 1)` (`stokesW_sq`),
`w w′ = 1 − 1/τ` (`stokesW_mul_deriv`) and `w′(1) = 1`.
-/

open Complex Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-- `τ − ln τ − 1`. -/
noncomputable def stokesLf (τ : ℂ) : ℂ := τ - Complex.log τ - 1

/-- `Q(τ) = (τ − ln τ − 1)/(τ − 1)²`, analytic at `τ = 1`. -/
noncomputable def stokesQ1 : ℂ → ℂ := dslope (dslope stokesLf 1) 1

/-- `w(τ) = (τ − 1)(2Q(τ))^{1/2}`, the variable of `½w² = τ − ln τ − 1`. -/
noncomputable def stokesW (τ : ℂ) : ℂ := (τ - 1) * (2 * stokesQ1 τ) ^ (2⁻¹ : ℂ)

/-- The right half-plane. -/
def stokesRhp : Set ℂ := {τ | 0 < τ.re}

theorem isOpen_stokesRhp : IsOpen stokesRhp := isOpen_lt continuous_const continuous_re

theorem one_mem_stokesRhp : (1 : ℂ) ∈ stokesRhp := by show (0 : ℝ) < (1 : ℂ).re; simp

theorem mem_slitPlane_of_stokesRhp {τ : ℂ} (h : τ ∈ stokesRhp) : τ ∈ slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl h)

theorem hasDerivAt_stokesLf {τ : ℂ} (h : τ ∈ stokesRhp) :
    HasDerivAt stokesLf (1 - τ⁻¹) τ := by
  have h1 := ((hasDerivAt_id τ).sub (Complex.hasDerivAt_log (mem_slitPlane_of_stokesRhp h))).sub_const 1
  unfold stokesLf
  convert h1 using 1
  funext x; rfl

theorem differentiableOn_stokesLf : DifferentiableOn ℂ stokesLf stokesRhp :=
  fun _ h => (hasDerivAt_stokesLf h).differentiableAt.differentiableWithinAt

theorem stokesLf_one : stokesLf 1 = 0 := by simp [stokesLf]

theorem dslope_stokesLf_one : dslope stokesLf 1 1 = 0 := by
  rw [dslope_same, (hasDerivAt_stokesLf one_mem_stokesRhp).deriv]; simp

theorem differentiableOn_stokesQ1 : DifferentiableOn ℂ stokesQ1 stokesRhp := by
  have h1 : stokesRhp ∈ 𝓝 (1 : ℂ) := isOpen_stokesRhp.mem_nhds one_mem_stokesRhp
  exact (differentiableOn_dslope h1).mpr ((differentiableOn_dslope h1).mpr differentiableOn_stokesLf)

theorem stokesLf_eq (τ : ℂ) : stokesLf τ = (τ - 1) ^ 2 * stokesQ1 τ := by
  have h1 := sub_smul_dslope stokesLf 1 τ
  have h2 := sub_smul_dslope (dslope stokesLf 1) 1 τ
  rw [stokesLf_one, sub_zero, smul_eq_mul] at h1
  rw [dslope_stokesLf_one, sub_zero, smul_eq_mul] at h2
  rw [← h1, ← h2, stokesQ1]; ring

theorem stokesQ1_of_ne {τ : ℂ} (h : τ ≠ 1) : stokesQ1 τ = stokesLf τ / (τ - 1) ^ 2 := by
  rw [stokesLf_eq τ]; field_simp [sub_ne_zero.mpr h]

/-- `τ − ln τ − 1` on the positive axis. -/
theorem stokesLf_ofReal {x : ℝ} (hx : 0 < x) : stokesLf x = ((x - Real.log x - 1 : ℝ) : ℂ) := by
  simp [stokesLf, Complex.ofReal_log hx.le]

theorem real_lf_pos {x : ℝ} (hx : 0 < x) (h1 : x ≠ 1) : 0 < x - Real.log x - 1 := by
  have := Real.log_lt_sub_one_of_pos hx h1; linarith

/-- `Q(1) = 1/2`, from `|ln(1 + t) − t + t²/2| ≤ |t|³/(1 − |t|)`. -/
theorem stokesQ1_one : stokesQ1 1 = 1 / 2 := by
  have hc : ContinuousAt stokesQ1 1 :=
    (differentiableOn_stokesQ1.differentiableAt (isOpen_stokesRhp.mem_nhds one_mem_stokesRhp)).continuousAt
  have h1 : Tendsto (fun t : ℝ => stokesQ1 ((1 + t : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 (stokesQ1 1)) := by
    have : Tendsto (fun t : ℝ => ((1 + t : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 1) := by
      have h := ((by fun_prop : Continuous fun t : ℝ => ((1 + t : ℝ) : ℂ)).tendsto 0)
      simpa using h.mono_left nhdsWithin_le_nhds
    exact hc.tendsto.comp this
  have h2 : Tendsto (fun t : ℝ => stokesQ1 ((1 + t : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun t : ℝ => 2 * |t|) (𝓝[≠] 0) (𝓝 0) := by
      have h := ((by fun_prop : Continuous fun t : ℝ => 2 * |t|).tendsto 0)
      simpa using h.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 ∧ |t| < 1 / 2 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))] with t h1 h2
      exact ⟨h1, by simpa [Real.dist_eq] using h2⟩
    filter_upwards [hev] with t ht
    obtain ⟨ht0, ht1⟩ := ht
    have hpos : (0 : ℝ) < 1 + t := by linarith [neg_abs_le t]
    have hne : ((1 + t : ℝ) : ℂ) ≠ 1 := by
      intro h; apply ht0; have := congrArg Complex.re h; simp at this; linarith
    rw [stokesQ1_of_ne hne, stokesLf_ofReal hpos]
    have hs : ∑ i ∈ Finset.range 2, (-t) ^ (i + 1) / ((i : ℝ) + 1) = -t + t ^ 2 / 2 := by
      simp [Finset.sum_range_succ]; ring
    have hlog := Real.abs_log_sub_add_sum_range_le (x := -t) (by rw [abs_neg]; linarith) 2
    rw [hs, sub_neg_eq_add, abs_neg] at hlog
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0
    have e : ((1 + t - Real.log (1 + t) - 1 : ℝ) : ℂ) / (((1 + t : ℝ) : ℂ) - 1) ^ 2 - 1 / 2 =
        (((t - Real.log (1 + t) - t ^ 2 / 2) / t ^ 2 : ℝ) : ℂ) := by
      have h1t : (((1 + t : ℝ) : ℂ) - 1) = (t : ℂ) := by push_cast; ring
      rw [h1t]; push_cast; field_simp; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0:ℝ) < t ^ 2)]
    rw [div_le_iff₀ (by positivity)]
    have ht2 : |t| ^ (2 + 1) / (1 - |t|) ≤ 2 * |t| * t ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have : |t| ^ (2 + 1) = |t| * t ^ 2 := by rw [pow_succ, sq_abs]; ring
      rw [this]
      have hx : 0 ≤ |t| * t ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * (1 - |t|) by linarith) hx]
    calc |t - Real.log (1 + t) - t ^ 2 / 2| = |-t + t ^ 2 / 2 + Real.log (1 + t)| := by
          rw [← abs_neg]; congr 1; ring
      _ ≤ |t| ^ (2 + 1) / (1 - |t|) := hlog
      _ ≤ 2 * |t| * t ^ 2 := ht2
  exact tendsto_nhds_unique h1 h2

/-- On the positive axis `Q` is real and positive. -/
theorem stokesQ1_ofReal {x : ℝ} (hx : 0 < x) : ∃ q : ℝ, 0 < q ∧ stokesQ1 x = q := by
  by_cases h1 : x = 1
  · subst h1; exact ⟨1 / 2, by norm_num, by rw [Complex.ofReal_one, stokesQ1_one]; norm_num⟩
  · have hne : (x : ℂ) ≠ 1 := by exact_mod_cast h1
    refine ⟨(x - Real.log x - 1) / (x - 1) ^ 2, div_pos (real_lf_pos hx h1)
      (by have : x - 1 ≠ 0 := sub_ne_zero.mpr h1; positivity), ?_⟩
    rw [stokesQ1_of_ne hne, stokesLf_ofReal hx]; push_cast; rfl

/-- `w² = 2(τ − ln τ − 1)`. -/
theorem stokesW_sq (τ : ℂ) : stokesW τ ^ 2 = 2 * stokesLf τ := by
  rw [stokesW, mul_pow, Complex.cpow_ofNat_inv_pow, stokesLf_eq]; ring

/-- The open set where `w` is analytic: `ℜτ > 0` and `2Q(τ)` off the cut. -/
def stokesU : Set ℂ := {τ | τ ∈ stokesRhp ∧ 2 * stokesQ1 τ ∈ slitPlane}

theorem isOpen_stokesU : IsOpen stokesU := by
  have hc : ContinuousOn (fun τ => 2 * stokesQ1 τ) stokesRhp :=
    continuousOn_const.mul differentiableOn_stokesQ1.continuousOn
  exact hc.isOpen_inter_preimage isOpen_stokesRhp Complex.isOpen_slitPlane

theorem ofReal_mem_stokesU {x : ℝ} (hx : 0 < x) : (x : ℂ) ∈ stokesU := by
  obtain ⟨q, hq, hQ⟩ := stokesQ1_ofReal hx
  refine ⟨show (0 : ℝ) < (x : ℂ).re by simpa using hx, ?_⟩
  rw [hQ]
  exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; positivity))

theorem one_mem_stokesU : (1 : ℂ) ∈ stokesU := by
  simpa using ofReal_mem_stokesU (x := 1) one_pos

theorem differentiableOn_stokesW : DifferentiableOn ℂ stokesW stokesU := by
  intro τ hτ
  refine DifferentiableAt.differentiableWithinAt ?_
  have hQ : DifferentiableAt ℂ stokesQ1 τ :=
    differentiableOn_stokesQ1.differentiableAt (isOpen_stokesRhp.mem_nhds hτ.1)
  exact ((differentiableAt_id.sub_const 1)).mul
    ((hQ.const_mul 2).cpow_const hτ.2)

theorem differentiableAt_stokesW {τ : ℂ} (hτ : τ ∈ stokesU) : DifferentiableAt ℂ stokesW τ :=
  differentiableOn_stokesW.differentiableAt (isOpen_stokesU.mem_nhds hτ)

/-- `w w′ = 1 − 1/τ`. -/
theorem stokesW_mul_deriv {τ : ℂ} (hτ : τ ∈ stokesU) :
    stokesW τ * deriv stokesW τ = 1 - τ⁻¹ := by
  have h1 : HasDerivAt (fun τ => stokesW τ ^ 2) (2 * stokesW τ * deriv stokesW τ) τ := by
    have := (differentiableAt_stokesW hτ).hasDerivAt.fun_pow 2
    convert this using 1; simp
  have h2 : HasDerivAt (fun τ => stokesW τ ^ 2) (2 * (1 - τ⁻¹)) τ := by
    have := (hasDerivAt_stokesLf hτ.1).const_mul 2
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun τ => stokesW_sq τ)
  have := h1.unique h2
  linear_combination this / 2

/-- `w′(1) = 1`. -/
theorem deriv_stokesW_one : deriv stokesW 1 = 1 := by
  have hQ : DifferentiableAt ℂ stokesQ1 1 :=
    differentiableOn_stokesQ1.differentiableAt (isOpen_stokesRhp.mem_nhds one_mem_stokesRhp)
  have hS : DifferentiableAt ℂ (fun τ => (2 * stokesQ1 τ) ^ (2⁻¹ : ℂ)) 1 :=
    (hQ.const_mul 2).cpow_const one_mem_stokesU.2
  have h := ((hasDerivAt_id (1 : ℂ)).sub_const 1).fun_mul hS.hasDerivAt
  have e : stokesW = fun τ => (id τ - 1) * (2 * stokesQ1 τ) ^ (2⁻¹ : ℂ) := rfl
  rw [e, h.deriv, stokesQ1_one]
  simp

/-! ### `w` on the positive axis -/

/-- `w` on the positive axis (it is real there). -/
noncomputable def realW (x : ℝ) : ℝ := (stokesW x).re

theorem stokesW_ofReal_eq {x : ℝ} (hx : 0 < x) : ∃ q : ℝ, 0 < q ∧
    stokesW x = (((x - 1) * Real.sqrt (2 * q) : ℝ) : ℂ) := by
  obtain ⟨q, hq, hQ⟩ := stokesQ1_ofReal hx
  refine ⟨q, hq, ?_⟩
  rw [stokesW, hQ, show (2 : ℂ) * q = ((2 * q : ℝ) : ℂ) by push_cast; ring,
    show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_cpow (by positivity),
    Real.sqrt_eq_rpow, show (1 / 2 : ℝ) = 2⁻¹ by norm_num]
  push_cast; ring

theorem stokesW_ofReal {x : ℝ} (hx : 0 < x) : stokesW x = (realW x : ℂ) := by
  obtain ⟨q, hq, h⟩ := stokesW_ofReal_eq hx
  rw [realW, h]; simp

theorem realW_eq {x : ℝ} (hx : 0 < x) : ∃ q : ℝ, 0 < q ∧ realW x = (x - 1) * Real.sqrt (2 * q) := by
  obtain ⟨q, hq, h⟩ := stokesW_ofReal_eq hx
  exact ⟨q, hq, by rw [realW, h]; simp⟩

theorem realW_sq {x : ℝ} (hx : 0 < x) : realW x ^ 2 = 2 * (x - Real.log x - 1) := by
  have h := stokesW_sq (x : ℂ)
  rw [stokesW_ofReal hx, stokesLf_ofReal hx] at h
  exact_mod_cast h

theorem deriv_stokesW_ofReal {x : ℝ} (hx : 0 < x) :
    deriv stokesW x = ((deriv stokesW x).re : ℂ) ∧ 0 < (deriv stokesW x).re := by
  have hU := ofReal_mem_stokesU hx
  have hm := stokesW_mul_deriv hU
  rw [stokesW_ofReal hx] at hm
  by_cases h1 : x = 1
  · subst h1; rw [Complex.ofReal_one, deriv_stokesW_one]; simp
  · obtain ⟨q, hq, hW⟩ := realW_eq hx
    have hW0 : realW x ≠ 0 := by
      rw [hW]; exact mul_ne_zero (sub_ne_zero.mpr h1) (Real.sqrt_pos.mpr (by positivity)).ne'
    have hd : deriv stokesW x = (((1 - x⁻¹) / realW x : ℝ) : ℂ) := by
      push_cast
      rw [eq_div_iff (by exact_mod_cast hW0)]
      linear_combination hm
    rw [hd]
    refine ⟨by simp, ?_⟩
    simp only [Complex.ofReal_re]
    have hs : 0 < Real.sqrt (2 * q) := Real.sqrt_pos.mpr (by positivity)
    rw [hW, show 1 - x⁻¹ = (x - 1) / x by field_simp]
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · exact div_pos_of_neg_of_neg (div_neg_of_neg_of_pos (by linarith) hx)
        (mul_neg_of_neg_of_pos (by linarith) hs)
    · exact div_pos (div_pos (by linarith) hx) (mul_pos (by linarith) hs)

theorem hasDerivAt_realW {x : ℝ} (hx : 0 < x) : HasDerivAt realW (deriv stokesW x).re x := by
  exact (differentiableAt_stokesW (ofReal_mem_stokesU hx)).hasDerivAt.real_of_complex

theorem strictMonoOn_realW : StrictMonoOn realW (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ fun x hx => ?_
  · exact fun x hx => (hasDerivAt_realW hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi] at hx
    rw [(hasDerivAt_realW hx).deriv]; exact (deriv_stokesW_ofReal hx).2

theorem realW_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ realW x := by
  obtain ⟨q, hq, h⟩ := realW_eq (by linarith : (0 : ℝ) < x)
  rw [h]; exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)

theorem realW_nonpos {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1) : realW x ≤ 0 := by
  obtain ⟨q, hq, h⟩ := realW_eq hx0
  rw [h]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)

theorem surjOn_realW : SurjOn realW (Ioi 0) univ := by
  intro y _
  -- a point with `realW ≥ y`
  have hup : ∃ x₂ : ℝ, 1 ≤ x₂ ∧ y ≤ realW x₂ := by
    set x := (|y| + 3) ^ 2
    have hx1 : 1 ≤ x := by nlinarith [abs_nonneg y]
    refine ⟨x, hx1, ?_⟩
    have hsq := realW_sq (by linarith : (0 : ℝ) < x)
    have hlog : Real.log x ≤ 2 * (|y| + 3) := by
      rw [show x = (|y| + 3) ^ 2 from rfl, Real.log_pow]
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < |y| + 3)
      push_cast; linarith
    have hnn := realW_nonneg hx1
    have h2 : y ^ 2 ≤ realW x ^ 2 := by
      rw [hsq]; nlinarith [abs_nonneg y, sq_abs y]
    exact (le_abs_self y).trans ((sq_le_sq₀ (abs_nonneg y) hnn).mp (by rwa [sq_abs]))
  have hdown : ∃ x₁ : ℝ, 0 < x₁ ∧ x₁ ≤ 1 ∧ realW x₁ ≤ y := by
    set x := Real.exp (-(y ^ 2 + 1))
    have hx0 : 0 < x := Real.exp_pos _
    have hx1 : x ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y])
    refine ⟨x, hx0, hx1, ?_⟩
    have hsq := realW_sq hx0
    rw [show Real.log x = -(y ^ 2 + 1) from Real.log_exp _] at hsq
    have hnp := realW_nonpos hx0 hx1
    have h2 : y ^ 2 ≤ realW x ^ 2 := by rw [hsq]; nlinarith
    have : |y| ≤ |realW x| := sq_le_sq.mp h2
    rw [abs_of_nonpos hnp] at this
    linarith [neg_abs_le y]
  obtain ⟨x₂, hx₂1, hx₂⟩ := hup
  obtain ⟨x₁, hx₁0, hx₁1, hx₁⟩ := hdown
  have hcont : ContinuousOn realW (Icc x₁ x₂) := fun x hx =>
    (hasDerivAt_realW (by linarith [hx.1])).continuousAt.continuousWithinAt
  obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc (by linarith) hcont ⟨hx₁, hx₂⟩
  exact ⟨x, show (0 : ℝ) < x by linarith [hx.1], hxy⟩

theorem image_realW : realW '' Ioi 0 = univ :=
  Set.eq_univ_of_forall fun y => surjOn_realW (mem_univ y)

/-- **The substitution `w = w(τ)`** on the positive axis:
`∫_0^∞ w′(τ) g(w(τ)) dτ = ∫_ℝ g(w) dw`. -/
theorem integral_comp_realW (g : ℝ → ℂ) :
    ∫ y, g y = ∫ x in Ioi (0 : ℝ), (deriv stokesW x).re • g (realW x) := by
  have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul (f := realW)
    (f' := fun x => (deriv stokesW x).re) measurableSet_Ioi
    (fun x hx => (hasDerivAt_realW hx).hasDerivWithinAt) strictMonoOn_realW.injOn g
  rw [image_realW, MeasureTheory.Measure.restrict_univ] at h
  rw [h]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [abs_of_pos (deriv_stokesW_ofReal hx).2]

/-! ### `w` near `τ = 1` -/

theorem differentiableOn_deriv_stokesW : DifferentiableOn ℂ (deriv stokesW) stokesU :=
  differentiableOn_stokesW.deriv isOpen_stokesU

/-- A disc about `1` inside the domain of `w` on which `|w′ − 1| ≤ 1/2`. -/
theorem exists_stokesW_ball : ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ 1 ∧ Metric.ball (1 : ℂ) r₁ ⊆ stokesU ∧
    ∀ τ ∈ Metric.ball (1 : ℂ) r₁, ‖deriv stokesW τ - 1‖ ≤ 1 / 2 := by
  obtain ⟨r₂, hr₂, hsub⟩ := Metric.isOpen_iff.mp isOpen_stokesU 1 one_mem_stokesU
  have hc : ContinuousAt (deriv stokesW) 1 :=
    (differentiableOn_deriv_stokesW.differentiableAt
      (isOpen_stokesU.mem_nhds one_mem_stokesU)).continuousAt
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨r₃, hr₃, h3⟩ := hc (1 / 2) (by norm_num)
  refine ⟨min (min r₂ r₃) 1, by positivity, min_le_right _ _,
    (Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_left _ _))).trans hsub,
    fun τ hτ => ?_⟩
  have := h3 (lt_of_lt_of_le hτ (le_trans (min_le_left _ _) (min_le_right _ _)))
  rw [deriv_stokesW_one, dist_eq_norm] at this
  exact this.le

theorem stokesW_one : stokesW 1 = 0 := by simp [stokesW]

/-- On that disc `|w(a) − w(b) − (a − b)| ≤ |a − b|/2`. -/
theorem stokesW_sub_le {r₁ : ℝ} (hsub : Metric.ball (1 : ℂ) r₁ ⊆ stokesU)
    (hd : ∀ τ ∈ Metric.ball (1 : ℂ) r₁, ‖deriv stokesW τ - 1‖ ≤ 1 / 2) {a b : ℂ}
    (ha : a ∈ Metric.ball (1 : ℂ) r₁) (hb : b ∈ Metric.ball (1 : ℂ) r₁) :
    ‖stokesW a - stokesW b - (a - b)‖ ≤ 1 / 2 * ‖a - b‖ := by
  have hg : ∀ τ ∈ Metric.ball (1 : ℂ) r₁,
      HasDerivWithinAt (fun τ => stokesW τ - τ) (deriv stokesW τ - 1) (Metric.ball 1 r₁) τ :=
    fun τ hτ => ((differentiableAt_stokesW (hsub hτ)).hasDerivAt.sub
      (hasDerivAt_id τ)).hasDerivWithinAt
  have := (convex_ball (1 : ℂ) r₁).norm_image_sub_le_of_norm_hasDerivWithin_le hg hd hb ha
  convert this using 2; ring

/-- **The branch** (Olver 1991a, (3.3)): `w(τ₀) = −i c(θ)` at the pole `τ₀ = −e^{iθ} = e^{i(θ−π)}`. -/
theorem stokesW_tau0 {r₁ : ℝ} (hr₁ : r₁ ≤ 1) (hsub : Metric.ball (1 : ℂ) r₁ ⊆ stokesU)
    (hd : ∀ τ ∈ Metric.ball (1 : ℂ) r₁, ‖deriv stokesW τ - 1‖ ≤ 1 / 2) {θ : ℝ}
    (hθ : |θ - π| < r₁) :
    stokesW (cexp (((θ - π : ℝ) : ℂ) * I)) = -I * stokesC θ := by
  set ε := θ - π
  set τ₀ := cexp ((ε : ℂ) * I)
  by_cases hε : ε = 0
  · have : θ = π := by simp only [ε] at hε; linarith
    subst this; simp [τ₀, hε, stokesW_one, stokesC]
  have hτ₀ : τ₀ ∈ Metric.ball (1 : ℂ) r₁ := by
    rw [Metric.mem_ball, dist_eq_norm, show τ₀ = cexp (I * ε) by rw [mul_comm]]
    exact lt_of_le_of_lt (Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by simp)) hθ
  -- the squares agree
  have hlog : Complex.log τ₀ = ε * I := by
    rw [Complex.log_exp] <;> simp <;> linarith [abs_lt.mp (hθ.trans_le hr₁), Real.pi_gt_three]
  have hsq : stokesW τ₀ ^ 2 = (-I * stokesC θ) ^ 2 := by
    rw [stokesW_sq, mul_pow, stokesC_sq, neg_sq, I_sq, stokesLf, hlog]
    simp only [stokesQ, τ₀, ε]
    rw [show ((θ - π : ℝ) : ℂ) * I = θ * I - π * I by push_cast; ring, Complex.exp_sub,
      Complex.exp_pi_mul_I]
    ring
  -- the imaginary parts have the sign of `ε`
  have hclose := stokesW_sub_le hsub hd hτ₀ (Metric.mem_ball_self (by linarith [abs_nonneg ε]))
  rw [stokesW_one, sub_zero] at hclose
  have hnorm : ‖τ₀ - 1‖ ≤ |ε| := by
    rw [show τ₀ = cexp (I * ε) by rw [mul_comm]]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by simp)
  have him : |(stokesW τ₀).im - Real.sin ε| ≤ 1 / 2 * |ε| := by
    have h1 := (Complex.abs_im_le_norm _).trans hclose
    have : (stokesW τ₀ - (τ₀ - 1)).im = (stokesW τ₀).im - Real.sin ε := by
      simp [τ₀, Complex.exp_ofReal_mul_I_im]
    rw [this] at h1
    linarith [mul_le_mul_of_nonneg_left hnorm (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hε1 : |ε| < 1 := lt_of_lt_of_le hθ hr₁
  have hcases := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  rcases hcases with h | h
  · exact h
  exfalso
  have hIm : (stokesW τ₀).im = (stokesC θ).re := by rw [h]; simp
  have hθ3 : θ < 3 * π := by
    have := abs_lt.mp hθ; simp only [ε] at this; linarith [this.2, Real.pi_gt_three]
  have hθm : -π < θ := by
    have := abs_lt.mp hθ; simp only [ε] at this; linarith [this.1, Real.pi_gt_three]
  rcases lt_or_gt_of_ne hε with hneg | hpos
  · -- `θ < π`: `ℑw(τ₀) < 0 < ℜc(θ)`
    have hs := Real.sin_gt_sub_cube (x := -ε) (by linarith)
    rw [Real.sin_neg] at hs
    rw [abs_of_neg hneg] at him hε1
    have hcube : ε ≤ ε ^ 3 := by nlinarith [sq_nonneg ε]
    have hwim : (stokesW τ₀).im < 0 := by
      have := (abs_le.mp him).2
      nlinarith
    have hcre : 0 < (stokesC θ).re := stokesC_re_pos hθm (by simp only [ε] at hneg; linarith)
    linarith
  · -- `θ > π`: `ℑw(τ₀) > 0 > ℜc(θ)`
    have hs := Real.sin_gt_sub_cube hpos
    rw [abs_of_pos hpos] at him hε1
    have hcube : ε ^ 3 ≤ ε := by nlinarith [sq_nonneg ε]
    have hwim : 0 < (stokesW τ₀).im := by
      have := (abs_le.mp him).1
      nlinarith
    have hcre : (stokesC θ).re < 0 := stokesC_re_neg (by simp only [ε] at hpos; linarith) hθ3
    linarith

end Azurite.DLMF
