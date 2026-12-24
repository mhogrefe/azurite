/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section14Paris
public import Azurite.Texts.DLMF.Chapter10.Section9ProductsMB
public import Azurite.Texts.DLMF.Chapter2.Section5LaplaceShift

@[expose] public section

/-!
# DLMF 10.14.1 (second inequality): `|J_ν(x)| ≤ 2^{−1/2}`, `ν ≥ 1`

Watson §13.42 (10): `J_μ² + 2∑_{n≥1} J_{μ+n}² ≤ 1` for `μ ≥ 0`, from §5.51 (5)
`∑ ε_n J_{μ+n}(x)² = 2μ ∫₀ˣ J_μ(t)² dt/t` and `∫₀^∞ J_μ(t)² dt/t = 1/(2μ)`.

Here: the finite sums `F_N = J_μ² + 2∑_{n=1}^N J_{μ+n}²` have derivative
`(2μ/x)J_μ² − 2J_{μ+N}J_{μ+N+1}` (telescoping), and the Mellin–Barnes form 10.9.29 of `J_μ²`
gives `G(X) = (1/2π)∫ mbP(X, σ + iτ) μ/(σ + iτ + μ) dτ` with `G′ = (2μ/X) J_μ²`, `G(0⁺) = 0`, and,
shifting the contour past the pole `t = −μ` (residue `1`), `G(X) → 1`. So `F_N ≤ 1 + o(1)`.
-/

open Complex Filter Topology Set MeasureTheory Metric
open scoped Real Nat

namespace Azurite.DLMF

theorem mbP_scale (μ ν : ℂ) (X : ℝ) (t : ℂ) :
    mbP μ ν X t = mbP μ ν 2 t * ((X : ℂ) / 2) ^ ((μ + ν) + 2 * t) := by
  unfold mbP
  rw [show ((2 : ℝ) : ℂ) / 2 = 1 by push_cast; norm_num, one_cpow]
  ring

/-- The kernel `mbP(X, t) · μ/(t + μ)`. -/
noncomputable def hansenK (μ : ℝ) (X : ℝ) (t : ℂ) : ℂ := mbP μ μ X t * ((μ : ℂ) / (t + μ))

theorem mbP_neg_self {μ : ℝ} (hμ : 0 < μ) (X : ℝ) : mbP μ μ X (-(μ : ℂ)) * μ = 1 := by
  unfold mbP
  have hG : Gamma (μ : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simpa using hμ)
  rw [show -(-(μ : ℂ)) = μ by ring, show 2 * -(μ : ℂ) + (μ + μ) + 1 = 1 by ring,
    show ((μ : ℂ) + μ) + 2 * -(μ : ℂ) = 0 by ring, cpow_zero,
    show -(μ : ℂ) + μ + 1 = 1 by ring, show -(μ : ℂ) + (μ + μ) + 1 = μ + 1 by ring,
    Complex.Gamma_add_one _ (by exact_mod_cast hμ.ne'), Complex.Gamma_one]
  have hμ0 : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  field_simp

theorem continuous_mbP_line (μ : ℝ) {X : ℝ} (hX : 0 < X) {σ : ℝ} (hσ : -μ - 1 / 2 < σ)
    (hσ0 : σ < 0) : Continuous fun y : ℝ => mbP μ μ X (σ + y * I) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  refine ContinuousAt.comp (g := mbP μ μ X) (f := fun y : ℝ => (σ : ℂ) + y * I)
    (differentiableAt_mbP μ μ hX (t := σ + y * I) (fun m hm => ?_) (fun m hm => ?_)).continuousAt
    (by fun_prop)
  · have := congrArg re hm; simp at this; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  · have := congrArg re hm; simp at this; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith

theorem integrable_hansenK_line {μ : ℝ} (hμ : 0 < μ) {X : ℝ} (hX : 0 < X) {σ : ℝ}
    (hσ : -μ - 1 / 4 < σ) (hσ0 : σ < 0) (hσμ : σ ≠ -μ) :
    Integrable fun y : ℝ => hansenK μ X (σ + y * I) := by
  have hL := integrable_mbP_vertical (μ : ℂ) μ hX (σ := σ) (by simp; linarith) (fun m h => by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)
  have hd : 0 < |σ + μ| := abs_pos.2 (by intro h; apply hσμ; linarith)
  have hcont : Continuous fun y : ℝ => hansenK μ X (σ + y * I) := by
    unfold hansenK
    refine (continuous_mbP_line μ hX (by linarith) hσ0).mul (continuous_const.div (by fun_prop) fun y h => ?_)
    have := congrArg re h; simp at this; exact hσμ (by linarith)
  refine (hL.norm.mul_const (μ / |σ + μ|)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  unfold hansenK
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hμ.le]
  gcongr
  calc |σ + μ| = |((σ : ℂ) + y * I + μ).re| := by simp
    _ ≤ ‖(σ : ℂ) + y * I + μ‖ := abs_re_le_norm _

theorem tendsto_hansenK_horizontal {μ : ℝ} (hμ : 0 < μ) {X : ℝ} (hX : 0 < X) {σ₁ σ₂ : ℝ}
    (h12 : σ₁ ≤ σ₂) (hσ : -2 * σ₁ - 2 * μ - 3 / 2 < 0) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    Tendsto (fun T : ℝ => ∫ σ in σ₁..σ₂, hansenK μ X (σ + (s * T : ℝ) * I)) atTop (𝓝 0) := by
  obtain ⟨T₁, C, hT₁, hC, hb⟩ := exists_bound_mbP_vertical (μ : ℂ) μ hX σ₁ σ₂
  set q := -2 * σ₁ - ((μ : ℂ) + μ).re - 3 / 2
  have hq : q < 0 := by simp only [q]; simp; linarith
  refine squeeze_zero_norm' (a := fun T : ℝ => μ * (C * T ^ q) * |σ₂ - σ₁|) ?_ ?_
  · filter_upwards [eventually_ge_atTop T₁] with T hT
    have hT1 : 1 ≤ T := hT₁.trans hT
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ' => ?_
    have hσI : σ ∈ Icc σ₁ σ₂ := by
      rw [uIoc_of_le h12] at hσ'; exact ⟨hσ'.1.le, hσ'.2⟩
    have habs : |s * T| = T := by
      rcases hs with rfl | rfl <;> simp [abs_of_pos (by linarith : (0 : ℝ) < T)]
    have h1 := hb σ hσI (s * T) (by rw [habs]; exact hT)
    rw [habs] at h1
    have h2 : C * T ^ (-2 * σ - ((μ : ℂ) + μ).re - 3 / 2) ≤ C * T ^ q :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT1 (by simp only [q]; linarith [hσI.1])) hC
    have h3 : ‖(μ : ℂ) / ((σ : ℂ) + (s * T : ℝ) * I + μ)‖ ≤ μ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hμ.le]
      have : 1 ≤ ‖(σ : ℂ) + (s * T : ℝ) * I + μ‖ := by
        calc (1 : ℝ) ≤ |s * T| := by rw [habs]; exact hT1
          _ = |((σ : ℂ) + (s * T : ℝ) * I + μ).im| := by simp
          _ ≤ _ := abs_im_le_norm _
      exact div_le_self hμ.le this
    unfold hansenK
    rw [norm_mul, mul_comm]
    exact mul_le_mul h3 (h1.trans h2) (norm_nonneg _) hμ.le
  · have := (((tendsto_rpow_neg_atTop (y := -q) (by linarith)).const_mul C).const_mul μ).mul_const
      |σ₂ - σ₁|
    simp only [neg_neg, mul_zero, zero_mul] at this
    exact this


theorem differentiableAt_hansenK {μ : ℝ} {X : ℝ} (hX : 0 < X) {t : ℂ}
    (h1 : -μ - 1 / 2 < t.re) (h2 : t.re < 0) (h3 : t ≠ -(μ : ℂ)) :
    DifferentiableAt ℂ (hansenK μ X) t := by
  unfold hansenK
  refine (differentiableAt_mbP μ μ hX (fun m hm => ?_) (fun m hm => ?_)).mul
    (differentiableAt_const _ |>.div (differentiableAt_id.add_const _) ?_)
  · have := congrArg re hm; simp at this; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  · have := congrArg re hm; simp at this; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  · intro h; exact h3 (by linear_combination h)

/-- The residue theorem on `[σ′, σ] × [−T, T]`: one simple pole at `−μ`, residue `1`. -/
theorem rect_hansenK {μ : ℝ} (hμ : 0 < μ) {X : ℝ} (hX : 0 < X) {σ σ' : ℝ}
    (h1 : -μ - 1 / 4 < σ') (h2 : σ' < -μ) (h3 : -μ < σ) (h4 : σ < 0) {T : ℝ} (hT : 0 < T) :
    rectBoundary (hansenK μ X) ⟨σ', -T⟩ ⟨σ, T⟩ = 2 * π * I := by
  set U : Set ℂ := {t | -μ - 1 / 2 < t.re ∧ t.re < 0}
  set R := min (1 / 4) (μ / 2)
  have hR : 0 < R := lt_min (by norm_num) (by linarith)
  have hball : ball (-(μ : ℂ)) R ⊆ U := fun t ht => by
    have := (abs_re_le_norm (t - -(μ : ℂ))).trans (show ‖t - -(μ : ℂ)‖ ≤ R from by
      rw [← dist_eq_norm]; exact (mem_ball.1 ht).le)
    rw [abs_le] at this
    simp only [sub_re, neg_re, ofReal_re] at this
    have hR1 : R ≤ 1 / 4 := min_le_left _ _
    have hR2 : R ≤ μ / 2 := min_le_right _ _
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  rw [rectBoundary_eq_sum_residues (p := ⟨σ', -T⟩) (q := ⟨σ, T⟩) (by simp; linarith)
    (by simp; linarith) (U := U)
    ((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const))
    (fun t ht => ⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩) (S := {-(μ : ℂ)})
    (fun s hs => by
      rw [Finset.mem_singleton] at hs; subst hs
      simp; exact ⟨h2, h3, hT⟩)
    (fun t ht => (differentiableAt_hansenK hX ht.1.1 ht.1.2 (by
      intro h; exact ht.2 (by simp [h]))).differentiableWithinAt)
    (fun _ => R) (fun s hs => by
      rw [Finset.mem_singleton] at hs; subst hs
      exact ⟨hR, hball, fun t ht hne => by rw [Finset.mem_singleton] at ht; exact absurd ht hne⟩)]
  rw [Finset.sum_singleton]
  have hres : residue (hansenK μ X) (-(μ : ℂ)) R = 1 := by
    rw [← mbP_neg_self hμ X]
    refine residue_eq_of_eq_div_add (A := fun t => mbP μ μ X t * μ) (g := fun _ => 0) hR ?_
      (differentiableOn_const 0) ?_
    · intro t ht
      have htU := hball ht
      refine ((differentiableAt_mbP μ μ hX (fun m hm => ?_) (fun m hm => ?_)).mul_const _).differentiableWithinAt
      · have := congrArg re hm; simp at this; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith [htU.2]
      · have := congrArg re hm; simp at this; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith [htU.1]
    · intro t ht
      have ht0 : t - -(μ : ℂ) ≠ 0 := norm_pos_iff.mp ht.1
      unfold hansenK
      rw [add_zero, show t + (μ : ℂ) = t - -(μ : ℂ) by ring]
      field_simp
  rw [hres, mul_one]


/-- The contour shift past `t = −μ`: `∫ K(σ + iy) dy = 2π + ∫ K(σ′ + iy) dy`. -/
theorem integral_hansenK_shift {μ : ℝ} (hμ : 0 < μ) {X : ℝ} (hX : 0 < X) {σ σ' : ℝ}
    (h1 : -μ - 1 / 4 < σ') (h2 : σ' < -μ) (h3 : -μ < σ) (h4 : σ < 0) :
    ∫ y : ℝ, hansenK μ X (σ + y * I) = 2 * π + ∫ y : ℝ, hansenK μ X (σ' + y * I) := by
  have hL := integrable_hansenK_line hμ hX (by linarith) h4 (by linarith : σ ≠ -μ)
  have hL' := integrable_hansenK_line hμ hX h1 (by linarith) (by linarith : σ' ≠ -μ)
  have h12 : σ' ≤ σ := by linarith
  have hb := tendsto_hansenK_horizontal hμ hX h12 (by linarith) (-1) (Or.inr rfl)
  have ht := tendsto_hansenK_horizontal hμ hX h12 (by linarith) 1 (Or.inl rfl)
  have hr := intervalIntegral_tendsto_integral hL tendsto_neg_atTop_atBot tendsto_id
  have hl := intervalIntegral_tendsto_integral hL' tendsto_neg_atTop_atBot tendsto_id
  have hlim : Tendsto (fun T : ℝ => rectBoundary (hansenK μ X) ⟨σ', -T⟩ ⟨σ, T⟩) atTop
      (𝓝 (0 - 0 + I * (∫ y : ℝ, hansenK μ X (σ + y * I)) - I * ∫ y : ℝ, hansenK μ X (σ' + y * I))) := by
    refine (((hb.sub ht).add (hr.const_mul I)).sub (hl.const_mul I)).congr fun T => ?_
    rw [rectBoundary_strip]
    simp only [id]
    congr 3 <;> refine intervalIntegral.integral_congr fun s _ => ?_ <;> congr 1 <;> push_cast <;>
      ring
  have hR : ∀ᶠ T : ℝ in atTop, rectBoundary (hansenK μ X) ⟨σ', -T⟩ ⟨σ, T⟩ = 2 * π * I := by
    filter_upwards [eventually_gt_atTop 0] with T hT
    exact rect_hansenK hμ hX h1 h2 h3 h4 hT
  have := tendsto_nhds_unique (tendsto_const_nhds.congr' (hR.mono fun T h => h.symm)) hlim
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  apply mul_left_cancel₀ hI
  linear_combination -this


theorem norm_ofReal_div_two_cpow {X : ℝ} (hX : 0 < X) (w : ℂ) :
    ‖((X : ℂ) / 2) ^ w‖ = (X / 2) ^ w.re := by
  rw [show (X : ℂ) / 2 = ((X / 2 : ℝ) : ℂ) by push_cast; rfl,
    norm_cpow_eq_rpow_re_of_pos (by positivity)]

theorem norm_hansenK_le {μ : ℝ} (hμ : 0 < μ) {X : ℝ} (hX : 0 < X) {s : ℝ} (hs : s ≠ -μ) (y : ℝ) :
    ‖hansenK μ X (s + y * I)‖ ≤ (X / 2) ^ (2 * μ + 2 * s) * (μ / |s + μ|) * ‖mbP μ μ 2 (s + y * I)‖ := by
  unfold hansenK
  rw [mbP_scale, norm_mul, norm_mul, norm_ofReal_div_two_cpow hX, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hμ.le]
  have hd : 0 < |s + μ| := abs_pos.2 (by intro h; apply hs; linarith)
  have hre : ((μ : ℂ) + μ + 2 * (s + y * I)).re = 2 * μ + 2 * s := by simp; ring
  rw [hre]
  have : μ / ‖(s : ℂ) + y * I + μ‖ ≤ μ / |s + μ| := by
    refine div_le_div_of_nonneg_left hμ.le hd ?_
    calc |s + μ| = |((s : ℂ) + y * I + μ).re| := by simp
      _ ≤ _ := abs_re_le_norm _
  have h1 : 0 ≤ (X / 2) ^ (2 * μ + 2 * s) := by positivity
  calc ‖mbP μ μ 2 (s + y * I)‖ * (X / 2) ^ (2 * μ + 2 * s) * (μ / ‖(s : ℂ) + y * I + μ‖)
      ≤ ‖mbP μ μ 2 (s + y * I)‖ * (X / 2) ^ (2 * μ + 2 * s) * (μ / |s + μ|) := by gcongr
    _ = _ := by ring

/-- `G(X) = (1/2π) ∫ K(σ + iy) dy`. -/
noncomputable def hansenG (μ σ X : ℝ) : ℂ := 1 / (2 * π) * ∫ y : ℝ, hansenK μ X (σ + y * I)

theorem integrable_mbP_two_line {μ σ : ℝ} (hσ : -μ - 1 / 4 < σ) (hσ0 : σ < 0) :
    Integrable fun y : ℝ => mbP μ μ 2 (σ + y * I) :=
  integrable_mbP_vertical (μ : ℂ) μ (x := 2) (by norm_num) (σ := σ) (by simp; linarith)
    (fun m h => by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)

/-- Bound on the line `σ`: `‖(1/2π)∫K(σ + iy)‖ ≤ C (X/2)^{2μ + 2σ}`. -/
theorem norm_integral_hansenK_le {μ : ℝ} (hμ : 0 < μ) {X : ℝ} (hX : 0 < X) {s : ℝ}
    (hs1 : -μ - 1 / 4 < s) (hs0 : s < 0) (hs : s ≠ -μ) :
    ‖1 / (2 * π) * ∫ y : ℝ, hansenK μ X (s + y * I)‖ ≤
      (X / 2) ^ (2 * μ + 2 * s) * (1 / (2 * π) * ((μ / |s + μ|) *
        ∫ y : ℝ, ‖mbP μ μ 2 (s + y * I)‖)) := by
  have hπ := Real.pi_pos
  rw [norm_mul, show ‖(1 / (2 * π) : ℂ)‖ = 1 / (2 * π) by
    rw [show (1 / (2 * π) : ℂ) = ((1 / (2 * π) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]]
  have hM := (integrable_mbP_two_line hs1 hs0).norm
  have h := (norm_integral_le_integral_norm _).trans (integral_mono
    (integrable_hansenK_line hμ hX hs1 hs0 hs).norm
    (hM.const_mul ((X / 2) ^ (2 * μ + 2 * s) * (μ / |s + μ|)))
    (fun y => norm_hansenK_le hμ hX hs y))
  rw [integral_const_mul] at h
  calc 1 / (2 * π) * ‖∫ y : ℝ, hansenK μ X (s + y * I)‖
      ≤ 1 / (2 * π) * ((X / 2) ^ (2 * μ + 2 * s) * (μ / |s + μ|) *
          ∫ y : ℝ, ‖mbP μ μ 2 (s + y * I)‖) := by gcongr
    _ = _ := by ring

/-- `G(X) → 0` as `X → 0⁺`. -/
theorem tendsto_hansenG_zero {μ σ : ℝ} (hμ : 0 < μ) (h3 : -μ < σ) (h4 : σ < 0) :
    Tendsto (hansenG μ σ) (𝓝[>] 0) (𝓝 0) := by
  set C := 1 / (2 * π) * ((μ / |σ + μ|) * ∫ y : ℝ, ‖mbP μ μ 2 (σ + y * I)‖)
  have ha : 0 < 2 * μ + 2 * σ := by linarith
  have hlim : Tendsto (fun X : ℝ => (X / 2) ^ (2 * μ + 2 * σ) * C) (𝓝[>] 0) (𝓝 0) := by
    have := (((continuous_id.div_const (2 : ℝ)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).rpow_const (p := 2 * μ + 2 * σ) (Or.inr ha.le)
    simpa [Real.zero_rpow ha.ne'] using this.mul_const C
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with X (hX : 0 < X)
  exact norm_integral_hansenK_le hμ hX (by linarith) h4 (by linarith)

/-- `G(X) → 1` as `X → ∞` (one residue). -/
theorem tendsto_hansenG_atTop {μ σ : ℝ} (hμ : 0 < μ) (h3 : -μ < σ) (h4 : σ < 0) :
    Tendsto (hansenG μ σ) atTop (𝓝 1) := by
  set σ' := -μ - 1 / 8
  have h1 : -μ - 1 / 4 < σ' := by simp only [σ']; linarith
  have h2 : σ' < -μ := by simp only [σ']; linarith
  set C := 1 / (2 * π) * ((μ / |σ' + μ|) * ∫ y : ℝ, ‖mbP μ μ 2 (σ' + y * I)‖)
  have ha : 2 * μ + 2 * σ' < 0 := by simp only [σ']; linarith
  have hπ := Real.pi_pos
  have hlim : Tendsto (fun X : ℝ => (X / 2) ^ (2 * μ + 2 * σ') * C) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (y := -(2 * μ + 2 * σ')) (by linarith)).comp
      (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))).mul_const C
    simpa using this
  have hR : Tendsto (fun X : ℝ => 1 / (2 * π) * ∫ y : ℝ, hansenK μ X (σ' + y * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with X hX
    exact norm_integral_hansenK_le hμ hX h1 (by linarith) h2.ne
  have := hR.const_add 1
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with X hX
  unfold hansenG
  rw [integral_hansenK_shift hμ hX h1 h2 h3 h4]
  have hπ0 : (2 * π : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.2 hπ.ne')
  rw [mul_add, one_div_mul_cancel hπ0]


/-- 10.9.29 with `ν = μ`, in `mbP` form. -/
theorem besselJ_sq_eq_mbP {μ σ X : ℝ} (hX : 0 < X) (hσ : -μ - 1 / 4 < σ) (hσ0 : σ < 0) :
    besselJ μ X ^ 2 = 1 / (2 * π) * ∫ y : ℝ, mbP μ μ X (σ + y * I) := by
  have h := dlmf_10_9_29 (μ : ℂ) μ hX (σ := σ) (by simp; linarith) hσ0
  have hconv : ∫ τ : ℝ, Gamma (-((σ : ℂ) + τ * I)) * Gamma (2 * ((σ : ℂ) + τ * I) + (μ + μ) + 1) *
      ((X : ℂ) / 2) ^ ((μ + μ) + 2 * ((σ : ℂ) + τ * I)) /
      (Gamma ((σ : ℂ) + τ * I + μ + 1) * Gamma ((σ : ℂ) + τ * I + μ + 1) *
        Gamma ((σ : ℂ) + τ * I + (μ + μ) + 1)) = ∫ y : ℝ, mbP μ μ X (σ + y * I) := by
    refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
    simp only [mbP, div_eq_mul_inv, mul_inv]
  rw [hconv] at h
  rw [pow_two, h]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  field_simp

/-- `G′(X) = (2μ/X) J_μ(X)²`. -/
theorem hasDerivAt_hansenG {μ σ X₀ : ℝ} (hμ : 0 < μ) (h3 : -μ < σ) (h4 : σ < 0) (hX₀ : 0 < X₀) :
    HasDerivAt (hansenG μ σ) (2 * μ / X₀ * besselJ μ X₀ ^ 2) X₀ := by
  have hσ1 : -μ - 1 / 4 < σ := by linarith
  have hσμ : σ ≠ -μ := by linarith
  set a := 2 * μ + 2 * σ
  have ha : 0 < a := by simp only [a]; linarith
  set s := Ioo (X₀ / 2) (2 * X₀)
  have hs : s ∈ 𝓝 X₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hM := (integrable_mbP_two_line hσ1 h4).norm
  have hdiff : ∀ y : ℝ, ∀ X ∈ s, HasDerivAt (fun X : ℝ => hansenK μ X (σ + y * I))
      ((2 * μ / X : ℝ) * mbP μ μ X (σ + y * I)) X := by
    intro y X hX
    have hX0 : 0 < X := by linarith [hX.1]
    set t : ℂ := σ + y * I
    set w : ℂ := ((μ : ℂ) + μ) + 2 * t
    have htμ : t + μ ≠ 0 := by
      intro h; have := congrArg re h; simp [t] at this; exact hσμ (by linarith)
    have hfun : (fun X : ℝ => hansenK μ X t) =
        fun X : ℝ => (mbP μ μ 2 t * ((μ : ℂ) / (t + μ))) * ((X : ℂ) / 2) ^ w := by
      funext X; unfold hansenK; rw [mbP_scale]; ring
    rw [hfun]
    have hsl : (X : ℂ) / 2 ∈ slitPlane := by
      rw [mem_slitPlane_iff]; left; simp; linarith
    have hc : HasDerivAt (fun z : ℂ => (z / 2) ^ w) (w * ((X : ℂ) / 2) ^ (w - 1) * (1 / 2)) (X : ℂ) :=
      ((hasDerivAt_id' (X : ℂ)).div_const 2).cpow_const hsl
    refine (hc.comp_ofReal.const_mul _).congr_deriv ?_
    have hX2 : (X : ℂ) / 2 ≠ 0 := by simp; linarith
    rw [mbP_scale μ μ X t, cpow_sub _ _ hX2, cpow_one]
    have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX0.ne'
    push_cast
    field_simp
    simp only [w]
    ring
  have hbound : ∀ y : ℝ, ∀ X ∈ s, ‖((2 * μ / X : ℝ) : ℂ) * mbP μ μ X (σ + y * I)‖ ≤
      4 * μ / X₀ * X₀ ^ a * ‖mbP μ μ 2 (σ + y * I)‖ := by
    intro y X hX
    have hX0 : 0 < X := by linarith [hX.1]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mbP_scale, norm_mul,
      norm_ofReal_div_two_cpow hX0]
    have hre : ((μ : ℂ) + μ + 2 * (σ + y * I)).re = a := by simp [a]; ring
    rw [hre]
    have h1 : 2 * μ / X ≤ 4 * μ / X₀ := by
      rw [div_le_div_iff₀ hX0 hX₀]; nlinarith [hX.1]
    have h2 : (X / 2) ^ a ≤ X₀ ^ a := Real.rpow_le_rpow (by positivity) (by linarith [hX.2]) ha.le
    have := norm_nonneg (mbP μ μ 2 (σ + y * I))
    calc 2 * μ / X * (‖mbP μ μ 2 (σ + y * I)‖ * (X / 2) ^ a)
        ≤ 4 * μ / X₀ * (‖mbP μ μ 2 (σ + y * I)‖ * X₀ ^ a) := by gcongr
      _ = _ := by ring
  have hL := integrable_mbP_vertical (μ : ℂ) μ hX₀ (σ := σ) (by simp; linarith)
    (fun m h => by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)
  obtain ⟨-, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (X : ℝ) (y : ℝ) => hansenK μ X (σ + y * I))
    (F' := fun (X : ℝ) (y : ℝ) => ((2 * μ / X : ℝ) : ℂ) * mbP μ μ X (σ + y * I))
    (bound := fun y : ℝ => 4 * μ / X₀ * X₀ ^ a * ‖mbP μ μ 2 (σ + y * I)‖) hs
    (by
      filter_upwards [hs] with X hX
      exact (integrable_hansenK_line hμ (by linarith [hX.1]) hσ1 h4 hσμ).aestronglyMeasurable)
    (integrable_hansenK_line hμ hX₀ hσ1 h4 hσμ)
    ((hL.const_mul _).aestronglyMeasurable)
    (Eventually.of_forall hbound) (hM.const_mul _) (Eventually.of_forall hdiff)
  have h := hd.const_mul (1 / (2 * π) : ℂ)
  refine h.congr_deriv ?_
  rw [integral_const_mul, besselJ_sq_eq_mbP hX₀ hσ1 h4]
  push_cast
  ring

/-- `ℜG ≤ 1`. -/
theorem re_hansenG_le_one {μ σ X : ℝ} (hμ : 0 < μ) (h3 : -μ < σ) (h4 : σ < 0) (hX : 0 < X) :
    (hansenG μ σ X).re ≤ 1 := by
  have hd : ∀ Y ∈ Ioi (0 : ℝ), HasDerivAt (fun Y => (hansenG μ σ Y).re)
      ((2 * μ / Y * besselJ μ Y ^ 2 : ℂ).re) Y := fun Y hY =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt Y (hasDerivAt_hansenG hμ h3 h4 hY)
  have hmono : MonotoneOn (fun Y => (hansenG μ σ Y).re) (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun Y hY => (hd Y hY).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioi]; exact fun Y hY => (hd Y hY).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro Y hY
      rw [(hd Y hY).deriv, ← besselJR_eq hY]
      have : (0 : ℝ) < Y := hY
      rw [show (2 * (μ : ℂ) / Y * ((besselJR μ Y : ℝ) : ℂ) ^ 2) =
        ((2 * μ / Y * besselJR μ Y ^ 2 : ℝ) : ℂ) by push_cast; ring, ofReal_re]
      positivity
  have ht := (Complex.continuous_re.tendsto _).comp (tendsto_hansenG_atTop hμ h3 h4)
  simp only [one_re] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop X] with Y hY
  exact hmono hX (hX.trans_le hY) hY


/-! ### The finite sums -/

/-- `F_N = J_μ² + 2∑_{n=1}^{N} J_{μ+n}²`. -/
noncomputable def hansenF (μ : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  besselJR μ x ^ 2 + 2 * ∑ n ∈ Finset.range N, besselJR (μ + ((n : ℝ) + 1)) x ^ 2

theorem hasDerivAt_besselJR_sq (l : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => besselJR l x ^ 2)
      (2 * besselJR l x * (l / x * besselJR l x - besselJR (l + 1) x)) x := by
  have := (hasDerivAt_besselJR l hx).pow 2
  exact this.congr_deriv (by push_cast; ring)

/-- `F_N′ = (2μ/x)J_μ² − 2J_{μ+N}J_{μ+N+1}` (telescoping with 10.6.1). -/
theorem hasDerivAt_hansenF (μ : ℝ) (N : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (hansenF μ N)
      (2 * μ / x * besselJR μ x ^ 2 - 2 * besselJR (μ + N) x * besselJR (μ + N + 1) x) x := by
  induction N with
  | zero =>
    unfold hansenF
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, CharP.cast_eq_zero]
    exact (hasDerivAt_besselJR_sq μ hx).congr_deriv (by ring)
  | succ N ih =>
    have hf : hansenF μ (N + 1) = fun x => hansenF μ N x + 2 * besselJR (μ + N + 1) x ^ 2 := by
      funext y; unfold hansenF; rw [Finset.sum_range_succ, show μ + ((N : ℝ) + 1) = μ + N + 1 by ring]
      ring
    rw [hf]
    refine (ih.add ((hasDerivAt_besselJR_sq (μ + N + 1) hx).const_mul 2)).congr_deriv ?_
    have hr := besselJR_rec (μ + N) hx
    rw [show μ + N + 2 = μ + N + 1 + 1 by ring] at hr
    rw [show μ + ((N + 1 : ℕ) : ℝ) = μ + N + 1 by push_cast; ring]
    linear_combination (-2 * besselJR (μ + N + 1) x) * hr

theorem measurable_besselJR (l : ℝ) : Measurable (besselJR l) := by
  have hE : Measurable (besselE (l : ℂ)) := (differentiable_besselE_z _).continuous.measurable
  have : besselJR l = fun t : ℝ => ((1 / 2 * (t : ℂ)) ^ (l : ℂ) * besselE l t).re := by
    funext t; unfold besselJR; rw [besselJ_eq_mul_besselE]
  rw [this]
  fun_prop

theorem abs_besselJR_le_one {l : ℝ} (hl0 : 0 ≤ l) (t : ℝ) : |besselJR l t| ≤ 1 :=
  (abs_re_le_norm _).trans (dlmf_10_14_1_one hl0 t)

/-- `|J_λ(t)| ≤ (t/2)^λ/Γ(λ+1)` on `t > 0` (10.14.4). -/
theorem abs_besselJR_le {l : ℝ} (hl0 : 0 ≤ l) {t : ℝ} (ht : 0 < t) :
    |besselJR l t| ≤ (t / 2) ^ l / Real.Gamma (l + 1) := by
  have h := dlmf_10_14_4 (by linarith : -1 / 2 ≤ l) (t : ℂ)
  simp only [ofReal_im, abs_zero, Real.exp_zero, mul_one] at h
  have hn : ‖1 / 2 * (t : ℂ)‖ = t / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]; norm_num; ring
  rw [hn] at h
  exact (abs_re_le_norm _).trans h

/-- `E_N(x) = ∫₀ˣ J_{μ+N} J_{μ+N+1}`. -/
noncomputable def hansenE (μ : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, besselJR (μ + N) t * besselJR (μ + N + 1) t

theorem intervalIntegrable_hansen {μ : ℝ} (hμ : 0 ≤ μ) (N : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun t => besselJR (μ + N) t * besselJR (μ + N + 1) t) volume a b := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine (intervalIntegrable_iff).2 (Measure.integrableOn_of_bounded (M := 1) (by simp)
    ((measurable_besselJR _).mul (measurable_besselJR _)).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_))
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := abs_besselJR_le_one (by linarith : 0 ≤ μ + N) t
  have h2 := abs_besselJR_le_one (by linarith : 0 ≤ μ + N + 1) t
  nlinarith [abs_nonneg (besselJR (μ + N) t), abs_nonneg (besselJR (μ + N + 1) t)]

theorem hasDerivAt_hansenE {μ : ℝ} (hμ : 0 ≤ μ) (N : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (hansenE μ N) (besselJR (μ + N) x * besselJR (μ + N + 1) x) x := by
  refine intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_hansen hμ N 0 x)
    ((measurable_besselJR _).mul (measurable_besselJR _)).stronglyMeasurable.stronglyMeasurableAtFilter
    ?_
  exact ((hasDerivAt_besselJR _ hx).continuousAt).mul (hasDerivAt_besselJR _ hx).continuousAt

theorem abs_hansenE_le {μ : ℝ} (hμ : 0 ≤ μ) (N : ℕ) {x : ℝ} (hx : 0 < x) :
    |hansenE μ N x| ≤ x * ((x / 2) ^ (μ + N) / Real.Gamma (μ + N + 1)) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  unfold hansenE
  rw [← Real.norm_eq_abs]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x)
    (C := (x / 2) ^ (μ + N) / Real.Gamma (μ + N + 1))
    (f := fun t => besselJR (μ + N) t * besselJR (μ + N + 1) t) fun t ht => by
      rw [uIoc_of_le hx.le] at ht
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := abs_besselJR_le (by linarith : 0 ≤ μ + N) ht.1
      have h2 := abs_besselJR_le_one (by linarith : 0 ≤ μ + N + 1) t
      have h3 : (t / 2) ^ (μ + N) ≤ (x / 2) ^ (μ + N) :=
        Real.rpow_le_rpow (by linarith [ht.1]) (by linarith [ht.2]) (by linarith)
      have hG : 0 < Real.Gamma (μ + N + 1) := Real.Gamma_pos_of_pos (by linarith)
      have h4 : |besselJR (μ + N) t| ≤ (x / 2) ^ (μ + N) / Real.Gamma (μ + N + 1) :=
        h1.trans (div_le_div_of_nonneg_right h3 hG.le)
      calc |besselJR (μ + N) t| * |besselJR (μ + N + 1) t|
          ≤ (x / 2) ^ (μ + N) / Real.Gamma (μ + N + 1) * 1 :=
            mul_le_mul h4 h2 (abs_nonneg _) (by positivity)
        _ = _ := mul_one _
  rw [sub_zero, abs_of_pos hx] at this
  linarith

theorem Gamma_add_nat_ge {μ : ℝ} (hμ : 0 ≤ μ) (N : ℕ) :
    Real.Gamma (μ + 1) * N ! ≤ Real.Gamma (μ + N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rw [Nat.factorial_succ, Nat.cast_mul, show μ + ((N + 1 : ℕ) : ℝ) + 1 = (μ + N + 1) + 1 by
      push_cast; ring, Real.Gamma_add_one (s := μ + N + 1) (ne_of_gt (by linarith))]
    have hG : 0 ≤ Real.Gamma (μ + 1) * N ! := by
      have := Real.Gamma_pos_of_pos (by linarith : 0 < μ + 1); positivity
    push_cast
    nlinarith

theorem tendsto_hansenE {μ : ℝ} (hμ : 0 ≤ μ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N : ℕ => hansenE μ N x) atTop (𝓝 0) := by
  have hG := Real.Gamma_pos_of_pos (by linarith : 0 < μ + 1)
  set K := x * ((x / 2) ^ μ / Real.Gamma (μ + 1))
  have hlim : Tendsto (fun N : ℕ => K * ((x / 2) ^ N / N !)) atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (x / 2)).const_mul K
  refine squeeze_zero_norm (fun N => ?_) hlim
  rw [Real.norm_eq_abs]
  refine (abs_hansenE_le hμ N hx).trans ?_
  have hN : 0 < Real.Gamma (μ + N + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hF : (0 : ℝ) < N ! := by exact_mod_cast N.factorial_pos
  rw [Real.rpow_add (by positivity), Real.rpow_natCast]
  have h1 := Gamma_add_nat_ge hμ N
  have hx2 : 0 ≤ (x / 2) ^ μ := by positivity
  have hx3 : 0 ≤ (x / 2) ^ N := by positivity
  simp only [K]
  rw [show x * ((x / 2) ^ μ / Real.Gamma (μ + 1)) * ((x / 2) ^ N / N !) =
    x * ((x / 2) ^ μ * (x / 2) ^ N / (Real.Gamma (μ + 1) * N !)) by field_simp]
  gcongr


/-! ### Conclusion -/

theorem eq_of_deriv_zero_of_tendsto {D : ℝ → ℝ} {b L : ℝ}
    (hd : ∀ θ ∈ Ioo 0 b, HasDerivAt D 0 θ) (hlim : Tendsto D (𝓝[>] 0) (𝓝 L)) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 b) : D θ = L := by
  have h1 := ge_of_deriv_nonneg_of_tendsto (f' := fun _ => 0) hd (fun _ _ => le_rfl) hlim hθ
  have h2 := ge_of_deriv_nonneg_of_tendsto (f := fun θ => -D θ) (f' := fun _ => 0)
    (fun t ht => by have := (hd t ht).neg; rw [neg_zero] at this; exact this)
    (fun _ _ => le_rfl) hlim.neg hθ
  linarith

theorem tendsto_besselJR_zero {l : ℝ} (hl : 0 < l) : Tendsto (besselJR l) (𝓝[>] 0) (𝓝 0) := by
  have hG := Real.Gamma_pos_of_pos (by linarith : 0 < l + 1)
  have hlim : Tendsto (fun y : ℝ => (y / 2) ^ l / Real.Gamma (l + 1)) (𝓝[>] 0) (𝓝 0) := by
    have := ((((continuous_id.div_const (2 : ℝ)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).rpow_const (p := l) (Or.inr hl.le)).div_const
      (Real.Gamma (l + 1))
    simpa [Real.zero_rpow hl.ne'] using this
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  rw [Real.norm_eq_abs]; exact abs_besselJR_le hl.le hy

theorem tendsto_besselJR_zero_order : Tendsto (besselJR 0) (𝓝[>] 0) (𝓝 1) := by
  have hA : ContinuousAt (besselJ (0 : ℂ)) 0 := by
    rw [show besselJ (0 : ℂ) = Complex.besselJ ((0 : ℤ) : ℂ) by
      funext z; rw [besselJ_eq_complexBesselJ]; simp]
    exact (Complex.analyticAt_besselJ_int 0 0).continuousAt
  have hc : ContinuousAt (besselJR 0) 0 := by
    show ContinuousAt (fun y : ℝ => (besselJ ((0 : ℝ) : ℂ) (y : ℂ)).re) 0
    rw [ofReal_zero]
    exact continuous_re.continuousAt.comp
      (hA.comp_of_eq (f := fun y : ℝ => (y : ℂ)) continuous_ofReal.continuousAt (by simp))
  have h1 : besselJR 0 0 = 1 := by
    simp [besselJR, besselJ_eq_complexBesselJ, Complex.besselJ_zero]
  have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rwa [h1] at this

theorem tendsto_hansenF {μ : ℝ} (hμ : 0 ≤ μ) (N : ℕ) :
    Tendsto (hansenF μ N) (𝓝[>] 0) (𝓝 (if μ = 0 then 1 else 0)) := by
  have hsum : Tendsto (fun y => ∑ n ∈ Finset.range N, besselJR (μ + ((n : ℝ) + 1)) y ^ 2) (𝓝[>] 0)
      (𝓝 (∑ n ∈ Finset.range N, (0 : ℝ) ^ 2)) :=
    tendsto_finsetSum _ fun n _ => (tendsto_besselJR_zero (by positivity)).pow 2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero] at hsum
  unfold hansenF
  split_ifs with h
  · subst h
    have := (tendsto_besselJR_zero_order.pow 2).add (hsum.const_mul 2)
    simpa using this
  · have := ((tendsto_besselJR_zero (lt_of_le_of_ne hμ (Ne.symm h))).pow 2).add (hsum.const_mul 2)
    simpa using this

theorem tendsto_hansenE_zero {μ : ℝ} (hμ : 0 ≤ μ) (N : ℕ) :
    Tendsto (hansenE μ N) (𝓝[>] 0) (𝓝 0) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine squeeze_zero_norm' ?_ (tendsto_id_zero)
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  rw [Real.norm_eq_abs]
  unfold hansenE
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := y) (C := 1)
    (f := fun t => besselJR (μ + N) t * besselJR (μ + N + 1) t) fun t _ => by
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := abs_besselJR_le_one (by linarith : 0 ≤ μ + N) t
      have h2 := abs_besselJR_le_one (by linarith : 0 ≤ μ + N + 1) t
      nlinarith [abs_nonneg (besselJR (μ + N) t), abs_nonneg (besselJR (μ + N + 1) t)]
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hy] at this
  linarith

/-- `F_N(x) ≤ 1 + 2|E_N(x)|`. -/
theorem hansenF_le {μ : ℝ} (hμ : 0 ≤ μ) (N : ℕ) {x : ℝ} (hx : 0 < x) :
    hansenF μ N x ≤ 1 + 2 * |hansenE μ N x| := by
  have hxI : x ∈ Ioo 0 (x + 1) := ⟨hx, by linarith⟩
  rcases hμ.lt_or_eq with hμ0 | rfl
  · set σ := -μ / 2
    have h3 : -μ < σ := by simp only [σ]; linarith
    have h4 : σ < 0 := by simp only [σ]; linarith
    set D := fun y => hansenF μ N y - (hansenG μ σ y).re + 2 * hansenE μ N y
    have hD : ∀ y ∈ Ioo 0 (x + 1), HasDerivAt D 0 y := by
      intro y hy
      have hG := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_hansenG hμ0 h3 h4 hy.1)
      refine (((hasDerivAt_hansenF μ N hy.1).sub hG).add
        ((hasDerivAt_hansenE hμ N hy.1).const_mul 2)).congr_deriv ?_
      simp only [reCLM_apply]
      rw [← besselJR_eq hy.1, show (2 * (μ : ℂ) / y * ((besselJR μ y : ℝ) : ℂ) ^ 2) =
        ((2 * μ / y * besselJR μ y ^ 2 : ℝ) : ℂ) by push_cast; ring, ofReal_re]
      ring
    have hlim : Tendsto D (𝓝[>] 0) (𝓝 (0 - 0 + 2 * 0)) := by
      have hF := tendsto_hansenF hμ N
      simp only [hμ0.ne', ↓reduceIte] at hF
      exact (hF.sub ((Complex.continuous_re.tendsto _).comp (tendsto_hansenG_zero hμ0 h3 h4))).add
        ((tendsto_hansenE_zero hμ N).const_mul 2)
    have h := eq_of_deriv_zero_of_tendsto hD hlim hxI
    simp only [D] at h
    have hGle := re_hansenG_le_one hμ0 h3 h4 hx
    have := neg_abs_le (hansenE μ N x)
    linarith
  · set D := fun y => hansenF 0 N y + 2 * hansenE 0 N y
    have hD : ∀ y ∈ Ioo 0 (x + 1), HasDerivAt D 0 y := by
      intro y hy
      refine ((hasDerivAt_hansenF 0 N hy.1).add
        ((hasDerivAt_hansenE le_rfl N hy.1).const_mul 2)).congr_deriv ?_
      ring
    have hlim : Tendsto D (𝓝[>] 0) (𝓝 (1 + 2 * 0)) := by
      have hF := tendsto_hansenF (le_refl (0 : ℝ)) N
      simp only [↓reduceIte] at hF
      exact hF.add ((tendsto_hansenE_zero le_rfl N).const_mul 2)
    have h := eq_of_deriv_zero_of_tendsto hD hlim hxI
    simp only [D] at h
    have := neg_abs_le (hansenE 0 N x)
    linarith

/-- **DLMF 10.14.1** (second): `|J_ν(x)| ≤ 2^{−1/2}`, `ν ≥ 1`, `x ∈ ℝ` (Watson §13.42 (10)). -/
theorem dlmf_10_14_1_half {ν : ℝ} (hν : 1 ≤ ν) (x : ℝ) :
    ‖besselJ ν x‖ ≤ 2 ^ (-(1 / 2 : ℝ)) := by
  have hpos : ∀ y : ℝ, 0 < y → ‖besselJ ν y‖ ≤ 2 ^ (-(1 / 2 : ℝ)) := by
    intro y hy
    set μ := ν - 1
    have hμ : 0 ≤ μ := by simp only [μ]; linarith
    have hsq : 2 * besselJR ν y ^ 2 ≤ 1 := by
      have hb : ∀ N : ℕ, 2 * besselJR ν y ^ 2 ≤ 1 + 2 * |hansenE μ (N + 1) y| := by
        intro N
        refine le_trans ?_ (hansenF_le hμ (N + 1) hy)
        unfold hansenF
        rw [Finset.sum_range_succ']
        have hν' : μ + ((0 : ℕ) + 1 : ℝ) = ν := by simp only [μ]; push_cast; ring
        simp only [Nat.cast_zero] at hν' ⊢
        rw [show μ + ((0 : ℝ) + 1) = ν by simp only [μ]; ring]
        have : 0 ≤ ∑ n ∈ Finset.range N, besselJR (μ + (((n + 1 : ℕ) : ℝ) + 1)) y ^ 2 :=
          Finset.sum_nonneg fun n _ => sq_nonneg _
        nlinarith [sq_nonneg (besselJR μ y)]
      have hlim : Tendsto (fun N : ℕ => 1 + 2 * |hansenE μ (N + 1) y|) atTop (𝓝 (1 + 2 * |0|)) :=
        ((((tendsto_hansenE hμ hy).comp (tendsto_add_atTop_nat 1)).abs).const_mul 2).const_add 1
      simp only [abs_zero, mul_zero, add_zero] at hlim
      exact ge_of_tendsto' hlim hb
    rw [← besselJR_eq hy, Complex.norm_real, Real.norm_eq_abs]
    have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = √(1 / 2) := by
      rw [Real.sqrt_eq_rpow, Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow,
        Real.rpow_neg (by norm_num), inv_eq_one_div]
    rw [h2]
    exact Real.abs_le_sqrt (by linarith)
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [show x = -(-x) by ring, norm_besselJ_neg_ofReal]; exact hpos _ (by linarith)
  · rw [ofReal_zero, besselJ_eq_complexBesselJ, Complex.besselJ_zero]
    have : (ν : ℂ) ≠ 0 := by exact_mod_cast (by linarith : ν ≠ 0)
    simp only [this, ↓reduceIte, norm_zero]
    positivity
  · exact hpos x h

end Azurite.DLMF
