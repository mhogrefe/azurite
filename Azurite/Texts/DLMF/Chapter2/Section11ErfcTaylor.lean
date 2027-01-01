/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter2.Section11ErfcLocal

@[expose] public section

/-!
# DLMF 2.11.15 near the Stokes line: the regular part

The function `G(τ) = τ^α/(τ − τ₀) − τ₀^{α−1} τ w′(τ)/(w(τ) − w(τ₀))` of `stokes_repr` has a
removable singularity at the pole `τ₀`: `stokesGhat` is its analytic continuation, written with
difference quotients. On a fixed circle `|ξ − 1| = r` around the saddle point, Cauchy's formula
gives the Taylor coefficients `stokesTc` of `G` at `1` and the Taylor remainder `stokesTr`
(`stokesGhat_taylor`), with bounds in terms of `max |G|` on the circle.
-/

open Complex Filter Topology Set MeasureTheory Metric
open scoped Real

namespace Azurite.DLMF

/-- A disc about `1` on which `w` is analytic with `|w′ − 1| ≤ 1/2`. -/
structure StokesDisc (R : ℝ) : Prop where
  pos : 0 < R
  le_one : R ≤ 1
  sub : ball (1 : ℂ) R ⊆ stokesU
  deriv_le : ∀ τ ∈ ball (1 : ℂ) R, ‖deriv stokesW τ - 1‖ ≤ 1 / 2

theorem exists_stokesDisc : ∃ R, StokesDisc R := by
  obtain ⟨r₁, h0, h1, hs, hd⟩ := exists_stokesW_ball
  exact ⟨r₁, h0, h1, hs, hd⟩

theorem ball_one_subset_slitPlane {R : ℝ} (hR : R ≤ 1) : ball (1 : ℂ) R ⊆ slitPlane := by
  intro u hu
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  have h1 := (Complex.abs_re_le_norm (u - 1)).trans_lt (mem_ball_iff_norm.mp hu)
  rw [sub_re, one_re, abs_lt] at h1
  linarith

theorem norm_stokesTau0_sub_one_le (θ : ℝ) : ‖stokesTau0 θ - 1‖ ≤ |θ - π| := by
  rw [stokesTau0, show (((θ - π : ℝ) : ℂ) * I) = I * ((θ - π : ℝ) : ℂ) by ring]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by simp)

namespace StokesDisc

variable {R : ℝ} (hD : StokesDisc R)
include hD

theorem norm_stokesW_sub_ge {a b : ℂ} (ha : a ∈ ball (1 : ℂ) R) (hb : b ∈ ball (1 : ℂ) R) :
    1 / 2 * ‖a - b‖ ≤ ‖stokesW a - stokesW b‖ := by
  have h := stokesW_sub_le hD.sub hD.deriv_le ha hb
  have h2 : ‖a - b‖ ≤ ‖stokesW a - stokesW b‖ + ‖stokesW a - stokesW b - (a - b)‖ := by
    calc ‖a - b‖ = ‖(stokesW a - stokesW b) - (stokesW a - stokesW b - (a - b))‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
  linarith

theorem stokesW_sub_ne_zero {a b : ℂ} (ha : a ∈ ball (1 : ℂ) R) (hb : b ∈ ball (1 : ℂ) R)
    (hab : a ≠ b) : stokesW a - stokesW b ≠ 0 := by
  intro h
  have := hD.norm_stokesW_sub_ge ha hb
  rw [h, norm_zero] at this
  have : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  linarith

theorem norm_dslope_stokesW_sub_one_le {τ₀ u : ℂ} (hτ₀ : τ₀ ∈ ball (1 : ℂ) R)
    (hu : u ∈ ball (1 : ℂ) R) : ‖dslope stokesW τ₀ u - 1‖ ≤ 1 / 2 := by
  by_cases h : u = τ₀
  · subst h; rw [dslope_same]; exact hD.deriv_le u hu
  · rw [dslope_of_ne _ h, slope_def_field]
    have hne : u - τ₀ ≠ 0 := sub_ne_zero.mpr h
    rw [show (stokesW u - stokesW τ₀) / (u - τ₀) - 1 =
      (stokesW u - stokesW τ₀ - (u - τ₀)) / (u - τ₀) by field_simp, norm_div,
      div_le_iff₀ (norm_pos_iff.mpr hne)]
    exact stokesW_sub_le hD.sub hD.deriv_le hu hτ₀

theorem dslope_stokesW_ne_zero {τ₀ u : ℂ} (hτ₀ : τ₀ ∈ ball (1 : ℂ) R)
    (hu : u ∈ ball (1 : ℂ) R) : dslope stokesW τ₀ u ≠ 0 := by
  intro h
  have := hD.norm_dslope_stokesW_sub_one_le hτ₀ hu
  rw [h, zero_sub, norm_neg, norm_one] at this
  norm_num at this

end StokesDisc

/-- The analytic continuation of `stokesG` across the pole `τ₀`:
`(τ^α − τ₀^α)/(τ − τ₀) + τ₀^{α−1} (τ₀ W(τ) − τ w′(τ))/((τ − τ₀) W(τ))`, `W = dslope w τ₀`. -/
noncomputable def stokesGhat (θ : ℝ) (α u : ℂ) : ℂ :=
  dslope (fun v : ℂ => v ^ α) (stokesTau0 θ) u +
    stokesTau0 θ ^ (α - 1) *
      dslope (fun v => stokesTau0 θ * dslope stokesW (stokesTau0 θ) v - v * deriv stokesW v)
        (stokesTau0 θ) u / dslope stokesW (stokesTau0 θ) u

theorem stokesGhat_eq {R : ℝ} (hD : StokesDisc R) {θ : ℝ} (hτ₀ : stokesTau0 θ ∈ ball (1 : ℂ) R)
    (α : ℂ) {u : ℂ} (hu : u ∈ ball (1 : ℂ) R) (hne : u ≠ stokesTau0 θ) :
    stokesGhat θ α u = stokesG θ α u := by
  set τ₀ := stokesTau0 θ
  have h0 : τ₀ ≠ 0 := stokesTau0_ne_zero θ
  have hsub : u - τ₀ ≠ 0 := sub_ne_zero.mpr hne
  have hw : stokesW u - stokesW τ₀ ≠ 0 := hD.stokesW_sub_ne_zero hu hτ₀ hne
  have hN : τ₀ * dslope stokesW τ₀ τ₀ - τ₀ * deriv stokesW τ₀ = 0 := by
    rw [dslope_same]; ring
  rw [stokesGhat, stokesG, dslope_of_ne _ hne, dslope_of_ne _ hne, dslope_of_ne _ hne,
    slope_def_field, slope_def_field, slope_def_field, hN, dslope_of_ne _ hne, slope_def_field,
    Complex.cpow_sub _ _ h0, Complex.cpow_one]
  rw [show stokesTau0 θ = τ₀ from rfl]
  field_simp
  ring

theorem differentiableOn_stokesGhat {R : ℝ} (hD : StokesDisc R) {θ : ℝ}
    (hτ₀ : stokesTau0 θ ∈ ball (1 : ℂ) R) (α : ℂ) :
    DifferentiableOn ℂ (stokesGhat θ α) (ball (1 : ℂ) R) := by
  set τ₀ := stokesTau0 θ
  have hn : ball (1 : ℂ) R ∈ 𝓝 τ₀ := isOpen_ball.mem_nhds hτ₀
  have hW : DifferentiableOn ℂ stokesW (ball (1 : ℂ) R) := differentiableOn_stokesW.mono hD.sub
  have hW' : DifferentiableOn ℂ (deriv stokesW) (ball (1 : ℂ) R) :=
    differentiableOn_deriv_stokesW.mono hD.sub
  have hpow : DifferentiableOn ℂ (fun v : ℂ => v ^ α) (ball (1 : ℂ) R) := fun v hv =>
    (differentiableAt_id.cpow (differentiableAt_const α)
      (ball_one_subset_slitPlane hD.le_one hv)).differentiableWithinAt
  have hdW : DifferentiableOn ℂ (dslope stokesW τ₀) (ball (1 : ℂ) R) :=
    (differentiableOn_dslope hn).mpr hW
  have hNn : DifferentiableOn ℂ
      (fun v => τ₀ * dslope stokesW τ₀ v - v * deriv stokesW v) (ball (1 : ℂ) R) :=
    (hdW.const_mul τ₀).sub (differentiableOn_id.mul hW')
  refine ((differentiableOn_dslope hn).mpr hpow).add ?_
  refine (((differentiableOn_dslope hn).mpr hNn).const_mul _).div hdW fun u hu => ?_
  exact hD.dslope_stokesW_ne_zero hτ₀ hu

/-! ### Cauchy's formula on a circle about the saddle point -/

/-- The Taylor coefficients of `G` at `1`, from the circle `|ξ − 1| = r`. -/
noncomputable def stokesTc (r θ : ℝ) (α : ℂ) (k : ℕ) : ℂ :=
  (2 * π * I)⁻¹ * ∮ ξ in C(1, r), stokesG θ α ξ / (ξ - 1) ^ (k + 1)

/-- The Taylor remainder factor `(2πi)⁻¹ ∮ G(ξ)/((ξ − 1)^N (ξ − u)) dξ`. -/
noncomputable def stokesTr (r θ : ℝ) (α : ℂ) (N : ℕ) (u : ℂ) : ℂ :=
  (2 * π * I)⁻¹ * ∮ ξ in C(1, r), stokesG θ α ξ / ((ξ - 1) ^ N * (ξ - u))

theorem norm_two_pi_I_inv : ‖(2 * π * I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
  rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  norm_num

section circle

variable {R r θ : ℝ} (hD : StokesDisc R) (hr : 0 < r) (hrR : r < R)
  (hτ : ‖stokesTau0 θ - 1‖ < r) (α : ℂ)
include hD hr hrR hτ

omit hD hr in
theorem stokesTau0_mem_ball : stokesTau0 θ ∈ ball (1 : ℂ) R :=
  mem_ball_iff_norm.mpr (hτ.trans hrR)

omit hr in
theorem stokesG_eq_hat_sphere : EqOn (stokesG θ α) (stokesGhat θ α) (sphere (1 : ℂ) r) := by
  intro ξ hξ
  have hξ' : ‖ξ - 1‖ = r := mem_sphere_iff_norm.mp hξ
  refine (stokesGhat_eq hD (stokesTau0_mem_ball hrR hτ) α
    (mem_ball_iff_norm.mpr (by rw [hξ']; exact hrR)) ?_).symm
  intro h; rw [h] at hξ'; linarith

omit hr in
theorem continuousOn_stokesG_sphere : ContinuousOn (stokesG θ α) (sphere (1 : ℂ) r) := by
  refine ((differentiableOn_stokesGhat hD (stokesTau0_mem_ball hrR hτ) α).continuousOn.mono
    fun ξ hξ => mem_ball_iff_norm.mpr ?_).congr (stokesG_eq_hat_sphere hD hrR hτ α)
  rw [mem_sphere_iff_norm.mp hξ]; exact hrR

theorem stokesTr_zero {u : ℂ} (hu : u ∈ ball (1 : ℂ) r) :
    stokesTr r θ α 0 u = stokesGhat θ α u := by
  have hcl : DifferentiableOn ℂ (stokesGhat θ α) (closedBall (1 : ℂ) r) :=
    (differentiableOn_stokesGhat hD (stokesTau0_mem_ball hrR hτ) α).mono
      (closedBall_subset_ball hrR)
  have hC := hcl.circleIntegral_sub_inv_smul hu
  rw [stokesTr, circleIntegral.integral_congr hr.le (g := fun ξ => (ξ - u)⁻¹ • stokesGhat θ α ξ)
    fun ξ hξ => by
      simp only [pow_zero, one_mul, smul_eq_mul]
      rw [stokesG_eq_hat_sphere hD hrR hτ α hξ, div_eq_inv_mul], hC, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), one_mul]

theorem stokesTr_succ {u : ℂ} (hu : u ∈ ball (1 : ℂ) r) (N : ℕ) :
    stokesTr r θ α N u = stokesTc r θ α N + (u - 1) * stokesTr r θ α (N + 1) u := by
  have hG := continuousOn_stokesG_sphere hD hrR hτ α
  have hne1 : ∀ ξ ∈ sphere (1 : ℂ) r, ξ - 1 ≠ 0 := fun ξ hξ h => by
    have := mem_sphere_iff_norm.mp hξ; rw [h, norm_zero] at this; linarith
  have hneu : ∀ ξ ∈ sphere (1 : ℂ) r, ξ - u ≠ 0 := fun ξ hξ h => by
    have h1 := mem_sphere_iff_norm.mp hξ
    rw [sub_eq_zero] at h; rw [h] at h1
    exact absurd (mem_ball_iff_norm.mp hu) (by rw [h1]; exact lt_irrefl r)
  have i1 : CircleIntegrable (fun ξ => stokesG θ α ξ / (ξ - 1) ^ (N + 1)) 1 r :=
    (hG.div (by fun_prop) fun ξ hξ => pow_ne_zero _ (hne1 ξ hξ)).circleIntegrable hr.le
  have i2 : CircleIntegrable (fun ξ => (u - 1) • (stokesG θ α ξ / ((ξ - 1) ^ (N + 1) * (ξ - u))))
      1 r :=
    ((hG.div (by fun_prop) fun ξ hξ => mul_ne_zero (pow_ne_zero _ (hne1 ξ hξ)) (hneu ξ hξ)).const_smul
      (u - 1)).circleIntegrable hr.le
  have hpt : EqOn (fun ξ => stokesG θ α ξ / ((ξ - 1) ^ N * (ξ - u)))
      (fun ξ => stokesG θ α ξ / (ξ - 1) ^ (N + 1) +
        (u - 1) • (stokesG θ α ξ / ((ξ - 1) ^ (N + 1) * (ξ - u)))) (sphere (1 : ℂ) r) := by
    intro ξ hξ
    have h1 := hne1 ξ hξ
    have h2 := hneu ξ hξ
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [stokesTr, circleIntegral.integral_congr hr.le hpt, circleIntegral.integral_add i1 i2,
    circleIntegral.integral_smul, stokesTc, stokesTr, smul_eq_mul]
  ring

/-- **Taylor's formula with Cauchy remainder** for `Ĝ` at `1`. -/
theorem stokesGhat_taylor {u : ℂ} (hu : u ∈ ball (1 : ℂ) r) (N : ℕ) :
    stokesGhat θ α u = ∑ k ∈ Finset.range N, stokesTc r θ α k * (u - 1) ^ k +
      (u - 1) ^ N * stokesTr r θ α N u := by
  induction N with
  | zero => simp [stokesTr_zero hD hr hrR hτ α hu]
  | succ N ih =>
    rw [ih, stokesTr_succ hD hr hrR hτ α hu N, Finset.sum_range_succ]
    ring

omit hD hrR hτ in
theorem norm_stokesTc_le {M : ℝ} (hM : ∀ ξ ∈ sphere (1 : ℂ) r, ‖stokesG θ α ξ‖ ≤ M) (k : ℕ) :
    ‖stokesTc r θ α k‖ ≤ M / r ^ k := by
  have hb : ∀ ξ ∈ sphere (1 : ℂ) r, ‖stokesG θ α ξ / (ξ - 1) ^ (k + 1)‖ ≤ M / r ^ (k + 1) := by
    intro ξ hξ
    rw [norm_div, norm_pow, mem_sphere_iff_norm.mp hξ]
    exact div_le_div_of_nonneg_right (hM ξ hξ) (by positivity)
  rw [stokesTc, norm_mul, norm_two_pi_I_inv]
  calc (2 * π)⁻¹ * ‖∮ ξ in C(1, r), stokesG θ α ξ / (ξ - 1) ^ (k + 1)‖
      ≤ (2 * π)⁻¹ * (2 * π * r * (M / r ^ (k + 1))) := by
        gcongr; exact circleIntegral.norm_integral_le_of_norm_le_const hr.le hb
    _ = M / r ^ k := by
        have := Real.pi_pos
        field_simp
        ring

omit hD hrR hτ in
theorem norm_stokesTr_le {M : ℝ} (hM : ∀ ξ ∈ sphere (1 : ℂ) r, ‖stokesG θ α ξ‖ ≤ M)
    {u : ℂ} (hu : ‖u - 1‖ < r) (N : ℕ) :
    ‖stokesTr r θ α N u‖ ≤ r * M / (r ^ N * (r - ‖u - 1‖)) := by
  have hd : 0 < r - ‖u - 1‖ := by linarith
  have hM0 : 0 ≤ M := by
    have hmem : (1 + r : ℂ) ∈ sphere (1 : ℂ) r := by
      rw [mem_sphere_iff_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
    exact (norm_nonneg _).trans (hM _ hmem)
  have hb : ∀ ξ ∈ sphere (1 : ℂ) r, ‖stokesG θ α ξ / ((ξ - 1) ^ N * (ξ - u))‖ ≤
      M / (r ^ N * (r - ‖u - 1‖)) := by
    intro ξ hξ
    have h1 := mem_sphere_iff_norm.mp hξ
    have h2 : r - ‖u - 1‖ ≤ ‖ξ - u‖ := by
      have := norm_sub_norm_le (ξ - 1) (u - 1)
      rw [h1, show ξ - 1 - (u - 1) = ξ - u by ring] at this
      linarith
    rw [norm_div, norm_mul, norm_pow, h1]
    exact div_le_div₀ hM0 (hM ξ hξ) (by positivity) (by gcongr)
  rw [stokesTr, norm_mul, norm_two_pi_I_inv]
  calc (2 * π)⁻¹ * ‖∮ ξ in C(1, r), stokesG θ α ξ / ((ξ - 1) ^ N * (ξ - u))‖
      ≤ (2 * π)⁻¹ * (2 * π * r * (M / (r ^ N * (r - ‖u - 1‖)))) := by
        gcongr; exact circleIntegral.norm_integral_le_of_norm_le_const hr.le hb
    _ = r * M / (r ^ N * (r - ‖u - 1‖)) := by
        have := Real.pi_pos
        field_simp

end circle

/-! ### Uniformity in `(θ, α)` -/

theorem continuous_stokesTau0 : Continuous stokesTau0 := by
  unfold stokesTau0; fun_prop

theorem continuousAt_stokesG_param {R : ℝ} (hD : StokesDisc R) {q : (ℝ × ℂ) × ℂ}
    (hτ : stokesTau0 q.1.1 ∈ ball (1 : ℂ) R) (hu : q.2 ∈ ball (1 : ℂ) R)
    (hne : q.2 ≠ stokesTau0 q.1.1) :
    ContinuousAt (fun q : (ℝ × ℂ) × ℂ => stokesG q.1.1 q.1.2 q.2) q := by
  have hτc : ContinuousAt (fun q : (ℝ × ℂ) × ℂ => stokesTau0 q.1.1) q :=
    (continuous_stokesTau0.comp (by fun_prop)).continuousAt
  have hslit := ball_one_subset_slitPlane hD.le_one
  have h1 : ContinuousAt (fun q : (ℝ × ℂ) × ℂ => q.2 ^ q.1.2) q :=
    continuousAt_snd.cpow (continuousAt_snd.comp continuousAt_fst) (hslit hu)
  have h2 : ContinuousAt (fun q : (ℝ × ℂ) × ℂ => stokesTau0 q.1.1 ^ (q.1.2 - 1)) q :=
    hτc.cpow ((continuousAt_snd.comp continuousAt_fst).sub continuousAt_const) (hslit hτ)
  have hWc : ∀ v ∈ ball (1 : ℂ) R, ContinuousAt stokesW v := fun v hv =>
    (differentiableAt_stokesW (hD.sub hv)).continuousAt
  have hW'c : ContinuousAt (deriv stokesW) q.2 :=
    (differentiableOn_deriv_stokesW.differentiableAt
      (isOpen_stokesU.mem_nhds (hD.sub hu))).continuousAt
  have h3 : ContinuousAt (fun q : (ℝ × ℂ) × ℂ => stokesW q.2 - stokesW (stokesTau0 q.1.1)) q :=
    ((hWc _ hu).comp continuousAt_snd).sub
      ((hWc _ hτ).comp (f := fun q : (ℝ × ℂ) × ℂ => stokesTau0 q.1.1) hτc)
  have hd1 : q.2 - stokesTau0 q.1.1 ≠ 0 := sub_ne_zero.mpr hne
  have hd2 : stokesW q.2 - stokesW (stokesTau0 q.1.1) ≠ 0 := hD.stokesW_sub_ne_zero hu hτ hne
  unfold stokesG
  exact (h1.div (continuousAt_snd.sub hτc) hd1).sub
    (((h2.mul continuousAt_snd).mul (hW'c.comp continuousAt_snd)).div h3 hd2)

section uniform

variable {R r : ℝ} (hD : StokesDisc R) (hr : 0 < r) (hrR : r < R)
include hD hr hrR

omit hD hr in
theorem stokes_param_ok {θ : ℝ} (hθ : |θ - π| < r) {ξ : ℂ} (hξ : ξ ∈ sphere (1 : ℂ) r) :
    stokesTau0 θ ∈ ball (1 : ℂ) R ∧ ξ ∈ ball (1 : ℂ) R ∧ ξ ≠ stokesTau0 θ := by
  have hτ : ‖stokesTau0 θ - 1‖ < r := (norm_stokesTau0_sub_one_le θ).trans_lt hθ
  have h1 := mem_sphere_iff_norm.mp hξ
  refine ⟨stokesTau0_mem_ball hrR hτ, mem_ball_iff_norm.mpr (by rw [h1]; exact hrR), ?_⟩
  intro h; rw [h] at h1; linarith

omit hr in
/-- A bound for `G` on the circle, uniform for `|θ − π| ≤ r₂ < r` and `|α| ≤ A`. -/
theorem exists_stokesG_sphere_bound {r₂ : ℝ} (hr₂ : r₂ < r) (A : ℝ) :
    ∃ M : ℝ, ∀ θ : ℝ, |θ - π| ≤ r₂ → ∀ α : ℂ, ‖α‖ ≤ A → ∀ ξ ∈ sphere (1 : ℂ) r,
      ‖stokesG θ α ξ‖ ≤ M := by
  set Kset : Set ((ℝ × ℂ) × ℂ) :=
    (Icc (π - r₂) (π + r₂) ×ˢ closedBall (0 : ℂ) A) ×ˢ sphere (1 : ℂ) r
  have hK : IsCompact Kset :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).prod (isCompact_sphere _ _)
  have hc : ContinuousOn (fun q : (ℝ × ℂ) × ℂ => stokesG q.1.1 q.1.2 q.2) Kset := by
    intro q hq
    have hθ : |q.1.1 - π| < r := by
      have := hq.1.1; rw [mem_Icc] at this
      exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith, by linarith⟩) hr₂
    obtain ⟨h1, h2, h3⟩ := stokes_param_ok hrR hθ hq.2
    exact (continuousAt_stokesG_param hD h1 h2 h3).continuousWithinAt
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨M, fun θ hθ α hα ξ hξ => hM ((θ, α), ξ) ⟨⟨?_, ?_⟩, hξ⟩⟩
  · rw [abs_le] at hθ; exact ⟨by linarith, by linarith⟩
  · simpa using hα

/-- The Taylor coefficients are continuous in `(θ, α)`. -/
theorem continuousOn_stokesTc (k : ℕ) :
    ContinuousOn (fun p : ℝ × ℂ => stokesTc r p.1 p.2 k) {p | |p.1 - π| < r} := by
  set S : Set (ℝ × ℂ) := {p | |p.1 - π| < r}
  rw [continuousOn_iff_continuous_domRestrict]
  show Continuous fun x : S => (2 * π * I)⁻¹ * ∫ t in (0 : ℝ)..2 * π,
    deriv (circleMap 1 r) t • (stokesG (x : ℝ × ℂ).1 (x : ℝ × ℂ).2 (circleMap 1 r t) /
      (circleMap 1 r t - 1) ^ (k + 1))
  refine continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 (2 * π))
  simp only [deriv_circleMap]
  have hG : Continuous fun x : S × ℝ =>
      stokesG (x.1 : ℝ × ℂ).1 (x.1 : ℝ × ℂ).2 (circleMap 1 r x.2) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    obtain ⟨h1, h2, h3⟩ := stokes_param_ok hrR x.1.2 (circleMap_mem_sphere 1 hr.le x.2)
    exact ContinuousAt.comp (f := fun x : S × ℝ => ((x.1 : ℝ × ℂ), circleMap 1 r x.2))
      (continuousAt_stokesG_param (q := ((x.1 : ℝ × ℂ), circleMap 1 r x.2)) hD h1 h2 h3)
      (by fun_prop : Continuous fun x : S × ℝ => ((x.1 : ℝ × ℂ), circleMap 1 r x.2)).continuousAt
  have hden : ∀ x : S × ℝ, (circleMap 1 r x.2 - 1) ^ (k + 1) ≠ 0 := fun x =>
    pow_ne_zero _ (sub_ne_zero.mpr (circleMap_ne_center hr.ne'))
  exact (by fun_prop : Continuous fun x : S × ℝ => circleMap 0 r x.2 * I).smul
    (hG.div (by fun_prop) hden)

end uniform

/-! ### `G` on the positive axis away from `1` -/

theorem one_le_rpow_add_rpow {u : ℝ} (hu : 0 < u) (M : ℕ) :
    1 ≤ u ^ (M : ℝ) + u ^ (-(M : ℝ)) := by
  have h1 := Real.rpow_nonneg hu.le (M : ℝ)
  have h2 := Real.rpow_nonneg hu.le (-(M : ℝ))
  rcases le_total 1 u with h | h
  · have := Real.one_le_rpow h (Nat.cast_nonneg M); linarith
  · have := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu h
      (neg_nonpos.mpr (Nat.cast_nonneg M)); linarith

theorem add_one_le_rpow_add_rpow {u : ℝ} (hu : 0 < u) {M : ℕ} (hM : 1 ≤ M) :
    u + 1 ≤ 2 * (u ^ (M : ℝ) + u ^ (-(M : ℝ))) := by
  have h1 := Real.rpow_nonneg hu.le (M : ℝ)
  have h2 := Real.rpow_nonneg hu.le (-(M : ℝ))
  have h3 := one_le_rpow_add_rpow hu M
  rcases le_total 1 u with h | h
  · have : u ≤ u ^ (M : ℝ) := by
      calc u = u ^ (1 : ℝ) := (Real.rpow_one u).symm
        _ ≤ u ^ (M : ℝ) := Real.rpow_le_rpow_of_exponent_le h (by exact_mod_cast hM)
    linarith
  · linarith

theorem realW_pos {x : ℝ} (hx : 1 < x) : 0 < realW x := by
  obtain ⟨q, hq, h⟩ := realW_eq (by linarith : (0 : ℝ) < x)
  rw [h]; exact mul_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))

theorem realW_neg {x : ℝ} (hx0 : 0 < x) (hx : x < 1) : realW x < 0 := by
  obtain ⟨q, hq, h⟩ := realW_eq hx0
  rw [h]; exact mul_neg_of_neg_of_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))

/-- `|w(u)| ≥ m₀ > 0` on the positive axis for `|u − 1| ≥ ε`. -/
theorem exists_realW_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ u : ℝ, 0 < u → ε ≤ |u - 1| → m₀ ≤ |realW u| := by
  refine ⟨min (realW (1 + ε)) (-realW (1 - ε)),
    lt_min (realW_pos (by linarith)) (by linarith [realW_neg (by linarith) (by linarith :
      1 - ε < 1)]), fun u hu h => ?_⟩
  rcases le_total 1 u with h1 | h1
  · rw [abs_of_nonneg (by linarith)] at h
    have hm := strictMonoOn_realW.monotoneOn (show (0 : ℝ) < 1 + ε by linarith)
      (show (0 : ℝ) < u from hu) (by linarith)
    rw [abs_of_nonneg (realW_nonneg h1)]
    exact (min_le_left _ _).trans hm
  · rw [abs_of_nonpos (by linarith)] at h
    have hm := strictMonoOn_realW.monotoneOn (show (0 : ℝ) < u from hu)
      (show (0 : ℝ) < 1 - ε by linarith) (by linarith)
    rw [abs_of_nonpos (realW_nonpos hu h1)]
    exact (min_le_right _ _).trans (by linarith)

theorem norm_stokesTau0_cpow_le {θ : ℝ} (hθ : |θ - π| ≤ 1) {α : ℂ} {A : ℝ} (hα : ‖α‖ ≤ A) :
    ‖stokesTau0 θ ^ (α - 1)‖ ≤ Real.exp A := by
  rw [stokesTau0_cpow (hθ.trans_lt (by linarith [Real.pi_gt_three])), Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hre : ((α - 1) * (((θ - π : ℝ) : ℂ) * I)).re = -(α.im * (θ - π)) := by
    simp [mul_re, mul_im]
  rw [hre]
  have h1 : |α.im * (θ - π)| ≤ A := by
    rw [abs_mul]
    calc |α.im| * |θ - π| ≤ ‖α‖ * 1 :=
          mul_le_mul (Complex.abs_im_le_norm α) hθ (abs_nonneg _) (norm_nonneg _)
      _ ≤ A := by linarith
  linarith [neg_abs_le (α.im * (θ - π)), (abs_le.mp h1).1]

theorem stokesG_far_bound {R : ℝ} (hD : StokesDisc R) {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hW : ∀ u : ℝ, 0 < u → R / 4 ≤ |u - 1| → m₀ ≤ |realW u|) {θ : ℝ}
    (hθ1 : |θ - π| ≤ R / 8) (hθ2 : |θ - π| ≤ m₀ / 3) {α : ℂ} {A : ℝ} (hα : ‖α‖ ≤ A)
    {M : ℕ} (hAM : A ≤ M) (hM1 : 1 ≤ M) {u : ℝ} (hu : 0 < u) (hfar : R / 4 ≤ |u - 1|) :
    ‖stokesG θ α u‖ ≤ (8 / R + 4 * Real.exp A / m₀ ^ 2) * (u ^ (M : ℝ) + u ^ (-(M : ℝ))) := by
  have hR := hD.pos
  have hR1 := hD.le_one
  set τ₀ := stokesTau0 θ
  set X := u ^ (M : ℝ) + u ^ (-(M : ℝ))
  have hX1 : 1 ≤ X := one_le_rpow_add_rpow hu M
  have hτ1 : ‖τ₀ - 1‖ ≤ R / 8 := (norm_stokesTau0_sub_one_le θ).trans hθ1
  have hτR : τ₀ ∈ ball (1 : ℂ) R := mem_ball_iff_norm.mpr (by linarith)
  have hnu : ‖(u : ℂ) - 1‖ = |u - 1| := by
    rw [show (u : ℂ) - 1 = ((u - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs]
  -- the first term
  have hden1 : R / 8 ≤ ‖(u : ℂ) - τ₀‖ := by
    have := norm_sub_norm_le ((u : ℂ) - 1) (τ₀ - 1)
    rw [hnu, show (u : ℂ) - 1 - (τ₀ - 1) = (u : ℂ) - τ₀ by ring] at this
    linarith
  have hpow : ‖(u : ℂ) ^ α‖ ≤ X := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]
    exact rpow_le_pow_add_pow hu ((Complex.abs_re_le_norm α).trans (hα.trans hAM))
  have t1 : ‖(u : ℂ) ^ α / ((u : ℂ) - τ₀)‖ ≤ 8 / R * X := by
    rw [norm_div]
    calc ‖(u : ℂ) ^ α‖ / ‖(u : ℂ) - τ₀‖ ≤ X / (R / 8) :=
          div_le_div₀ (by linarith) hpow (by positivity) hden1
      _ = 8 / R * X := by field_simp
  -- the second term
  have hrW : m₀ ≤ |realW u| := hW u hu hfar
  have hrW0 : realW u ≠ 0 := fun h => by rw [h, abs_zero] at hrW; linarith
  have hWu : stokesW u = (realW u : ℂ) := stokesW_ofReal hu
  have huw' : (u : ℂ) * deriv stokesW u = ((u : ℂ) - 1) / (realW u : ℂ) := by
    have h := stokesW_mul_deriv (ofReal_mem_stokesU hu)
    rw [hWu] at h
    have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    have hr0 : (realW u : ℂ) ≠ 0 := by exact_mod_cast hrW0
    field_simp
    linear_combination (u : ℂ) * h - mul_inv_cancel₀ hu0
  have hwτ : ‖stokesW τ₀‖ ≤ m₀ / 2 := by
    have h := stokesW_sub_le hD.sub hD.deriv_le hτR (mem_ball_self hR)
    rw [stokesW_one, sub_zero] at h
    have h2 : ‖stokesW τ₀‖ ≤ ‖stokesW τ₀ - (τ₀ - 1)‖ + ‖τ₀ - 1‖ := by
      calc ‖stokesW τ₀‖ = ‖(stokesW τ₀ - (τ₀ - 1)) + (τ₀ - 1)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    have h3 : ‖τ₀ - 1‖ ≤ m₀ / 3 := (norm_stokesTau0_sub_one_le θ).trans hθ2
    linarith
  have hden2 : |realW u| / 2 ≤ ‖stokesW u - stokesW τ₀‖ := by
    have := norm_sub_norm_le (stokesW u) (stokesW τ₀)
    rw [hWu, Complex.norm_real, Real.norm_eq_abs] at this
    rw [hWu]; linarith
  have hτp := norm_stokesTau0_cpow_le (hθ1.trans (by linarith)) hα
  have hA0 : 0 ≤ A := (norm_nonneg α).trans hα
  have t2 : ‖stokesTau0 θ ^ (α - 1) * u * deriv stokesW u / (stokesW u - stokesW τ₀)‖ ≤
      4 * Real.exp A / m₀ ^ 2 * X := by
    rw [mul_assoc, huw', norm_div, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, hnu]
    have hm2 : 0 < |realW u| := abs_pos.mpr hrW0
    have hu1 : |u - 1| ≤ 2 * X := by
      have := add_one_le_rpow_add_rpow hu hM1
      rw [abs_le]; constructor <;> linarith
    calc ‖stokesTau0 θ ^ (α - 1)‖ * (|u - 1| / |realW u|) / ‖stokesW u - stokesW τ₀‖
        ≤ Real.exp A * (2 * X / |realW u|) / (|realW u| / 2) := by
          refine div_le_div₀ (by positivity) (mul_le_mul hτp ?_ (by positivity) (by positivity))
            (by positivity) hden2
          gcongr
      _ = 4 * Real.exp A * X / |realW u| ^ 2 := by field_simp; ring
      _ ≤ 4 * Real.exp A * X / m₀ ^ 2 := by gcongr
      _ = 4 * Real.exp A / m₀ ^ 2 * X := by ring
  unfold stokesG
  calc ‖(u : ℂ) ^ α / ((u : ℂ) - stokesTau0 θ) -
        stokesTau0 θ ^ (α - 1) * u * deriv stokesW u / (stokesW u - stokesW (stokesTau0 θ))‖
      ≤ 8 / R * X + 4 * Real.exp A / m₀ ^ 2 * X := (norm_sub_le _ _).trans (add_le_add t1 t2)
    _ = _ := by ring

theorem stokesTau0_ne_ofReal {θ : ℝ} (hθ : θ ≠ π) (hθπ : |θ - π| < π) (u : ℝ) :
    (u : ℂ) ≠ stokesTau0 θ := by
  intro h
  have := congrArg Complex.im h
  rw [stokesTau0, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im] at this
  have h0 := (Real.sin_eq_zero_iff_of_lt_of_lt (abs_lt.mp hθπ).1 (abs_lt.mp hθπ).2).mp this.symm
  exact hθ (by linarith)

/-- **The Taylor remainder of `G` on the positive axis**:
`|G(u) − ∑_{k<2K} gₖ (u − 1)^k| ≤ C₀ (u − 1)^{2K} (u^M + u^{−M})` for all `u > 0`, uniformly for
`0 < |θ − π| ≤ r₂` and `|α| ≤ A`, with `gₖ = stokesTc (R/2) θ α k` bounded by `B`. -/
theorem exists_stokesG_rem_bound {R : ℝ} (hD : StokesDisc R) (K M : ℕ) {A : ℝ} (hAM : A ≤ M)
    (hM1 : 1 ≤ M) :
    ∃ r₂ B C₀ : ℝ, 0 < r₂ ∧ r₂ ≤ R / 8 ∧ 0 ≤ B ∧ 0 ≤ C₀ ∧
      ∀ θ : ℝ, |θ - π| ≤ r₂ → ∀ α : ℂ, ‖α‖ ≤ A →
        (∀ k < 2 * K, ‖stokesTc (R / 2) θ α k‖ ≤ B) ∧
        (θ ≠ π → ∀ u : ℝ, 0 < u →
          ‖stokesG θ α u - ∑ k ∈ Finset.range (2 * K), stokesTc (R / 2) θ α k * ((u : ℂ) - 1) ^ k‖ ≤
            C₀ * ((u - 1) ^ (2 * K) * (u ^ (M : ℝ) + u ^ (-(M : ℝ))))) := by
  have hR := hD.pos
  have hR1 := hD.le_one
  set N := 2 * K
  set r := R / 2 with hrdef
  set ε₀ := R / 4 with hε₀def
  have hr : 0 < r := by positivity
  have hrR : r < R := by linarith
  have hr1 : r ≤ 1 := by linarith
  have hε₀ : 0 < ε₀ := by positivity
  obtain ⟨m₀, hm₀, hW⟩ := exists_realW_lower (ε := R / 4) (by positivity) (by linarith)
  obtain ⟨Mc, hMc⟩ := exists_stokesG_sphere_bound hD hrR (r₂ := R / 8) (by linarith) A
  set Mc' := max Mc 0
  have hMc' : 0 ≤ Mc' := le_max_right _ _
  set CG := 8 / R + 4 * Real.exp A / m₀ ^ 2
  have hCG : 0 ≤ CG := by positivity
  set Cnear := r * Mc' / (r ^ N * (r - ε₀))
  have hCnear : 0 ≤ Cnear := by
    have : 0 < r - ε₀ := by simp only [r, ε₀]; linarith
    positivity
  set Cfar := CG / ε₀ ^ N + ∑ k ∈ Finset.range N, Mc' / r ^ k / ε₀ ^ (N - k)
  have hCfar : 0 ≤ Cfar := by positivity
  refine ⟨min (R / 8) (m₀ / 3), Mc' / r ^ N, Cnear + Cfar, lt_min (by positivity) (by positivity),
    min_le_left _ _, by positivity, by positivity, fun θ hθ α hα => ?_⟩
  have hθ1 : |θ - π| ≤ R / 8 := hθ.trans (min_le_left _ _)
  have hθ2 : |θ - π| ≤ m₀ / 3 := hθ.trans (min_le_right _ _)
  have hτ : ‖stokesTau0 θ - 1‖ < r :=
    (norm_stokesTau0_sub_one_le θ).trans_lt (by simp only [r]; linarith)
  have hM : ∀ ξ ∈ sphere (1 : ℂ) r, ‖stokesG θ α ξ‖ ≤ Mc' := fun ξ hξ =>
    (hMc θ hθ1 α hα ξ hξ).trans (le_max_left _ _)
  have hgk : ∀ k, ‖stokesTc r θ α k‖ ≤ Mc' / r ^ k := norm_stokesTc_le hr α hM
  refine ⟨fun k hk => (hgk k).trans ?_, fun hθπ u hu => ?_⟩
  · exact div_le_div_of_nonneg_left hMc' (by positivity) (pow_le_pow_of_le_one hr.le hr1 hk.le)
  set X := u ^ (M : ℝ) + u ^ (-(M : ℝ))
  have hX1 : 1 ≤ X := one_le_rpow_add_rpow hu M
  have hnu : ‖(u : ℂ) - 1‖ = |u - 1| := by
    rw [show (u : ℂ) - 1 = ((u - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs]
  have hNeven : Even N := ⟨K, by omega⟩
  have hpowN : (u - 1) ^ N = |u - 1| ^ N := (hNeven.pow_abs (u - 1)).symm
  rw [hpowN]
  have hY : 0 ≤ |u - 1| ^ N := by positivity
  by_cases hnear : |u - 1| < ε₀
  · -- near the saddle point: Taylor's formula
    have hub : (u : ℂ) ∈ ball (1 : ℂ) r := by
      rw [mem_ball_iff_norm, hnu]; simp only [r, ε₀] at hnear ⊢; linarith
    have hne := stokesTau0_ne_ofReal hθπ
      (lt_of_le_of_lt hθ1 (by linarith [Real.pi_gt_three])) u
    have hG := stokesGhat_eq hD (stokesTau0_mem_ball hrR hτ) α
      (mem_ball_iff_norm.mpr ((mem_ball_iff_norm.mp hub).trans hrR)) hne
    have hT := stokesGhat_taylor hD hr hrR hτ α hub N
    rw [← hG, hT, add_sub_cancel_left, norm_mul, norm_pow, hnu]
    have hTr := norm_stokesTr_le hr α hM (by rw [hnu]; linarith) N
    rw [hnu] at hTr
    have h1 : ‖stokesTr r θ α N u‖ ≤ Cnear := by
      refine hTr.trans ?_
      have : 0 < r - ε₀ := by simp only [r, ε₀]; linarith
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    calc |u - 1| ^ N * ‖stokesTr r θ α N u‖ ≤ |u - 1| ^ N * Cnear :=
          mul_le_mul_of_nonneg_left h1 hY
      _ ≤ (Cnear + Cfar) * (|u - 1| ^ N * X) := by
          nlinarith [mul_nonneg (mul_nonneg hCnear hY) (sub_nonneg.mpr hX1),
            mul_nonneg hCfar (mul_nonneg hY (by linarith : (0 : ℝ) ≤ X))]
  · -- away from the saddle point
    push Not at hnear
    have hGb := stokesG_far_bound hD hm₀ hW hθ1 hθ2 hα hAM hM1 hu hnear
    have hq : 1 ≤ (|u - 1| / ε₀) ^ N := one_le_pow₀ ((one_le_div hε₀).mpr hnear)
    have hX0 : 0 ≤ X := by linarith
    have e1 : CG * X ≤ CG / ε₀ ^ N * (|u - 1| ^ N * X) := by
      calc CG * X ≤ CG * X * (|u - 1| / ε₀) ^ N := le_mul_of_one_le_right (by positivity) hq
        _ = _ := by rw [div_pow]; field_simp
    have e2 : ‖∑ k ∈ Finset.range N, stokesTc r θ α k * ((u : ℂ) - 1) ^ k‖ ≤
        (∑ k ∈ Finset.range N, Mc' / r ^ k / ε₀ ^ (N - k)) * (|u - 1| ^ N * X) := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      have hkN := (Finset.mem_range.mp hk).le
      rw [norm_mul, norm_pow, hnu]
      have hpk : |u - 1| ^ k * ε₀ ^ (N - k) ≤ |u - 1| ^ N := by
        calc |u - 1| ^ k * ε₀ ^ (N - k) ≤ |u - 1| ^ k * |u - 1| ^ (N - k) := by gcongr
          _ = |u - 1| ^ N := by rw [← pow_add]; congr 1; omega
      have hε₀N : 0 < ε₀ ^ (N - k) := by positivity
      calc ‖stokesTc r θ α k‖ * |u - 1| ^ k ≤ Mc' / r ^ k * |u - 1| ^ k := by
            gcongr; exact hgk k
        _ ≤ Mc' / r ^ k / ε₀ ^ (N - k) * |u - 1| ^ N := by
            rw [div_mul_eq_mul_div _ (ε₀ ^ (N - k)), le_div_iff₀ hε₀N, mul_assoc]
            gcongr
        _ ≤ Mc' / r ^ k / ε₀ ^ (N - k) * (|u - 1| ^ N * X) := by
            gcongr; exact le_mul_of_one_le_right hY hX1
    calc ‖stokesG θ α u - ∑ k ∈ Finset.range N, stokesTc r θ α k * ((u : ℂ) - 1) ^ k‖
        ≤ ‖stokesG θ α u‖ + ‖∑ k ∈ Finset.range N, stokesTc r θ α k * ((u : ℂ) - 1) ^ k‖ :=
          norm_sub_le _ _
      _ ≤ CG / ε₀ ^ N * (|u - 1| ^ N * X) +
          (∑ k ∈ Finset.range N, Mc' / r ^ k / ε₀ ^ (N - k)) * (|u - 1| ^ N * X) :=
          add_le_add (hGb.trans e1) e2
      _ = Cfar * (|u - 1| ^ N * X) := by simp only [Cfar]; ring
      _ ≤ (Cnear + Cfar) * (|u - 1| ^ N * X) := by
          nlinarith [mul_nonneg hCnear (mul_nonneg hY hX0)]

end Azurite.DLMF
