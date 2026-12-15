/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12WLim

@[expose] public section

/-!
# DLMF §8.12: the four anchors

The limits of the remainder along the final rays (`lim_right`, `lim_right_two_pi`, `lim_left`,
`lim_up`), and with the ray estimates of `Section12WPath.lean` the bounds at their starting
points (`anchor_right`, `anchor_right_two_pi`, `anchor_left`, `anchor_up`).
-/

open Complex Filter Topology Set Metric
open scoped Real Nat

namespace Azurite.DLMF

variable {a : ℂ} {K : ℕ} {δ₁ b : ℝ} {N : ℕ}

/-! ### Elementary facts -/

theorem abs_lt_pi_div_two_of_cos_pos' {ψ : ℝ} (hψ : |ψ| ≤ π) (hcos : 0 < Real.cos ψ) :
    |ψ| < π / 2 := by
  by_contra h
  push Not at h
  have := Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith [Real.pi_pos])
  rw [Real.cos_abs] at this
  linarith

/-- `|sin(ψ/2)| ≤ cos(ψ/2)` when `|ψ| ≤ π` and `cos ψ ≥ 0`. -/
theorem abs_sin_half_le_cos_half {ψ : ℝ} (hψ : |ψ| ≤ π) (hcos : 0 ≤ Real.cos ψ) :
    |Real.sin (ψ / 2)| ≤ Real.cos (ψ / 2) := by
  have hc : 0 ≤ Real.cos (ψ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [(abs_le.mp hψ).1], by linarith [(abs_le.mp hψ).2]⟩
  have h2 : Real.cos ψ = 2 * Real.cos (ψ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; congr 1; ring
  have h3 := Real.sin_sq_add_cos_sq (ψ / 2)
  exact abs_le_of_sq_le_sq (by nlinarith) hc

theorem fr_right_gain {θ u ψ t : ℝ} (hx : 2 ≤ Real.exp u) (hcos : 3 / 4 ≤ Real.cos ψ)
    (ht : 0 ≤ t) : Real.exp u * (Real.exp t - 1) / 4 ≤ Fr θ (u + t) ψ - Fr θ u ψ := by
  unfold Fr
  rw [Real.exp_add]
  have ht1 : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
  have hc1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have h3 : 0 ≤ Real.exp t - 1 := by linarith
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.exp u - 2) h3,
    mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ Real.exp u) h3)
      (by linarith : (0 : ℝ) ≤ Real.cos ψ - 3 / 4),
    mul_nonneg ht (by linarith : (0 : ℝ) ≤ 1 - Real.cos θ)]

theorem fr_right_lin {θ u ψ t : ℝ} (hx : 2 ≤ Real.exp u) (hcos : 3 / 4 ≤ Real.cos ψ)
    (ht : 0 ≤ t) : 1 / 2 * t - -Fr θ u ψ ≤ Fr θ (u + t) ψ := by
  have h1 := fr_right_gain (θ := θ) hx hcos ht
  have ht1 : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
  nlinarith [mul_le_mul_of_nonneg_left ht1 (by linarith : (0 : ℝ) ≤ Real.exp u)]

/-! ### The limits -/

/-- `R_K → 0` along a ray to the right with `cos ψ ≥ ¾` (`ψ = ph z`). -/
theorem lim_right (ha : a ≠ 0) (hA : 1 ≤ ‖a‖) (K : ℕ) (hδ₁ : 0 < δ₁) {u ψ : ℝ} (hψ : |ψ| ≤ π)
    (hstrip : |ψ - arg a| ≤ 2 * π - δ₁) (hx : 2 ≤ Real.exp u) (hcos : 3 / 4 ≤ Real.cos ψ) :
    Tendsto (fun t : ℝ => etaRW a K (wOf (arg a) (u + t) ψ)) atTop (𝓝 0) := by
  set θ := arg a
  obtain ⟨C, hC0, hC⟩ := sumCW_bound_strip K hδ₁
  have hψ2 := abs_lt_pi_div_two_of_cos_pos' hψ (by linarith)
  have hF : ∀ t : ℝ, 0 ≤ t → 1 / 2 * t - -Fr θ u ψ ≤ Fr θ (u + t) ψ := fun t ht =>
    fr_right_lin hx hcos ht
  have hΩ : ∀ t : ℝ, wOf θ (u + t) ψ ∈ etaOm := fun t =>
    Or.inl (by rw [wOf_im]; linarith)
  have hQ : Tendsto (fun t : ℝ => etaQU a (wOf θ (u + t) ψ)) atTop (𝓝 0) := by
    refine (tendsto_etaQU_right a (w := wOf θ u ψ) (by
      rw [wOf_im, show arg a + (ψ - θ) = ψ by simp [θ]]; exact hψ2)).congr fun t => ?_
    rw [wOf_add_re]
  have hg := tendsto_gaussEW_zero ha hA (u := fun t => u + t) (ψ := fun _ => ψ)
    (by norm_num : (0 : ℝ) < 1 / 2) hF
  have hE : Tendsto (fun t : ℝ => erfc (etaW (wOf θ (u + t) ψ) * halfSqrt a)) atTop (𝓝 0) := by
    refine tendsto_erfc_zero (Eventually.of_forall hΩ) ?_ hg
    filter_upwards [eventually_gt_atTop (4 - u)] with t ht
    refine re_etaW_mul_halfSqrt_right_nonneg ha (by rw [wOf_re]; linarith)
      (by rw [wOf_im]; linarith) ?_
    rw [wOf_im, show (ψ - θ + arg a) / 2 = ψ / 2 by simp [θ]]
    exact abs_sin_half_le_cos_half hψ (by linarith)
  have hG := tendsto_gauss_sum ha hA (u := fun t => u + t) (ψ := fun _ => ψ)
    (S := fun t => ∑ k ∈ Finset.range K, etaCW k (wOf θ (u + t) ψ) * a⁻¹ ^ k)
    (C := C) (c₁ := 0) (N := 0) (by norm_num : (0 : ℝ) < 1 / 2) hF
    (fun t _ => by simpa using hC a _ hA (by rw [wOf_im]; exact hstrip))
  have := tendsto_etaRW_of hQ hE hG
  simpa using this

/-- `R_K → −e^{2πia}` along the ray to the right with `ph z = 2π`. -/
theorem lim_right_two_pi (ha : a ≠ 0) (hA : 1 ≤ ‖a‖) (K : ℕ) (hδ₁ : 0 < δ₁) {u : ℝ}
    (hstrip : |2 * π - arg a| ≤ 2 * π - δ₁) (hx : 2 ≤ Real.exp u) :
    Tendsto (fun t : ℝ => etaRW a K (wOf (arg a) (u + t) (2 * π))) atTop
      (𝓝 (-cexp (2 * π * I * a))) := by
  set θ := arg a
  obtain ⟨C, hC0, hC⟩ := sumCW_bound_strip K hδ₁
  have hcos : (3 : ℝ) / 4 ≤ Real.cos (2 * π) := by rw [Real.cos_two_pi]; norm_num
  have hF : ∀ t : ℝ, 0 ≤ t → 1 / 2 * t - -Fr θ u (2 * π) ≤ Fr θ (u + t) (2 * π) := fun t ht =>
    fr_right_lin hx hcos ht
  have hΩ : ∀ t : ℝ, wOf θ (u + t) (2 * π) ∈ etaOm := fun t =>
    Or.inl (by rw [wOf_im]; linarith)
  have hQ : Tendsto (fun t : ℝ => etaQU a (wOf θ (u + t) (2 * π))) atTop
      (𝓝 (1 - cexp (2 * π * I * a))) := by
    refine (tendsto_etaQU_right_two_pi a (w := wOf θ u (2 * π))
      (by simp [θ]; positivity)).congr fun t => ?_
    rw [wOf_add_re]
  have hg := tendsto_gaussEW_zero ha hA (u := fun t => u + t) (ψ := fun _ => 2 * π)
    (by norm_num : (0 : ℝ) < 1 / 2) hF
  have hE : Tendsto (fun t : ℝ => erfc (etaW (wOf θ (u + t) (2 * π)) * halfSqrt a)) atTop
      (𝓝 2) := by
    refine tendsto_erfc_two (Eventually.of_forall hΩ) ?_ hg
    filter_upwards [eventually_gt_atTop (4 - u)] with t ht
    refine re_etaW_mul_halfSqrt_right_nonpos ha (by rw [wOf_re]; linarith)
      (by rw [wOf_im]; linarith) ?_
    rw [wOf_im, show (2 * π - θ + arg a) / 2 = π by simp [θ]]
    simp
  have hG := tendsto_gauss_sum ha hA (u := fun t => u + t) (ψ := fun _ => 2 * π)
    (S := fun t => ∑ k ∈ Finset.range K, etaCW k (wOf θ (u + t) (2 * π)) * a⁻¹ ^ k)
    (C := C) (c₁ := 0) (N := 0) (by norm_num : (0 : ℝ) < 1 / 2) hF
    (fun t _ => by simpa using hC a _ hA (by rw [wOf_im]; exact hstrip))
  have := tendsto_etaRW_of hQ hE hG
  rwa [show (1 : ℂ) - cexp (2 * π * I * a) - 2 / 2 = -cexp (2 * π * I * a) by ring] at this

theorem cos_arg_pos {a : ℂ} (hre : 0 < a.re) : 0 < Real.cos (arg a) := by
  have ha0 : a ≠ 0 := fun h => by rw [h] at hre; simp at hre
  rw [Complex.cos_arg ha0]
  exact div_pos hre (norm_pos_iff.mpr ha0)

theorem sin_arg_pos {a : ℂ} (him : 0 < a.im) : 0 < Real.sin (arg a) := by
  have ha0 : a ≠ 0 := fun h => by rw [h] at him; simp at him
  rw [Complex.sin_arg]
  exact div_pos him (norm_pos_iff.mpr ha0)

/-- `R_K → 0` along a ray to the left, for `ℜa > 0`. -/
theorem lim_left (hre : 0 < a.re) (hA : 1 ≤ ‖a‖) (K : ℕ) (hδ₁ : 0 < δ₁) {u ψ : ℝ}
    (hstrip : |ψ - arg a| ≤ 2 * π - δ₁) :
    Tendsto (fun t : ℝ => etaRW a K (wOf (arg a) (u - t) ψ)) atTop (𝓝 0) := by
  have ha : a ≠ 0 := fun h => by rw [h] at hre; simp at hre
  set θ := arg a
  obtain ⟨C, hC0, hC⟩ := sumCW_bound_strip K hδ₁
  have hc := cos_arg_pos hre
  have hF : ∀ t : ℝ, 0 ≤ t → Real.cos θ * t -
      (Real.exp u + Real.cos θ * (1 + u) - Real.sin θ * (ψ - θ)) ≤ Fr θ (u - t) ψ := by
    intro t ht
    unfold Fr
    have h1 : -Real.exp u ≤ Real.exp (u - t) * Real.cos ψ := by
      have h2 : Real.exp (u - t) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
      have h3 := Real.neg_one_le_cos ψ
      nlinarith [Real.exp_pos (u - t)]
    linarith
  have hΩ : ∀ t : ℝ, wOf θ (u - t) ψ ∈ etaOm := fun t =>
    Or.inl (by rw [wOf_im]; linarith)
  have hw : ∀ t : ℝ, wOf θ (u - t) ψ = wOf θ u ψ - (t : ℂ) := fun t => by
    rw [sub_eq_add_neg u t, wOf_add_re]; push_cast; ring
  have hQ : Tendsto (fun t : ℝ => etaQU a (wOf θ (u - t) ψ)) atTop (𝓝 1) :=
    (tendsto_etaQU_left hre (wOf θ u ψ)).congr fun t => by rw [hw]
  have hg := tendsto_gaussEW_zero ha hA (u := fun t => u - t) (ψ := fun _ => ψ) hc hF
  have hE : Tendsto (fun t : ℝ => erfc (etaW (wOf θ (u - t) ψ) * halfSqrt a)) atTop (𝓝 2) := by
    refine tendsto_erfc_two (Eventually.of_forall hΩ) ?_ hg
    filter_upwards [eventually_ge_atTop (u + 2)] with t ht
    have hu : (wOf θ (u - t) ψ).re ≤ -2 := by rw [wOf_re]; linarith
    refine re_etaW_mul_halfSqrt_left ha (by linarith) ?_
    have hφ : 0 < (phiW (wOf θ (u - t) ψ)).re := by
      rw [phiW_re]
      have hE : Real.exp (wOf θ (u - t) ψ).re ≤ 1 / 3 :=
        (Real.exp_le_exp.mpr hu).trans exp_neg_two_le
      have h3 := Real.neg_one_le_cos (wOf θ (u - t) ψ).im
      nlinarith [Real.exp_pos (wOf θ (u - t) ψ).re]
    have h1 : |arg (phiW (wOf θ (u - t) ψ))| < π / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hφ)
    have h2 : |arg a| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
    exact (abs_add_le _ _).trans (by linarith)
  have hG := tendsto_gauss_sum ha hA (u := fun t => u - t) (ψ := fun _ => ψ)
    (S := fun t => ∑ k ∈ Finset.range K, etaCW k (wOf θ (u - t) ψ) * a⁻¹ ^ k)
    (C := C) (c₁ := 0) (N := 0) hc hF
    (fun t _ => by simpa using hC a _ hA (by rw [wOf_im]; exact hstrip))
  have := tendsto_etaRW_of hQ hE hG
  simpa using this

/-- `R_K → 0` along an upward ray in `ℜw ≤ −2`, for `ℑa > 0`. -/
theorem lim_up (him : 0 < a.im) (hA : 1 ≤ ‖a‖) (K : ℕ) {u ψ : ℝ} (hu : u ≤ -2) :
    Tendsto (fun τ : ℝ => etaRW a K (wOf (arg a) u (ψ + τ))) atTop (𝓝 0) := by
  have ha : a ≠ 0 := fun h => by rw [h] at him; simp at him
  set θ := arg a
  obtain ⟨C, N, hC0, hC⟩ := sumCW_bound_left K
  have hs := sin_arg_pos him
  have hθ0 : 0 ≤ θ := Complex.arg_nonneg_iff.mpr him.le
  have hθπ : θ ≤ π := arg_le_pi a
  have hF : ∀ τ : ℝ, 0 ≤ τ → Real.sin θ * τ -
      (Real.exp u + Real.cos θ * (1 + u) - Real.sin θ * (ψ - θ)) ≤ Fr θ u (ψ + τ) := by
    intro τ _
    unfold Fr
    have h3 := Real.neg_one_le_cos (ψ + τ)
    nlinarith [Real.exp_pos u]
  have hΩ : ∀ τ : ℝ, wOf θ u (ψ + τ) ∈ etaOm := fun τ => Or.inr (by rw [wOf_re]; linarith)
  have hQ : Tendsto (fun τ : ℝ => etaQU a (wOf θ u (ψ + τ))) atTop (𝓝 1) :=
    (tendsto_etaQU_up him (wOf θ u ψ)).congr fun τ => by rw [wOf_add_im]
  have hg := tendsto_gaussEW_zero ha hA (u := fun _ => u) (ψ := fun τ => ψ + τ) hs hF
  have hE : Tendsto (fun τ : ℝ => erfc (etaW (wOf θ u (ψ + τ)) * halfSqrt a)) atTop (𝓝 2) := by
    refine tendsto_erfc_two (Eventually.of_forall hΩ) ?_ hg
    filter_upwards [eventually_ge_atTop (θ - ψ + 2)] with τ hτ
    refine re_etaW_mul_halfSqrt_left ha (by rw [wOf_re]; linarith) ?_
    have hφ : (phiW (wOf θ u (ψ + τ))).im < 0 := by
      rw [phiW_im, wOf_re, wOf_im]
      have hE : Real.exp u ≤ 1 / 3 := (Real.exp_le_exp.mpr hu).trans exp_neg_two_le
      have h3 := Real.sin_le_one (ψ + τ - θ)
      nlinarith [Real.exp_pos u]
    have h1 : arg (phiW (wOf θ u (ψ + τ))) < 0 := Complex.arg_neg_iff.mpr hφ
    have h2 := neg_pi_lt_arg (phiW (wOf θ u (ψ + τ)))
    rw [abs_le]; constructor <;> linarith
  have hG := tendsto_gauss_sum ha hA (u := fun _ => u) (ψ := fun τ => ψ + τ)
    (S := fun τ => ∑ k ∈ Finset.range K, etaCW k (wOf θ u (ψ + τ)) * a⁻¹ ^ k)
    (C := C) (c₁ := 1 + |ψ - θ|) (N := N) hs hF
    (fun τ hτ => by
      refine (hC a _ hA (by rw [wOf_re]; exact hu)).trans ?_
      rw [wOf_im]
      have h1 : |ψ + τ - θ| ≤ |ψ - θ| + τ := by
        have := abs_add_le (ψ - θ) τ
        rwa [show ψ - θ + τ = ψ + τ - θ by ring, abs_of_nonneg hτ] at this
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) N) hC0)
  have := tendsto_etaRW_of hQ hE hG
  simpa using this

/-! ### The anchors -/

theorem strip_of_principal {θ ψ : ℝ} (hθ : |θ| ≤ π - δ₁) (hψ : |ψ| ≤ π) :
    |ψ - θ| ≤ 2 * π - δ₁ := by
  have := abs_sub ψ θ
  linarith

/-- The bound at the start of a ray to the right. -/
theorem anchor_right (h : RemCtx a K δ₁ b N) (hθ : |arg a| ≤ π - δ₁) {u ψ : ℝ} (hψ : |ψ| ≤ π)
    (hx : 2 ≤ Real.exp u) (hcos : 3 / 4 ≤ Real.cos ψ) : Bd a K (remC a * b * 4) u ψ := by
  have hstrip := strip_of_principal hθ hψ
  have := ray_right h hstrip hx hcos (lim_right h.ha h.hA K h.hδ₁ hψ hstrip hx hcos)
  rw [zero_sub, norm_neg] at this
  unfold Bd
  linarith

/-- The bound, up to the constant `e^{2πia}`, at the start of the ray with `ph z = 2π`. -/
theorem anchor_right_two_pi (h : RemCtx a K δ₁ b N) (hθ1 : δ₁ ≤ arg a) (hθ2 : arg a ≤ π)
    {u : ℝ} (hx : 2 ≤ Real.exp u) :
    ‖etaRW a K (wOf (arg a) u (2 * π)) + cexp (2 * π * I * a)‖ ≤
      remC a * b * 4 * Real.exp (-(‖a‖ * Fr (arg a) u (2 * π))) := by
  have hstrip : |2 * π - arg a| ≤ 2 * π - δ₁ := by
    rw [abs_of_nonneg (by linarith [Real.pi_pos])]; linarith
  have := ray_right h hstrip hx (by rw [Real.cos_two_pi]; norm_num)
    (lim_right_two_pi h.ha h.hA K h.hδ₁ hstrip hx)
  rw [← norm_neg, show -(-cexp (2 * π * I * a) - etaRW a K (wOf (arg a) u (2 * π))) =
    etaRW a K (wOf (arg a) u (2 * π)) + cexp (2 * π * I * a) by ring] at this
  linarith

/-- The bound at the start of a ray to the left (`cos θ ≥ ½`). -/
theorem anchor_left (h : RemCtx a K δ₁ b N) (hθ : |arg a| ≤ π - δ₁) {u ψ : ℝ} (hψ : |ψ| ≤ π)
    (hc : 1 / 2 ≤ Real.cos (arg a)) (hx : Real.exp u ≤ 2)
    (hL : Real.exp u * Real.cos ψ ≤ Real.cos (arg a)) :
    Bd a K (remC a * b * (2 * Real.sqrt 3 * Real.exp (1 / 2))) u ψ := by
  have hstrip := strip_of_principal hθ hψ
  have hre : 0 < a.re := by
    rw [re_eq_norm_mul_cos h.ha]
    exact mul_pos (norm_pos_iff.mpr h.ha) (by linarith)
  have := ray_left h hstrip hc hx hL (lim_left hre h.hA K h.hδ₁ hstrip)
  rw [zero_sub, norm_neg] at this
  unfold Bd
  linarith

/-- The bound at the start of an upward ray (`sin θ ≥ σ > 0`). -/
theorem anchor_up (h : RemCtx a K δ₁ b N) (hθ : |arg a| ≤ π - δ₁) {u ψ σ : ℝ} (hψ : |ψ| ≤ π)
    (hσ : 0 < σ) (hs : σ ≤ Real.sin (arg a)) (hu : u ≤ -2) (hx : Real.exp u ≤ σ / 2) :
    Bd a K (remC a * b * upJ σ N) u ψ := by
  have hstrip : |ψ - arg a| ≤ 2 * π := by
    have := strip_of_principal hθ hψ
    linarith [h.hδ₁]
  have him : 0 < a.im := by
    rw [im_eq_norm_mul_sin a]
    exact mul_pos (norm_pos_iff.mpr h.ha) (by linarith)
  have := ray_up h hstrip hσ hs hu hx (lim_up him h.hA K hu)
  rw [zero_sub, norm_neg] at this
  unfold Bd
  linarith

end Azurite.DLMF
