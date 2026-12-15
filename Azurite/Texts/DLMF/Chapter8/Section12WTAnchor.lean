/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12WTRem

@[expose] public section

/-!
# DLMF 8.12.8: the limits of the remainder of `T` on the two neighbouring sheets

For `ℜa > 0`, `ℑa ≤ 0` (so `ln(−a) = ln a + πi`, `θ′ = ph(−a) = ph a + π`), in the coordinates
of the parameter `−a` (`ψ = θ′ + ℑw`), along a ray to the right with `cos ψ ≥ ¾`:

* near `ψ = 0`: `Γ(−a, ze^{πi}) → 0` and `erfc(iη(a/2)^{1/2}) → 0`, so `R^T_K → 0` (`limT_zero`);
* near `ψ = 2π`: by `etaTWc_sub` the first term tends to `−1`, and `erfc → 2`, so again
  `R^T_K → 0` (`limT_one`).

Both valleys of `e^{aφ}` next to the real axis are thus anchors with limit `0`
(`anchorT_zero`, `anchorT_one`).
-/

open Complex Filter Topology Set Metric
open scoped Real Nat

namespace Azurite.DLMF

variable {a : ℂ} {K : ℕ} {δ₁ b : ℝ}

/-! ### `−a` for `ℜa > 0`, `ℑa ≤ 0` -/

theorem log_neg_of_im_nonpos {a : ℂ} (hre : 0 < a.re) (him : a.im ≤ 0) :
    Complex.log (-a) = Complex.log a + π * I := by
  rcases him.lt_or_eq with h | h
  · exact log_neg_of_im_neg h
  · have h1 : arg a = 0 := Complex.arg_eq_zero_iff.mpr ⟨hre.le, h⟩
    have h2 : arg (-a) = π := Complex.arg_eq_pi_iff.mpr ⟨by simpa using hre, by simp [h]⟩
    apply Complex.ext
    · simp [log_re]
    · simp [log_im, h1, h2]

theorem arg_neg_of_im_nonpos {a : ℂ} (hre : 0 < a.re) (him : a.im ≤ 0) :
    arg (-a) = arg a + π := by
  have := congrArg Complex.im (log_neg_of_im_nonpos hre him)
  simpa [log_im] using this

theorem halfSqrt_neg_of_im_nonpos {a : ℂ} (hre : 0 < a.re) (him : a.im ≤ 0) :
    halfSqrt (-a) = I * halfSqrt a := by
  have ha : a ≠ 0 := fun h => by rw [h] at hre; simp at hre
  rw [halfSqrt_eq_exp (neg_ne_zero.mpr ha), halfSqrt_eq_exp ha, log_neg_of_im_nonpos hre him,
    show (Complex.log a + π * I) / 2 = π * I / 2 + Complex.log a / 2 by ring, Complex.exp_add,
    exp_pi_I_half]
  ring

/-! ### Assembling the limit -/

theorem tendsto_etaRT_of {γ : ℝ → ℂ} {T₀ E₀ : ℂ}
    (hT : Tendsto (fun t => etaTWc 1 a (γ t)) atTop (𝓝 T₀))
    (hE : Tendsto (fun t => erfc (I * (etaW (γ t) * halfSqrt a))) atTop (𝓝 E₀))
    (hG : Tendsto (fun t => gaussEW (-a) (γ t) *
      ∑ k ∈ Finset.range K, etaCW k (γ t) * (-a)⁻¹ ^ k) atTop (𝓝 0)) :
    Tendsto (fun t => etaRT a K (γ t)) atTop (𝓝 (-I * (T₀ + E₀ / 2))) := by
  have h := ((hT.add (hE.div_const 2)).const_mul (-I)).sub
    (hG.div_const (2 * (Real.sqrt π : ℂ) * halfSqrt a))
  rw [zero_div, sub_zero] at h
  refine h.congr fun t => ?_
  rw [etaRT, etaTc]; ring

/-- `R^T_K → 0` along a ray to the right with `cos ψ ≥ ¾`, `|ψ| ≤ π` (coordinates of `−a`). -/
theorem limT_zero (hre : 0 < a.re) (him : a.im ≤ 0) (hA : 1 ≤ ‖a‖) (K : ℕ) (hδ₁ : 0 < δ₁)
    {u ψ : ℝ} (hψ : |ψ| ≤ π) (hstrip : |ψ - arg (-a)| ≤ 2 * π - δ₁) (hx : 2 ≤ Real.exp u)
    (hcos : 3 / 4 ≤ Real.cos ψ) :
    Tendsto (fun t : ℝ => etaRT a K (wOf (arg (-a)) (u + t) ψ)) atTop (𝓝 0) := by
  have ha : a ≠ 0 := fun h => by rw [h] at hre; simp at hre
  set c := -a with hc
  have hc0 : c ≠ 0 := neg_ne_zero.mpr ha
  have hcA : 1 ≤ ‖c‖ := by rw [hc, norm_neg]; exact hA
  set θ := arg c
  obtain ⟨C, hC0, hC⟩ := sumCW_bound_strip K hδ₁
  have hψ2 := abs_lt_pi_div_two_of_cos_pos' hψ (by linarith)
  have hF : ∀ t : ℝ, 0 ≤ t → 1 / 2 * t - -Fr θ u ψ ≤ Fr θ (u + t) ψ := fun t ht =>
    fr_right_lin hx hcos ht
  have hΩ : ∀ t : ℝ, wOf θ (u + t) ψ ∈ etaOm := fun t =>
    Or.inl (by rw [wOf_im]; linarith)
  have hlog := log_neg_of_im_nonpos hre him
  have hT : Tendsto (fun t : ℝ => etaTWc 1 a (wOf θ (u + t) ψ)) atTop (𝓝 0) := by
    have h0 := (tendsto_incGammaUpperW_right c (W := Complex.log c + wOf θ u ψ) (by
      rw [add_im, log_im, wOf_im, show arg c + (ψ - θ) = ψ by simp [θ]]; exact hψ2)).const_mul
      (Gamma (a + 1) * cexp (((1 : ℝ) : ℂ) * π * I * a) / (2 * π * I))
    rw [mul_zero] at h0
    refine h0.congr fun t => ?_
    rw [etaTWc, wOf_add_re, hc, hlog]
    congr 2; push_cast; ring
  have hg := tendsto_gaussEW_zero hc0 hcA (u := fun t => u + t) (ψ := fun _ => ψ)
    (by norm_num : (0 : ℝ) < 1 / 2) hF
  have hE : Tendsto (fun t : ℝ => erfc (I * (etaW (wOf θ (u + t) ψ) * halfSqrt a))) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => erfc (etaW (wOf θ (u + t) ψ) * halfSqrt c)) atTop (𝓝 0) := by
      refine tendsto_erfc_zero (Eventually.of_forall hΩ) ?_ hg
      filter_upwards [eventually_gt_atTop (4 - u)] with t ht
      refine re_etaW_mul_halfSqrt_right_nonneg hc0 (by rw [wOf_re]; linarith)
        (by rw [wOf_im]; linarith) ?_
      rw [wOf_im, show (ψ - θ + arg c) / 2 = ψ / 2 by simp [θ]]
      exact abs_sin_half_le_cos_half hψ (by linarith)
    refine h1.congr fun t => ?_
    rw [hc, halfSqrt_neg_of_im_nonpos hre him]; congr 1; ring
  have hG := tendsto_gauss_sum hc0 hcA (u := fun t => u + t) (ψ := fun _ => ψ)
    (S := fun t => ∑ k ∈ Finset.range K, etaCW k (wOf θ (u + t) ψ) * c⁻¹ ^ k)
    (C := C) (c₁ := 0) (N := 0) (by norm_num : (0 : ℝ) < 1 / 2) hF
    (fun t _ => by simpa using hC c _ hcA (by rw [wOf_im]; exact hstrip))
  have := tendsto_etaRT_of (K := K) hT hE hG
  simpa using this

/-- `R^T_K → 0` along a ray to the right on the next sheet, `ψ = ψ₀ + 2π`, `cos ψ₀ ≥ ¾`. -/
theorem limT_one (hre : 0 < a.re) (him : a.im ≤ 0) (hA : 1 ≤ ‖a‖) (K : ℕ) (hδ₁ : 0 < δ₁)
    {u ψ₀ : ℝ} (hψ : |ψ₀| ≤ π) (hstrip : |ψ₀ + 2 * π - arg (-a)| ≤ 2 * π - δ₁)
    (hx : 2 ≤ Real.exp u) (hcos : 3 / 4 ≤ Real.cos ψ₀) :
    Tendsto (fun t : ℝ => etaRT a K (wOf (arg (-a)) (u + t) (ψ₀ + 2 * π))) atTop (𝓝 0) := by
  have ha : a ≠ 0 := fun h => by rw [h] at hre; simp at hre
  have hG1 : Gamma (a + 1) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  set c := -a with hc
  have hc0 : c ≠ 0 := neg_ne_zero.mpr ha
  have hcA : 1 ≤ ‖c‖ := by rw [hc, norm_neg]; exact hA
  set θ := arg c
  set ψ := ψ₀ + 2 * π with hψdef
  obtain ⟨C, hC0, hC⟩ := sumCW_bound_strip K hδ₁
  have hψ2 := abs_lt_pi_div_two_of_cos_pos' hψ (by linarith)
  have hcosψ : (3 : ℝ) / 4 ≤ Real.cos ψ := by rw [hψdef, Real.cos_add_two_pi]; exact hcos
  have hF : ∀ t : ℝ, 0 ≤ t → 1 / 2 * t - -Fr θ u ψ ≤ Fr θ (u + t) ψ := fun t ht =>
    fr_right_lin hx hcosψ ht
  have hΩ : ∀ t : ℝ, wOf θ (u + t) ψ ∈ etaOm := fun t =>
    Or.inl (by rw [wOf_im]; linarith)
  have hlog := log_neg_of_im_nonpos hre him
  have hTm : Tendsto (fun t : ℝ => etaTWc (-1) a (wOf θ (u + t) ψ)) atTop (𝓝 0) := by
    have h0 := (tendsto_incGammaUpperW_right c
      (W := Complex.log c + wOf θ u ψ - 2 * π * I) (by
      rw [sub_im, add_im, log_im, wOf_im]
      have : (2 * (π : ℂ) * I).im = 2 * π := by simp
      rw [this, show arg c + (ψ - θ) - 2 * π = ψ₀ by simp [θ, hψdef]]; exact hψ2)).const_mul
      (Gamma (a + 1) * cexp (((-1 : ℝ) : ℂ) * π * I * a) / (2 * π * I))
    rw [mul_zero] at h0
    refine h0.congr fun t => ?_
    rw [etaTWc, wOf_add_re, hc, hlog]
    congr 2; push_cast; ring
  have hT : Tendsto (fun t : ℝ => etaTWc 1 a (wOf θ (u + t) ψ)) atTop (𝓝 (-1)) := by
    have := hTm.add_const (-1)
    rw [zero_add] at this
    refine this.congr fun t => ?_
    linear_combination -(etaTWc_sub hG1 (wOf θ (u + t) ψ))
  have hg := tendsto_gaussEW_zero hc0 hcA (u := fun t => u + t) (ψ := fun _ => ψ)
    (by norm_num : (0 : ℝ) < 1 / 2) hF
  have hE : Tendsto (fun t : ℝ => erfc (I * (etaW (wOf θ (u + t) ψ) * halfSqrt a))) atTop
      (𝓝 2) := by
    have h1 : Tendsto (fun t : ℝ => erfc (etaW (wOf θ (u + t) ψ) * halfSqrt c)) atTop (𝓝 2) := by
      refine tendsto_erfc_two (Eventually.of_forall hΩ) ?_ hg
      filter_upwards [eventually_gt_atTop (4 - u)] with t ht
      refine re_etaW_mul_halfSqrt_right_nonpos hc0 (by rw [wOf_re]; linarith)
        (by rw [wOf_im]; linarith) ?_
      rw [wOf_im, show (ψ - θ + arg c) / 2 = ψ₀ / 2 + π by simp [θ, hψdef]; ring,
        Real.cos_add_pi, Real.sin_add_pi, abs_neg]
      linarith [abs_sin_half_le_cos_half hψ (by linarith)]
    refine h1.congr fun t => ?_
    rw [hc, halfSqrt_neg_of_im_nonpos hre him]; congr 1; ring
  have hG := tendsto_gauss_sum hc0 hcA (u := fun t => u + t) (ψ := fun _ => ψ)
    (S := fun t => ∑ k ∈ Finset.range K, etaCW k (wOf θ (u + t) ψ) * c⁻¹ ^ k)
    (C := C) (c₁ := 0) (N := 0) (by norm_num : (0 : ℝ) < 1 / 2) hF
    (fun t _ => by simpa using hC c _ hcA (by rw [wOf_im]; exact hstrip))
  have := tendsto_etaRT_of (K := K) hT hE hG
  rwa [show -I * ((-1 : ℂ) + 2 / 2) = 0 by ring] at this

/-! ### The anchors -/

theorem anchorT_zero {B : ℂ → ℂ} (h : RemSys (-a) (etaRT a K) B δ₁ b) (hre : 0 < a.re)
    (him : a.im ≤ 0) {u ψ : ℝ} (hψ : |ψ| ≤ π) (hstrip : |ψ - arg (-a)| ≤ 2 * π - δ₁)
    (hx : 2 ≤ Real.exp u) (hcos : 3 / 4 ≤ Real.cos ψ) :
    BdG (-a) (etaRT a K) (remC (-a) * b * 4) u ψ := by
  have hA : 1 ≤ ‖a‖ := by have := h.hA; rwa [norm_neg] at this
  have := gray_right h hstrip hx hcos (limT_zero hre him hA K h.hδ₁ hψ hstrip hx hcos)
  rw [zero_sub, norm_neg] at this
  unfold BdG
  linarith

theorem anchorT_one {B : ℂ → ℂ} (h : RemSys (-a) (etaRT a K) B δ₁ b) (hre : 0 < a.re)
    (him : a.im ≤ 0) {u ψ₀ : ℝ} (hψ : |ψ₀| ≤ π)
    (hstrip : |ψ₀ + 2 * π - arg (-a)| ≤ 2 * π - δ₁)
    (hx : 2 ≤ Real.exp u) (hcos : 3 / 4 ≤ Real.cos ψ₀) :
    BdG (-a) (etaRT a K) (remC (-a) * b * 4) u (ψ₀ + 2 * π) := by
  have hA : 1 ≤ ‖a‖ := by have := h.hA; rwa [norm_neg] at this
  have := gray_right h hstrip hx (by rw [Real.cos_add_two_pi]; exact hcos)
    (limT_one hre him hA K h.hδ₁ hψ hstrip hx hcos)
  rw [zero_sub, norm_neg] at this
  unfold BdG
  linarith

end Azurite.DLMF
