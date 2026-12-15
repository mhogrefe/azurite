/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12WTAnchor

@[expose] public section

/-!
# DLMF 8.12.8: routes for a parameter near the negative real axis

The remainder of `T(a, η)` belongs to the parameter `c = −a`. For `a` near the positive real axis,
`θ = ph c ∈ [π − δ₁/2, π]` (`cos θ ≤ −¾`, `0 ≤ sin θ ≤ min(¼, ½ sin δ₁)`), the factor `e^{−cφ}`
has valleys at `ψ = 0` and at `ψ = 2π` (`ψ = θ + ℑw`), both anchors with limit `0`, a hill on
the left and the saddle `w = 0` at `ψ = θ`. On the whole strip `|ψ − θ| = |ℑw| ≤ 2π − δ₁`
(`TGeom`):

* `e^u < ½`: right to `e^u = ½` (allowed at every `ψ`, since `e^u cos ψ ≥ −½ ≥ cos θ`; the
  gain is at least `t/4`, so the length does not matter);
* `½ ≤ e^u ≤ 2`: a vertical move to an angle with `cos ψ ≥ 0` — up to `0` or `3π/2`, or down to
  `π/2` or `2π + π/6`, according to the sign of `e^u sin ψ − sin θ` —, right to `e^u = 2`, a
  vertical move to `π/6` or `11π/6`, and the ray;
* `e^u > 2`: the horizontal move in the `p`-plane on the sheet of `ψ`.

`zoneT`: `|R| ≤ (D₀ + remC · b · JT) |e^{−cφ}|` at every point of the strip.
-/

open Complex Filter Topology Set Metric
open scoped Real Nat

namespace Azurite.DLMF

/-- The geometric hypotheses: a remainder for a parameter `c` with `ph c` just below `π`, and the
two anchors. -/
structure TGeom (c : ℂ) (R B : ℂ → ℂ) (δ₁ b D₀ : ℝ) : Prop where
  h : RemSys c R B δ₁ b
  hδ : δ₁ ≤ π / 2
  hD₀ : 0 ≤ D₀
  hθ1 : π - δ₁ / 2 ≤ arg c
  hθc : Real.cos (arg c) ≤ -3 / 4
  hθs0 : 0 ≤ Real.sin (arg c)
  hθs : Real.sin (arg c) ≤ min (1 / 4) (Real.sin δ₁ / 2)
  hanch0 : ∀ u ψ : ℝ, |ψ| ≤ π → |ψ - arg c| ≤ 2 * π - δ₁ → 2 ≤ Real.exp u →
    3 / 4 ≤ Real.cos ψ → BdG c R D₀ u ψ
  hanch1 : ∀ u ψ₀ : ℝ, |ψ₀| ≤ π → |ψ₀ + 2 * π - arg c| ≤ 2 * π - δ₁ → 2 ≤ Real.exp u →
    3 / 4 ≤ Real.cos ψ₀ → BdG c R D₀ u (ψ₀ + 2 * π)

variable {c : ℂ} {R B : ℂ → ℂ} {δ₁ b D₀ : ℝ}

/-- The sum of the constants of the moves. -/
noncomputable def JT : ℝ :=
  2 * (Real.sqrt 3 * (2 * π)) + Real.sqrt 3 * 2 + Real.sqrt 3 / (1 / 4) + 2

theorem neg_half_ge_sin {r : ℝ} (h1 : 7 * π / 6 ≤ r) (h2 : r ≤ 11 * π / 6) :
    Real.sin r ≤ -(1 / 2) := by
  have := half_le_sin (r := r - π) (by linarith) (by linarith)
  rw [Real.sin_sub_pi] at this
  linarith

theorem sin_ge_min {δ₁ y : ℝ} (hδ0 : 0 < δ₁) (hδ : δ₁ ≤ π / 2) (h1 : π / 6 ≤ y)
    (h2 : y ≤ π - δ₁) : min (1 / 2) (Real.sin δ₁) ≤ Real.sin y := by
  rcases le_total y (π / 2) with h | h
  · exact (min_le_left _ _).trans (half_le_sin h1 (by linarith [Real.pi_pos]))
  · have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := δ₁) (y := π - y)
      (by linarith [Real.pi_pos]) (by linarith) (by linarith)
    rw [Real.sin_pi_sub] at this
    exact (min_le_right _ _).trans this

namespace TGeom

variable (G : TGeom c R B δ₁ b D₀)
include G

theorem hcb : 0 ≤ remC c * b := mul_nonneg (remC_nonneg c) G.h.hb

omit G in
theorem hθ2 : arg c ≤ π := arg_le_pi c

theorem hs4 : Real.sin (arg c) ≤ 1 / 4 := G.hθs.trans (min_le_left _ _)

omit G in
/-- Points of the strip with phase between two points of the strip. -/
theorem strip_between {ψ₁ ψ₂ r : ℝ} (h1 : |ψ₁ - arg c| ≤ 2 * π - δ₁)
    (h2 : |ψ₂ - arg c| ≤ 2 * π - δ₁) (hr : r ∈ uIcc ψ₁ ψ₂) : |r - arg c| ≤ 2 * π - δ₁ := by
  rw [abs_le] at h1 h2 ⊢
  rcases mem_uIcc.mp hr with h | h <;> constructor <;> linarith [h.1, h.2]

theorem strip_zero : |(0 : ℝ) - arg c| ≤ 2 * π - δ₁ := by
  have := G.hθ1; have := (arg_le_pi c); have := G.hδ; have := G.h.hδ₁
  rw [abs_le]; constructor <;> linarith [Real.pi_pos]

theorem strip_mid {ψ : ℝ} (h1 : 0 ≤ ψ) (h2 : ψ ≤ 2 * π + π / 6) :
    |ψ - arg c| ≤ 2 * π - δ₁ := by
  have := G.hθ1; have := (arg_le_pi c); have := G.hδ; have := G.h.hδ₁
  rw [abs_le]; constructor <;> linarith [Real.pi_pos]

/-- At `e^u = 2`, on the lower sheet: `ψ ≤ 5π/6`. -/
theorem r2_low {ψ : ℝ} (hψ : |ψ - arg c| ≤ 2 * π - δ₁) (h2 : ψ ≤ 5 * π / 6) :
    BdG c R (D₀ + remC c * b * (Real.sqrt 3 * (2 * π))) (Real.log 2) ψ := by
  have hpi := Real.pi_pos
  have hθ1 := G.hθ1; have hθ2 := (arg_le_pi c); have hδ := G.hδ; have hδ0 := G.h.hδ₁
  have hlow : -π < ψ := by linarith [(abs_le.mp hψ).1]
  have hs3 : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  rcases le_or_gt ψ 0 with hψ0 | hψ0
  · refine gbd_V G.h (ψ' := 0) (fun r hr => TGeom.strip_between hψ G.strip_zero hr) exp_log_two.le
      (by rw [zero_sub, abs_neg, abs_of_nonpos hψ0]; linarith)
      (fun r hr => by
        rw [uIcc_of_le hψ0] at hr
        refine fr_mono_up hr.1 fun r' hr' => ?_
        have : Real.sin r' ≤ 0 :=
          Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hr'.2, hr.2]) (by linarith [hr'.1])
        nlinarith [Real.exp_pos (Real.log 2), G.hθs0])
      (G.hanch0 _ 0 (by simp; positivity) G.strip_zero exp_log_two.ge
        (by rw [Real.cos_zero]; norm_num)) G.hD₀
  · by_cases hcos : 3 / 4 ≤ Real.cos ψ
    · refine (G.hanch0 _ ψ (by rw [abs_le]; constructor <;> linarith) hψ exp_log_two.ge hcos).mono ?_
      nlinarith [G.hcb, mul_nonneg hs3 (by linarith : (0 : ℝ) ≤ 2 * π)]
    · push Not at hcos
      have hψ6 := pi_div_six_lt_of_cos_lt hψ0.le hcos
      have hstr6 : |π / 6 - arg c| ≤ 2 * π - δ₁ := G.strip_mid (by positivity) (by linarith)
      refine gbd_V G.h (ψ' := π / 6) (fun r hr => TGeom.strip_between hψ hstr6 hr) exp_log_two.le
        (by rw [abs_of_nonpos (by linarith)]; linarith)
        (fun r hr => by
          rw [uIcc_of_ge hψ6.le] at hr
          refine fr_mono_down hr.2 fun r' hr' => ?_
          have := half_le_sin (r := r') (by linarith [hr'.1, hr.1]) (by linarith [hr'.2])
          rw [exp_log_two]
          linarith [G.hs4])
        (G.hanch0 _ (π / 6) (by rw [abs_of_nonneg (by positivity)]; linarith) hstr6
          exp_log_two.ge three_quarters_le_cos_pi_div_six) G.hD₀

/-- At `e^u = 2`, on the upper sheet: `3π/2 ≤ ψ ≤ 2π + π/6`. -/
theorem r2_high {ψ : ℝ} (h1 : 3 * π / 2 ≤ ψ) (h2 : ψ ≤ 2 * π + π / 6) :
    BdG c R (D₀ + remC c * b * (Real.sqrt 3 * (2 * π))) (Real.log 2) ψ := by
  have hpi := Real.pi_pos
  have hθ1 := G.hθ1; have hθ2 := (arg_le_pi c); have hδ := G.hδ; have hδ0 := G.h.hδ₁
  have hs3 : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hstr : |ψ - arg c| ≤ 2 * π - δ₁ := G.strip_mid (by linarith) h2
  by_cases hcos : 3 / 4 ≤ Real.cos ψ
  · have := G.hanch1 (Real.log 2) (ψ - 2 * π) (by rw [abs_le]; constructor <;> linarith)
      (by rw [sub_add_cancel]; exact hstr) exp_log_two.ge (by rwa [Real.cos_sub_two_pi])
    rw [sub_add_cancel] at this
    refine this.mono ?_
    nlinarith [G.hcb, mul_nonneg hs3 (by linarith : (0 : ℝ) ≤ 2 * π)]
  · push Not at hcos
    have hψ11 : ψ < 11 * π / 6 := by
      by_contra hge
      push Not at hge
      have h3 : Real.cos (π / 6) ≤ Real.cos |ψ - 2 * π| :=
        Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith)
          (by rw [abs_le]; constructor <;> linarith)
      rw [Real.cos_abs, Real.cos_sub_two_pi] at h3
      linarith [three_quarters_le_cos_pi_div_six]
    have hstr11 : |11 * π / 6 - arg c| ≤ 2 * π - δ₁ := G.strip_mid (by positivity) (by linarith)
    have habs6 : |(-(π / 6) : ℝ)| ≤ π := by
      rw [abs_neg, abs_of_nonneg (by positivity)]; linarith
    have hanch := G.hanch1 (Real.log 2) (-(π / 6)) habs6
      (by rw [show -(π / 6) + 2 * π = 11 * π / 6 by ring]; exact hstr11) exp_log_two.ge
      (by rw [Real.cos_neg]; exact three_quarters_le_cos_pi_div_six)
    rw [show -(π / 6) + 2 * π = 11 * π / 6 by ring] at hanch
    refine gbd_V G.h (ψ' := 11 * π / 6) (fun r hr => TGeom.strip_between hstr hstr11 hr) exp_log_two.le
      (by rw [abs_of_nonneg (by linarith)]; linarith)
      (fun r hr => by
        rw [uIcc_of_le hψ11.le] at hr
        refine fr_mono_up hr.1 fun r' hr' => ?_
        have := neg_half_ge_sin (r := r') (by linarith [hr'.1]) (by linarith [hr'.2, hr.2])
        rw [exp_log_two]
        linarith [G.hθs0])
      hanch G.hD₀

/-- Right to `e^u = 2` at an angle with `cos ψ ≥ 0`, from `½ ≤ e^u ≤ 2`. -/
theorem to_r2 {u ψ D : ℝ} (hψ : |ψ - arg c| ≤ 2 * π - δ₁) (hxl : 1 / 2 ≤ Real.exp u)
    (hx : Real.exp u ≤ 2) (hcos : 0 ≤ Real.cos ψ) (hD0 : 0 ≤ D)
    (hD : BdG c R D (Real.log 2) ψ) :
    BdG c R (D + remC c * b * (Real.sqrt 3 * 2)) u ψ := by
  have hul := le_log_two hx
  have hlen : Real.log 2 - u ≤ 2 := by
    have h1 : -Real.log 2 ≤ u := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hxl
      rw [Real.log_exp, one_div, Real.log_inv] at this
      exact this
    have := Real.log_two_lt_d9
    linarith
  refine gbd_H G.h hψ hx exp_log_two.le (by rw [abs_of_nonneg (by linarith)]; exact hlen)
    (fun r hr => by
      rw [uIcc_of_le hul] at hr
      have := fr_right (θ := arg c) (u := u) (ψ := ψ) hcos
        (by nlinarith [G.hθc, Real.exp_pos u]) (t := r - u) (by linarith [hr.1])
      rwa [add_sub_cancel] at this) hD hD0

/-- The zone `½ ≤ e^u ≤ 2`. -/
theorem zoneMid {u ψ : ℝ} (hψ : |ψ - arg c| ≤ 2 * π - δ₁) (hxl : 1 / 2 ≤ Real.exp u)
    (hx : Real.exp u ≤ 2) :
    BdG c R (D₀ + remC c * b * (2 * (Real.sqrt 3 * (2 * π)) + Real.sqrt 3 * 2)) u ψ := by
  have hpi := Real.pi_pos
  have hθ1 := G.hθ1; have hθ2 := (arg_le_pi c); have hδ := G.hδ; have hδ0 := G.h.hδ₁
  have hs3 : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hcb := G.hcb
  have hE := Real.exp_pos u
  have hlow : -π < ψ := by linarith [(abs_le.mp hψ).1]
  have hup : ψ ≤ 3 * π - δ₁ := by linarith [(abs_le.mp hψ).2]
  have hV0 : 0 ≤ Real.sqrt 3 * (2 * π) := by positivity
  have hD1 : 0 ≤ D₀ + remC c * b * (Real.sqrt 3 * (2 * π)) := by
    have := G.hD₀; have := mul_nonneg hcb hV0; linarith
  -- after a vertical move to an angle `ψ'` with `cos ψ' ≥ 0`
  have viaLow : ∀ ψ' : ℝ, 0 ≤ ψ' → ψ' ≤ π / 2 →
      BdG c R (D₀ + remC c * b * (Real.sqrt 3 * (2 * π)) + remC c * b * (Real.sqrt 3 * 2)) u ψ' :=
    fun ψ' h1 h2 => by
      have hstr : |ψ' - arg c| ≤ 2 * π - δ₁ := G.strip_mid h1 (by linarith)
      exact G.to_r2 hstr hxl hx (Real.cos_nonneg_of_mem_Icc ⟨by linarith, h2⟩) hD1
        (G.r2_low hstr (by linarith))
  have viaHigh : ∀ ψ' : ℝ, 3 * π / 2 ≤ ψ' → ψ' ≤ 2 * π + π / 6 →
      BdG c R (D₀ + remC c * b * (Real.sqrt 3 * (2 * π)) + remC c * b * (Real.sqrt 3 * 2)) u ψ' :=
    fun ψ' h1 h2 => by
      have hstr : |ψ' - arg c| ≤ 2 * π - δ₁ := G.strip_mid (by linarith) h2
      have hcos : 0 ≤ Real.cos ψ' := by
        have := Real.cos_nonneg_of_mem_Icc (x := ψ' - 2 * π) ⟨by linarith, by linarith⟩
        rwa [Real.cos_sub_two_pi] at this
      exact G.to_r2 hstr hxl hx hcos hD1 (G.r2_high h1 h2)
  have hDv : 0 ≤ D₀ + remC c * b * (Real.sqrt 3 * (2 * π)) + remC c * b * (Real.sqrt 3 * 2) := by
    have := mul_nonneg hcb (by positivity : (0 : ℝ) ≤ Real.sqrt 3 * 2); linarith
  -- a vertical move from `ψ` to `ψ'`, then the routes above
  have fin : ∀ ψ' : ℝ, |ψ' - arg c| ≤ 2 * π - δ₁ → |ψ' - ψ| ≤ 2 * π →
      (∀ r ∈ uIcc ψ ψ', Fr (arg c) u ψ ≤ Fr (arg c) u r) →
      BdG c R (D₀ + remC c * b * (Real.sqrt 3 * (2 * π)) + remC c * b * (Real.sqrt 3 * 2)) u ψ' →
      BdG c R (D₀ + remC c * b * (2 * (Real.sqrt 3 * (2 * π)) + Real.sqrt 3 * 2)) u ψ :=
    fun ψ' hstr' hlen hmono hB =>
      (gbd_V G.h (fun r hr => TGeom.strip_between hψ hstr' hr) hx hlen hmono hB hDv).mono
        (le_of_eq (by ring))
  rcases le_or_gt ψ 0 with hψ0 | hψ0
  · -- up to `0`
    refine fin 0 G.strip_zero (by rw [zero_sub, abs_neg, abs_of_nonpos hψ0]; linarith)
      (fun r hr => ?_) (viaLow 0 le_rfl (by positivity))
    rw [uIcc_of_le hψ0] at hr
    refine fr_mono_up hr.1 fun r' hr' => ?_
    have : Real.sin r' ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hr'.2, hr.2]) (by linarith [hr'.1])
    nlinarith [G.hθs0]
  rcases le_or_gt ψ (π / 2) with hψ1 | hψ1
  · exact (viaLow ψ hψ0.le hψ1).mono (by nlinarith)
  rcases le_or_gt ψ π with hψ2 | hψ2
  · by_cases hQ : Real.sin (arg c) ≤ Real.exp u * Real.sin ψ
    · -- down to `π/2`
      refine fin (π / 2) (G.strip_mid (by positivity) (by linarith))
        (by rw [abs_of_nonpos (by linarith)]; linarith) (fun r hr => ?_)
        (viaLow (π / 2) (by positivity) le_rfl)
      rw [uIcc_of_ge hψ1.le] at hr
      refine fr_mono_down hr.2 fun r' hr' => ?_
      have hsin : Real.sin ψ ≤ Real.sin r' := by
        have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π - ψ) (y := π - r')
          (by linarith) (by linarith [hr'.1, hr.1]) (by linarith [hr'.2])
        rwa [Real.sin_pi_sub, Real.sin_pi_sub] at this
      nlinarith
    · -- up to `3π/2`
      push Not at hQ
      refine fin (3 * π / 2) (G.strip_mid (by positivity) (by linarith))
        (by rw [abs_of_nonneg (by linarith)]; linarith) (fun r hr => ?_)
        (viaHigh (3 * π / 2) le_rfl (by linarith))
      rw [uIcc_of_le (by linarith)] at hr
      refine fr_mono_up hr.1 fun r' hr' => ?_
      rcases le_total r' π with hr'π | hr'π
      · have hsin : Real.sin r' ≤ Real.sin ψ := by
          have := Real.sin_le_sin_of_le_of_le_pi_div_two (x := π - r') (y := π - ψ)
            (by linarith) (by linarith) (by linarith [hr'.1])
          rwa [Real.sin_pi_sub, Real.sin_pi_sub] at this
        nlinarith
      · have hsin : Real.sin r' ≤ 0 := by
          have := Real.sin_nonneg_of_nonneg_of_le_pi (x := r' - π) (by linarith)
            (by linarith [hr'.2, hr.2])
          rw [Real.sin_sub_pi] at this
          linarith
        nlinarith [G.hθs0]
  rcases lt_or_ge ψ (3 * π / 2) with hψ3 | hψ3
  · -- up to `3π/2` from `(π, 3π/2)`
    refine fin (3 * π / 2) (G.strip_mid (by positivity) (by linarith))
      (by rw [abs_of_nonneg (by linarith)]; linarith) (fun r hr => ?_)
      (viaHigh (3 * π / 2) le_rfl (by linarith))
    rw [uIcc_of_le hψ3.le] at hr
    refine fr_mono_up hr.1 fun r' hr' => ?_
    have hsin : Real.sin r' ≤ 0 := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := r' - π) (by linarith [hr'.1])
        (by linarith [hr'.2, hr.2])
      rw [Real.sin_sub_pi] at this
      linarith
    nlinarith [G.hθs0]
  rcases le_or_gt ψ (2 * π + π / 6) with hψ4 | hψ4
  · exact (viaHigh ψ hψ3 hψ4).mono (by nlinarith)
  · -- down to `2π + π/6`
    refine fin (2 * π + π / 6) (G.strip_mid (by positivity) le_rfl)
      (by rw [abs_of_nonpos (by linarith)]; linarith) (fun r hr => ?_)
      (viaHigh (2 * π + π / 6) (by linarith) le_rfl)
    rw [uIcc_of_ge hψ4.le] at hr
    refine fr_mono_down hr.2 fun r' hr' => ?_
    have hmin := sin_ge_min hδ0 hδ (y := r' - 2 * π) (by linarith [hr'.1, hr.1])
      (by linarith [hr'.2])
    rw [Real.sin_sub_two_pi] at hmin
    have hs := G.hθs
    have h1 : min (1 / 4) (Real.sin δ₁ / 2) = 1 / 2 * min (1 / 2) (Real.sin δ₁) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring_nf
    rw [h1] at hs
    have hm0 : 0 ≤ min (1 / 2) (Real.sin δ₁) :=
      le_min (by norm_num) (Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)).le
    nlinarith

/-- The zone `e^u ≤ 2`: for `e^u < ½` first right to `e^u = ½`, with gain `t/4`. -/
theorem zoneLow {u ψ : ℝ} (hψ : |ψ - arg c| ≤ 2 * π - δ₁) (hx : Real.exp u ≤ 2) :
    BdG c R (D₀ + remC c * b * (2 * (Real.sqrt 3 * (2 * π)) + Real.sqrt 3 * 2 +
      Real.sqrt 3 / (1 / 4))) u ψ := by
  have hcb := G.hcb
  have hs3 : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hpi := Real.pi_pos
  have hD : 0 ≤ D₀ + remC c * b * (2 * (Real.sqrt 3 * (2 * π)) + Real.sqrt 3 * 2) := by
    have := G.hD₀
    have := mul_nonneg hcb (by positivity : (0 : ℝ) ≤ 2 * (Real.sqrt 3 * (2 * π)) + Real.sqrt 3 * 2)
    linarith
  by_cases hxl : 1 / 2 ≤ Real.exp u
  · refine (G.zoneMid hψ hxl hx).mono ?_
    have : 0 ≤ remC c * b * (Real.sqrt 3 / (1 / 4)) := mul_nonneg hcb (by positivity)
    nlinarith
  · push Not at hxl
    set T := Real.log (1 / 2) - u with hT
    have hhalf : Real.exp (u + T) = 1 / 2 := by
      rw [hT, add_sub_cancel, Real.exp_log (by norm_num)]
    have hT0 : 0 ≤ T := by
      have := Real.log_le_log (Real.exp_pos u) hxl.le
      rw [Real.log_exp] at this
      linarith
    have key := gbd_H_gain G.h (u := u) (T := T) (ψ := ψ) (κ := 1 / 4) hT0 (by norm_num) hψ
      (by rw [hhalf]; norm_num)
      (fun t ht => by
        unfold Fr
        rw [Real.exp_add]
        have hxt : Real.exp u * Real.exp t ≤ 1 / 2 := by
          rw [← Real.exp_add, ← hhalf]; exact Real.exp_le_exp.mpr (by linarith [ht.2])
        have het : Real.exp t - 1 ≤ t * Real.exp t := by
          have := Real.add_one_le_exp (-t)
          have h2 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
          nlinarith [Real.exp_pos t]
        have hc1 := Real.neg_one_le_cos ψ
        have hE := Real.exp_pos u
        have h1 : Real.exp u * (Real.exp t - 1) ≤ t / 2 := by
          have : Real.exp u * (Real.exp t - 1) ≤ Real.exp u * (t * Real.exp t) :=
            mul_le_mul_of_nonneg_left het hE.le
          nlinarith [ht.1]
        have h0 : 0 ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t, ht.1]
        have h2 : -(Real.exp u * (Real.exp t - 1)) ≤
            Real.exp u * (Real.exp t - 1) * Real.cos ψ := by
          nlinarith [mul_nonneg hE.le h0]
        nlinarith [G.hθc, ht.1])
      (G.zoneMid (u := u + T) hψ (by rw [hhalf]) (by rw [hhalf]; norm_num)) hD
    exact key.mono (le_of_eq (by ring))

end TGeom

end Azurite.DLMF
