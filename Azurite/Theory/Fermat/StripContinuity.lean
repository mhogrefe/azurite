/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.StripBounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section

/-!
# Continuity of the primitive on the closed strip

`docs/schneider_beta_plan.md`, F3.  The primitive `uF α β` of `2 sin^α φ cos^β φ` is defined by
integrals along segments from `π/4`; at the corners `0` and `π/2` of the strip the integrand
is singular (integrably, for `α, β > −1`).

* `norm_sF_seg_le`: a majorant of the integrand along the segments ending near the left
  boundary.
* `sF_reflect`, `segInt_reflect`: the symmetry `φ ↦ π/2 − φ`, which exchanges `α` and `β`.
* **`continuousOn_uF`**: `uF α β` is continuous on the closed strip (dominated convergence).
-/

namespace Azurite.Fermat

open Complex Set MeasureTheory Filter
open scoped Real Topology Interval

/-- The base point `π/4`. -/
noncomputable abbrev c₀ : ℂ := ((π / 4 : ℝ) : ℂ)

theorem seg_re (φ : ℂ) (t : ℝ) : (c₀ + t * (φ - c₀)).re = (1 - t) * (π / 4) + t * φ.re := by
  simp [c₀]
  ring

theorem seg_im (φ : ℂ) (t : ℝ) : (c₀ + t * (φ - c₀)).im = t * φ.im := by
  simp [c₀]

/-- The points of the segments from `π/4` into the closed strip lie in `Sdom`, except possibly
the end point. -/
theorem seg_mem_Sdom {φ : ℂ} (hφ : φ ∈ cS) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    c₀ + t * (φ - c₀) ∈ Sdom := by
  have hπ := Real.pi_pos
  have h1 : 0 < (1 - t) * (π / 4) := mul_pos (by linarith) (by linarith)
  have h2 : 0 ≤ t * φ.re := mul_nonneg ht0 hφ.1
  have h3 : t * φ.re ≤ t * (π / 2) := mul_le_mul_of_nonneg_left hφ.2 ht0
  refine ⟨?_, ?_, Or.inr ⟨?_, ?_⟩⟩ <;> rw [seg_re] <;> nlinarith

/-- **The majorant along the segments** ending in the part `Re φ ≤ π/3` of the closed strip. -/
theorem norm_sF_seg_le {α β κ R : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hα : -κ ≤ α) (hβ : -κ ≤ β)
    (hα1 : α ≤ 1) (hβ1 : β ≤ 1) {φ : ℂ} (hφ : φ ∈ cS) (hre : φ.re ≤ π / 3) (him : |φ.im| ≤ R)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ‖sF α β (c₀ + t * (φ - c₀))‖
      ≤ 2 * (|1 / 2 * (1 - t)| ^ (-κ) + Real.cosh R) * (2 + Real.cosh R) := by
  have hπ := Real.pi_pos
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℂ, ψ = c₀ + t * (φ - c₀) := ⟨_, rfl⟩
  rw [← hψ]
  have hψre : ψ.re = (1 - t) * (π / 4) + t * φ.re := by rw [hψ, seg_re]
  have hψim : ψ.im = t * φ.im := by rw [hψ, seg_im]
  have hlo : 0 < 1 / 2 * (1 - t) := by linarith
  have hR : 0 ≤ R := (abs_nonneg _).trans him
  have h1 : 0 ≤ t * φ.re := mul_nonneg ht0 hφ.1
  have h2 : t * φ.re ≤ t * (π / 3) := mul_le_mul_of_nonneg_left hre ht0
  have hre0 : 0 ≤ ψ.re := by rw [hψre]; nlinarith
  have hre3 : ψ.re ≤ π / 3 := by rw [hψre]; nlinarith
  have hcosh : Real.cosh ψ.im ≤ Real.cosh R := by
    rw [Real.cosh_le_cosh, hψim, abs_mul, abs_of_nonneg ht0, abs_of_nonneg hR]
    calc t * |φ.im| ≤ 1 * R := mul_le_mul ht1.le him (abs_nonneg _) zero_le_one
      _ = R := one_mul R
  have hsin : 1 / 2 * (1 - t) ≤ ‖Complex.sin ψ‖ := by
    refine le_trans ?_ ((le_abs_self _).trans (abs_sin_le_norm_sin ψ))
    refine le_trans ?_ (Real.mul_le_sin hre0 (by linarith))
    rw [hψre]
    have : 2 / π * ((1 - t) * (π / 4)) = 1 / 2 * (1 - t) := by
      field_simp
      ring
    have h3 : 0 ≤ 2 / π * (t * φ.re) := mul_nonneg (by positivity) h1
    nlinarith
  have hcos : (1 / 2 : ℝ) ≤ ‖Complex.cos ψ‖ := by
    refine le_trans ?_ ((le_abs_self _).trans (abs_cos_le_norm_cos ψ))
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hre0 (by linarith) hre3
  have hhalf : (1 / 2 : ℝ) ^ (-κ) ≤ 2 := by
    rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
    calc ((1 / 2 : ℝ)⁻¹) ^ κ = (2 : ℝ) ^ κ := by norm_num
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hκ1
      _ = 2 := Real.rpow_one 2
  have b1 := rpow_le_add (α := α) hlo hsin ((norm_sin_le_cosh ψ).trans hcosh) hα hκ0 hα1
  have b2 := rpow_le_add (α := β) (by norm_num) hcos ((norm_cos_le_cosh ψ).trans hcosh)
    hβ hκ0 hβ1
  have b3 : ‖Complex.cos ψ‖ ^ β ≤ 2 + Real.cosh R := by linarith
  have hC : 0 < Real.cosh R := Real.cosh_pos R
  rw [norm_sF, abs_of_pos hlo]
  exact mul_le_mul (mul_le_mul_of_nonneg_left b1 (by norm_num)) b3
    (Real.rpow_nonneg (norm_nonneg _) _)
    (by have := Real.rpow_nonneg hlo.le (-κ); positivity)

theorem intervalIntegrable_seg_bound {κ : ℝ} (hκ : κ < 1) (R : ℝ) :
    IntervalIntegrable
      (fun t : ℝ => 2 * (|1 / 2 * (1 - t)| ^ (-κ) + Real.cosh R) * (2 + Real.cosh R))
      volume 0 1 := by
  have h1 := ((intervalIntegrable_abs_rpow (r := -κ) (by linarith) (1 / 2) 0).comp_mul_left
    (c := 1 / 2)).comp_sub_left 1
  have h2 : IntervalIntegrable (fun t : ℝ => |1 / 2 * (1 - t)| ^ (-κ)) volume 0 1 := by
    convert h1 using 1 <;> norm_num
  exact ((h2.add intervalIntegrable_const).const_mul 2).mul_const _

theorem measurable_sF (α β : ℝ) : Measurable (sF α β) := by
  unfold sF
  exact (measurable_const.mul (Complex.measurable_sin.pow_const _)).mul
    (Complex.measurable_cos.pow_const _)

/-- Continuity of the segment integral at the points with `Re φ < π/3`. -/
theorem continuousWithinAt_segInt_left {α β κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hα : -κ ≤ α)
    (hβ : -κ ≤ β) (hα1 : α ≤ 1) (hβ1 : β ≤ 1) {φ₀ : ℂ} (hφ₀ : φ₀ ∈ cS) (hre : φ₀.re < π / 3) :
    ContinuousWithinAt (segInt (sF α β) c₀) cS φ₀ := by
  unfold segInt
  refine (continuousWithinAt_id.sub continuousWithinAt_const).mul ?_
  have hev : ∀ᶠ φ in 𝓝[cS] φ₀, φ ∈ cS ∧ φ.re ≤ π / 3 ∧ |φ.im| ≤ |φ₀.im| + 1 := by
    have h1 : ∀ᶠ φ in 𝓝 φ₀, φ.re < π / 3 :=
      Complex.continuous_re.continuousAt.eventually_lt continuousAt_const hre
    have h2 : ∀ᶠ φ in 𝓝 φ₀, |φ.im| < |φ₀.im| + 1 :=
      (Complex.continuous_im.abs.continuousAt (x := φ₀)).eventually_lt continuousAt_const
        (lt_add_one _)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2]
      with φ a b c
    exact ⟨a, b.le, c.le⟩
  have hne : ∀ᵐ t : ℝ, t ∉ ({1} : Set ℝ) := (countable_singleton (1 : ℝ)).ae_notMem volume
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (bound := fun t : ℝ =>
      2 * (|1 / 2 * (1 - t)| ^ (-κ) + Real.cosh (|φ₀.im| + 1)) * (2 + Real.cosh (|φ₀.im| + 1)))
    ?_ ?_ (intervalIntegrable_seg_bound hκ1 _) ?_
  · exact Eventually.of_forall fun φ =>
      ((measurable_sF α β).comp (by fun_prop)).aestronglyMeasurable
  · filter_upwards [hev] with φ hφ
    filter_upwards [hne] with t ht1 ht
    rw [uIoc_of_le zero_le_one] at ht
    have ht1' : t < 1 := lt_of_le_of_ne ht.2 (fun h => ht1 (by simp [h]))
    exact norm_sF_seg_le hκ0 hκ1.le hα hβ hα1 hβ1 hφ.1 hφ.2.1 hφ.2.2 ht.1.le ht1'
  · filter_upwards [hne] with t ht1 ht
    rw [uIoc_of_le zero_le_one] at ht
    have ht1' : t < 1 := lt_of_le_of_ne ht.2 (fun h => ht1 (by simp [h]))
    have hmem := seg_mem_Sdom hφ₀ ht.1.le ht1'
    have hc : ContinuousAt (sF α β) (c₀ + t * (φ₀ - c₀)) :=
      ((differentiableOn_sF α β).differentiableAt (isOpen_Sdom.mem_nhds hmem)).continuousAt
    have hg : ContinuousAt (fun φ : ℂ => c₀ + t * (φ - c₀)) φ₀ := by fun_prop
    exact (ContinuousAt.comp (f := fun φ : ℂ => c₀ + t * (φ - c₀)) hc hg).continuousWithinAt

/-! ### The symmetry `φ ↦ π/2 − φ` -/

theorem sF_reflect (α β : ℝ) (φ : ℂ) : sF α β (π / 2 - φ) = sF β α φ := by
  unfold sF
  rw [Complex.sin_pi_div_two_sub, Complex.cos_pi_div_two_sub]
  ring

theorem segInt_reflect (α β : ℝ) (φ : ℂ) :
    segInt (sF α β) c₀ (π / 2 - φ) = -segInt (sF β α) c₀ φ := by
  have hc : (π / 2 : ℂ) - c₀ = c₀ := by
    simp only [c₀]
    push_cast
    ring
  unfold segInt
  have h1 : ∀ t : ℝ, sF α β (c₀ + t * (π / 2 - φ - c₀)) = sF β α (c₀ + t * (φ - c₀)) := by
    intro t
    rw [← sF_reflect]
    congr 1
    linear_combination (1 - (t : ℂ)) * hc
  simp only [h1]
  linear_combination (∫ t in (0 : ℝ)..1, sF β α (c₀ + t * (φ - c₀))) * hc

theorem reflect_mem_cS {φ : ℂ} (hφ : φ ∈ cS) : (π / 2 : ℂ) - φ ∈ cS := by
  have h : ((π / 2 : ℂ) - φ).re = π / 2 - φ.re := by simp
  constructor <;> rw [h] <;> linarith [hφ.1, hφ.2]

/-- **The segment integral is continuous on the closed strip.** -/
theorem continuousOn_segInt {α β κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hα : -κ ≤ α)
    (hβ : -κ ≤ β) (hα1 : α ≤ 1) (hβ1 : β ≤ 1) : ContinuousOn (segInt (sF α β) c₀) cS := by
  have hπ := Real.pi_pos
  intro φ₀ hφ₀
  rcases lt_or_ge φ₀.re (π / 3) with h | h
  · exact continuousWithinAt_segInt_left hκ0 hκ1 hα hβ hα1 hβ1 hφ₀ h
  · have hfun : segInt (sF α β) c₀ = fun φ => -segInt (sF β α) c₀ (π / 2 - φ) := by
      funext φ
      rw [← segInt_reflect, sub_sub_cancel]
    rw [hfun]
    have h1 : ((π / 2 : ℂ) - φ₀).re < π / 3 := by
      have : ((π / 2 : ℂ) - φ₀).re = π / 2 - φ₀.re := by simp
      rw [this]
      linarith
    have h2 := continuousWithinAt_segInt_left hκ0 hκ1 hβ hα hβ1 hα1 (reflect_mem_cS hφ₀) h1
    have h3 : ContinuousWithinAt (fun φ : ℂ => (π / 2 : ℂ) - φ) cS φ₀ :=
      (continuous_const.sub continuous_id).continuousWithinAt
    exact (h2.comp h3 fun φ hφ => reflect_mem_cS hφ).neg

/-- **The primitive is continuous on the closed strip.** -/
theorem continuousOn_uF {α β κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hα : -κ ≤ α)
    (hβ : -κ ≤ β) (hα1 : α ≤ 1) (hβ1 : β ≤ 1) : ContinuousOn (uF α β) cS :=
  (continuousOn_segInt hκ0 hκ1 hα hβ hα1 hβ1).sub continuousOn_const

end Azurite.Fermat
