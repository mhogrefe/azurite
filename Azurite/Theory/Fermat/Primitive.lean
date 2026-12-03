/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Primitives on star-convex domains

`docs/schneider_beta_plan.md`, F3.

* `segInt f c z = (z − c)·∫_0^1 f(c + t(z − c)) dt`: the integral of `f` along the segment from
  `c` to `z`.
* **`hasDerivAt_segInt`**: if `f` is holomorphic on an open set `U` that is star-convex about
  `c`, then `segInt f c` is a primitive of `f` on `U`.
-/

namespace Azurite.Fermat

open Complex Set Metric MeasureTheory
open scoped Topology Interval

/-- The integral of `f` along the segment from `c` to `z`. -/
noncomputable def segInt (f : ℂ → ℂ) (c z : ℂ) : ℂ :=
  (z - c) * ∫ t in (0 : ℝ)..1, f (c + t * (z - c))

theorem segInt_self (f : ℂ → ℂ) (c : ℂ) : segInt f c c = 0 := by simp [segInt]

/-- The points of the segment from `c` to `z` lie in a set that is star-convex about `c`. -/
theorem mem_of_starConvex {U : Set ℂ} {c z : ℂ} (hstar : StarConvex ℝ c U) (hz : z ∈ U)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : c + t * (z - c) ∈ U := by
  have := hstar hz (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have e : (1 - t) • c + t • z = c + t * (z - c) := by
    simp only [Complex.real_smul]
    push_cast
    ring
  rwa [e] at this

/-- **Primitives on star-convex domains.** -/
theorem hasDerivAt_segInt {U : Set ℂ} (hU : IsOpen U) {c : ℂ} (hstar : StarConvex ℝ c U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (segInt f c) (f z) z := by
  -- a compact neighbourhood of the segment
  have hK : IsCompact ((fun t : ℝ => c + t * (z - c)) '' Icc (0 : ℝ) 1) :=
    isCompact_Icc.image (by fun_prop)
  have hKU : (fun t : ℝ => c + t * (z - c)) '' Icc (0 : ℝ) 1 ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    exact mem_of_starConvex hstar hz ht
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hK' : IsCompact (cthickening δ ((fun t : ℝ => c + t * (z - c)) '' Icc (0 : ℝ) 1)) :=
    hK.cthickening
  have hmem : ∀ w ∈ ball z δ, ∀ t ∈ Icc (0 : ℝ) 1, c + t * (w - c)
      ∈ cthickening δ ((fun t : ℝ => c + t * (z - c)) '' Icc (0 : ℝ) 1) := by
    intro w hw t ht
    refine mem_cthickening_of_dist_le _ (c + t * (z - c)) δ _ ⟨t, ht, rfl⟩ ?_
    rw [dist_eq_norm]
    have e : c + t * (w - c) - (c + t * (z - c)) = t * (w - z) := by ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have h1 : ‖w - z‖ ≤ δ := by
      rw [← dist_eq_norm]
      exact (mem_ball.mp hw).le
    calc t * ‖w - z‖ ≤ 1 * δ := mul_le_mul ht.2 h1 (norm_nonneg _) zero_le_one
      _ = δ := one_mul δ
  have hfc : ContinuousOn f U := hf.continuousOn
  have hf'c : ContinuousOn (deriv f) U := (hf.deriv hU).continuousOn
  obtain ⟨M₁, hM₁⟩ := hK'.exists_bound_of_continuousOn (hfc.mono hδU)
  obtain ⟨M₂, hM₂⟩ := hK'.exists_bound_of_continuousOn (hf'c.mono hδU)
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ _ (hmem z (mem_ball_self hδ) 0 ⟨le_rfl,
    zero_le_one⟩))
  -- the integrand and its derivative
  let F : ℂ → ℝ → ℂ := fun w t => (w - c) * f (c + t * (w - c))
  let F' : ℂ → ℝ → ℂ := fun w t =>
    f (c + t * (w - c)) + (w - c) * (deriv f (c + t * (w - c)) * t)
  have hdiff : ∀ w ∈ ball z δ, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun w => F w t) (F' w t) w := by
    intro w hw t ht
    have hp : c + t * (w - c) ∈ U := hδU (hmem w hw t ht)
    have h1 : HasDerivAt (fun w : ℂ => c + t * (w - c)) (t : ℂ) w := by
      simpa using ((hasDerivAt_id w).sub_const c).const_mul (t : ℂ) |>.const_add c
    have h2 : HasDerivAt (fun w : ℂ => f (c + t * (w - c)))
        (deriv f (c + t * (w - c)) * t) w :=
      ((hf.differentiableAt (hU.mem_nhds hp)).hasDerivAt).comp w h1
    have h3 : HasDerivAt (fun w : ℂ => (w - c) * f (c + t * (w - c)))
        (1 * f (c + t * (w - c)) + (w - c) * (deriv f (c + t * (w - c)) * t)) w :=
      ((hasDerivAt_id w).sub_const c).mul h2
    rw [one_mul] at h3
    exact h3
  have hFcont : ∀ w ∈ ball z δ, ContinuousOn (F w) (Icc (0 : ℝ) 1) := by
    intro w hw
    refine continuousOn_const.mul (hfc.comp (by fun_prop) fun t ht => hδU (hmem w hw t ht))
  have hF'cont : ∀ w ∈ ball z δ, ContinuousOn (F' w) (Icc (0 : ℝ) 1) := by
    intro w hw
    have hmap : MapsTo (fun t : ℝ => c + t * (w - c)) (Icc (0 : ℝ) 1) U :=
      fun t ht => hδU (hmem w hw t ht)
    exact (hfc.comp (by fun_prop) hmap).add (continuousOn_const.mul
      ((hf'c.comp (by fun_prop) hmap).mul (by fun_prop)))
  have hIoc : Ι (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one]
    exact Ioc_subset_Icc_self
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := F') (x₀ := z) (a := 0) (b := 1)
    (bound := fun _ => M₁ + (‖z - c‖ + δ) * (M₂ * 1)) (s := ball z δ) (ball_mem_nhds z hδ)
    (Filter.eventually_of_mem (ball_mem_nhds z hδ) fun w hw =>
      ((hFcont w hw).mono hIoc).aestronglyMeasurable measurableSet_uIoc)
    ((hFcont z (mem_ball_self hδ)).intervalIntegrable_of_Icc zero_le_one)
    (((hF'cont z (mem_ball_self hδ)).mono hIoc).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun t ht w hw => by
      have ht' := hIoc ht
      have hp := hmem w hw t ht'
      have h1 : ‖w - c‖ ≤ ‖z - c‖ + δ := by
        have : w - c = (z - c) + (w - z) := by ring
        rw [this]
        refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
        rw [← dist_eq_norm]
        exact (mem_ball.mp hw).le
      have h2 : ‖(t : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht'.1]
        exact ht'.2
      calc ‖F' w t‖ ≤ ‖f (c + t * (w - c))‖
            + ‖w - c‖ * (‖deriv f (c + t * (w - c))‖ * ‖(t : ℂ)‖) := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul]
        _ ≤ M₁ + (‖z - c‖ + δ) * (M₂ * 1) :=
            add_le_add (hM₁ _ hp) (mul_le_mul h1 (mul_le_mul (hM₂ _ hp) h2 (norm_nonneg _)
              hM₂0) (by positivity) (by positivity)))
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t ht w hw => hdiff w hw t (hIoc ht))
  -- the value of the derivative
  have hval : ∫ t in (0 : ℝ)..1, F' z t = f z := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (t : ℂ) * f (c + t * (z - c))) (F' z t) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hp : c + t * (z - c) ∈ U := mem_of_starConvex hstar hz ht
      have h1 : HasDerivAt (fun t : ℝ => c + (t : ℂ) * (z - c)) (z - c) t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z - c)).const_add c
      have h2 : HasDerivAt (fun t : ℝ => f (c + t * (z - c)))
          ((z - c) • deriv f (c + t * (z - c))) t :=
        HasDerivAt.scomp t (hf.differentiableAt (hU.mem_nhds hp)).hasDerivAt h1
      have h3 : HasDerivAt (fun t : ℝ => (t : ℂ) * f (c + t * (z - c)))
          (1 * f (c + t * (z - c)) + (t : ℂ) * ((z - c) • deriv f (c + t * (z - c)))) t :=
        (Complex.ofRealCLM.hasDerivAt (x := t)).mul h2
      convert h3 using 1
      simp only [F', smul_eq_mul]
      ring
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hF'cont z (mem_ball_self hδ)).intervalIntegrable_of_Icc zero_le_one)
    rw [this]
    simp
  have hfun : segInt f c = fun w => ∫ t in (0 : ℝ)..1, F w t := by
    funext w
    simp only [segInt, F]
    rw [intervalIntegral.integral_const_mul]
  rw [hfun, ← hval]
  exact key.2

end Azurite.Fermat
