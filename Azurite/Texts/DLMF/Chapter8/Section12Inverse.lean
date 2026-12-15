/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12TFinal

@[expose] public section

/-!
# DLMF §8.12: the inverse function (8.12.21)

* **8.12.21** (`dlmf_8_12_21`): for `a > 0` and `0 < q < 1` the equation `Q(a, x) = q` has
  exactly one solution `x > 0` (`x(a, q)`): `λ ↦ P(a, aλ)` is continuous and strictly increasing
  on `(0, ∞)` from `0` to `1`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

theorem strictMonoOn_etaPR {a : ℝ} (ha : 0 < a) : StrictMonoOn (etaPR a) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun t ht => (hasDerivAt_etaPR ha ht).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Ioi] at ht
  rw [(hasDerivAt_etaPR ha ht).deriv]
  have := etaDR_pos ht; have := h0R_pos ht; have := gaussR_pos a t; have := gammaStarR_pos ha
  positivity

/-- `λ ↦ P(a, aλ)` takes every value in `(0, 1)` exactly once on `(0, ∞)`. -/
theorem existsUnique_etaPR {a : ℝ} (ha : 0 < a) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃! t : ℝ, 0 < t ∧ etaPR a t = p := by
  have hmono := strictMonoOn_etaPR ha
  obtain ⟨t1, ht1, h1⟩ : ∃ t1, 0 < t1 ∧ etaPR a t1 < p := by
    have := (tendsto_etaPR_zero ha).eventually (gt_mem_nhds hp0)
    obtain ⟨t, ht, h⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨t, h, ht⟩
  obtain ⟨t2, ht2, h2⟩ : ∃ t2, t1 < t2 ∧ p < etaPR a t2 := by
    have := (tendsto_etaPR_atTop ha).eventually (lt_mem_nhds hp1)
    obtain ⟨t, ht, h⟩ := (this.and (eventually_gt_atTop t1)).exists
    exact ⟨t, h, ht⟩
  have hcont : ContinuousOn (etaPR a) (Icc t1 t2) := fun t ht =>
    (hasDerivAt_etaPR ha (lt_of_lt_of_le ht1 ht.1)).continuousAt.continuousWithinAt
  obtain ⟨t, ht, hpt⟩ := intermediate_value_Icc ht2.le hcont ⟨h1.le, h2.le⟩
  have ht0 : 0 < t := lt_of_lt_of_le ht1 ht.1
  refine ⟨t, ⟨ht0, hpt⟩, fun s ⟨hs0, hs⟩ => ?_⟩
  exact hmono.injOn (mem_Ioi.mpr hs0) (mem_Ioi.mpr ht0) (hs.trans hpt.symm)

/-- `Q(a, x) = 1 − P(a, a · x/a)` in real form. -/
theorem incGammaQ_ofReal {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    incGammaQ a x = ((1 - etaPR a (x / a) : ℝ) : ℂ) := by
  have hax : a * (x / a) = x := by field_simp
  have h := incGammaLowerR_add_upperR ha hx
  have hG := (Real.Gamma_pos_of_pos ha).ne'
  have hGC : ((Real.Gamma a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hG
  have hC : (incGammaLowerR a x : ℂ) + (incGammaUpperR a x : ℂ) = (Real.Gamma a : ℂ) := by
    exact_mod_cast h
  rw [incGammaQ, incGammaUpper_ofReal a hx.le, Complex.Gamma_ofReal, etaPR, hax]
  push_cast
  field_simp
  linear_combination hC

/-- **DLMF 8.12.21**: `Q(a, x) = q` defines `x = x(a, q)`: for `a > 0` and `0 < q < 1` there is
exactly one `x > 0` with `Q(a, x) = q`. -/
theorem dlmf_8_12_21 {a : ℝ} (ha : 0 < a) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃! x : ℝ, 0 < x ∧ incGammaQ a x = q := by
  obtain ⟨t, ⟨ht0, ht⟩, huniq⟩ := existsUnique_etaPR ha (p := 1 - q) (by linarith) (by linarith)
  refine ⟨a * t, ⟨mul_pos ha ht0, ?_⟩, fun x ⟨hx0, hx⟩ => ?_⟩
  · rw [incGammaQ_ofReal ha (mul_pos ha ht0), mul_div_cancel_left₀ _ ha.ne', ht]; push_cast; ring
  · rw [incGammaQ_ofReal ha hx0] at hx
    have hx' : 1 - etaPR a (x / a) = q := by exact_mod_cast hx
    have := huniq (x / a) ⟨div_pos hx0 ha, by linarith⟩
    rw [← this]; field_simp

end Azurite.DLMF
