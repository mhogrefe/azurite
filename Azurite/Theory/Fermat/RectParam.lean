/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.RectCount
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

@[expose] public section

/-!
# Rectangle integrals depending on a parameter

`docs/schneider_beta_plan.md`, plan Y (P1).

* `hasDerivAt_pathIntegral`: differentiation of `t ↦ ∫_a^b F t (γ x) dx` for a path `γ` in a
  compact set on which `∂_t F` is jointly continuous.
* **`hasDerivAt_rectBoundary`**: `d/dt ∮_{∂Q} F t = ∮_{∂Q} ∂_t F t`.
-/

namespace Azurite.Fermat

open Complex Set Filter Metric MeasureTheory Azurite.DLMF
open scoped Real Topology Interval

/-- Differentiation of an integral along a path under the integral sign. -/
theorem hasDerivAt_pathIntegral {F F' : ℝ → ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K) {t₀ τ : ℝ}
    (hτ : 0 < τ)
    (hF : ∀ t ∈ Ioo (t₀ - τ) (t₀ + τ), ContinuousOn (F t) K)
    (hF' : ContinuousOn (fun x : ℝ × ℂ => F' x.1 x.2) (Icc (t₀ - τ) (t₀ + τ) ×ˢ K))
    (hd : ∀ t ∈ Ioo (t₀ - τ) (t₀ + τ), ∀ z ∈ K, HasDerivAt (fun t => F t z) (F' t z) t)
    {γ : ℝ → ℂ} (hγ : Continuous γ) {a b : ℝ} (hab : a ≤ b) (hγK : ∀ x ∈ Icc a b, γ x ∈ K) :
    HasDerivAt (fun t => ∫ x in a..b, F t (γ x)) (∫ x in a..b, F' t₀ (γ x)) t₀ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hF'
  have hs : Ioo (t₀ - τ) (t₀ + τ) ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have ht₀ : t₀ ∈ Ioo (t₀ - τ) (t₀ + τ) := ⟨by linarith, by linarith⟩
  have hIoc : Ι a b ⊆ Icc a b := by
    rw [uIoc_of_le hab]
    exact Ioc_subset_Icc_self
  have hFc : ∀ t ∈ Ioo (t₀ - τ) (t₀ + τ), ContinuousOn (fun x => F t (γ x)) (Icc a b) :=
    fun t ht => (hF t ht).comp hγ.continuousOn hγK
  have hF'c : ContinuousOn (fun x => F' t₀ (γ x)) (Icc a b) := by
    have h1 : ContinuousOn (fun x : ℝ => ((t₀, γ x) : ℝ × ℂ)) (Icc a b) :=
      (continuous_const.prodMk hγ).continuousOn
    exact hF'.comp h1 fun x hx => ⟨⟨by linarith, by linarith⟩, hγK x hx⟩
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun t x => F t (γ x)) (F' := fun t x => F' t (γ x)) (x₀ := t₀)
    (a := a) (b := b) (bound := fun _ => C) (s := Ioo (t₀ - τ) (t₀ + τ)) hs
    (Filter.eventually_of_mem hs fun t ht =>
      ((hFc t ht).mono hIoc).aestronglyMeasurable measurableSet_uIoc)
    ((hFc t₀ ht₀).intervalIntegrable_of_Icc hab)
    ((hF'c.mono hIoc).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun x hx t ht =>
      hC (t, γ x) ⟨⟨ht.1.le, ht.2.le⟩, hγK x (hIoc hx)⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun x hx t ht => hd t ht _ (hγK x (hIoc hx)))).2

/-- **Differentiation of a rectangle integral with respect to a parameter.** -/
theorem hasDerivAt_rectBoundary {F F' : ℝ → ℂ → ℂ} {p q : ℂ} (hx : p.re ≤ q.re)
    (hy : p.im ≤ q.im) {t₀ τ : ℝ} (hτ : 0 < τ)
    (hF : ∀ t ∈ Ioo (t₀ - τ) (t₀ + τ), ContinuousOn (F t) (bRect p q))
    (hF' : ContinuousOn (fun x : ℝ × ℂ => F' x.1 x.2) (Icc (t₀ - τ) (t₀ + τ) ×ˢ bRect p q))
    (hd : ∀ t ∈ Ioo (t₀ - τ) (t₀ + τ), ∀ z ∈ bRect p q,
      HasDerivAt (fun t => F t z) (F' t z) t) :
    HasDerivAt (fun t => rectBoundary (F t) p q) (rectBoundary (F' t₀) p q) t₀ := by
  have hK := isCompact_bRect p q
  have h1 := hasDerivAt_pathIntegral hK hτ hF hF' hd
    (γ := fun x : ℝ => (x : ℂ) + p.im * I) (by fun_prop) hx
    fun x hx' => hor_mem_bRect hy (Or.inl rfl) hx'
  have h2 := hasDerivAt_pathIntegral hK hτ hF hF' hd
    (γ := fun x : ℝ => (x : ℂ) + q.im * I) (by fun_prop) hx
    fun x hx' => hor_mem_bRect hy (Or.inr rfl) hx'
  have h3 := hasDerivAt_pathIntegral hK hτ hF hF' hd
    (γ := fun y : ℝ => (q.re : ℂ) + y * I) (by fun_prop) hy
    fun y hy' => ver_mem_bRect hx (Or.inr rfl) hy'
  have h4 := hasDerivAt_pathIntegral hK hτ hF hF' hd
    (γ := fun y : ℝ => (p.re : ℂ) + y * I) (by fun_prop) hy
    fun y hy' => ver_mem_bRect hx (Or.inl rfl) hy'
  exact ((h1.sub h2).add (h3.const_smul I)).sub (h4.const_smul I)

end Azurite.Fermat
