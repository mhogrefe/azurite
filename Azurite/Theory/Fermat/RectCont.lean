/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.RectParam
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Continuity of rectangle integrals in a parameter

`docs/schneider_beta_plan.md`, plan Y′ (Y′4).

* **`continuousOn_rectBoundary`**: if `(e, z) ↦ F e z` is continuous on `K × ∂Q` with `K` compact,
  then `e ↦ ∮_{∂Q} F e` is continuous on `K`.
* `eq_of_continuousOn_natCast`: a continuous function on a preconnected set with values in the
  natural numbers is constant.
-/

namespace Azurite.Fermat

open Complex Set Filter Metric MeasureTheory Azurite.DLMF
open scoped Real Topology Interval

variable {X : Type*} [PseudoMetricSpace X]

theorem continuousOn_pathIntegral {F : X → ℂ → ℂ} {K : Set X} (hK : IsCompact K) {B : Set ℂ}
    (hB : IsCompact B) (hF : ContinuousOn (fun x : X × ℂ => F x.1 x.2) (K ×ˢ B))
    {γ : ℝ → ℂ} (hγ : Continuous γ) {a b : ℝ} (hab : a ≤ b) (hγB : ∀ x ∈ Icc a b, γ x ∈ B) :
    ContinuousOn (fun e => ∫ x in a..b, F e (γ x)) K := by
  obtain ⟨C, hC⟩ := (hK.prod hB).exists_bound_of_continuousOn hF
  have hIoc : Ι a b ⊆ Icc a b := by
    rw [uIoc_of_le hab]
    exact Ioc_subset_Icc_self
  intro e₀ he₀
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ => C)
    ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with e he
    have hc : ContinuousOn (fun x : ℝ => F e (γ x)) (Icc a b) :=
      hF.comp (continuous_const.prodMk hγ).continuousOn fun x hx => ⟨he, hγB x hx⟩
    exact (hc.mono hIoc).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [self_mem_nhdsWithin] with e he
    exact Eventually.of_forall fun x hx => hC (e, γ x) ⟨he, hγB x (hIoc hx)⟩
  · refine Eventually.of_forall fun x hx => ?_
    have hc : ContinuousOn (fun e : X => F e (γ x)) K :=
      hF.comp (continuous_id.prodMk continuous_const).continuousOn
        fun e he => ⟨he, hγB x (hIoc hx)⟩
    exact hc e₀ he₀

/-- **Continuity of a rectangle integral in a parameter.** -/
theorem continuousOn_rectBoundary {F : X → ℂ → ℂ} {K : Set X} (hK : IsCompact K) {p q : ℂ}
    (hx : p.re ≤ q.re) (hy : p.im ≤ q.im)
    (hF : ContinuousOn (fun x : X × ℂ => F x.1 x.2) (K ×ˢ bRect p q)) :
    ContinuousOn (fun e => rectBoundary (F e) p q) K := by
  have hB := isCompact_bRect p q
  have h1 := continuousOn_pathIntegral hK hB hF
    (γ := fun x : ℝ => (x : ℂ) + p.im * I) (by fun_prop) hx
    fun x hx' => hor_mem_bRect hy (Or.inl rfl) hx'
  have h2 := continuousOn_pathIntegral hK hB hF
    (γ := fun x : ℝ => (x : ℂ) + q.im * I) (by fun_prop) hx
    fun x hx' => hor_mem_bRect hy (Or.inr rfl) hx'
  have h3 := continuousOn_pathIntegral hK hB hF
    (γ := fun y : ℝ => (q.re : ℂ) + y * I) (by fun_prop) hy
    fun y hy' => ver_mem_bRect hx (Or.inr rfl) hy'
  have h4 := continuousOn_pathIntegral hK hB hF
    (γ := fun y : ℝ => (p.re : ℂ) + y * I) (by fun_prop) hy
    fun y hy' => ver_mem_bRect hx (Or.inl rfl) hy'
  unfold rectBoundary
  simp only [smul_eq_mul]
  exact ((h1.sub h2).add (continuousOn_const.mul h3)).sub (continuousOn_const.mul h4)

/-- A continuous function with natural values on a preconnected set is constant. -/
theorem eq_of_continuousOn_natCast {f : X → ℂ} {K : Set X} (hK : IsPreconnected K)
    (hf : ContinuousOn f K) (hn : ∀ e ∈ K, ∃ n : ℕ, f e = n) {a b : X} (ha : a ∈ K)
    (hb : b ∈ K) : f a = f b := by
  have hre : ContinuousOn (fun e => (f e).re) K := Complex.continuous_re.comp_continuousOn hf
  obtain ⟨m, hm⟩ := hn a ha
  obtain ⟨n, hn'⟩ := hn b hb
  by_contra hne
  have hmn : m ≠ n := fun h => hne (by rw [hm, hn', h])
  have key : ∀ {a b : X} {m n : ℕ}, a ∈ K → b ∈ K → f a = m → f b = n → m < n → False := by
    intro a b m n ha hb hm hn' hlt
    have hmem : (m : ℝ) + 1 / 2 ∈ Icc (f a).re (f b).re := by
      rw [hm, hn']
      have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
      simp only [Complex.natCast_re]
      constructor <;> linarith
    obtain ⟨c, hc, hval⟩ := hK.intermediate_value ha hb hre hmem
    obtain ⟨k, hk⟩ := hn c hc
    simp only [hk, Complex.natCast_re] at hval
    have h2 : (2 * k : ℝ) = 2 * m + 1 := by linarith
    have h3 : (2 * k : ℕ) = 2 * m + 1 := by exact_mod_cast h2
    omega
  rcases lt_or_gt_of_ne hmn with h | h
  · exact key ha hb hm hn' h
  · exact key hb ha hn' hm h

end Azurite.Fermat
