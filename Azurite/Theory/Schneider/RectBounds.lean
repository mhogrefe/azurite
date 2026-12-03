/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schneider.Rectangular

@[expose] public section

/-!
# Bounds for rectangular lattices

The parallelograms `Upar τ K` of `Chudnovsky/Bounds.lean` for `τ = it` are the rectangles
`|Re z| < K + 1/2`, `|Im z| < (K + 1/2)t`:

* `norm_le_of_mem_Ucl_rect`: `‖z‖ ≤ (1 + t)(K + 1/2)` on the closed rectangle;
* `farD_of_frontier`: a boundary point is at distance `≥ min(1, t)/2` from the lattice;
* `norm_sub_ge_of_frontier`: a boundary point is at distance
  `≥ min(K + 1/2 − X, (K + 1/2)t)` from a real point `x`, `|x| ≤ X`;
* `exists_weierstrassP_bound_rect`: `℘` is bounded on the points at distance `≥ δ` from the
  lattice (periodicity and compactness).
-/

namespace Azurite.Schneider

open Complex Set UpperHalfPlane Azurite.Chudnovsky

variable {t : ℝ} (ht : 0 < t)

theorem coB_rect (z : ℂ) : coB (rectTau ht) z = z.im / t := by
  simp [coB]

theorem coA_rect (z : ℂ) : coA (rectTau ht) z = z.re := by
  simp [coA]

theorem norm_le_of_mem_Ucl_rect {K : ℕ} {z : ℂ} (hz : z ∈ Ucl (rectTau ht) K) :
    ‖z‖ ≤ (1 + t) * (K + 1 / 2) := by
  have h1 := hz.1
  have h2 := hz.2
  rw [coA_rect] at h1
  rw [coB_rect, abs_div, abs_of_pos ht, div_le_iff₀ ht] at h2
  have := Complex.norm_le_abs_re_add_abs_im z
  nlinarith

theorem isBounded_Upar_rect (K : ℕ) : Bornology.IsBounded (Upar (rectTau ht) K) :=
  (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := (1 + t) * (K + 1 / 2))).subset fun _ hz =>
    mem_closedBall_zero_iff.mpr (norm_le_of_mem_Ucl_rect ht (Upar_subset_Ucl _ K hz))

/-- `z` is at distance `≥ δ` from the lattice. -/
def FarD (τ : ℍ) (δ : ℝ) (z : ℂ) : Prop := ∀ l ∈ (pairOf τ).lattice, δ ≤ ‖z - l‖

theorem FarD.notMem {τ : ℍ} {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (h : FarD τ δ z) :
    z ∉ (pairOf τ).lattice := fun hz => by
  have := h z hz
  rw [sub_self, norm_zero] at this
  linarith

theorem FarD.sub_coe {τ : ℍ} {δ : ℝ} {z l : ℂ} (h : FarD τ δ z) (hl : l ∈ (pairOf τ).lattice) :
    FarD τ δ (z - l) := fun l' hl' => by
  rw [sub_sub]
  exact h _ (add_mem hl hl')

theorem FarD.mono {τ : ℍ} {δ δ' : ℝ} (hδ : δ' ≤ δ) {z : ℂ} (h : FarD τ δ z) : FarD τ δ' z :=
  fun l hl => hδ.trans (h l hl)

/-- A boundary point of a rectangle is far from the lattice. -/
theorem farD_of_frontier {K : ℕ} {z : ℂ} (hz : z ∈ frontier (Upar (rectTau ht) K)) :
    FarD (rectTau ht) (min 1 t / 2) z := by
  intro l hl
  obtain ⟨m, n, rfl⟩ := mem_lattice_pairOf.mp hl
  have hre : (z - (m + n * (rectTau ht : ℍ))).re = z.re - m := by simp
  have him : (z - (m + n * (rectTau ht : ℍ))).im = z.im - n * t := by simp
  rcases (frontier_Upar hz).2 with h | h
  · rw [coA_rect] at h
    have h1 := half_le_abs_sub_int h m
    have h2 := Complex.abs_re_le_norm (z - (m + n * (rectTau ht : ℍ)))
    rw [hre] at h2
    have := min_le_left 1 t
    linarith
  · have h1 := half_le_abs_sub_int h n
    rw [coB_rect] at h1
    have h2 := Complex.abs_im_le_norm (z - (m + n * (rectTau ht : ℍ)))
    rw [him] at h2
    have h3 : |z.im - n * t| = |z.im / t - n| * t := by
      rw [← abs_of_pos ht, ← abs_mul, abs_of_pos ht]
      congr 1
      field_simp
    rw [h3] at h2
    have := min_le_right 1 t
    nlinarith

/-- A boundary point of a rectangle is far from the real points of small absolute value. -/
theorem norm_sub_ge_of_frontier {K : ℕ} {z : ℂ} (hz : z ∈ frontier (Upar (rectTau ht) K))
    {x X : ℝ} (hx : |x| ≤ X) : min (K + 1 / 2 - X) ((K + 1 / 2) * t) ≤ ‖z - x‖ := by
  rcases (frontier_Upar hz).2 with h | h
  · rw [coA_rect] at h
    have h2 := Complex.abs_re_le_norm (z - x)
    have hre : (z - x).re = z.re - x := by simp
    rw [hre] at h2
    have h3 : |z.re| - |x| ≤ |z.re - x| := abs_sub_abs_le_abs_sub _ _
    exact (min_le_left _ _).trans (by linarith)
  · rw [coB_rect, abs_div, abs_of_pos ht, div_eq_iff ht.ne'] at h
    have h2 := Complex.abs_im_le_norm (z - x)
    have him : (z - x).im = z.im := by simp
    rw [him, h] at h2
    exact (min_le_right _ _).trans h2

/-- The far part of the fundamental rectangle is compact. -/
theorem isCompact_fundFarD (δ : ℝ) :
    IsCompact (Ucl (rectTau ht) 0 ∩ {z | FarD (rectTau ht) δ z}) := by
  have hcl : IsClosed {z | FarD (rectTau ht) δ z} := by
    have : {z | FarD (rectTau ht) δ z}
        = ⋂ l ∈ ((rect ht).lattice : Set ℂ), {z : ℂ | δ ≤ ‖z - l‖} := by
      ext z
      simp [FarD]
    rw [this]
    exact isClosed_biInter fun l _ => isClosed_le continuous_const (by fun_prop)
  refine Metric.isCompact_of_isClosed_isBounded ((isClosed_Ucl _ 0).inter hcl) ?_
  exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := (1 + t) * ((0 : ℕ) + 1 / 2))).subset
    fun z hz => mem_closedBall_zero_iff.mpr (norm_le_of_mem_Ucl_rect ht hz.1)

/-- **`℘` is bounded away from a rectangular lattice.** -/
theorem exists_weierstrassP_bound_rect {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z, FarD (rectTau ht) δ z → ‖(rect ht).weierstrassP z‖ ≤ C := by
  have hsub : Ucl (rectTau ht) 0 ∩ {z | FarD (rectTau ht) δ z}
      ⊆ ((rect ht).lattice : Set ℂ)ᶜ := fun _ hz => FarD.notMem hδ hz.2
  obtain ⟨C, hC⟩ := (isCompact_fundFarD ht δ).exists_bound_of_continuousOn
    ((rect ht).differentiableOn_weierstrassP.continuousOn.mono hsub)
  refine ⟨max C 1, le_max_right _ _, fun z hz => ?_⟩
  set τ := rectTau ht with hτ
  have h := (rect ht).weierstrassP_add_coe (z - nearest τ z) ⟨_, nearest_mem τ z⟩
  simp only [sub_add_cancel] at h
  rw [h]
  refine (hC _ ⟨⟨?_, ?_⟩, hz.sub_coe (nearest_mem τ z)⟩).trans (le_max_left _ _)
  · have h := coA_add_mul τ ((round (coA τ z) : ℤ) : ℝ) ((round (coB τ z) : ℤ) : ℝ)
    push_cast at h
    rw [coA_sub, nearest, h]
    simpa using abs_sub_round (coA τ z)
  · have h := coB_add_mul τ ((round (coA τ z) : ℤ) : ℝ) ((round (coB τ z) : ℤ) : ℝ)
    push_cast at h
    rw [coB_sub, nearest, h]
    simpa using abs_sub_round (coB τ z)

end Azurite.Schneider
