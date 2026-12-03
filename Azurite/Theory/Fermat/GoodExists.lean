/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.Simple
public import Azurite.Theory.Theta.ZeroNull

@[expose] public section

/-!
# Good parameters exist

`docs/schneider_beta_plan.md`, F6.  The parameters that are not good are, on every sheet, the
translates of the zero set of the theta function along the two boundary lines and at four
points; by `volume_curve_sub_zero` they form a null set.

* **`exists_good`**: there is a good parameter.
* **`exists_simple_good`**: there are a good parameter all of whose zeros are simple, and a ball
  around it with a common margin.
-/

namespace Azurite.Fermat

open Complex Set Filter Metric MeasureTheory Azurite.Theta
open scoped Real Topology ContDiff

variable {N : ℕ} [NeZero N]

theorem differentiableAt_U_vl (g : Grp N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (π / 2)) {y : ℝ}
    (hy : y ≠ 0) : DifferentiableAt ℝ (fun y : ℝ => U g (vl t y)) y := by
  have h1 : HasDerivAt (fun y : ℝ => vl t y) I y := by
    unfold vl
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (t : ℂ)
  exact (HasDerivAt.scomp y (hasDerivAt_U g (vl_mem_Sdom ht hy)) h1).differentiableAt

namespace FermatTheta

variable (T : FermatTheta N)

/-- **There is a good parameter.** -/
theorem exists_good : ∃ e, T.Good e := by
  classical
  have hπ := Real.pi_pos
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) (π / 2) := ⟨le_rfl, by linarith⟩
  have hmem : (π / 2 : ℝ) ∈ Icc (0 : ℝ) (π / 2) := ⟨by linarith, le_rfl⟩
  have hline : ∀ (g : Grp N) (t : ℝ), t ∈ Icc (0 : ℝ) (π / 2) →
      volume {e : Idx N → ℂ | ∃ y ∈ ({0}ᶜ : Set ℝ), T.θ (U g (vl t y) - e) = 0} = 0 :=
    fun g t ht => volume_curve_sub_zero T.hθ T.hne fun y hy => differentiableAt_U_vl g ht hy
  have hpt : ∀ a : Idx N → ℂ,
      volume {e : Idx N → ℂ | ∃ y ∈ (univ : Set ℝ), T.θ ((fun _ : ℝ => a) y - e) = 0} = 0 :=
    fun a => volume_curve_sub_zero T.hθ T.hne fun y _ => differentiableAt_const a
  by_contra hcon
  push Not at hcon
  have hsub : (univ : Set (Idx N → ℂ)) ⊆ ⋃ g : Grp N,
      ({e | ∃ y ∈ ({0}ᶜ : Set ℝ), T.θ (U g (vl 0 y) - e) = 0}
      ∪ {e | ∃ y ∈ ({0}ᶜ : Set ℝ), T.θ (U g (vl (π / 2) y) - e) = 0}
      ∪ {e | ∃ y ∈ (univ : Set ℝ), T.θ ((fun _ : ℝ => U g (vl 0 0)) y - e) = 0}
      ∪ {e | ∃ y ∈ (univ : Set ℝ), T.θ ((fun _ : ℝ => U g (vl (π / 2) 0)) y - e) = 0}
      ∪ {e | ∃ y ∈ (univ : Set ℝ), T.θ ((fun _ : ℝ => Lp g) y - e) = 0}
      ∪ {e | ∃ y ∈ (univ : Set ℝ), T.θ ((fun _ : ℝ => Lm g) y - e) = 0}) := by
    intro e _
    have hbad := hcon e
    unfold Good at hbad
    push Not at hbad
    obtain ⟨g, hg⟩ := hbad
    refine mem_iUnion.mpr ⟨g, ?_⟩
    by_cases h1 : ∃ y : ℝ, T.θ (U g (vl 0 y) - e) = 0
    · obtain ⟨y, hy⟩ := h1
      by_cases hy0 : y = 0
      · subst hy0
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨0, mem_univ _, hy⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨y, hy0, hy⟩))))
    by_cases h2 : ∃ y : ℝ, T.θ (U g (vl (π / 2) y) - e) = 0
    · obtain ⟨y, hy⟩ := h2
      by_cases hy0 : y = 0
      · subst hy0
        exact Or.inl (Or.inl (Or.inr ⟨0, mem_univ _, hy⟩))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨y, hy0, hy⟩))))
    push Not at h1 h2
    by_cases h3 : T.θ (Lp g - e) = 0
    · exact Or.inl (Or.inr ⟨0, mem_univ _, h3⟩)
    · exact Or.inr ⟨0, mem_univ _, hg h1 h2 h3⟩
  have hnull : volume (⋃ g : Grp N,
      ({e : Idx N → ℂ | ∃ y ∈ ({0}ᶜ : Set ℝ), T.θ (U g (vl 0 y) - e) = 0}
      ∪ {e | ∃ y ∈ ({0}ᶜ : Set ℝ), T.θ (U g (vl (π / 2) y) - e) = 0}
      ∪ {e | ∃ y ∈ (univ : Set ℝ), T.θ ((fun _ : ℝ => U g (vl 0 0)) y - e) = 0}
      ∪ {e | ∃ y ∈ (univ : Set ℝ), T.θ ((fun _ : ℝ => U g (vl (π / 2) 0)) y - e) = 0}
      ∪ {e | ∃ y ∈ (univ : Set ℝ), T.θ ((fun _ : ℝ => Lp g) y - e) = 0}
      ∪ {e | ∃ y ∈ (univ : Set ℝ), T.θ ((fun _ : ℝ => Lm g) y - e) = 0})) = 0 := by
    refine measure_iUnion_null fun g => ?_
    simp only [measure_union_null_iff]
    exact ⟨⟨⟨⟨⟨hline g 0 h0mem, hline g _ hmem⟩, hpt _⟩, hpt _⟩, hpt _⟩, hpt _⟩
  have hpos := isOpen_univ.measure_pos (μ := (volume : Measure (Idx N → ℂ))) ⟨0, mem_univ _⟩
  exact (lt_of_lt_of_le hpos ((measure_mono hsub).trans hnull.le)).false

/-- **A good parameter with simple zeros**, in a ball with a common margin. -/
theorem exists_simple_good :
    ∃ (e : Idx N → ℂ) (ε₀ Y₀ c r : ℝ), 0 < r ∧ Margin T (ball e r) ε₀ Y₀ c ∧
      ∀ g : Grp N, ∀ s ∈ oS, T.mθ e g s = 0 → (analyticOrderAt (T.mθ e g) s).toNat = 1 := by
  obtain ⟨e₁, he₁⟩ := T.exists_good
  obtain ⟨ε₀, Y₀, c, r, hε, hε', hY, hc, hr, hball⟩ := he₁.exists_ball
  have M : Margin T (ball e₁ r) ε₀ Y₀ c :=
    ⟨hε, hε', hY, hc, fun e he => (hball e he).1, fun e he => (hball e he).2⟩
  obtain ⟨e, he, hsimple⟩ := M.exists_simple isOpen_ball (convex_ball e₁ r)
    ⟨e₁, mem_ball_self hr⟩
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp isOpen_ball e he
  exact ⟨e, ε₀, Y₀, c, ρ, hρ,
    ⟨hε, hε', hY, hc, fun e' he' => M.good e' (hsub he'), fun e' he' => M.marg e' (hsub he')⟩,
    hsimple⟩

end FermatTheta

end Azurite.Fermat
