/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.GoodExists

@[expose] public section

/-!
# A parameter with simple zeros at a regular point of the Abel map

`docs/schneider_beta_plan.md`, plan Y′ (Y′5, first half).

* `volume_image_patMap_crit`: the image under `patMap p` of the configurations at which its
  derivative is not injective is a null set (Sard).
* **`Margin.exists_regular`**: in a nonempty convex open set of good parameters with a common
  margin there is a parameter `e` whose zeros are simple, enumerated as `(γ k, w k)`,
  `k : Idx N`, such that the derivative of the Abel map `w ↦ Σ_k U (γ k) (w k)` at `w` is
  injective (the divisor of zeros is nonspecial).
-/

namespace Azurite.Fermat

open Complex Set Filter Metric MeasureTheory
open scoped Real Topology ContDiff

variable {N : ℕ} [NeZero N]

/-- **Sard for the Abel map.** -/
theorem volume_image_patMap_crit (p : Idx N → Grp N × ℕ) :
    volume (patMap p '' {w : Idx N → ℂ | (∀ k, w k ∈ oS) ∧
      ¬Function.Injective (patD p w)}) = 0 := by
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (μ := volume)
    (f' := fun w => (patD p w).restrictScalars ℝ)
    (fun w hw => ((hasFDerivAt_patMap p hw.1).restrictScalars ℝ).hasFDerivWithinAt)
    (fun w hw => ?_)
  rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot]
  intro hbot
  apply hw.2
  have hinj : Function.Injective (((patD p w).restrictScalars ℝ : (Idx N → ℂ) →L[ℝ] (Idx N → ℂ))
      : (Idx N → ℂ) →ₗ[ℝ] (Idx N → ℂ)) := LinearMap.ker_eq_bot.mp hbot
  exact fun a b hab => hinj hab

namespace FermatTheta

variable {T : FermatTheta N} {W : Set (Idx N → ℂ)} {ε₀ Y₀ c : ℝ}

/-- **A parameter with simple zeros forming a nonspecial divisor.** -/
theorem Margin.exists_regular (M : Margin T W ε₀ Y₀ c) (hW : IsOpen W) (hWc : Convex ℝ W)
    (hne : W.Nonempty) :
    ∃ e ∈ W, ∃ (γ : Idx N → Grp N) (w : Idx N → ℂ),
      (∀ k, w k ∈ oS ∧ T.mθ e (γ k) (w k) = 0) ∧
      (∀ g, ∀ s ∈ oS, T.mθ e g s = 0 → ∃ k, γ k = g ∧ w k = s) ∧
      Function.Injective (fun k => (γ k, w k)) ∧
      (∀ g, ∀ s ∈ oS, T.mθ e g s = 0 → (analyticOrderAt (T.mθ e g) s).toNat = 1) ∧
      Function.Injective (patD (fun k => (γ k, 1)) w) := by
  classical
  obtain ⟨κ, hκ⟩ := M.exists_kappa hW hWc hne
  -- a parameter outside the two null sets
  obtain ⟨e, he, hsimple, hcrit⟩ : ∃ e ∈ W,
      (¬∃ g : Grp N, ∃ s ∈ oS, T.mθ e g s = 0 ∧ (analyticOrderAt (T.mθ e g) s).toNat ≠ 1) ∧
      ∀ γ : Idx N → Grp N, e ∉ (fun x : Idx N → ℂ => x + κ) ⁻¹'
        (patMap (fun k => (γ k, 1)) '' {w : Idx N → ℂ | (∀ k, w k ∈ oS) ∧
          ¬Function.Injective (patD (fun k => (γ k, 1)) w)}) := by
    by_contra hcon
    push Not at hcon
    have hsub : W ⊆ {e : Idx N → ℂ | e ∈ W ∧ ∃ g : Grp N, ∃ s ∈ oS, T.mθ e g s = 0 ∧
        (analyticOrderAt (T.mθ e g) s).toNat ≠ 1}
        ∪ ⋃ γ : Idx N → Grp N, (fun x : Idx N → ℂ => x + κ) ⁻¹'
          (patMap (fun k => (γ k, 1)) '' {w : Idx N → ℂ | (∀ k, w k ∈ oS) ∧
            ¬Function.Injective (patD (fun k => (γ k, 1)) w)}) := by
      intro e he
      by_cases h : ∃ g : Grp N, ∃ s ∈ oS, T.mθ e g s = 0 ∧
          (analyticOrderAt (T.mθ e g) s).toNat ≠ 1
      · exact Or.inl ⟨he, h⟩
      · push Not at h
        obtain ⟨γ, hγ⟩ := hcon e he h
        exact Or.inr (mem_iUnion.mpr ⟨γ, hγ⟩)
    have hnull : volume ({e : Idx N → ℂ | e ∈ W ∧ ∃ g : Grp N, ∃ s ∈ oS, T.mθ e g s = 0 ∧
        (analyticOrderAt (T.mθ e g) s).toNat ≠ 1}
        ∪ ⋃ γ : Idx N → Grp N, (fun x : Idx N → ℂ => x + κ) ⁻¹'
          (patMap (fun k => (γ k, 1)) '' {w : Idx N → ℂ | (∀ k, w k ∈ oS) ∧
            ¬Function.Injective (patD (fun k => (γ k, 1)) w)})) = 0 := by
      rw [measure_union_null_iff]
      refine ⟨M.volume_multiple hW hWc, measure_iUnion_null fun γ => ?_⟩
      rw [measure_preimage_add_right]
      exact volume_image_patMap_crit _
    have hpos := hW.measure_pos (μ := (volume : Measure (Idx N → ℂ))) hne
    exact (lt_of_lt_of_le hpos ((measure_mono hsub).trans hnull.le)).false
  push Not at hsimple
  -- the zeros and their enumeration
  obtain ⟨Z, hZ⟩ : ∃ Z : Grp N → Finset ℂ, ∀ g z, z ∈ Z g ↔ z ∈ oS ∧ T.mθ e g z = 0 :=
    ⟨fun g => ((M.good e he).finite_zeros g).1.toFinset, fun g z => Set.Finite.mem_toFinset _⟩
  obtain ⟨-, hcount⟩ := M.count_eq he hZ
  have hone : ∀ g, ∀ s ∈ Z g, (analyticOrderAt (T.mθ e g) s).toNat = 1 := fun g s hs =>
    hsimple g s ((hZ g s).mp hs).1 ((hZ g s).mp hs).2
  obtain ⟨D, hD⟩ : ∃ D : Finset (Σ _ : Grp N, ℂ), D = (Finset.univ : Finset (Grp N)).sigma Z :=
    ⟨_, rfl⟩
  have hDmem : ∀ d : Σ _ : Grp N, ℂ, d ∈ D ↔ d.2 ∈ Z d.1 := fun d => by
    rw [hD]
    simp
  have hcard : Fintype.card (Idx N) = Fintype.card ↥D := by
    rw [Fintype.card_coe, ← hcount, hD, Finset.card_sigma]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun s hs => hone g s hs
  obtain ⟨σ⟩ : Nonempty (Idx N ≃ ↥D) := ⟨Fintype.equivOfCardEq hcard⟩
  refine ⟨e, he, fun k => (σ k).1.1, fun k => (σ k).1.2, fun k => ?_, fun g s hs h0 => ?_,
    fun k k' h => ?_, hsimple, ?_⟩
  · exact (hZ _ _).mp ((hDmem (σ k).1).mp (σ k).2)
  · refine ⟨σ.symm ⟨⟨g, s⟩, (hDmem ⟨g, s⟩).mpr ((hZ g s).mpr ⟨hs, h0⟩)⟩, ?_, ?_⟩ <;> simp
  · have h1 := (Prod.ext_iff.mp h).1
    have h2 := (Prod.ext_iff.mp h).2
    simp only at h1 h2
    have : (σ k).1 = (σ k').1 := Sigma.ext h1 (heq_of_eq h2)
    exact σ.injective (Subtype.ext this)
  · by_contra hninj
    apply hcrit fun k => (σ k).1.1
    refine ⟨fun k => (σ k).1.2, ⟨fun k => ((hZ _ _).mp ((hDmem (σ k).1).mp (σ k).2)).1, hninj⟩, ?_⟩
    funext j
    have h1 : patMap (fun k => ((σ k).1.1, 1)) (fun k => (σ k).1.2) j
        = ∑ d : ↥D, U d.1.1 d.1.2 j := by
      simp only [patMap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_one, one_mul]
      exact Equiv.sum_comp σ fun d : ↥D => U d.1.1 d.1.2 j
    rw [h1, Finset.sum_coe_sort D (fun d => U d.1 d.2 j), hD, Finset.sum_sigma]
    have h2 := hκ e he Z hZ j
    show _ = e j + κ j
    rw [← h2]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun s hs => ?_
    rw [hone g s hs]
    simp

end FermatTheta

end Azurite.Fermat
