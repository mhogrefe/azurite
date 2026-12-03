/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.Abel
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

@[expose] public section

/-!
# Parameters with simple zeros

`docs/schneider_beta_plan.md`, plan Y′ (Y′3).

* `patMap p w = Σ_k n_k • U g_k (w k)` for a pattern `p k = (g_k, n_k)`: the sum of the integrals
  of the first kind over a configuration of points with multiplicities.
* `volume_image_patMap`: if some multiplicity `n_{k₀}` vanishes, the image of `patMap p` is a
  null set (Sard: the derivative kills the `k₀`-th coordinate).
* `exists_pattern`: a configuration of `g` zeros (with multiplicity) containing a multiple zero
  is `patMap p w` for a pattern with a vanishing multiplicity.
* **`Margin.exists_simple`**: a nonempty convex open set of good parameters with a common margin
  contains a parameter all of whose zeros are simple (Abel's theorem puts the parameters with a
  multiple zero into countably many null sets).
-/

namespace Azurite.Fermat

open Complex Set Filter Metric MeasureTheory
open scoped Real Topology ContDiff

variable {N : ℕ} [NeZero N]

/-- The sum of the integrals of the first kind over a configuration with multiplicities. -/
noncomputable def patMap (p : Idx N → Grp N × ℕ) (w : Idx N → ℂ) : Idx N → ℂ :=
  ∑ k, ((p k).2 : ℂ) • U (p k).1 (w k)

/-- The derivative of `patMap`. -/
noncomputable def patD (p : Idx N → Grp N × ℕ) (w : Idx N → ℂ) :
    (Idx N → ℂ) →L[ℂ] (Idx N → ℂ) :=
  ∑ k, ((p k).2 : ℂ) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Idx N => ℂ) k).smulRight
    (dU (p k).1 (w k))

theorem hasFDerivAt_patMap (p : Idx N → Grp N × ℕ) {w : Idx N → ℂ} (hw : ∀ k, w k ∈ oS) :
    HasFDerivAt (patMap p) (patD p w) w := by
  have hterm : ∀ k : Idx N, HasFDerivAt
      (fun w : Idx N → ℂ => ((p k).2 : ℂ) • U (p k).1 (w k))
      (((p k).2 : ℂ) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Idx N => ℂ) k).smulRight
        (dU (p k).1 (w k))) w := by
    intro k
    have h1 : HasFDerivAt (U (p k).1) ((1 : ℂ →L[ℂ] ℂ).smulRight (dU (p k).1 (w k))) (w k) :=
      (hasDerivAt_U (p k).1 (mem_Sdom_of_mem_oS (hw k))).hasFDerivAt
    have h2 : HasFDerivAt (fun w : Idx N → ℂ => w k)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Idx N => ℂ) k) w :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Idx N => ℂ) k).hasFDerivAt
    have h3 := (h1.comp w h2).const_smul ((p k).2 : ℂ)
    have hL : ((p k).2 : ℂ) • (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Idx N => ℂ) k).smulRight (dU (p k).1 (w k))
        = ((p k).2 : ℂ) • ((1 : ℂ →L[ℂ] ℂ).smulRight (dU (p k).1 (w k))).comp
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Idx N => ℂ) k) := by
      ext v j
      simp
    rw [hL]
    exact h3
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun k _ => hterm k
  have hfun : patMap p = ∑ k : Idx N, fun w : Idx N → ℂ => ((p k).2 : ℂ) • U (p k).1 (w k) := by
    funext w
    simp [patMap, Finset.sum_apply]
  rw [hfun]
  exact hsum

theorem patD_single (p : Idx N → Grp N × ℕ) (w : Idx N → ℂ) {k₀ : Idx N} (h0 : (p k₀).2 = 0) :
    patD p w (Pi.single k₀ 1) = 0 := by
  classical
  unfold patD
  rw [sum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k = k₀
  · subst hk
    simp [h0]
  · simp [hk]

/-- **Sard for configurations with a missing point.** -/
theorem volume_image_patMap (p : Idx N → Grp N × ℕ) {k₀ : Idx N} (h0 : (p k₀).2 = 0) :
    volume (patMap p '' {w : Idx N → ℂ | ∀ k, w k ∈ oS}) = 0 := by
  classical
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (μ := volume)
    (f' := fun w => (patD p w).restrictScalars ℝ)
    (fun w hw => ((hasFDerivAt_patMap p hw).restrictScalars ℝ).hasFDerivWithinAt)
    (fun w _ => ?_)
  have hker : (Pi.single k₀ 1 : Idx N → ℂ)
      ∈ LinearMap.ker (((patD p w).restrictScalars ℝ : (Idx N → ℂ) →L[ℝ] (Idx N → ℂ))
        : (Idx N → ℂ) →ₗ[ℝ] (Idx N → ℂ)) := by
    rw [LinearMap.mem_ker]
    exact patD_single p w h0
  have hne : (Pi.single k₀ 1 : Idx N → ℂ) ≠ 0 := by
    intro h
    have := congrFun h k₀
    simp at this
  rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot]
  intro hbot
  rw [hbot, Submodule.mem_bot] at hker
  exact hne hker

theorem pi_div_four_mem_oS : (((π / 4 : ℝ) : ℂ)) ∈ oS := by
  have := Real.pi_pos
  constructor <;> simp <;> linarith

/-- A configuration of zeros with a multiple zero is a pattern with a missing point. -/
theorem exists_pattern {Z : Grp N → Finset ℂ} {n : Grp N → ℂ → ℕ}
    (hZo : ∀ g, ∀ s ∈ Z g, s ∈ oS) (hn : ∀ g, ∀ s ∈ Z g, 1 ≤ n g s)
    (hcount : ∑ g : Grp N, ∑ s ∈ Z g, n g s = Fintype.card (Idx N))
    (hmult : ∃ g, ∃ s ∈ Z g, 2 ≤ n g s) :
    ∃ (p : Idx N → Grp N × ℕ) (w : Idx N → ℂ) (k₀ : Idx N), (p k₀).2 = 0 ∧ (∀ k, w k ∈ oS) ∧
      ∀ j, patMap p w j = ∑ g : Grp N, ∑ s ∈ Z g, (n g s : ℂ) * U g s j := by
  classical
  obtain ⟨D, hD⟩ : ∃ D : Finset (Σ _ : Grp N, ℂ), D = (Finset.univ : Finset (Grp N)).sigma Z :=
    ⟨_, rfl⟩
  have hDmem : ∀ d : Σ _ : Grp N, ℂ, d ∈ D ↔ d.2 ∈ Z d.1 := fun d => by
    rw [hD]
    simp
  have hsumD : ∑ d ∈ D, n d.1 d.2 = Fintype.card (Idx N) := by
    rw [hD, Finset.sum_sigma]
    exact hcount
  have hcard : D.card < Fintype.card (Idx N) := by
    obtain ⟨g, s, hs, h2⟩ := hmult
    rw [← hsumD, Finset.card_eq_sum_ones]
    refine Finset.sum_lt_sum (fun d hd => hn d.1 d.2 ((hDmem d).mp hd))
      ⟨⟨g, s⟩, (hDmem ⟨g, s⟩).mpr hs, h2⟩
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (α := ↥D) (β := Idx N)
    (by rw [Fintype.card_coe]; exact hcard.le)
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Idx N, ¬∃ d : ↥D, ι d = k₀ := by
    by_contra h
    push Not at h
    have := Fintype.card_le_of_surjective ι h
    rw [Fintype.card_coe] at this
    omega
  refine ⟨Function.extend ι (fun d => (d.1.1, n d.1.1 d.1.2)) (fun _ => (0, 0)),
    Function.extend ι (fun d => d.1.2) (fun _ => ((π / 4 : ℝ) : ℂ)), k₀, ?_, fun k => ?_,
    fun j => ?_⟩
  · rw [Function.extend_apply' _ _ _ hk₀]
  · by_cases hk : ∃ d : ↥D, ι d = k
    · obtain ⟨d, rfl⟩ := hk
      rw [ι.injective.extend_apply]
      exact hZo _ _ ((hDmem d.1).mp d.2)
    · rw [Function.extend_apply' _ _ _ hk]
      exact pi_div_four_mem_oS
  · have h1 : patMap (Function.extend ι (fun d => (d.1.1, n d.1.1 d.1.2)) (fun _ => (0, 0)))
        (Function.extend ι (fun d => d.1.2) (fun _ => ((π / 4 : ℝ) : ℂ))) j
        = ∑ d : ↥D, (n d.1.1 d.1.2 : ℂ) * U d.1.1 d.1.2 j := by
      simp only [patMap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine (Fintype.sum_of_injective ι ι.injective _ _ (fun k hk => ?_) fun d => ?_).symm
      · have hk' : ¬∃ d : ↥D, ι d = k := fun ⟨d, hd⟩ => hk ⟨d, hd⟩
        rw [Function.extend_apply' _ _ _ hk']
        simp
      · rw [ι.injective.extend_apply, ι.injective.extend_apply]
    rw [h1, Finset.sum_coe_sort D (fun d => (n d.1 d.2 : ℂ) * U d.1 d.2 j), hD,
      Finset.sum_sigma]

namespace FermatTheta

variable {T : FermatTheta N} {W : Set (Idx N → ℂ)} {ε₀ Y₀ c : ℝ}

/-- The constant of Abel's theorem on a set of parameters with a margin. -/
theorem Margin.exists_kappa (M : Margin T W ε₀ Y₀ c) (hW : IsOpen W) (hWc : Convex ℝ W)
    (hne : W.Nonempty) :
    ∃ κ : Idx N → ℂ, ∀ e ∈ W, ∀ Z : Grp N → Finset ℂ,
      (∀ g z, z ∈ Z g ↔ z ∈ oS ∧ T.mθ e g z = 0) → ∀ j,
      (∑ g : Grp N, ∑ s ∈ Z g, ((analyticOrderAt (T.mθ e g) s).toNat : ℂ) * U g s j)
        = e j + κ j := by
  obtain ⟨e₁, he₁⟩ := hne
  obtain ⟨Z₁, hZ₁⟩ : ∃ Z : Grp N → Finset ℂ, ∀ g z, z ∈ Z g ↔ z ∈ oS ∧ T.mθ e₁ g z = 0 :=
    ⟨fun g => ((M.good e₁ he₁).finite_zeros g).1.toFinset, fun g z => Set.Finite.mem_toFinset _⟩
  refine ⟨fun j => (∑ g : Grp N, ∑ s ∈ Z₁ g,
    ((analyticOrderAt (T.mθ e₁ g) s).toNat : ℂ) * U g s j) - e₁ j, fun e he Z hZ j => ?_⟩
  have := M.abel hW hWc he₁ he Z₁ Z hZ₁ hZ j
  linear_combination this

/-- The orders of the zeros of a good parameter are positive and add up to the genus. -/
theorem Margin.count_eq (M : Margin T W ε₀ Y₀ c) {e : Idx N → ℂ} (he : e ∈ W)
    {Z : Grp N → Finset ℂ} (hZ : ∀ g z, z ∈ Z g ↔ z ∈ oS ∧ T.mθ e g z = 0) :
    (∀ g, ∀ s ∈ Z g, 1 ≤ (analyticOrderAt (T.mθ e g) s).toNat) ∧
      ∑ g : Grp N, ∑ s ∈ Z g, (analyticOrderAt (T.mθ e g) s).toNat = Fintype.card (Idx N) := by
  constructor
  · intro g s hs
    have hso := ((hZ g s).mp hs).1
    have hs0 := ((hZ g s).mp hs).2
    have han : AnalyticAt ℂ (T.mθ e g) s :=
      (T.differentiableOn_mθ e g).analyticOnNhd isOpen_oS s hso
    have htop := ((M.good e he).finite_zeros g).2 s hso
    have hne0 : analyticOrderAt (T.mθ e g) s ≠ 0 := han.analyticOrderAt_ne_zero.mpr hs0
    have h3 : (analyticOrderAt (T.mθ e g) s).toNat ≠ 0 := fun h =>
      (ENat.toNat_eq_zero.mp h).elim hne0 htop
    omega
  · rw [← (M.good e he).count]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr ?_ fun s _ => rfl
    ext z
    rw [hZ g z, Set.Finite.mem_toFinset]
    rfl

/-- **The parameters with a multiple zero form a null set.** -/
theorem Margin.volume_multiple (M : Margin T W ε₀ Y₀ c) (hW : IsOpen W) (hWc : Convex ℝ W) :
    volume {e : Idx N → ℂ | e ∈ W ∧ ∃ g : Grp N, ∃ s ∈ oS, T.mθ e g s = 0 ∧
      (analyticOrderAt (T.mθ e g) s).toNat ≠ 1} = 0 := by
  classical
  rcases W.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨κ, hκ⟩ := M.exists_kappa hW hWc hne
  have hsub : {e : Idx N → ℂ | e ∈ W ∧ ∃ g : Grp N, ∃ s ∈ oS, T.mθ e g s = 0 ∧
      (analyticOrderAt (T.mθ e g) s).toNat ≠ 1}
      ⊆ ⋃ (p : Idx N → Grp N × ℕ) (_ : ∃ k₀, (p k₀).2 = 0),
      (fun x : Idx N → ℂ => x + κ) ⁻¹' (patMap p '' {w : Idx N → ℂ | ∀ k, w k ∈ oS}) := by
    rintro e ⟨he, g, s, hs, h0, h1⟩
    obtain ⟨Z, hZ⟩ : ∃ Z : Grp N → Finset ℂ, ∀ g z, z ∈ Z g ↔ z ∈ oS ∧ T.mθ e g z = 0 :=
      ⟨fun g => ((M.good e he).finite_zeros g).1.toFinset, fun g z => Set.Finite.mem_toFinset _⟩
    obtain ⟨hord, hcount⟩ := M.count_eq he hZ
    obtain ⟨p, w, k₀, hp, hw, hsum⟩ := exists_pattern (Z := Z)
      (n := fun g s => (analyticOrderAt (T.mθ e g) s).toNat)
      (fun g s hs => ((hZ g s).mp hs).1) hord hcount
      ⟨g, s, (hZ g s).mpr ⟨hs, h0⟩, by
        have := hord g s ((hZ g s).mpr ⟨hs, h0⟩)
        omega⟩
    refine mem_iUnion₂.mpr ⟨p, ⟨k₀, hp⟩, w, hw, ?_⟩
    funext j
    rw [hsum j, hκ e he Z hZ j]
    rfl
  refine measure_mono_null hsub (measure_iUnion_null fun p => measure_iUnion_null fun hp => ?_)
  obtain ⟨k₀, hk₀⟩ := hp
  rw [measure_preimage_add_right]
  exact volume_image_patMap p hk₀

/-- **There are parameters all of whose zeros are simple.** -/
theorem Margin.exists_simple (M : Margin T W ε₀ Y₀ c) (hW : IsOpen W) (hWc : Convex ℝ W)
    (hne : W.Nonempty) :
    ∃ e ∈ W, ∀ g : Grp N, ∀ s ∈ oS, T.mθ e g s = 0 →
      (analyticOrderAt (T.mθ e g) s).toNat = 1 := by
  by_contra hcon
  push Not at hcon
  have hsub : W ⊆ {e : Idx N → ℂ | e ∈ W ∧ ∃ g : Grp N, ∃ s ∈ oS, T.mθ e g s = 0 ∧
      (analyticOrderAt (T.mθ e g) s).toNat ≠ 1} := fun e he => ⟨he, hcon e he⟩
  have hpos := hW.measure_pos (μ := (volume : Measure (Idx N → ℂ))) hne
  exact (lt_of_lt_of_le hpos ((measure_mono hsub).trans (M.volume_multiple hW hWc).le)).false

end FermatTheta

end Azurite.Fermat
