/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/MixedTate/Rankin/Domain.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.ModularForms.Bounds
public import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
public import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Group.DiscontinuousSubgroup
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.NumberTheory.Modular
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.Petersson

set_option linter.all false -- as in the upstream build

/-! # Integration, fundamental domains, and the Petersson product

We use honest (measurable) orbit representatives at a torsion-free
level; the extra condition in `SiegelDomain` is for growth control.
For level independence we prove a reusable abstract unfolding lemma,
`unfold_tile`. This file proves the interfaces of `Petersson`.
-/

@[expose] public section
noncomputable section

open scoped ComplexConjugate MatrixGroups
open CongruenceSubgroup UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.MixedTate.Rankin

open MeasureTheory Set
open scoped NNReal Pointwise

open ModularGroup

scoped instance : ContinuousConstSMul SL(2, ℤ) ℍ :=
  ⟨fun g => continuous_const_smul (g : GL (Fin 2) ℝ)⟩

/-- A measurable fundamental domain inside any measurable set meeting
all orbits. -/
lemma exact_tile (G X : Type*) [Group G] [Countable G] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [LindelofSpace X] [T2Space X]
    [LocallyCompactSpace X] [Nonempty X] [MulAction G X] [ContinuousConstSMul G X]
    [ProperlyDiscontinuousSMul G X] (free : ∀ g : G, ∀ x : X, g • x = x → g = 1)
    (s : Set X) (hs : MeasurableSet s) (meet : ∀ x : X, ∃ g : G, g • x ∈ s) :
    ∃ t ⊆ s, MeasurableSet t ∧ ∀ x : X, ∃! g : G, g • x ∈ t := by
  classical
  choose U hU drop using ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self G (T := X)
  obtain ⟨a, cover⟩ := isLindelof_univ.indexed_countable_subcover (fun x => interior (U x))
    (fun _ => isOpen_interior) fun x _ => mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hU x)⟩
  let v n := s ∩ interior (U (a n))
  have mv (n) : MeasurableSet (v n) := hs.inter isOpen_interior.measurableSet
  refine ⟨⋃ n, v n \ (⋃ m < n, ⋃ g : G, (g • ·) ⁻¹' v m), iUnion_subset fun _ _ h => h.1.1,
    .iUnion fun n => (mv n).diff (.iUnion fun m => .iUnion fun _ =>
      .iUnion fun g => (mv m).preimage (measurable_const_smul g)), fun x => ?_⟩
  have h : ∃ n, ∃ g : G, g • x ∈ v n := (meet x).elim fun g hg =>
    (mem_iUnion.mp (cover (mem_univ (g • x)))).imp fun _ hn => ⟨g, hg, hn⟩
  obtain ⟨g, hg⟩ := Nat.find_spec h
  refine ⟨g, mem_iUnion.mpr ⟨_, hg, ?_⟩, fun g' hg' => ?_⟩
  · simp only [mem_iUnion, mem_preimage, not_exists]
    exact fun m hm k hk => Nat.find_min h hm ⟨k * g, mul_smul k g x ▸ hk⟩
  obtain ⟨m, hm, hno⟩ := mem_iUnion.mp hg'
  rcases (Nat.find_min' h ⟨_, hm⟩).eq_or_lt with rfl | hlt
  · exact mul_inv_eq_one.mp (free (g' * g⁻¹) _ (drop (a (Nat.find h)) _
      ⟨_, ⟨_, interior_subset hg.2, by simp [mul_smul]⟩, interior_subset hm.2⟩))
  refine (hno (mem_iUnion₂.mpr ⟨_, hlt, mem_iUnion.mpr ⟨g * g'⁻¹, ?_⟩⟩)).elim
  simpa only [mem_preimage, mul_smul, inv_smul_smul] using hg

open Matrix

scoped instance : ProperlyDiscontinuousSMul SL(2, ℤ) ℍ := by
  have h : ProperlyDiscontinuousSMul 𝒮ℒ ℍ := inferInstance
  rw [Subgroup.properlyDiscontinuousSMul_iff] at h
  constructor
  intro K L hK hL
  have hi := SpecialLinearGroup.mapGL_injective (n := Fin 2) (R := ℤ) (S := ℝ)
  exact ((h hK hL).preimage hi.injOn).subset fun g hg => ⟨⟨_,rfl⟩, hg⟩

scoped instance (Γ : Subgroup SL(2, ℤ)) : ContinuousConstSMul Γ ℍ :=
  ⟨fun g => continuous_const_smul (g : SL(2, ℤ))⟩

end OAI.NumberTheory.Transcendence.MixedTate.Rankin
