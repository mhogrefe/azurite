/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Reduction.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Statement
public import Azurite.Theory.Schanuel.Schanuel.Counterexample
import Azurite.Theory.Schanuel.Schanuel.Ax.Tangents
import Azurite.Theory.Schanuel.Fields.Kaehler
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option linter.all false -- as in the upstream build


/-! # Reduction to a special configuration

Affine Ax-type step. Assuming `NoCounterexample`, we prove a finite discrepancy
form of Schanuel; it implies Schanuel itself by dimension.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace Ax

open KaehlerDifferential

variable {ι : Type}

local notation "τ" => (2 * Real.pi * Complex.I : ℂ)

private theorem rank {F : Type} [Field F] [CharZero F] [Finite ι] (y z : ι → F)
    (hg : IntermediateField.adjoin ℚ (Set.range y ∪ Set.range z) = ⊤) :
    Module.Finite F (Derivation ℚ F F) ∧
      Algebra.trdeg ℚ F = (Module.finrank F (Derivation ℚ F F) : Cardinal) := by
  let s := Set.range y ∪ Set.range z
  have fs : s.Finite := (Set.finite_range y).union (Set.finite_range z)
  have gen : Fields.dSpan ℚ s = ⊤ :=
    Fields.dSpan_eq_top.mpr (top_unique (hg ▸ IntermediateField.le_acl _))
  have : Module.Finite F Ω[F⁄ℚ] := by
    constructor
    rw [← gen]
    exact Submodule.fg_span (fs.image _)
  let e : Module.Dual F Ω[F⁄ℚ] ≃ₗ[F] Derivation ℚ F F :=
    linearMapEquivDerivation ℚ F
  refine ⟨Module.Finite.equiv e, ?_⟩
  rw [← e.finrank_eq, Subspace.dual_finrank_eq, Module.finrank_eq_rank, Fields.rank_kaehler]

private theorem lift (y z : ι → ℂ) (K : IntermediateField ℚ ℂ)
    (hK : IntermediateField.adjoin ℚ (Set.range y ∪ Set.range z) = K) :
    ∃ y' z' : ι → K, y = K.val ∘ y' ∧ z = K.val ∘ z' ∧
      IntermediateField.adjoin ℚ (Set.range y' ∪ Set.range z') = ⊤ := by
  subst K
  let K := IntermediateField.adjoin ℚ (Set.range y ∪ Set.range z)
  refine ⟨fun i => ⟨_, IntermediateField.subset_adjoin _ _ (.inl ⟨i, rfl⟩)⟩,
    fun i => ⟨_, IntermediateField.subset_adjoin _ _ (.inr ⟨i, rfl⟩)⟩, rfl, rfl, ?_⟩
  apply IntermediateField.map_injective K.val
  erw [IntermediateField.adjoin_map, Set.image_union, ← Set.range_comp, ← Set.range_comp]
  change K = _
  ext a
  exact ⟨fun h => ⟨⟨a, h⟩, trivial, rfl⟩, by rintro ⟨b, -, rfl⟩; exact b.2⟩

private theorem trdeg [Fintype ι] (y z : ι → ℂ)
    (h : LinearMap.range (disc y z) = ⊤) :
    (Fintype.card ι : Cardinal) ≤
      Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range y)) := by
  generalize hK : IntermediateField.adjoin ℚ (Set.range z ∪ Set.range y) = K
  rw [Set.union_comm] at hK
  obtain ⟨y', z', hy', hz', gen⟩ := lift y z K hK
  obtain ⟨fin, rk⟩ := rank y' z' gen
  rw [hy', hz'] at h
  rw [rk, ← Module.finrank_fintype_fun_eq_card (R := K)]
  exact Nat.cast_le.mpr <| LinearMap.finrank_le_finrank_of_surjective
    (LinearMap.range_eq_top.mp ((disc_range_map_iff y' z' K.val.toRingHom).mp h))

private theorem not_primitive [Fintype ι] (good : NoCounterexample)
    (z : Option ι → ℂ) (hli : LinearIndependent ℚ z) (hτ : z none = τ) :
    ¬ Primitive (Complex.exp ∘ z) z := by
  intro bad
  obtain ⟨K, hK⟩ : ∃ K, IntermediateField.adjoin ℚ
      (Set.range (Complex.exp ∘ z) ∪ Set.range z) = K := ⟨_, rfl⟩
  obtain ⟨y', z', hy', hz', gen⟩ := lift (Complex.exp ∘ z) z K hK
  rw [hy', hz'] at bad
  subst z
  have b := (primitive_map_iff y' z' K.val.toRingHom).mp bad
  have inj := b.injective gen
  have fr := (LinearMap.finrank_range_of_inj inj).symm.trans b.finrank
  obtain ⟨fin, rk⟩ := rank y' z' gen
  rw [fr] at rk
  exact good ι K y' z' {
    tau := hτ
    exp := congrFun hy'
    li := LinearIndependent.of_comp K.val.toLinearMap hli
    generated := gen
    trdeg := rk
    ax := fun f => ((primitive_map_iff y' z' f).mpr b).ax
  }

/-- The discrepancy on a derivation, additive in the input logarithm. -/
private def delta (D : Derivation ℚ ℂ ℂ) : ℂ →ₗ[ℚ] ℂ :=
  let s : ℂ →+ ℂ := {
    toFun z := D z - D (Complex.exp z) / Complex.exp z
    map_zero' := by simp
    map_add' z w := by
      rw [map_add, Complex.exp_add, D.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
  }
  { s with map_smul' := map_rat_smul s }

private theorem basis (V : Submodule ℚ ℂ) (h : τ ∈ V) :
    ∃ (ι : Type) (b : Module.Basis (Option ι) ℚ V), (b none : ℂ) = τ := by
  classical
  let x : V := ⟨τ, h⟩
  have hs : LinearIndepOn ℚ id {x} := by
    rw [linearIndepOn_singleton_iff, id_eq]
    have : τ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
        Complex.I_ne_zero
    exact fun e => this (congrArg Subtype.val e)
  let i : hs.extend (Set.subset_univ _) := ⟨x, hs.subset_extend _ (Set.mem_singleton x)⟩
  refine ⟨_, (Module.Basis.extend hs).reindex (Equiv.optionSubtypeNe i).symm, ?_⟩
  rw [Module.Basis.reindex_apply, Equiv.symm_symm, Equiv.optionSubtypeNe_none,
    Module.Basis.extend_apply_self]

private def Good (V : Submodule ℚ ℂ) : Prop :=
  ∀ f : ℂ →ₗ[ℚ] ℂ, ∃ D, ∀ x ∈ V, delta D x = f x

private theorem fill (V : Submodule ℚ ℂ) (hτ : τ ∈ V)
    (ih : ∀ U, U < V → τ ∈ U → Good U)
    (z : Option ι → ℂ) (hli : LinearIndependent ℚ z) (hz : ∀ i, z i ∈ V) (ht : z none = τ)
    (m : Option ι → ℤ) (hm₀ : m none = 0) (hm : m ≠ 0) :
    LinearMap.range (disc (Complex.exp ∘ z) z) ⊔ ℂ ∙ (fun i => (m i : ℂ)) = ⊤ := by
  obtain ⟨p, hp⟩ := Fields.exists_linearMap hli (fun i => (m i : ℚ))
  obtain ⟨t, htV, ht1⟩ : ∃ t ∈ V, p t = 1 := by
    obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
      by_contra! he
      exact hm (funext he)
    exact ⟨_, V.smul_mem (m j : ℚ)⁻¹ (hz j), by simp [hp, hj]⟩
  have good : Good (V ⊓ LinearMap.ker p) :=
    ih _ (lt_of_le_not_ge inf_le_left (fun h => one_ne_zero <|
      ht1.symm.trans (LinearMap.mem_ker.mp ((h htV).2))))
      ⟨hτ, LinearMap.mem_ker.mpr (by rw [← ht, hp, hm₀, Int.cast_zero])⟩
  apply top_unique
  intro w _
  obtain ⟨f, hf⟩ := Fields.exists_linearMap hli w
  obtain ⟨D, hD⟩ := good f
  apply Submodule.mem_sup.mpr
  refine ⟨_, ⟨D, rfl⟩, _, Submodule.mem_span_singleton.mpr ⟨f t - delta D t, rfl⟩, ?_⟩
  funext i
  have h := hD (z i - (m i : ℚ) • t)
    ⟨sub_mem (hz i) (V.smul_mem _ htV), LinearMap.mem_ker.mpr (by simp [hp, ht1])⟩
  rw [map_sub, map_sub, hf, map_smul, map_smul, Rat.smul_def, Rat.smul_def,
    Rat.cast_intCast] at h
  change delta D (z i) + (f t - delta D t) * m i = w i
  linear_combination h

private theorem achieve (good : NoCounterexample)
    (V : Submodule ℚ ℂ) [Module.Finite ℚ V] (hτ : τ ∈ V) :
    Good V := by
  induction hn : Module.finrank ℚ V using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    obtain ⟨ι, b, hb⟩ := basis V hτ
    have : Finite (Option ι) := Module.Finite.finite_basis b
    have := Finite.of_injective some (Option.some_injective ι)
    let := Fintype.ofFinite ι
    let z := V.subtype ∘ b
    change z none = τ at hb
    have hli : LinearIndependent ℚ z :=
      b.linearIndependent.map' V.subtype V.ker_subtype
    have surj : LinearMap.range (disc (Complex.exp ∘ z) z) = ⊤ := by
      by_contra bad
      -- If proper, we would have a primitive tuple.
      refine not_primitive good z hli hb
        ⟨by rw [Function.comp_apply, hb, Complex.exp_two_pi_mul_I], bad,
          fill V hτ ?_ z hli (fun i => (b i).2) hb⟩
      intro U hU hτU
      have := Submodule.finiteDimensional_of_le hU.le
      exact ih _ ((Submodule.finrank_lt_finrank_of_lt hU).trans_eq hn) U hτU rfl
    intro f
    obtain ⟨D, hD⟩ := LinearMap.range_eq_top.mp surj (f ∘ z)
    refine ⟨D, fun x hx => ?_⟩
    have : (delta D).comp V.subtype = f.comp V.subtype :=
      b.ext (congrFun hD)
    exact DFunLike.congr_fun this ⟨x, hx⟩

/-- Discrepancy conclusion on any finite tuple. -/
public theorem disc_complex [Finite ι] (good : NoCounterexample)
    (z : ι → ℂ) (hz : LinearIndependent ℚ z) :
    LinearMap.range (disc (Complex.exp ∘ z) z) = ⊤ := by
  let V := Submodule.span ℚ (insert τ (Set.range z))
  have : Module.Finite ℚ V :=
    Module.Finite.span_of_finite _ ((Set.finite_range z).insert τ)
  apply LinearMap.range_eq_top.mpr
  intro w
  obtain ⟨f, hf⟩ := Fields.exists_linearMap hz w
  obtain ⟨D, hD⟩ := achieve good V (Submodule.subset_span (.inl rfl)) f
  exact ⟨D, funext fun i =>
    (hD _ (Submodule.subset_span (.inr ⟨i, rfl⟩))).trans (hf i)⟩

end Ax

public theorem Conjecture.of_noCounterexample : NoCounterexample → Conjecture := by
  intro good n z hz
  simpa using Ax.trdeg _ _ (Ax.disc_complex good z hz)

end OAI.NumberTheory.Transcendence.Schanuel
