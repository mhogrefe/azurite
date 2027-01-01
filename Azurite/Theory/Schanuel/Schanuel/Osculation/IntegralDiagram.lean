/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Osculation/IntegralDiagram.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Osculation.PathTests
import Mathlib.Algebra.Category.Grp.Injective

set_option linter.all false -- as in the upstream build

attribute [-simp] Finset.univ_eq_empty Fintype.card_eq_zero

/-!
# Integer relations among path tests

Following §M3 of the Schanuel manuscript, describe the tests by a split integer matrix.
Each additional test can require an integer combination of the variables to vanish.
Finitely many such tests enforce all integer relations.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Osculation

open PowerSeries Matrix

variable {K : IntermediateField ℚ ℂ} {I α : Type} [Fintype I]

structure IntegralDiagram (m : ℕ) (H : α → Matrix I I K⟦X⟧) (deg : I → ℕ)
    (e : I → K⟦X⟧) (target : (I → ℂ) → Prop) where
  Var : Type
  Slot : Type
  [ftVar : Fintype Var]
  [ftSlot : Fintype Slot]
  [decVar : DecidableEq Var]
  [decSlot : DecidableEq Slot]
  mark : Var
  M : Matrix (Slot × (Fin (m+1) → Bool)) Var ℤ
  split : ∀ j, ∃ t, ∀ k, M t k = if k = j then 1 else 0
  screen : Slot → PathTest K I α m
  good : ∀ s, (screen s).good H deg
  high : ∃ v : Var → I → K⟦X⟧, v mark = e ∧ ∀ s u, ∑ j, M (s,u) j • v j = (screen s).input u
  low : ∀ w : Var → I → ℂ⟦X⟧, (∀ s, (screen s).accept H deg (fun u => ∑ j, M (s,u) j • w j)) →
    target (constant (w mark))

attribute [instance] IntegralDiagram.ftVar IntegralDiagram.ftSlot IntegralDiagram.decVar IntegralDiagram.decSlot

variable {m : ℕ} {H : α → Matrix I I K⟦X⟧} {deg : I → ℕ} {e : I → K⟦X⟧}
    {target : (I → ℂ) → Prop}

namespace IntegralDiagram

variable (D : IntegralDiagram m H deg e target)

instance : Nonempty D.Var := ⟨D.mark⟩

instance : Nonempty D.Slot :=
  (D.split D.mark).elim fun t _ => ⟨t.1⟩

lemma split_matrix : ∃ L : Matrix _ _ ℤ, L * D.M = (1 : Matrix D.Var D.Var ℤ) := by
  choose t ht using D.split
  refine ⟨of fun i j => if j = t i then 1 else 0, ?_⟩
  ext i k
  simp [Matrix.mul_apply, ht, Matrix.one_apply,eq_comm]

lemma high_lift : ∃ v : D.Var → I → ℂ⟦X⟧, v D.mark = Osculation.lift ∘ e ∧
    ∀ s u, ∑ j, D.M (s,u) j • v j = Osculation.lift ∘ (D.screen s).input u := by
  obtain ⟨v,start,h⟩ := D.high
  refine ⟨fun j => Osculation.lift ∘ v j, by simp only [start], fun s u => ?_⟩
  rw [← h]
  funext i
  simp

end IntegralDiagram

private lemma match_rows {J A B : Type} [Fintype J]
    [AddCommGroup A] [AddCommGroup B] [Module ℚ A] [Module ℚ B]
    (v : J → A) (w : J → B)
    (compat : (Fintype.linearCombination ℤ v).ker ≤ (Fintype.linearCombination ℤ w).ker) :
    ∃ T : A →ₗ[ℚ] B, ∀ j, T (v j) = w j := by
  classical
  have : Module.Injective ℤ B := by
    let : DivisibleBy B ℤ := ⟨fun b n => (n:ℚ)⁻¹ • b, by simp, fun {n} b h => by
      simpa only [Int.cast_smul_eq_zsmul] using
        smul_inv_smul₀ ((Int.cast_ne_zero (α := ℚ)).mpr h) b⟩
    exact (Module.Baer.of_divisible _).injective
  let f := Fintype.linearCombination ℤ v
  obtain ⟨L,hL⟩ := Module.Injective.out
    (f.range.subtype.comp f.quotKerEquivRange.toLinearMap)
    (Subtype.val_injective.comp f.quotKerEquivRange.injective)
    (f.ker.liftQ (Fintype.linearCombination ℤ w) compat)
  refine ⟨⟨L.toAddHom, map_rat_smul L⟩, fun j => ?_⟩
  let z (k : J) : ℤ := if k = j then 1 else 0
  have h : L (Fintype.linearCombination ℤ v z) = Fintype.linearCombination ℤ w z :=
    hL (f.ker.mkQ z)
  change L (v j) = _
  simpa [Fintype.linearCombination_apply,z,ite_smul] using h

private theorem exists_integralDiagram {S : Type} [Fintype S]
    (screen : S → PathTest K I α m)
    (good : ∀ s, (screen s).good H deg)
    (s₀ : S) (init : (screen s₀).v = e)
    (force : ∀ T : Operator K I, (∀ s, (screen s).pass H deg T) →
      target (constant (T e))) :
    Nonempty (IntegralDiagram m H deg e target) := by
  classical
  let J := S × (Fin (m+1) → Bool)
  let v (j : J) := (screen j.1).input j.2
  have base : v (s₀, fun _ => false) = e := (PathTest.input_false _).trans init
  obtain ⟨R,rel⟩ := IsNoetherian.noetherian (Fintype.linearCombination ℤ v).ker
  refine ⟨{
    Var := J
    Slot := S ⊕ R
    mark := (s₀,fun _ => false)
    M := of fun t k => t.1.elim (fun s => if k = (s,t.2) then 1 else 0)
      (fun r : R => if t.2 = (fun _ => true) then r.val k else 0)
    split := fun (s,u) => ⟨(.inl s,u), fun _ => rfl⟩
    screen := Sum.elim screen (fun _ => ⟨0,0,none⟩)
    good := Sum.rec good (fun _ _ => by simp)
    high := ⟨v,base,?_⟩
    low := ?_ }⟩
  · rintro (s|r) u
    · simp [ite_smul,v,J]
    have h : ∑ j, r.val j • v j = 0 := (rel ▸ Submodule.subset_span r.property :
      r.val ∈ (Fintype.linearCombination ℤ v).ker)
    by_cases hu : u = (fun _ => true) <;> simp [hu, PathTest.input, cubeInput, -zsmul_eq_mul, h]
  · intro w accept
    obtain ⟨T,hT⟩ := match_rows v w <| rel ▸ Submodule.span_le.2 fun r hr => by
      simpa [cubeRow, Fintype.linearCombination_apply, PathTest.accept] using accept (.inr ⟨r,hr⟩)
    rw [← hT,base]
    refine force T fun s => ?_
    rw [PathTest.pass, (funext fun u => hT (s, u) : T ∘ (screen s).input = _)]
    simpa [ite_smul,J] using accept (.inl s)

theorem FiniteTests.exists_diagram (h : FiniteTests m H deg e target) :
    Nonempty (IntegralDiagram m H deg e target) := by
  obtain ⟨F,good,force⟩ := h
  classical
  let screen : Option F → PathTest K I α m
    | some s => s.val
    | none => ⟨e,0,none⟩
  refine exists_integralDiagram screen ?_ none rfl (fun T pass => force T (fun s hs => pass (some ⟨s,hs⟩)))
  rintro (_|⟨s⟩)
  · simp [PathTest.good,screen]
  · exact good s.val s.property

end OAI.NumberTheory.Transcendence.Schanuel.Osculation
