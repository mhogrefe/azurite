/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Curves/Paths/BasisSpec.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Curves.Paths.PathBasis
public import Azurite.Theory.Schanuel.Curves.ComparisonSpec
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.all false -- as in the upstream build

/-!
# Path basis existence specification for smooth affine curves

Also coordinates on additive characters.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

section
variable {C : Type*} [TopologicalSpace C]

/-- An additive character as a multiplicative homomorphism. -/
def LoopChar.hom {x : C} (f : LoopChar x) :
    FundamentalGroup C x →* Multiplicative ℂ where
  toFun p := Multiplicative.ofAdd (f p.toPath)
  map_one' := congrArg Multiplicative.ofAdd f.refl
  map_mul' p q :=
    congrArg Multiplicative.ofAdd ((f.trans q.toPath p.toPath).trans (add_comm ..))

namespace PathBasis
variable {α : Type*} (b : PathBasis C α)

theorem char_ext {x : C} {f g : LoopChar x}
    (h : ∀ i, f (b.gen x i) = g (b.gen x i)) : f = g := by
  have he : f.hom = g.hom := b.hom_ext (fun i => congrArg Multiplicative.ofAdd (h i))
  exact LoopChar.ext fun p =>
    congrArg Multiplicative.toAdd (DFunLike.congr_fun he (FundamentalGroup.fromPath p))

/-- Additive characters are determined freely on the basis loops. -/
def equivLoopChar (x : C) : LoopChar x ≃ₗ[ℂ] (α → ℂ) where
  toFun f i := f (b.gen x i)
  invFun u :=
    LoopChar.mk
      (fun p => (FreeGroup.lift (fun i => Multiplicative.ofAdd (u i))
        (b.equiv p)).toAdd)
      (by simp [add_comm])
  left_inv f := b.char_ext (by simp)
  right_inv u := by ext; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem equivLoopChar_apply (x : C) (f : LoopChar x) (i : α) :
    b.equivLoopChar x f i = f (b.gen x i) := rfl

end PathBasis
end

/-- The conjugacy class of a small positive circle. -/
def PositiveAround {s : Set ℂ} (a : ℂ) {x : s} (γ : πpath x x) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (u : ℂ) (y : s) (p : πpath x y) (q : Path y y),
    u ≠ 0 ∧ ‖u‖ < ε ∧
    (∀ t, (q t : ℂ) = a + u * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ))) ∧
    γ = (p.trans (.mk q)).trans p.symm

/-- Path basis for punctured lines with standard local monodromy. -/
class FreeLine : Prop where
  positive {α : Type} [Finite α] (s : Set ℂ) (p : α ↪ ℂ)
    (hs : s = (Set.range p)ᶜ) :
    ∃ b : PathBasis s α, ∀ (x : s) (i : α), PositiveAround (p i) (b.gen x i)

theorem FreeLine.basis_U [FreeLine] (S : Finset ℂ) :
    Nonempty (PathBasis (U S) S) := by
  obtain ⟨b,_⟩ := FreeLine.positive (U S) (Function.Embedding.subtype fun x => x ∈ S)
    (by simp [U])
  exact ⟨b⟩

end OAI.NumberTheory.Transcendence.Curves
