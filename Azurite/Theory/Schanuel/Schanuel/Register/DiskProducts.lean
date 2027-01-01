/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Register/DiskProducts.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Growth.ProductMaps
public import Azurite.Theory.Schanuel.Schanuel.Growth.DiscOperations
public import Azurite.Theory.Schanuel.Schanuel.Register.Operations
public import Azurite.Theory.Schanuel.Schanuel.Register.Products

set_option linter.all false -- as in the upstream build

/-!
Disc and Register products. Includes Growth object product induction for family properties.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace Growth

open LimitState
open scoped Alphabet

variable [StateSpace.Facts]

section

variable {ι : Type*} {B : ScaledFamily ι}

theorem prod_family {Z : Type*}
    (P : ∀ {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)], (Z → LimitState B X) → Prop)
    (cold : ∀ {X} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)],
      P (fun _ => anchor B X 0))
    (pair : ∀ {X Y : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
      [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
      {x : Z → LimitState B X} {y : Z → LimitState B Y},
      P x → P y → P (fun z => pack (x z) (y z)))
    (run : ∀ {X Y : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
      [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
      {x : Z → LimitState B X} (e : ∀ i, X i ≃+ Y i),
      P x → P (fun z => relabel (fun i => (e i).toEquiv) (x z)))
    {J : Type} [fj : Finite J] {X : J → ι → Type} [∀ j i, AddCommGroup (X j i)]
    [∀ j i, Alphabet (X j i)]
    {x : ∀ j, Z → LimitState B (X j)} (h : ∀ j, P (x j)) :
    P (fun z => packPi (fun j => x j z)) := by
  induction J, fj using Circuit.nary_induction_fin with
  | empty =>
    convert cold (X := fun i => ∀ j, X j i) using 1
    funext z
    rw [← packPi_anchor, packPi_inj]
    exact fun j => isEmptyElim j
  | peel J j ih =>
    rw [funext (fun z => packPi_splitAt (fun k => x k z) j)]
    exact run (fun i => (Circuit.peelAdd j (fun k => X k i)).symm)
      (pair (h j) (ih (X := fun k => X k) (x := fun k => x k) fun k => h k))

variable {J : Type} [Finite J] {X : J → ι → Type} [∀ j i, AddCommGroup (X j i)]
  [∀ j i, Alphabet (X j i)]
variable {K : Type*} [TopologicalSpace K]

theorem Disc.packPi {x : ∀ j, (ι → ClosedUnitDisc) → LimitState B (X j)} (h : ∀ j, Disc (x j)) :
    Disc (fun z => LimitState.packPi (fun j => x j z)) :=
  prod_family Disc ((Disc.const (band_anchor B _ le_rfl zero_le_one)))
    Disc.pack (fun _ hx => hx.relabel (.addEquiv _)) h

end

variable {ι : Type} {B : ScaledFamily ι} {n : ι → ℕ}
variable {K : Type*} [TopologicalSpace K]

section
variable {α α' : Type} [Finite α] [Finite α'] (e : α ≃ α')

theorem Disc.reindex {x : (ι → ClosedUnitDisc) → Register B n α}
    (h : Disc x) :
    Disc (fun z => Register.reindex e (x z)) :=
  h.relabel (.addEquiv _)

end

section
variable {α₁ α₂ : Type} [Finite α₁] [Finite α₂]

theorem Disc.pair {x₁ : (ι → ClosedUnitDisc) → Register B n α₁} {x₂ : (ι → ClosedUnitDisc) → Register B n α₂}
    (h₁ : Disc x₁) (h₂ : Disc x₂) :
    Disc (fun z => Register.pair (x₁ z) (x₂ z)) :=
  (h₁.pack h₂).relabel (.addEquiv _)

end

section
variable {J : Type} [Finite J] {α : J → Type} [∀ j, Finite (α j)]

theorem Disc.deck {x : ∀ j, (ι → ClosedUnitDisc) → Register B n (α j)}
    (h : ∀ j, Disc (x j)) :
    Disc (fun z => Register.deck (fun j => (x j) z)) :=
  (Disc.packPi h).relabel (.addEquiv _)

end

end Growth
end OAI.NumberTheory.Transcendence.Schanuel
