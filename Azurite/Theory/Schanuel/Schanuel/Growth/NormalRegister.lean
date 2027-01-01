/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Growth/NormalRegister.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Growth.NormalPairs
public import Azurite.Theory.Schanuel.Schanuel.Growth.PushPull
public import Azurite.Theory.Schanuel.Schanuel.Register.Operations
public import Azurite.Theory.Schanuel.Schanuel.Register.Grading
public import Azurite.Theory.Schanuel.Schanuel.Growth.SquareLimits

set_option linter.all false -- as in the upstream build

section

/-! Normality commutes with the PP-operation vocabulary. -/

public section

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState

open scoped Alphabet

variable {ι : Type*} {B : ScaledFamily ι} {X Y : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
variable {x x' : LimitState B X} {y y' : LimitState B Y} {e : ∀ i, X i ≃ Y i}

theorem Normal.relabel (hx : Normal x x') (he : B.QuasiAdditiveEquiv e) :
    Normal (LimitState.relabel e x) (LimitState.relabel e x') := by
  refine hx.preserve _ (fun a b => (D_relabel he a b).le) (fun a b s _ => ?_)
  rw [fee, fee, D_relabel he, ← relabel_shift he, D_relabel he]

theorem normal_relabel (he : B.QuasiAdditiveEquiv e) :
    Normal (relabel e x) (relabel e x') ↔ Normal x x' :=
  ⟨fun h => by simpa [relabel_symm_cancel he] using h.relabel he.symm,
    fun h => h.relabel he⟩

theorem Here.relabel (hx : Here x x') (he : B.QuasiAdditiveEquiv e) :
    Here (LimitState.relabel e x) (LimitState.relabel e x') :=
  ⟨hx.band.relabel he, hx.normal.relabel he⟩

theorem here_relabel (he : B.QuasiAdditiveEquiv e) :
    Here (relabel e x) (relabel e x') ↔ Here x x' :=
  ⟨fun h => by simpa [relabel_symm_cancel he] using h.relabel he.symm,
    fun h => h.relabel he⟩

theorem here_pack : Here (pack x y) (pack x' y') ↔ Here x x' ∧ Here y y' :=
  ⟨fun h =>
    let ⟨hx, hy⟩ := band_pack.mp h.band
    let ⟨nx, ny⟩ := normal_pack.mp h.normal
    ⟨⟨hx, nx⟩, ⟨hy, ny⟩⟩,
   fun h => ⟨h.1.band.pack h.2.band, h.1.normal.pack h.2.normal⟩⟩

variable {f : ∀ i, X i → Y i}

theorem Normal.graphKernel (hx : Normal x x') (hy : Normal y y') (hf : B.QuasiAdditive f) :
    Normal (LimitState.graphKernel f x y) (LimitState.graphKernel f x' y') := by
  rw [graphKernel_def, graphKernel_def]
  exact ((hx.pack hy).relabel hf.mix).gradeKernel .refl

theorem Normal.back (hy : Normal y y') (hf : B.QuasiAdditive f) (s : ℝ) :
    Normal (LimitState.back f s y) (LimitState.back f s y') := by
  rw [back_def, back_def]
  exact (Normal.refl _).graphKernel hy hf

end OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState
end

end

/-! Normality and square limit lemmas on digital registers. -/

public section
namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth LimitState Register
open scoped Alphabet

variable {ι : Type} {B : ScaledFamily ι} [StateSpace.Facts]
variable {α β : Type} [Finite α] [Finite β]
variable {n m : ι → ℕ}
variable {x x' : Register B n α} {y y' : Register B n β}

variable {a : ℕ → Register B n α} {b : ℕ → Register B n β}

namespace Register

theorem normal_pair : Normal (pair x y) (pair x' y') ↔ Normal x x' ∧ Normal y y' := by
  rw [pair, pair, normal_relabel (.addEquiv _), normal_pack]

theorem normal_reindex (e : α ≃ β) : Normal (reindex e x) (reindex e x') ↔ Normal x x' :=
  normal_relabel (.addEquiv _)

theorem here_pair : Here (pair x y) (pair x' y') ↔ Here x x' ∧ Here y y' := by
  rw [pair, pair, here_relabel (.addEquiv _), here_pack]

theorem sqLim_pair :
    SqLim (fun j => pair (a j) (b j)) (pair x y) ↔ SqLim a x ∧ SqLim b y := by
  unfold pair
  rw [sqLim_relabel (.addEquiv _), sqLim_pack]

end Register

namespace Growth.LimitState

theorem Normal.pair (h : Normal x x') (h' : Normal y y') :
    Normal (Register.pair x y) (Register.pair x' y') := normal_pair.mpr ⟨h,h'⟩

theorem Here.pair (h : Here x x') (h' : Here y y') :
    Here (Register.pair x y) (Register.pair x' y') := here_pair.mpr ⟨h,h'⟩

theorem Normal.highBits (h : Normal x x') (e : m ≤ n) :
    Normal (Register.highBits m x) (Register.highBits m x') := by
  rw [highBits_grade e, highBits_grade e]
  exact h.gradeKernel (tile_bitsChart _)

theorem SqLim.pair (h : SqLim a x) (h' : SqLim b y) :
    SqLim (fun j => Register.pair (a j) (b j)) (Register.pair x y) := sqLim_pair.mpr ⟨h,h'⟩

end Growth.LimitState

end OAI.NumberTheory.Transcendence.Schanuel
