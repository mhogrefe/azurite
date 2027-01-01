/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Growth/Adjunction.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Growth.PushPull

set_option linter.all false -- as in the upstream build

/-!
# Adjunction and projection formulas for limit states
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter Circuit
open scoped Alphabet unitInterval

namespace LimitState

variable {ι : Type*} {B : ScaledFamily ι} {X Y Z W : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (Z i)]
variable [∀ i, AddCommGroup (W i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)] [∀ i, Alphabet (Z i)]
variable [∀ i, Alphabet (W i)]

variable {a a' : LimitState B X} {b b' : LimitState B Y}
variable {l u : ℝ} {f : ∀ i, X i → Y i}

theorem graphQuotient_via_forward (hf : B.QuasiAdditive f) (a : LimitState B X) (hb : b ≤ anchor B Y u) :
    graphQuotient f a b = forward f u a ⊓ b := by
  rw [forward_def, ← graphQuotient_restrict hf, inf_eq_right.mpr hb]

theorem graphKernel_via_back (hf : B.QuasiAdditive f) (ha : anchor B X l ≤ a) (b : LimitState B Y) :
    graphKernel f a b = back f l b ⊔ a := by
  rw [back_def, ← graphKernel_restrict hf, sup_eq_right.mpr ha]

theorem defect_via_forward (hf : B.QuasiAdditive f) (a : LimitState B X) (hb : b ≤ anchor B Y u) :
    defect f a b = D b (forward f u a) := by
  rw [defect_via_graphQuotient hf, graphQuotient_via_forward hf a hb, D_inf_right_of_le le_rfl]

theorem defect_via_back (hf : B.QuasiAdditive f) (ha : anchor B X l ≤ a) (b : LimitState B Y) :
    defect f a b = D (back f l b) a := by
  rw [defect_via_graphKernel hf, graphKernel_via_back hf ha, D_sup_left_of_le le_rfl]

theorem forward_comp (hf : B.QuasiAdditive f) {g : ∀ i, Y i → Z i} (hg : B.QuasiAdditive g)
    (u : ℝ) (a : LimitState B X) :
    forward (fun i p => g i (f i p)) u a = forward g u (forward f u a) := by
  apply eq_of_forall_le_iff
  intro c
  rw [le_forward (hg.comp hf), le_forward hg, map_from_forward hf]
  exact ⟨fun h => ⟨⟨h.1, map_of_bounds hg le_rfl h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

theorem forward_near (hf : B.QuasiAdditive f) {g : ∀ i, X i → Y i} (h : B.Near f g)
    (u : ℝ) (a : LimitState B X) : forward f u a = forward g u a := by
  rw [forward_def, forward_def, graphQuotient_near hf h]

theorem forward_inf (hf : B.QuasiAdditive f) (u : ℝ) (a a' : LimitState B X) :
    forward f u (a ⊓ a') = forward f u a ⊓ forward f u a' := by
  rw [forward_def, forward_def, forward_def, ← graphQuotient_inf hf, inf_idem]

theorem back_near (hf : B.QuasiAdditive f) {g : ∀ i, X i → Y i} (h : B.Near f g)
    (l : ℝ) (b : LimitState B Y) : back f l b = back g l b := by
  rw [back_def, back_def, graphKernel_near hf h]

theorem back_sup (hf : B.QuasiAdditive f) (l : ℝ) (b b' : LimitState B Y) :
    back f l (b ⊔ b') = back f l b ⊔ back f l b' := by
  rw [back_def, back_def, back_def, ← graphKernel_sup hf, sup_idem]

theorem forward_pack (hf : B.QuasiAdditive f) {g : ∀ i, Z i → W i} (hg : B.QuasiAdditive g)
    (u : ℝ) (a : LimitState B X) (c : LimitState B Z) :
    forward (fun i => Prod.map (f i) (g i)) u (pack a c) =
      pack (forward f u a) (forward g u c) := by
  rw [forward_def, forward_def, forward_def, ← pack_anchor, graphQuotient_pack hf hg]

theorem back_pack (hf : B.QuasiAdditive f) {g : ∀ i, Z i → W i} (hg : B.QuasiAdditive g)
    (l : ℝ) (b : LimitState B Y) (c : LimitState B W) :
    back (fun i => Prod.map (f i) (g i)) l (pack b c) =
      pack (back f l b) (back g l c) := by
  rw [back_def, back_def, back_def, ← pack_anchor, graphKernel_pack hf hg]

/-! Projection formulae. -/

section Grade

variable {e : ∀ i, X i ≃ Y i × Z i}

theorem forward_proj (he : Tile e) (u : ℝ) (a : LimitState B X) :
    forward (fun i p => (e i p).1) u a = gradeQuotient e a ⊓ anchor B Y u := by
  apply eq_of_forall_le_iff
  intro b
  rw [le_forward (he.quasi_proj B), le_inf_iff, le_gradeQuotient he]

theorem forward_proj_of_le (he : Tile e) (ha : a ≤ anchor B X u) :
    forward (fun i p => (e i p).1) u a = gradeQuotient e a := by
  rw [forward_proj he]
  exact inf_eq_left.mpr ((gradeQuotient_mono he ha).trans_eq (gradeQuotient_anchor B he _))

theorem back_incl (he : Tile e) (l : ℝ) (a : LimitState B X) :
    back (fun i p => (e i).symm (0, p)) l a = gradeKernel e a ⊔ anchor B Z l := by
  apply eq_of_forall_ge_iff
  intro c
  rw [back_le (he.quasi_incl B), sup_le_iff, gradeKernel_le he, and_comm]

theorem back_incl_of_le (he : Tile e) (ha : anchor B X l ≤ a) :
    back (fun i p => (e i).symm (0, p)) l a = gradeKernel e a := by
  rw [back_incl he]
  exact sup_eq_left.mpr ((gradeKernel_anchor B he _).symm.le.trans (gradeKernel_mono he ha))

end Grade

end OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState
