/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Growth/ProductMaps.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Growth.FiniteProduct
public import Azurite.Theory.Schanuel.Schanuel.Growth.PushPull

set_option linter.all false -- as in the upstream build

/-!
# Grading and change of labels for finite products
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter
open scoped Alphabet unitInterval

variable {ι : Type*} {B : ScaledFamily ι}
variable {J : Type} [Finite J] {X Y : J → ι → Type}
variable [∀ j i, AddCommGroup (X j i)] [∀ j i, AddCommGroup (Y j i)]

namespace LimitState

variable [StateSpace.Facts]

section

variable [∀ j i, Alphabet (X j i)] [∀ j i, Alphabet (Y j i)]

theorem packPi_splitAt [DecidableEq J] (a : ∀ j, LimitState B (X j)) (j : J) :
    packPi a = relabel (fun i => (Equiv.piSplitAt j (fun j => X j i)).symm)
      (pack (a j) (packPi fun k : {k // k ≠ j} => a k)) :=
  (packPi_represents a).unique
    (((a j).represents.pack (packPi_represents (fun k : {k // k ≠ j} => a k))).run
      (fun i => (Circuit.peelAdd j (fun j => X j i)).symm))
    (funext fun i => Circuit.packPi_splitAt (fun j => (a j).rep i) j)

variable {f : ∀ j i, X j i → Y j i}

theorem graphQuotient_packPi (hf : ∀ j, B.QuasiAdditive (f j))
    (a : ∀ j, LimitState B (X j)) (b : ∀ j, LimitState B (Y j)) :
    graphQuotient (fun i p j => f j i (p j)) (packPi a) (packPi b) =
      packPi (fun j => graphQuotient (f j) (a j) (b j)) := by
  symm
  apply eq_of_length_le
  · exact (le_graphQuotient (.piMap hf)).mpr
      ⟨Map.piMap (fun j => map_graphQuotient (hf j) ..), packPi_mono fun j => graphQuotient_le (hf j) ..⟩
  · let := Fintype.ofFinite J
    rw [length_graphQuotient (.piMap hf), length_packPi, defect_packPi hf, length_packPi,
      ← Finset.sum_sub_distrib]
    exact (Finset.sum_congr rfl fun j _ => (length_graphQuotient (hf j) ..).symm).le

theorem graphKernel_packPi (hf : ∀ j, B.QuasiAdditive (f j))
    (a : ∀ j, LimitState B (X j)) (b : ∀ j, LimitState B (Y j)) :
    graphKernel (fun i p j => f j i (p j)) (packPi a) (packPi b) =
      packPi (fun j => graphKernel (f j) (a j) (b j)) := by
  apply eq_of_length_le
  · exact (graphKernel_le (.piMap hf)).mpr
      ⟨packPi_mono (fun j => le_graphKernel (hf j) ..), Map.piMap (fun j => map_graphKernel (hf j) ..)⟩
  · let := Fintype.ofFinite J
    rw [length_packPi, length_graphKernel (.piMap hf), length_packPi, defect_packPi hf,
      ← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun j _ => length_graphKernel (hf j) ..).le

theorem forward_packPi (hf : ∀ j, B.QuasiAdditive (f j)) (u : ℝ) (a : ∀ j, LimitState B (X j)) :
    forward (fun i p j => f j i (p j)) u (packPi a) =
      packPi (fun j => forward (f j) u (a j)) := by
  simp only [forward_def]
  rw [← packPi_anchor, graphQuotient_packPi hf]

theorem back_packPi (hf : ∀ j, B.QuasiAdditive (f j)) (l : ℝ) (b : ∀ j, LimitState B (Y j)) :
    back (fun i p j => f j i (p j)) l (packPi b) =
      packPi (fun j => back (f j) l (b j)) := by
  simp only [back_def]
  rw [← packPi_anchor, graphKernel_packPi hf]

end

/-! ### Also useful for products: change of labels -/

variable {U V U' V' : ι → Type}
variable [∀ i, AddCommGroup (U i)] [∀ i, AddCommGroup (V i)]
variable [∀ i, AddCommGroup (U' i)] [∀ i, AddCommGroup (V' i)]

variable {f : ∀ i, U i → V i} {g : ∀ i, U' i → V' i}
variable {e : ∀ i, U i ≃ U' i} {d : ∀ i, V i ≃ V' i}

omit [StateSpace.Facts] in
private theorem flip_square (hf : B.QuasiAdditive f) (he : B.QuasiAdditiveEquiv e) (hd : B.QuasiAdditiveEquiv d)
    (sq : B.Near (fun i p => d i (f i p)) (fun i p => g i (e i p))) :
    B.QuasiAdditive g ∧ B.Near (fun i p => (d i).symm (g i p)) (fun i p => f i ((e i).symm p)) := by
  have sq' : B.Near (fun i p => d i (f i ((e i).symm p))) g := by
    simpa using sq.comp_right (fun i p => (e i).symm p)
  exact ⟨sq'.quasi (hd.quasi.comp (hf.comp he.symm.quasi)), by
    simpa using hd.symm.quasi.map_near sq'.symm⟩

variable [∀ i, Alphabet (U i)] [∀ i, Alphabet (V i)]
variable [∀ i, Alphabet (U' i)] [∀ i, Alphabet (V' i)]

theorem forward_relabel_square (hf : B.QuasiAdditive f) (he : B.QuasiAdditiveEquiv e) (hd : B.QuasiAdditiveEquiv d)
    (sq : B.Near (fun i p => d i (f i p)) (fun i p => g i (e i p))) (u : ℝ) (a : LimitState B U) :
    forward g u (relabel e a) = relabel d (forward f u a) := by
  obtain ⟨hg, sq'⟩ := flip_square hf he hd sq
  symm
  rw [relabel_eq_iff hd, forward_def, forward_def]
  exact ⟨map_graphQuotient_square hf hg sq (map_relabel he a) (map_anchor hd.quasi u),
    map_graphQuotient_square hg hf sq' (map_relabel_symm he a) (map_anchor hd.symm.quasi u)⟩

theorem back_relabel_square (hf : B.QuasiAdditive f) (he : B.QuasiAdditiveEquiv e) (hd : B.QuasiAdditiveEquiv d)
    (sq : B.Near (fun i p => d i (f i p)) (fun i p => g i (e i p))) (l : ℝ) (b : LimitState B V) :
    back g l (relabel d b) = relabel e (back f l b) := by
  obtain ⟨hg, sq'⟩ := flip_square hf he hd sq
  symm
  rw [relabel_eq_iff he, back_def, back_def]
  exact ⟨map_graphKernel_square hf hg sq (map_anchor he.quasi l) (map_relabel hd b),
    map_graphKernel_square hg hf sq' (map_anchor he.symm.quasi l) (map_relabel_symm hd b)⟩

end LimitState
end OAI.NumberTheory.Transcendence.Schanuel.Growth
