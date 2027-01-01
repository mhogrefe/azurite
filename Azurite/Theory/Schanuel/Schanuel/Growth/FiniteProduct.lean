/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Growth/FiniteProduct.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Growth.Lattice
public import Azurite.Theory.Schanuel.Schanuel.StateSpace.FiniteProduct
public import Azurite.Theory.Schanuel.OAI.Analysis.QuasiAdditivePi

set_option linter.all false -- as in the upstream build

/-!
# Finite products of limit states

A map into a product defines a morphism precisely when all of its coordinate
maps do. Products respect the lattice operations.
-/

public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter
open scoped Alphabet unitInterval

variable {ι : Type*}

theorem _root_.OAI.Analysis.Scale.eval_finsetSum {J : Type*} (s : Scale ι) (t : Finset J) (f : ι → J → ℝ) :
    s.eval (fun i => ∑ j ∈ t, f i j) = ∑ j ∈ t, s.eval (fun i => f i j) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | @insert _ _ hj ih => simp only [Finset.sum_insert hj, s.eval_add, ih]

variable {B : ScaledFamily ι} {J : Type} {X Y : J → ι → Type} {Z : ι → Type}

namespace StateFamily

/-- Product at each index. -/
@[expose] def packPi [Finite J] (x : ∀ j, StateFamily B (X j)) : StateFamily B (fun i => ∀ j, X j i) :=
  fun i => Circuit.packPi (fun j => x j i)

variable (B X) in
theorem packPi_anchor [Finite J] [∀ j i, Alphabet (X j i)] (t : ℝ) :
    packPi (fun j => anchor B (X j) t) = anchor B (fun i => ∀ j, X j i) t :=
  funext fun i => ((B.arena i).anchor_pi (fun j => X j i) t).symm

theorem length_packPi [Fintype J] (x : ∀ j, StateFamily B (X j)) :
    length (packPi x) = ∑ j, length (x j) := by
  simp only [length, packPi, StateSpace.length_packPi, Scale.eval_finsetSum]

variable [StateSpace.Facts]

theorem defect_packPi [Fintype J] [∀ j i, AddCommGroup (Y j i)]
    (f : ∀ j i, X j i → Y j i) (x : ∀ j, StateFamily B (X j)) (y : ∀ j, StateFamily B (Y j)) :
    defect (fun i p j => f j i (p j)) (packPi x) (packPi y) =
      ∑ j, defect (f j) (x j) (y j) := by
  unfold defect
  rw [← Scale.eval_finsetSum]
  exact B.eval_congr (.of_forall fun i => StateSpace.defect_packPi (fun j => f j i) ..)

theorem defect_packPi_src [Finite J] [∀ i, AddCommGroup (Z i)] (j : J)
    (f : ∀ i, X j i → Z i) (x : ∀ j, StateFamily B (X j)) (z : StateFamily B Z) :
    defect (fun i p => f i (p j)) (packPi x) z = defect f (x j) z := by
  unfold defect packPi
  exact B.eval_congr (.of_forall fun i => StateSpace.defect_packPi_src (X := fun j => X j i)
    j (f i) (fun j => x j i) (z i))

variable [∀ j i, AddCommGroup (X j i)]

theorem defect_packPi_tgt [Finite J] [DecidableEq J] (j : J)
    (f : ∀ i, Z i → X j i) (z : StateFamily B Z) (x : ∀ j, StateFamily B (X j)) :
    defect (fun i p => Pi.single j (f i p)) z (packPi x) = defect f z (x j) := by
  unfold defect packPi
  exact B.eval_congr (.of_forall fun i => StateSpace.defect_packPi_tgt (Y := fun j => X j i)
    j (f i) (z i) (fun j => x j i))

theorem D_packPi [Fintype J] (x x' : ∀ j, StateFamily B (X j)) :
    D (packPi x) (packPi x') = ∑ j, D (x j) (x' j) :=
  defect_packPi (fun _ _ => id) x' x

variable [Finite J] {x x' : ∀ j, StateFamily B (X j)} {l u : ℝ}

theorem caps_packPi : Caps l u (packPi x) ↔ l ≤ u ∧ ∀ j, Caps l u (x j) := by
  simp only [Caps, packPi, StateSpace.caps_packPi, eventually_and, eventually_const, eventually_all]

theorem Caps.packPi (hle : l ≤ u) (h : ∀ j, Caps l u (x j)) : Caps l u (packPi x) :=
  caps_packPi.mpr ⟨hle, h⟩

theorem Bounded.packPi (h : ∀ j, (x j).Bounded) : (packPi x).Bounded := by
  choose l u hlim using h
  obtain ⟨L, hL⟩ := (Set.finite_range l).bddBelow
  obtain ⟨U, hU⟩ := (Set.finite_range u).bddAbove
  exact ⟨L, max L U, .packPi (le_max_left ..) fun j =>
    (hlim j).enlarge (hL ⟨j, rfl⟩) ((hU ⟨j, rfl⟩).trans (le_max_right ..))⟩

theorem Equivalent.packPi (h : ∀ j, (x j).Equivalent (x' j)) : (packPi x).Equivalent (packPi x') := by
  let := Fintype.ofFinite J
  constructor
  · rw [D_packPi]; exact Finset.sum_eq_zero fun j _ => (h j).le
  · rw [D_packPi]; exact Finset.sum_eq_zero fun j _ => (h j).ge

theorem Admissible.packPi (h : ∀ j, (x j).Admissible) : (packPi x).Admissible := by
  let := Fintype.ofFinite J
  exact ⟨.packPi (fun j => (h j).bounded),
    (Equivalent.packPi fun j => (h j).equivalent).le,
    (defect_packPi (fun _ _ a => -a) x x).trans
      (Finset.sum_eq_zero fun j _ => (h j).self_neg)⟩

end StateFamily

variable [StateSpace.Facts]
variable [∀ j i, AddCommGroup (X j i)] [∀ j i, Alphabet (X j i)]

/-- Product of macroscopic objects. -/
def LimitState.packPi [Finite J] (a : ∀ j, LimitState B (X j)) : LimitState B (fun i => ∀ j, X j i) :=
  (StateFamily.packPi (fun j => (a j).rep)).obj

theorem StateFamily.Represents.packPi [Finite J] {x : ∀ j, StateFamily B (X j)} {a : ∀ j, LimitState B (X j)}
    (h : ∀ j, (x j).Represents (a j)) : (packPi x).Represents (LimitState.packPi a) :=
  (Admissible.packPi (fun j => (a j).live_rep)).represents.congr
    (.packPi (fun j => (h j).live)) (.packPi (fun j => (h j).equivalent (a j).represents))

namespace LimitState

theorem packPi_represents [Finite J] (a : ∀ j, LimitState B (X j)) :
    (StateFamily.packPi (fun j => (a j).rep)).Represents (packPi a) :=
  .packPi (fun j => (a j).represents)

variable [∀ j i, AddCommGroup (Y j i)] [∀ j i, Alphabet (Y j i)]
variable [∀ i, AddCommGroup (Z i)] [∀ i, Alphabet (Z i)]

theorem length_packPi [Fintype J] (a : ∀ j, LimitState B (X j)) :
    length (packPi a) = ∑ j, length (a j) := by
  rw [← (packPi_represents a).length_eq, StateFamily.length_packPi]
  rfl

theorem defect_packPi [Fintype J] {f : ∀ j i, X j i → Y j i}
    (hf : ∀ j, B.QuasiAdditive (f j)) (a : ∀ j, LimitState B (X j)) (b : ∀ j, LimitState B (Y j)) :
    defect (fun i p j => f j i (p j)) (packPi a) (packPi b) =
      ∑ j, defect (f j) (a j) (b j) := by
  rw [← (packPi_represents a).defect_eq (packPi_represents b) (Scale.QuasiAdditive.piMap hf),
    StateFamily.defect_packPi f]
  rfl

theorem D_packPi [Fintype J] (a a' : ∀ j, LimitState B (X j)) :
    D (packPi a) (packPi a') = ∑ j, D (a j) (a' j) :=
  defect_packPi (f := fun _ _ => id) (fun _ => .id) a' a

section

variable [Finite J]

theorem defect_packPi_src (j : J) {f : ∀ i, X j i → Z i}
    (hf : B.QuasiAdditive f) (a : ∀ j, LimitState B (X j)) (z : LimitState B Z) :
    defect (fun i p => f i (p j)) (packPi a) z = defect f (a j) z := by
  rw [← (packPi_represents a).defect_eq z.represents (hf.comp (.proj (Y := X) j))]
  exact StateFamily.defect_packPi_src (X := X) j f _ _

theorem defect_packPi_tgt [DecidableEq J] (j : J) {f : ∀ i, Z i → X j i}
    (hf : B.QuasiAdditive f) (z : LimitState B Z) (a : ∀ j, LimitState B (X j)) :
    defect (fun i p => Pi.single j (f i p)) z (packPi a) = defect f z (a j) := by
  rw [← z.represents.defect_eq (packPi_represents a) ((Scale.QuasiAdditive.single (Y := X) j).comp hf)]
  exact StateFamily.defect_packPi_tgt (X := X) j f _ _

variable (B X) in
theorem packPi_anchor (t : ℝ) :
    packPi (fun j => anchor B (X j) t) = anchor B (fun i => ∀ j, X j i) t :=
  (StateFamily.Represents.packPi (fun j => StateFamily.represents_anchor B (X j) t)).unique
    (StateFamily.represents_anchor ..) (StateFamily.packPi_anchor ..)

variable {a a' : ∀ j, LimitState B (X j)} {l u : ℝ}

theorem packPi_le_iff : packPi a ≤ packPi a' ↔ ∀ j, a j ≤ a' j := by
  let := Fintype.ofFinite J
  simp only [le_def, D_packPi, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => D_nonneg ..),
    Finset.mem_univ, forall_const]

theorem packPi_mono (h : ∀ j, a j ≤ a' j) : packPi a ≤ packPi a' := packPi_le_iff.mpr h

theorem packPi_inj : packPi a = packPi a' ↔ ∀ j, a j = a' j := by
  simp only [le_antisymm_iff, packPi_le_iff, forall_and]

theorem band_packPi : Band l u (packPi a) ↔ l ≤ u ∧ ∀ j, Band l u (a j) := by
  constructor
  · rintro ⟨hle, hl, hu⟩
    rw [← packPi_anchor, packPi_le_iff] at hl hu
    exact ⟨hle, fun j => ⟨hle, hl j, hu j⟩⟩
  · rintro ⟨hle, h⟩
    refine ⟨hle, ?_, ?_⟩
    · rw [← packPi_anchor, packPi_le_iff]
      exact fun j => (h j).lower
    · rw [← packPi_anchor, packPi_le_iff]
      exact fun j => (h j).upper

theorem packPi_inf (a a' : ∀ j, LimitState B (X j)) :
    packPi (fun j => a j ⊓ a' j) = packPi a ⊓ packPi a' := by
  let := Fintype.ofFinite J
  refine eq_of_length_le (le_inf (packPi_mono fun _ => inf_le_left)
    (packPi_mono fun _ => inf_le_right)) ?_
  simp [length_inf, length_packPi, D_packPi, Finset.sum_sub_distrib]

theorem packPi_sup (a a' : ∀ j, LimitState B (X j)) :
    packPi (fun j => a j ⊔ a' j) = packPi a ⊔ packPi a' := by
  let := Fintype.ofFinite J
  symm
  refine eq_of_length_le (sup_le (packPi_mono fun _ => le_sup_left)
    (packPi_mono fun _ => le_sup_right)) ?_
  simp [length_sup, length_packPi, D_packPi, Finset.sum_add_distrib]

end

/-! ### Arrows -/

section
variable {J' : Type*} {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Alphabet (W i)]

theorem Map.sum_finset {t : Finset J'} {f : ∀ i, W i → J' → Z i} {w : LimitState B W} {z : LimitState B Z}
    (h : ∀ j ∈ t, Map (fun i p => f i p j) w z) :
    Map (fun i p => ∑ j ∈ t, f i p j) w z := by
  classical
  induction t using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using Map.zero w z
  | @insert a _ ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end

variable {a : ∀ j, LimitState B (X j)} {b : ∀ j, LimitState B (Y j)} {z : LimitState B Z}

section
variable [Finite J]

theorem map_single [DecidableEq J] (a : ∀ j, LimitState B (X j)) (j : J) :
    Map (fun _ => Pi.single j) (a j) (packPi a) :=
  ⟨.single j, (defect_packPi_tgt j (f := fun _ => id) .id (a j) a).trans (D_self _)⟩

theorem map_eval (a : ∀ j, LimitState B (X j)) (j : J) :
    Map (fun _ p => p j) (packPi a) (a j) :=
  ⟨.proj j, (defect_packPi_src j (f := fun _ => id) .id a (a j)).trans (D_self _)⟩

theorem map_to_packPi {f : ∀ i, Z i → ∀ j, X j i} :
    Map f z (packPi a) ↔ ∀ j, Map (fun i p => f i p j) z (a j) := by
  classical
  let := Fintype.ofFinite J
  refine ⟨fun h j => (map_eval a j).comp h, fun h => ?_⟩
  have : Map (fun i p => ∑ j, Pi.single j (f i p j)) z (packPi a) :=
    .sum_finset fun j _ => (map_single a j).comp (h j)
  exact this.congr fun _ _ => Finset.univ_sum_single _

theorem map_from_packPi [DecidableEq J] {f : ∀ i, (∀ j, X j i) → Z i}
    (hf : B.QuasiAdditive f) :
    Map f (packPi a) z ↔ ∀ j, Map (fun i p => f i (Pi.single j p)) (a j) z := by
  let := Fintype.ofFinite J
  refine ⟨fun h j => h.comp (map_single a j), fun h => (map_near hf.columns).mpr ?_⟩
  exact .sum_finset fun j _ => (h j).comp (map_eval a j)

theorem map_piMap_iff {f : ∀ j i, X j i → Y j i} :
    Map (fun i p j => f j i (p j)) (packPi a) (packPi b) ↔ ∀ j, Map (f j) (a j) (b j) := by
  classical
  rw [map_to_packPi]
  exact ⟨fun h j => ((h j).comp (map_single a j)).congr (by simp),
    fun h j => (h j).comp (map_eval a j)⟩

theorem Map.piMap {f : ∀ j i, X j i → Y j i} (h : ∀ j, Map (f j) (a j) (b j)) :
    Map (fun i p j => f j i (p j)) (packPi a) (packPi b) :=
  map_piMap_iff.mpr h

end

end LimitState
end OAI.NumberTheory.Transcendence.Schanuel.Growth
