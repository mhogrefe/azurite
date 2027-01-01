/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/StateSpace/FiniteProduct.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.StateSpace.Laws
public import Azurite.Theory.Schanuel.Schanuel.Circuit.Bundle

set_option linter.all false -- as in the upstream build

/-!
# Lengths and distances in finite products of states
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.StateSpace

open Circuit CAT
open scoped unitInterval

variable {J : Type} {X Y : J → Type} {Z : Type}

theorem anchor_pi (A : StateSpace) [fi : Finite J] (X : J → Type) [∀ j, Alphabet (X j)] (t : ℝ) :
    A.anchor (∀ j, X j) t = packPi (fun j => A.anchor (X j) t) := by
  induction J, fi using nary_induction_fin with
  | empty => exact Subsingleton.elim _ _
  | peel J i ih =>
    rw [packPi_splitAt _ i, ← ih (fun j => X j), ← A.anchor_prod, A.run_anchor]

theorem length_packPi (A : StateSpace) [fi : Fintype J] (x : ∀ j, A (X j)) :
    A.length (packPi x) = ∑ j, A.length (x j) := by
  induction J, fi using nary_induction with
  | empty =>
    let := A.alphabet (packPi x)
    rw [Subsingleton.elim (packPi x) (A.anchor _ 0), A.length_anchor]
    simp
  | peel J i ih =>
    rw [packPi_splitAt x i, length_run, length_pack, ih,
      Fintype.sum_eq_add_sum_subtype_ne (fun j => A.length (x j)) i]

variable {A : StateSpace}

theorem sq_packPi [fi : Fintype J] (x y : ∀ j, A (X j)) :
    dist (packPi x) (packPi y) ^ 2 = ∑ j, dist (x j) (y j) ^ 2 := by
  induction J, fi using nary_induction with
  | empty => rw [Subsingleton.elim (packPi x) (packPi y)]; simp
  | peel J i ih =>
    rw [packPi_splitAt x i, packPi_splitAt y i, dist_run, sq_pack, ih,
      Fintype.sum_eq_add_sum_subtype_ne (fun j => dist (x j) (y j) ^ 2) i]

/-- Additive split at a coordinate. -/
def _root_.OAI.NumberTheory.Transcendence.Schanuel.Circuit.peelAdd (i : J) (X : J → Type)
    [DecidableEq J] [∀ j, Add (X j)] :
    (∀ j, X j) ≃+ X i × (∀ j : {j // j ≠ i}, X j) :=
  { Equiv.piSplitAt i X with map_add' := fun _ _ => rfl }

variable [Facts]

theorem lower_packPi [fi : Finite J]
    (t : ℝ) (x : ∀ j, A (X j)) :
    Lower t (packPi x) ↔ ∀ j, Lower t (x j) := by
  constructor
  · intro h i
    classical
    rw [packPi_splitAt x i] at h
    have g : Lower t _ := h.run (invG (R := Type) (Equiv.piSplitAt i X).symm)
    rw [run_inv, lower_pack] at g
    exact @And.left _ _ g
  · induction J, fi using nary_induction_fin with
    | empty =>
      let := A.alphabet (packPi x)
      rw [Subsingleton.elim (packPi x) (A.anchor _ t)]
      exact fun _ => lower_anchor A t
    | peel J i ih =>
      intro h
      rw [packPi_splitAt x i]
      exact Lower.run (Lower.pack (h i) (ih _ (fun j => h j))) (Equiv.piSplitAt i X).symm

theorem Lower.packPi [Finite J]
    {t : ℝ} {x : ∀ j, A (X j)} (h : ∀ j, Lower t (x j)) : Lower t (Circuit.packPi x) :=
  (lower_packPi ..).mpr h

theorem upper_packPi [fi : Finite J] [∀ j, AddCommGroup (X j)]
    (t : ℝ) (x : ∀ j, A (X j)) :
    Upper t (packPi x) ↔ ∀ j, Upper t (x j) := by
  constructor
  · intro h i
    classical
    rw [packPi_splitAt x i] at h
    have g : Upper t _ := h.run (peelAdd i X)
    rw [show (peelAdd i X).toEquiv = invG (R := Type) (Equiv.piSplitAt i X).symm from rfl,
      run_inv, upper_pack] at g
    exact @And.left _ _ g
  · induction J, fi using nary_induction_fin with
    | empty =>
      let := A.alphabet (packPi x)
      rw [Subsingleton.elim (packPi x) (A.anchor _ t)]
      exact fun _ => upper_anchor A t
    | peel J i ih =>
      intro h
      rw [packPi_splitAt x i]
      exact Upper.run (Upper.pack (h i) (ih _ (fun j => h j))) (peelAdd i X).symm

theorem Upper.packPi [Finite J] [∀ j, AddCommGroup (X j)]
    {t : ℝ} {x : ∀ j, A (X j)} (h : ∀ j, Upper t (x j)) : Upper t (Circuit.packPi x) :=
  (upper_packPi ..).mpr h

theorem caps_packPi [Finite J] [∀ j, AddCommGroup (X j)] (l u : ℝ) (x : ∀ j, A (X j)) :
    Caps l u (packPi x) ↔ l ≤ u ∧ ∀ j, Caps l u (x j) := by
  constructor
  · rintro ⟨hle, hlo, hup⟩
    rw [lower_packPi] at hlo
    rw [upper_packPi] at hup
    exact ⟨hle, fun j => ⟨hle, hlo j, hup j⟩⟩
  · rintro ⟨hle, h⟩
    exact ⟨hle, Lower.packPi fun j => (h j).lower, Upper.packPi fun j => (h j).upper⟩

variable [∀ j, AddCommGroup (Y j)]

private theorem defect_split [DecidableEq J] [Finite J] (f : Z → ∀ j, Y j)
    (z : A Z) (y : ∀ j, A (Y j)) (i : J) :
    defect f z (packPi y) = defect (fun p => peelAdd i Y (f p)) z
      (y i ⊠ packPi fun j : {j // j ≠ i} => y j) := by
  rw [packPi_splitAt y i]
  exact defect_run_target (peelAdd i Y).symm ..

private theorem defect_subsingle {W : Type} [AddCommGroup W] [Subsingleton W]
    (f : Z → W) (z : A Z) (w : A W) : defect f z w = 0 := by
  rw [Subsingleton.elim f (fun _ => 0), defect_zero]

theorem defect_col_pi [fi : Fintype J] (f : Z → ∀ j, Y j)
    (z : A Z) (y : ∀ j, A (Y j)) :
    defect f z (packPi y) ≤ ∑ j, defect (fun p => f p j) z (y j) := by
  induction J, fi using nary_induction with
  | empty => rw [defect_subsingle]; simp
  | peel J i ih =>
    rw [defect_split _ _ _ i, Fintype.sum_eq_add_sum_subtype_ne _ i]
    exact (defect_col (fun p => f p i) (fun p (j : {j // j ≠ i}) => f p j) ..).trans
      (add_le_add le_rfl (ih _ _))

theorem defect_packPi [fi : Fintype J] (f : ∀ j, X j → Y j)
    (x : ∀ j, A (X j)) (y : ∀ j, A (Y j)) :
    defect (fun p j => f j (p j)) (packPi x) (packPi y) =
      ∑ j, defect (f j) (x j) (y j) := by
  induction J, fi using nary_induction with
  | empty => rw [defect_subsingle]; simp
  | peel J i ih =>
    have he : (fun p => peelAdd i Y (fun j => f j ((Equiv.piSplitAt i X).symm p j))) =
        Prod.map (f i) (fun (q : ∀ j : {j // j ≠ i}, X j) (j : {j // j ≠ i}) => f j (q j)) := by
      funext p
      obtain ⟨r, rfl⟩ := (Equiv.piSplitAt i X).surjective p
      rw [Equiv.symm_apply_apply]
      rfl
    rw [defect_split _ _ _ i, packPi_splitAt x i, defect_run, he, defect_pack,
      ih (fun j => f j)]
    exact (Fintype.sum_eq_add_sum_subtype_ne (fun j => defect (f j) (x j) (y j)) i).symm

theorem defect_packPi_src [Finite J] [AddCommGroup Z] (i : J) (f : X i → Z)
    (x : ∀ j, A (X j)) (z : A Z) :
    defect (fun p => f (p i)) (packPi x) z = defect f (x i) z := by
  classical
  have he : (fun p => f ((Equiv.piSplitAt i X).symm p i)) = fun p => f p.1 := by
    funext p
    exact congrArg (fun q => f q.1) ((Equiv.piSplitAt i X).apply_symm_apply _)
  rw [packPi_splitAt x i, defect_run, he, defect_pack_src]

theorem defect_packPi_tgt [Finite J] [DecidableEq J] (i : J) (f : Z → Y i)
    (z : A Z) (y : ∀ j, A (Y j)) :
    defect (fun p => Pi.single i (f p)) z (packPi y) = defect f z (y i) := by
  have he : (fun p => peelAdd i Y (Pi.single i (f p))) =
      fun p => (f p, 0) := by
    funext p
    exact Prod.ext (Pi.single_eq_same ..) (funext fun j => Pi.single_eq_of_ne j.2 _)
  rw [defect_split _ _ _ i, he, defect_pack_tgt]

end OAI.NumberTheory.Transcendence.Schanuel.StateSpace
