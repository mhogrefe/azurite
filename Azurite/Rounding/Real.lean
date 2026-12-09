/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Rounding.Symmetric
public import Mathlib.Tactic.ApplyAt
public import Mathlib.Tactic.Have

@[expose] public section

/-!
# `RoundingTarget` and `SymmetricRoundingTarget` instances for `ℝ`

The image of `ℝ` in `EReal` is itself a `RoundingTarget`: every real `x` rounds to
itself in both directions.  `realSet` has no neighboring pairs (the midpoint of two reals lies
between them, `neighborPairs_realSet`), so its tiebreaker is never consulted; it is also a
`SymmetricRoundingTarget`, the symmetry condition being vacuous.
-/

namespace Azurite
namespace RoundingTarget

/-- The image of `ℝ` in `EReal`. -/
def realSet : Set EReal := {e | ∃ x : ℝ, (x : EReal) = e}

/-- Given `a : ↥realSet`, recover the underlying real. Noncomputable. -/
noncomputable def toReal (a : ↥realSet) : ℝ := Classical.choose a.property

/-- The defining spec of `toReal`: its real-cast equals the underlying value. -/
lemma toReal_spec (a : ↥realSet) : ((toReal a : ℝ) : EReal) = a.val :=
  Classical.choose_spec a.property

/-- If `a : ↥realSet` has value `((x : ℝ) : EReal)`, then `toReal a = x`. -/
lemma toReal_eq_of_val {a : ↥realSet} {x : ℝ} (h : ((x : ℝ) : EReal) = a.val) :
    toReal a = x := by
  have hsp := toReal_spec a
  have heq : ((toReal a : ℝ) : EReal) = ((x : ℝ) : EReal) := hsp.trans h.symm
  exact_mod_cast heq

lemma realSet_neg_mem {s : EReal} (h : s ∈ realSet) : -s ∈ realSet := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨-x, by push_cast; rfl⟩

private lemma toReal_neg (a : ↥realSet) :
    toReal ⟨-a.val, realSet_neg_mem a.property⟩ = -toReal a := by
  apply toReal_eq_of_val
  rw [EReal.coe_neg, toReal_spec a]

/-- **`realSet` has no neighboring pairs**: the midpoint of two reals lies strictly between them. -/
lemma neighborPairs_realSet {p : ℝ × ℝ} (hp : p ∈ NeighborPairs realSet) : False := by
  obtain ⟨-, -, hlt, hnone⟩ := hp
  apply hnone (((p.1 + p.2) / 2 : ℝ) : EReal) ⟨_, rfl⟩
  constructor
  · exact EReal.coe_lt_coe_iff.mpr (by linarith)
  · exact EReal.coe_lt_coe_iff.mpr (by linarith)

/-- Tiebreaker for the real rounding target; never consulted, `realSet` having no neighboring
pairs. -/
noncomputable def realTiebreak (_ : NeighborPairs realSet) : Bool := false

noncomputable instance realRoundingTarget : RoundingTarget realSet where
  existsReal := ⟨0, 0, rfl⟩
  existsLeastGE x :=
    ⟨(x : EReal), ⟨⟨x, rfl⟩, le_refl _⟩, fun _ ⟨_, hs⟩ => hs⟩
  existsGreatestLE x :=
    ⟨(x : EReal), ⟨⟨x, rfl⟩, le_refl _⟩, fun _ ⟨_, hs⟩ => hs⟩
  tiebreak := realTiebreak

noncomputable instance realSymmetricRoundingTarget : SymmetricRoundingTarget realSet where
  zero_mem := ⟨0, by push_cast; rfl⟩
  neg_mem := realSet_neg_mem
  tiebreak_neg p _ _ := (neighborPairs_realSet p.2).elim

end RoundingTarget
end Azurite
