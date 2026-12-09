/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Rounding.Symmetric
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.ApplyAt
public import Mathlib.Tactic.Have
public import Mathlib.Tactic.Set

@[expose] public section

/-!
# `RoundingTarget` instance for the integers

The subset `intSet ⊆ EReal` consisting of (the images of) the integers is a
`RoundingTarget`: every real number rounds down to `⌊x⌋` and rounds up to `⌈x⌉`.

The neighboring pairs are the pairs `(n, n + 1)` of consecutive integers
(`neighborPairs_intSet`), and the tiebreaker picks the even one: the second exactly when the
first is odd.

Since `intSet` contains `0`, is closed under negation, and the mirror image of `(n, n + 1)` is
`(−n − 1, −n)`, whose even element is the mirror image of the even element of `(n, n + 1)`, the
integers form a `SymmetricRoundingTarget`.
-/

namespace Azurite
namespace RoundingTarget

/-- The image of `ℤ` in `EReal` (via `ℤ → ℝ → EReal`). -/
def intSet : Set EReal := {e | ∃ z : ℤ, ((z : ℝ) : EReal) = e}

/-- Given `a : ↥intSet`, recover the underlying integer. Noncomputable. -/
noncomputable def toInt (a : ↥intSet) : ℤ := Classical.choose a.property

/-- Tiebreaker for the integer rounding target: on consecutive integers `(n, n + 1)`, select the
second exactly when `n` is odd, i.e. pick the even one. -/
noncomputable def intTiebreak (p : NeighborPairs intSet) : Bool := !decide (Even ⌊p.val.1⌋)

noncomputable instance intRoundingTarget : RoundingTarget intSet where
  existsReal := ⟨0, 0, by push_cast; rfl⟩
  existsLeastGE x := by
    refine ⟨((⌈x⌉ : ℝ) : EReal), ⟨⟨⌈x⌉, rfl⟩, ?_⟩, ?_⟩
    · exact_mod_cast Int.le_ceil x
    · rintro s ⟨⟨z, rfl⟩, hz⟩
      have : x ≤ (z : ℝ) := by exact_mod_cast hz
      exact_mod_cast Int.ceil_le.mpr this
  existsGreatestLE x := by
    refine ⟨((⌊x⌋ : ℝ) : EReal), ⟨⟨⌊x⌋, rfl⟩, ?_⟩, ?_⟩
    · exact_mod_cast Int.floor_le x
    · rintro s ⟨⟨z, rfl⟩, hz⟩
      have : (z : ℝ) ≤ x := by exact_mod_cast hz
      exact_mod_cast Int.le_floor.mpr this
  tiebreak := intTiebreak

/-- The defining spec of `toInt`: its real-cast equals the underlying value. -/
lemma toInt_spec (a : ↥intSet) : ((toInt a : ℝ) : EReal) = a.val := by
  unfold toInt
  exact Classical.choose_spec a.property

/-- If `a : ↥intSet` has value `((z : ℝ) : EReal)`, then `toInt a = z`. -/
lemma toInt_eq_of_val {a : ↥intSet} {z : ℤ} (h : ((z : ℝ) : EReal) = a.val) :
    toInt a = z := by
  have hsp := toInt_spec a
  have heq : ((toInt a : ℝ) : EReal) = ((z : ℝ) : EReal) := hsp.trans h.symm
  exact_mod_cast heq

/-- The floor of `x : ℝ` in `intSet` is `⌊x⌋`. -/
lemma val_roundFloor_intSet (x : ℝ) :
    (roundFloor intSet x).val = ((⌊x⌋ : ℝ) : EReal) := by
  apply (isGreatest_roundFloor intSet x).unique
  refine ⟨⟨⟨⌊x⌋, rfl⟩, ?_⟩, ?_⟩
  · exact_mod_cast Int.floor_le x
  · rintro s ⟨⟨z, rfl⟩, hz⟩
    have : (z : ℝ) ≤ x := by exact_mod_cast hz
    exact_mod_cast Int.le_floor.mpr this

/-- The ceiling of `x : ℝ` in `intSet` is `⌈x⌉`. -/
lemma val_roundCeiling_intSet (x : ℝ) :
    (roundCeiling intSet x).val = ((⌈x⌉ : ℝ) : EReal) := by
  apply (isLeast_roundCeiling intSet x).unique
  refine ⟨⟨⟨⌈x⌉, rfl⟩, ?_⟩, ?_⟩
  · exact_mod_cast Int.le_ceil x
  · rintro s ⟨⟨z, rfl⟩, hz⟩
    have : x ≤ (z : ℝ) := by exact_mod_cast hz
    exact_mod_cast Int.ceil_le.mpr this

private lemma toInt_roundFloor (x : ℝ) : toInt (roundFloor intSet x) = ⌊x⌋ :=
  toInt_eq_of_val (val_roundFloor_intSet x).symm

private lemma toInt_roundCeiling (x : ℝ) : toInt (roundCeiling intSet x) = ⌈x⌉ :=
  toInt_eq_of_val (val_roundCeiling_intSet x).symm

lemma intSet_neg_mem {s : EReal} (h : s ∈ intSet) : -s ∈ intSet := by
  obtain ⟨z, hz⟩ := h
  exact ⟨-z, by rw [Int.cast_neg, EReal.coe_neg, hz]⟩

/-- For `a : ↥intSet`, the underlying integer of the negated subtype. -/
private lemma toInt_neg (a : ↥intSet) :
    toInt ⟨-a.val, intSet_neg_mem a.property⟩ = -toInt a := by
  apply toInt_eq_of_val
  rw [Int.cast_neg, EReal.coe_neg, toInt_spec a]

private lemma val_eq_coe_toInt (a : ↥intSet) : a.val = ((toInt a : ℝ) : EReal) :=
  (toInt_spec a).symm

/-- **The neighboring pairs of `intSet`** are the pairs of consecutive integers. -/
lemma neighborPairs_intSet {p : ℝ × ℝ} (hp : p ∈ NeighborPairs intSet) :
    ∃ n : ℤ, p = ((n : ℝ), ((n + 1 : ℤ) : ℝ)) := by
  obtain ⟨⟨n, hn⟩, ⟨m, hm⟩, hlt, hnone⟩ := hp
  have hn' : (n : ℝ) = p.1 := EReal.coe_injective hn
  have hm' : (m : ℝ) = p.2 := EReal.coe_injective hm
  have hnm : n < m := by rw [← hn', ← hm'] at hlt; exact_mod_cast hlt
  have hm1 : m = n + 1 := by
    by_contra hne
    apply hnone (((n + 1 : ℤ) : ℝ) : EReal) ⟨n + 1, rfl⟩
    rw [← hn, ← hm]
    constructor
    · exact_mod_cast (show n < n + 1 by omega)
    · exact_mod_cast (show n + 1 < m by omega)
  exact ⟨n, Prod.ext hn'.symm (by rw [← hm', hm1])⟩

/-- The tiebreak on `(n, n + 1)`: the second exactly when `n` is odd. -/
lemma intTiebreak_consecutive (n : ℤ)
    (hp : ((n : ℝ), ((n + 1 : ℤ) : ℝ)) ∈ NeighborPairs intSet) :
    RoundingTarget.tiebreak (S := intSet) ⟨_, hp⟩ = !decide (Even n) := by
  show (!decide (Even ⌊(n : ℝ)⌋)) = _
  rw [Int.floor_intCast]

/-- **Ties to even**: at a tie between a real floor `⌊x⌋` and ceiling `⌈x⌉ = ⌊x⌋ + 1`, the
choice is the even one. -/
lemma val_tieChoice_intSet (x : ℝ) (h : ⌊x⌋ < ⌈x⌉) :
    (tieChoice intSet (roundFloor intSet x) (roundCeiling intSet x)).val
      = if Even ⌊x⌋ then ((⌊x⌋ : ℝ) : EReal) else ((⌈x⌉ : ℝ) : EReal) := by
  have hc1 : ⌈x⌉ = ⌊x⌋ + 1 :=
    le_antisymm (Int.ceil_le_floor_add_one x) (Int.add_one_le_iff.mpr h)
  have hC : (roundCeiling intSet x).val = ((((⌊x⌋ + 1 : ℤ) : ℝ) : ℝ) : EReal) := by
    rw [val_roundCeiling_intSet, hc1]
  rw [val_tieChoice_floor_ceil intSet x (val_roundFloor_intSet x) hC
    (by exact_mod_cast (show ⌊x⌋ < ⌊x⌋ + 1 by omega)), intTiebreak_consecutive, hc1]
  by_cases he : Even ⌊x⌋
  · simp [he]
  · simp [he]

noncomputable instance intSymmetricRoundingTarget : SymmetricRoundingTarget intSet where
  zero_mem := ⟨0, by push_cast; rfl⟩
  neg_mem := intSet_neg_mem
  tiebreak_neg p q hq := by
    obtain ⟨n, hn⟩ := neighborPairs_intSet p.2
    show (!decide (Even ⌊q.val.1⌋)) = !(!decide (Even ⌊p.val.1⌋))
    rw [hq, hn]
    simp only [Int.floor_intCast]
    rw [show -(((n + 1 : ℤ) : ℝ)) = ((-(n + 1) : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
    by_cases he : Even n
    · have : ¬ Even (-(n + 1)) := by rw [even_neg, Int.even_add_one]; exact not_not.mpr he
      rw [decide_eq_false this, decide_eq_true he]; rfl
    · have : Even (-(n + 1)) := by rw [even_neg, Int.even_add_one]; exact he
      rw [decide_eq_true this, decide_eq_false he]; rfl

end RoundingTarget
end Azurite
