/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Rounding.Basic

@[expose] public section

/-!
# Symmetric Rounding Targets

A `SymmetricRoundingTarget` extends `RoundingTarget` with sign-reversal closure:
`0 ∈ S`, `s ∈ S → -s ∈ S`, and a tiebreak that flips under negation: the mirror image of a
neighboring pair `(a, b)` is the neighboring pair `(−b, −a)`, and its tiebreak selects the
mirror image of the element selected on `(a, b)`.  The main theorem is `round_neg`: rounding
`-x` with mode `m` equals the negation of rounding `x` with mode `-m`.
-/

namespace Azurite

/-- A **symmetric rounding target** is a `RoundingTarget` that contains `0`, is closed
under negation, and whose tiebreak flips under negation.

`zero_mem` is needed for `round_neg` at `x = 0` for the `Down`/`Up` modes.  Since `0 ∈ S`, no
neighboring pair is its own mirror image `(−a, a)`, so `tiebreak_neg` is consistent. -/
class SymmetricRoundingTarget (S : Set EReal) extends RoundingTarget S where
  /-- `0` is in `S`. -/
  zero_mem : (0 : EReal) ∈ S
  /-- `S` is closed under negation. -/
  neg_mem : ∀ {s : EReal}, s ∈ S → -s ∈ S
  /-- The tiebreak of the mirror image `(−b, −a)` of a neighboring pair `(a, b)` selects the
  other position: the mirror image of the element selected on `(a, b)`. -/
  tiebreak_neg : ∀ p q : NeighborPairs S, q.val = (-p.val.2, -p.val.1) →
    RoundingTarget.tiebreak q = !RoundingTarget.tiebreak p

namespace RoundingTarget

section Symmetric

variable (S : Set EReal) [SymmetricRoundingTarget S]

private lemma coe_neg (x : ℝ) : ((-x : ℝ) : EReal) = -((x : ℝ) : EReal) := by
  push_cast; rfl

/-- The mirror image `(−b, −a)` of a neighboring pair `(a, b)` is a neighboring pair. -/
lemma neg_mem_neighborPairs {p : ℝ × ℝ} (hp : p ∈ NeighborPairs S) :
    (-p.2, -p.1) ∈ NeighborPairs S := by
  obtain ⟨h1, h2, hlt, hnone⟩ := hp
  refine ⟨?_, ?_, neg_lt_neg hlt, ?_⟩
  · rw [coe_neg]; exact SymmetricRoundingTarget.neg_mem h2
  · rw [coe_neg]; exact SymmetricRoundingTarget.neg_mem h1
  · rintro z hz ⟨hz1, hz2⟩
    apply hnone (-z) (SymmetricRoundingTarget.neg_mem hz)
    rw [coe_neg] at hz1 hz2
    exact ⟨EReal.lt_neg_comm.mp hz2, EReal.neg_lt_comm.mp hz1⟩

/-- Floor of `-x` equals the negation of the ceiling of `x`. -/
lemma val_roundFloor_neg (x : ℝ) :
    (roundFloor S (-x)).val = -(roundCeiling S x).val := by
  apply (isGreatest_roundFloor S (-x)).unique
  refine ⟨⟨SymmetricRoundingTarget.neg_mem (roundCeiling S x).property, ?_⟩, ?_⟩
  · rw [coe_neg]
    exact (EReal.neg_le_neg_iff).mpr (isLeast_roundCeiling S x).1.2
  · rintro s ⟨hs, hsle⟩
    have h_ms : -s ∈ S := SymmetricRoundingTarget.neg_mem hs
    have h_x_le_ms : (x : EReal) ≤ -s := by
      rw [coe_neg] at hsle
      exact (EReal.le_neg).mpr hsle
    have h_le := (isLeast_roundCeiling S x).2 ⟨h_ms, h_x_le_ms⟩
    exact (EReal.le_neg).mp h_le

/-- Ceiling of `-x` equals the negation of the floor of `x`. -/
lemma val_roundCeiling_neg (x : ℝ) :
    (roundCeiling S (-x)).val = -(roundFloor S x).val := by
  apply (isLeast_roundCeiling S (-x)).unique
  refine ⟨⟨SymmetricRoundingTarget.neg_mem (roundFloor S x).property, ?_⟩, ?_⟩
  · rw [coe_neg]
    exact (EReal.neg_le_neg_iff).mpr (isGreatest_roundFloor S x).1.2
  · rintro s ⟨hs, hxle⟩
    have h_ms : -s ∈ S := SymmetricRoundingTarget.neg_mem hs
    have h_ms_le_x : -s ≤ (x : EReal) := by
      rw [coe_neg] at hxle
      exact (EReal.neg_le).mp hxle
    have h_le := (isGreatest_roundFloor S x).2 ⟨h_ms, h_ms_le_x⟩
    exact (EReal.neg_le).mpr h_le

/-- Floor of `0` equals `0`. -/
lemma val_roundFloor_zero : (roundFloor S 0).val = 0 := by
  apply (isGreatest_roundFloor S 0).unique
  refine ⟨⟨SymmetricRoundingTarget.zero_mem, le_refl _⟩, ?_⟩
  rintro s ⟨_, hsle⟩
  exact_mod_cast hsle

/-- Ceiling of `0` equals `0`. -/
lemma val_roundCeiling_zero : (roundCeiling S 0).val = 0 := by
  apply (isLeast_roundCeiling S 0).unique
  refine ⟨⟨SymmetricRoundingTarget.zero_mem, le_refl _⟩, ?_⟩
  rintro s ⟨_, hxle⟩
  exact_mod_cast hxle

/-- Floor of `-x` equals the negated ceiling of `x` as elements of `↥S`. -/
lemma roundFloor_neg (x : ℝ) :
    roundFloor S (-x) =
      ⟨-(roundCeiling S x).val,
        SymmetricRoundingTarget.neg_mem (roundCeiling S x).property⟩ :=
  Subtype.ext (val_roundFloor_neg S x)

/-- Ceiling of `-x` equals the negated floor of `x` as elements of `↥S`. -/
lemma roundCeiling_neg (x : ℝ) :
    roundCeiling S (-x) =
      ⟨-(roundFloor S x).val,
        SymmetricRoundingTarget.neg_mem (roundFloor S x).property⟩ :=
  Subtype.ext (val_roundCeiling_neg S x)

open Classical in
/-- Over a `SymmetricRoundingTarget`, rounding `-x` with mode `m` equals the negation
of rounding `x` with mode `-m`. -/
theorem round_neg (mode : RoundingMode) (x : ℝ) :
    (round S mode (-x)).val = -(round S (-mode) x).val := by
  cases mode with
  | Floor =>
    show (roundFloor S (-x)).val = -(roundCeiling S x).val
    exact val_roundFloor_neg S x
  | Ceiling =>
    show (roundCeiling S (-x)).val = -(roundFloor S x).val
    exact val_roundCeiling_neg S x
  | Down =>
    show (if 0 ≤ -x then roundFloor S (-x) else roundCeiling S (-x)).val =
        -(if 0 ≤ x then roundFloor S x else roundCeiling S x).val
    by_cases hx0 : 0 ≤ x
    · by_cases hnx0 : 0 ≤ -x
      · have hx_eq : x = 0 := by linarith
        rw [hx_eq, neg_zero]
        simp only [le_refl, ↓reduceIte]
        rw [val_roundFloor_zero, neg_zero]
      · simp only [hnx0, ↓reduceIte, hx0]
        exact val_roundCeiling_neg S x
    · have hnx0 : 0 ≤ -x := by linarith
      simp only [hnx0, ↓reduceIte, hx0]
      exact val_roundFloor_neg S x
  | Up =>
    show (if 0 ≤ -x then roundCeiling S (-x) else roundFloor S (-x)).val =
        -(if 0 ≤ x then roundCeiling S x else roundFloor S x).val
    by_cases hx0 : 0 ≤ x
    · by_cases hnx0 : 0 ≤ -x
      · have hx_eq : x = 0 := by linarith
        rw [hx_eq, neg_zero]
        simp only [le_refl, ↓reduceIte]
        rw [val_roundCeiling_zero, neg_zero]
      · simp only [hnx0, ↓reduceIte, hx0]
        exact val_roundFloor_neg S x
    · have hnx0 : 0 ≤ -x := by linarith
      simp only [hnx0, ↓reduceIte, hx0]
      exact val_roundCeiling_neg S x
  | Nearest =>
    show (let F := roundFloor S (-x)
          let C := roundCeiling S (-x)
          let dF : EReal := ((-x : ℝ) : EReal) - F.val
          let dC : EReal := C.val - ((-x : ℝ) : EReal)
          match compare dF dC with
          | .lt => F
          | .gt => C
          | .eq => tieChoice S F C).val =
        -(let F := roundFloor S x
          let C := roundCeiling S x
          let dF : EReal := ((x : ℝ) : EReal) - F.val
          let dC : EReal := C.val - ((x : ℝ) : EReal)
          match compare dF dC with
          | .lt => F
          | .gt => C
          | .eq => tieChoice S F C).val
    simp only
    set F : ↥S := roundFloor S x with hF_def
    set C : ↥S := roundCeiling S x with hC_def
    set Fn : ↥S := roundFloor S (-x) with hFn_def
    set Cn : ↥S := roundCeiling S (-x) with hCn_def
    have hFn_val : Fn.val = -C.val := val_roundFloor_neg S x
    have hCn_val : Cn.val = -F.val := val_roundCeiling_neg S x
    -- Distance comparisons under negation.
    have h_dFn : ((-x : ℝ) : EReal) - Fn.val = C.val - ((x : ℝ) : EReal) := by
      rw [hFn_val, coe_neg, sub_eq_add_neg, neg_neg, add_comm, ← sub_eq_add_neg]
    have h_dCn : Cn.val - ((-x : ℝ) : EReal) = ((x : ℝ) : EReal) - F.val := by
      rw [hCn_val, coe_neg, sub_eq_add_neg, neg_neg, add_comm, ← sub_eq_add_neg]
    rw [h_dFn, h_dCn]
    set dF : EReal := ((x : ℝ) : EReal) - F.val
    set dC : EReal := C.val - ((x : ℝ) : EReal)
    rcases lt_trichotomy dF dC with h1 | h1 | h1
    · -- dF < dC: original picks F, negated picks Cn = -F.
      rw [show compare dC dF = .gt from compare_gt_iff_gt.mpr h1,
          show compare dF dC = .lt from compare_lt_iff_lt.mpr h1]
      exact hCn_val
    · -- Tie: both branches use `tieChoice`. Split on the two kinds of tie.
      rw [show compare dC dF = .eq from compare_eq_iff_eq.mpr h1.symm,
          show compare dF dC = .eq from compare_eq_iff_eq.mpr h1]
      show (tieChoice S Fn Cn).val = -(tieChoice S F C).val
      rcases tie_cases S x h1 with hFC | ⟨a, c, hFa, hCc, hac⟩
      · -- F = C: both choices are the common value.
        rw [tieChoice_of_val_eq S F C hFC,
          tieChoice_of_val_eq S Fn Cn (by rw [hFn_val, hCn_val, hFC]), hFn_val, hFC]
      · -- F = a < C = c: the neighboring pairs (a, c) and (−c, −a).
        have hp := mem_neighborPairs_floor_ceil S x hFa hCc hac
        have hq := neg_mem_neighborPairs S hp
        have hT := SymmetricRoundingTarget.tiebreak_neg (S := S) ⟨(a, c), hp⟩ ⟨_, hq⟩ rfl
        rw [tieChoice_of_neighbor S F C ⟨(a, c), hp⟩ hFa.symm hCc.symm,
          tieChoice_of_neighbor S Fn Cn ⟨_, hq⟩ (by rw [hFn_val, hCc, coe_neg])
            (by rw [hCn_val, hFa, coe_neg]), hT]
        cases RoundingTarget.tiebreak (S := S) ⟨(a, c), hp⟩
        · simpa using hCn_val
        · simpa using hFn_val
    · -- dC < dF: original picks C, negated picks Fn = -C.
      rw [show compare dC dF = .lt from compare_lt_iff_lt.mpr h1,
          show compare dF dC = .gt from compare_gt_iff_gt.mpr h1]
      exact hFn_val

end Symmetric

end RoundingTarget

end Azurite
