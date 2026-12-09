/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Rounding.IntIcc
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Finite.Lattice

@[expose] public section

/-!
# The extent of a rounding target

Basic facts about how large a `RoundingTarget` must be:

* `top_mem_or_unbounded_above`: `S` contains `+∞` or arbitrarily large reals;
* `bot_mem_or_unbounded_below`: `S` contains `-∞` or arbitrarily small reals;
* `bot_mem_and_top_mem_of_finite`: a finite target contains both `±∞`;
* `three_le_encard`: every target has at least three elements;
* `eq_triple_of_encard_eq_three`: a target with exactly three elements is `{-∞, r, +∞}` for a
  real `r`;
* `exists_encard_eq_three`: the bound is attained (by `{-∞, 0, +∞}`).
-/

namespace Azurite
namespace RoundingTarget

variable (S : Set EReal) [RoundingTarget S]

/-- A rounding target contains `+∞` or arbitrarily large reals. -/
theorem top_mem_or_unbounded_above :
    (⊤ : EReal) ∈ S ∨ ∀ M : ℝ, ∃ r : ℝ, M < r ∧ ((r : ℝ) : EReal) ∈ S := by
  by_cases h : (⊤ : EReal) ∈ S
  · exact Or.inl h
  refine Or.inr fun M => ?_
  obtain ⟨m, ⟨hmS, hm⟩, -⟩ := existsLeastGE (S := S) (M + 1)
  induction m using EReal.rec with
  | bot => exact absurd hm (not_le.mpr (EReal.bot_lt_coe _))
  | coe r => exact ⟨r, by have := EReal.coe_le_coe_iff.mp hm; linarith, hmS⟩
  | top => exact absurd hmS h

/-- A rounding target contains `-∞` or arbitrarily small reals. -/
theorem bot_mem_or_unbounded_below :
    (⊥ : EReal) ∈ S ∨ ∀ M : ℝ, ∃ r : ℝ, r < M ∧ ((r : ℝ) : EReal) ∈ S := by
  by_cases h : (⊥ : EReal) ∈ S
  · exact Or.inl h
  refine Or.inr fun M => ?_
  obtain ⟨m, ⟨hmS, hm⟩, -⟩ := existsGreatestLE (S := S) (M - 1)
  induction m using EReal.rec with
  | bot => exact absurd hmS h
  | coe r => exact ⟨r, by have := EReal.coe_le_coe_iff.mp hm; linarith, hmS⟩
  | top => exact absurd hm (not_le.mpr (EReal.coe_lt_top _))

/-- A finite rounding target contains both `-∞` and `+∞`. -/
theorem bot_mem_and_top_mem_of_finite (hS : S.Finite) :
    (⊥ : EReal) ∈ S ∧ (⊤ : EReal) ∈ S := by
  obtain ⟨B, hB⟩ := (hS.image EReal.toReal).bddAbove
  obtain ⟨C, hC⟩ := (hS.image EReal.toReal).bddBelow
  constructor
  · refine (bot_mem_or_unbounded_below S).resolve_right fun h => ?_
    obtain ⟨r, hr, hrS⟩ := h C
    exact absurd (hC ⟨_, hrS, EReal.toReal_coe r⟩) (not_le.mpr hr)
  · refine (top_mem_or_unbounded_above S).resolve_right fun h => ?_
    obtain ⟨r, hr, hrS⟩ := h B
    exact absurd (hB ⟨_, hrS, EReal.toReal_coe r⟩) (not_le.mpr hr)

/-- The set `{-∞, r, +∞}` has exactly three elements. -/
lemma encard_bot_coe_top (r : ℝ) : ({⊥, ((r : ℝ) : EReal), ⊤} : Set EReal).encard = 3 := by
  rw [Set.encard_insert_of_notMem, Set.encard_pair (EReal.coe_ne_top r)]
  · rfl
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨(EReal.bot_ne_coe r), bot_ne_top⟩

/-- A finite rounding target contains `{-∞, r, +∞}` for some real `r`. -/
lemma exists_triple_subset_of_finite (hS : S.Finite) :
    ∃ r : ℝ, ({⊥, ((r : ℝ) : EReal), ⊤} : Set EReal) ⊆ S := by
  obtain ⟨hbot, htop⟩ := bot_mem_and_top_mem_of_finite S hS
  obtain ⟨r, hr⟩ := existsReal (S := S)
  refine ⟨r, ?_⟩
  rintro e (rfl | rfl | rfl) <;> assumption

/-- Every rounding target has at least three elements. -/
theorem three_le_encard : 3 ≤ S.encard := by
  by_cases hS : S.Finite
  · obtain ⟨r, hr⟩ := exists_triple_subset_of_finite S hS
    exact (encard_bot_coe_top r).symm.le.trans (Set.encard_le_encard hr)
  · rw [Set.Infinite.encard_eq hS]
    exact le_top

/-- A rounding target with exactly three elements is `{-∞, r, +∞}` for a real `r`. -/
theorem eq_triple_of_encard_eq_three (h : S.encard = 3) :
    ∃ r : ℝ, S = {⊥, ((r : ℝ) : EReal), ⊤} := by
  have hS : S.Finite := Set.finite_of_encard_eq_coe h
  obtain ⟨r, hr⟩ := exists_triple_subset_of_finite S hS
  refine ⟨r, (Set.Finite.eq_of_subset_of_encard_le ?_ hr ?_).symm⟩
  · exact hS.subset hr
  · rw [h, encard_bot_coe_top]

/-- `{-∞, 0, +∞}` (the integers in `[0, 0]` with `±∞`) is a rounding target with three
elements, so the bound of `three_le_encard` is attained. -/
theorem exists_encard_eq_three :
    ∃ (T : Set EReal) (_ : RoundingTarget T), T.encard = 3 := by
  have : Fact ((0 : ℤ) ≤ 0) := ⟨le_refl 0⟩
  refine ⟨intIccBotTopSet 0 0, inferInstance, ?_⟩
  have : intIccBotTopSet 0 0 = {⊥, (((0 : ℤ) : ℝ) : EReal), ⊤} := by
    ext e
    simp only [intIccBotTopSet, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h | ⟨z, h0, h1, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl (by rw [le_antisymm h1 h0]))
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨0, le_refl 0, le_refl 0, h.symm⟩)
      · exact Or.inr (Or.inl h)
  rw [this, encard_bot_coe_top]

end RoundingTarget
end Azurite
