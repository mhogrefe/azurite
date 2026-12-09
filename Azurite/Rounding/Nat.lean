/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Rounding.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

/-!
# `ℕ` and `ℕ ∪ {-∞}` as rounding targets

The subset `natSet ⊆ EReal` consisting of (the images of) the naturals is *not* a
`RoundingTarget`: for any negative real `x`, no element of `natSet` is `≤ x`, so
the `existsGreatestLE` condition fails.

Adjoining `⊥ = -∞` restores that condition: `natBotSet = natSet ∪ {⊥}` is a
`RoundingTarget`. Its neighboring pairs are consecutive naturals `(n, n + 1)` (`⊥` is not real),
and the tiebreaker picks the even one, as for `ℤ`.
-/

namespace Azurite
namespace RoundingTarget

/-- The image of `ℕ` in `EReal` (via `ℕ → ℝ → EReal`). -/
def natSet : Set EReal := {e | ∃ n : ℕ, ((n : ℝ) : EReal) = e}

/-- No element of `natSet` is `≤ -1`, so `{s ∈ natSet | s ≤ -1}` has no maximum. -/
theorem not_existsGreatestLE_natSet :
    ¬ ∃ M, IsGreatest {s | s ∈ natSet ∧ s ≤ ((-1 : ℝ) : EReal)} M := by
  rintro ⟨M, ⟨⟨n, hn⟩, hM_le⟩, _⟩
  have h1 : ((n : ℝ) : EReal) ≤ ((-1 : ℝ) : EReal) := hn ▸ hM_le
  have h2 : (n : ℝ) ≤ -1 := by exact_mod_cast h1
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- `natSet` cannot be equipped with a `RoundingTarget` structure: the
`existsGreatestLE` field has no witness at `x = -1`. -/
theorem not_nonempty_roundingTarget_natSet :
    ¬ Nonempty (RoundingTarget natSet) := by
  rintro ⟨inst⟩
  exact not_existsGreatestLE_natSet (inst.existsGreatestLE (-1))

/-- `natSet` together with `⊥ = -∞`: adjoining `⊥` restores `existsGreatestLE` for
negative reals. -/
def natBotSet : Set EReal := {e | e = ⊥ ∨ ∃ n : ℕ, ((n : ℝ) : EReal) = e}

open Classical in
/-- Recover the underlying nat, returning `0` on `⊥`. -/
noncomputable def natBotToNat (a : ↥natBotSet) : ℕ :=
  if h : ∃ n : ℕ, ((n : ℝ) : EReal) = a.val then h.choose else 0

/-- Tiebreaker for `natBotSet`: on consecutive naturals `(n, n + 1)`, select the second exactly
when `n` is odd, i.e. pick the even one. -/
noncomputable def natBotTiebreak (p : NeighborPairs natBotSet) : Bool :=
  !decide (Even ⌊p.val.1⌋)

noncomputable instance natBotRoundingTarget : RoundingTarget natBotSet where
  existsReal := ⟨0, Or.inr ⟨0, by push_cast; rfl⟩⟩
  existsLeastGE x := by
    refine ⟨((⌈x⌉₊ : ℝ) : EReal), ⟨Or.inr ⟨⌈x⌉₊, rfl⟩, ?_⟩, ?_⟩
    · exact_mod_cast Nat.le_ceil x
    · rintro s ⟨hmem, hge⟩
      rcases hmem with rfl | ⟨n, rfl⟩
      · exact absurd hge (not_le_of_gt (EReal.bot_lt_coe x))
      · have : x ≤ (n : ℝ) := by exact_mod_cast hge
        exact_mod_cast Nat.ceil_le.mpr this
  existsGreatestLE x := by
    by_cases hx : 0 ≤ x
    · refine ⟨((⌊x⌋₊ : ℝ) : EReal), ⟨Or.inr ⟨⌊x⌋₊, rfl⟩, ?_⟩, ?_⟩
      · exact_mod_cast Nat.floor_le hx
      · rintro s ⟨hmem, hle⟩
        rcases hmem with rfl | ⟨n, rfl⟩
        · exact bot_le
        · have : (n : ℝ) ≤ x := by exact_mod_cast hle
          exact_mod_cast Nat.le_floor this
    · have hx : x < 0 := lt_of_not_ge hx
      refine ⟨⊥, ⟨Or.inl rfl, bot_le⟩, ?_⟩
      rintro s ⟨hmem, hle⟩
      rcases hmem with rfl | ⟨n, rfl⟩
      · exact le_refl ⊥
      · exfalso
        have h1 : (n : ℝ) ≤ x := by exact_mod_cast hle
        linarith [Nat.cast_nonneg (α := ℝ) n]
  tiebreak := natBotTiebreak

/-- **Ties to even on `natBotSet`**: at a tie between the floor `q` and the ceiling `q + 1`, the
choice is the even one. -/
lemma val_tieChoice_natBot (x : ℝ) (q : ℕ)
    (hF : (roundFloor natBotSet x).val = ((q : ℝ) : EReal))
    (hC : (roundCeiling natBotSet x).val = (((q + 1 : ℕ) : ℝ) : EReal)) :
    (tieChoice natBotSet (roundFloor natBotSet x) (roundCeiling natBotSet x)).val
      = if Even q then ((q : ℝ) : EReal) else (((q + 1 : ℕ) : ℝ) : EReal) := by
  rw [val_tieChoice_floor_ceil _ x hF hC (by push_cast; linarith)]
  show (if (!decide (Even ⌊((q : ℕ) : ℝ)⌋)) = true then _ else _) = _
  rw [Int.floor_natCast]
  by_cases he : Even q
  · have he' : Even (q : ℤ) := (Int.even_natCast q).mpr he
    rw [decide_eq_true he', ite_eq_left_of_eq_true _ _ (eq_true he)]
    rfl
  · have he' : ¬ Even (q : ℤ) := fun h => he ((Int.even_natCast q).mp h)
    rw [decide_eq_false he', ite_eq_right_of_eq_false _ _ (eq_false he)]
    rfl

end RoundingTarget
end Azurite
