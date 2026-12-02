/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzNat.Average
public import Azurite.AzNat.Equiv.SumProduct
public import Azurite.AzNat.Equiv.DivRound

@[expose] public section

/-!
# Correctness of `average` and `averageRound`

For a nonempty list the result is the rounding of the exact mean `(∑ l) / |l|` (as a real) to a
natural number in the given mode (`averageRound_spec`, against `natBotSet` as for `divRound`),
and the `Ordering` compares it with the mean; `average_spec` is the nearest mode.
-/

namespace Azurite.AzNat

open Azurite.RoundingTarget

/-- The average exists exactly for nonempty lists. -/
theorem averageRound_isSome (l : List AzNat) (mode : RoundingMode) :
    (averageRound l mode).isSome ↔ l ≠ [] := by
  unfold averageRound
  cases l <;> simp

/-- The average exists exactly for nonempty lists. -/
theorem average_isSome (l : List AzNat) : (average l).isSome ↔ l ≠ [] := by
  rw [average, Option.isSome_map, averageRound_isSome]

/-- **Correctness of `averageRound`**: the rounding of the exact mean in `mode`, with the
comparison of the rounded value and the mean. -/
theorem averageRound_spec {l : List AzNat} {mode : RoundingMode} {r : AzNat × Ordering}
    (h : averageRound l mode = some r) :
    ((r.1.toNat : ℕ) : EReal) =
        (round natBotSet mode (((l.map toNat).sum : ℝ) / (l.length : ℝ))).val ∧
      r.2 = Ord.compare ((r.1.toNat : ℕ) : ℝ) (((l.map toNat).sum : ℝ) / (l.length : ℝ)) := by
  unfold averageRound at h
  cases l with
  | nil => simp at h
  | cons a t =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    have hy : 0 < (ofNat (a :: t).length).toNat := by rw [toNat_ofNat]; simp
    have hv := toNat_divRound (sum (a :: t)) (ofNat (a :: t).length) mode hy
    have ho := snd_divRound (sum (a :: t)) (ofNat (a :: t).length) mode hy
    rw [toNat_sum, toNat_ofNat] at hv ho
    exact ⟨hv, ho⟩

/-- **Correctness of `average`**: the exact mean rounded to nearest, ties to even. -/
theorem average_spec {l : List AzNat} {a : AzNat} (h : average l = some a) :
    ((a.toNat : ℕ) : EReal) =
      (round natBotSet .Nearest (((l.map toNat).sum : ℝ) / (l.length : ℝ))).val := by
  unfold average at h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (averageRound_spec hr).1

end Azurite.AzNat
