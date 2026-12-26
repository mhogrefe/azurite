/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzInt.ShiftRoundWithOrdering
public import Azurite.AzInt.Equiv.ShiftRightRound
public import Azurite.AzNat.Equiv.ShiftRoundWithOrdering
public import Azurite.AzNat.Equiv.Mul.ToomEval

/-!
# Correctness of `AzInt.shiftRightRoundWithOrdering`

`AzInt.shiftRightRoundWithOrdering_eq`: the function is the rounded shift of `4z - o` by
`sh + 2` (Malachite's naive form), so `toInt_shiftRightRoundWithOrdering` and
`snd_shiftRightRoundWithOrdering` read it as the rounding of the exact value
`shrOrdArgInt z o / 4`, which `compare_shrOrdArgInt` places on the `o` side of `z`.
-/

@[expose] public section

namespace Azurite
open RoundingTarget

/-- The scaled exact value standing behind the integer `z` with ordering `o`: `4z + 1`,
`4z` or `4z - 1` for `o = .lt`, `.eq`, `.gt`. -/
def shrOrdArgInt (z : ℤ) : Ordering → ℤ
  | .lt => 4 * z + 1
  | .eq => 4 * z
  | .gt => 4 * z - 1

/-- `z` compares with the exact value `shrOrdArgInt z o / 4` as `o` says. -/
theorem compare_shrOrdArgInt (z : ℤ) (o : Ordering) :
    compare (z : ℝ) ((shrOrdArgInt z o : ℝ) / 4) = o := by
  cases o
  · exact compare_lt_iff_lt.mpr (by simp only [shrOrdArgInt]; push_cast; linarith)
  · exact compare_eq_iff_eq.mpr (by simp only [shrOrdArgInt]; push_cast; ring)
  · exact compare_gt_iff_gt.mpr (by simp only [shrOrdArgInt]; push_cast; linarith)

private theorem shrOrdArgInt_natCast (n : ℕ) (o : Ordering) (h : ¬(n = 0 ∧ o = .gt)) :
    shrOrdArgInt n o = (shrOrdArg n o : ℤ) := by
  cases o with
  | lt => simp only [shrOrdArgInt, shrOrdArg]; push_cast; ring
  | eq => simp only [shrOrdArgInt, shrOrdArg]; push_cast; ring
  | gt =>
    have : 1 ≤ n := by simp at h; omega
    simp only [shrOrdArgInt, shrOrdArg]
    rw [Nat.cast_sub (by omega)]; push_cast; ring

private theorem shrOrdArgInt_neg_natCast (n : ℕ) (o : Ordering) (h : ¬(n = 0 ∧ o = .lt)) :
    shrOrdArgInt (-(n : ℤ)) o = -(shrOrdArg n o.swap : ℤ) := by
  cases o <;> simp only [shrOrdArgInt, shrOrdArg, Ordering.swap]
  · have : 1 ≤ n := by simp at h; omega
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  · push_cast; ring
  · push_cast; ring

/-- **Malachite's naive form.** `shiftRightRoundWithOrdering` is the rounded shift of
`4z - o` by `sh + 2`. -/
theorem AzInt.shiftRightRoundWithOrdering_eq (z : AzInt) (sh : ℕ) (mode : RoundingMode)
    (o : Ordering) :
    z.shiftRightRoundWithOrdering sh mode o =
      (AzInt.ofInt (shrOrdArgInt z.toInt o)).shiftRightRound mode (sh + 2) := by
  have hz0 : z.abs.limbs.size = 0 ↔ z.abs.toNat = 0 := (AzNat.toNat_eq_zero_iff _).symm
  unfold shiftRightRoundWithOrdering AzInt.shiftRightRound exactSign
  by_cases hs : (if z.abs.limbs.size = 0 then o != .gt else z.sign) = true
  · -- the exact value is nonnegative
    have hzt : z.toInt = (z.abs.toNat : ℤ) := by
      unfold toInt
      split_ifs with hsg
      · rfl
      · have : z.abs.limbs.size = 0 := by
          by_contra hne; rw [ite_eq_right hne] at hs; exact hsg hs
        rw [hz0.mp this]; simp
    have hng : ¬(z.abs.toNat = 0 ∧ o = .gt) := by
      rintro ⟨h0, rfl⟩
      rw [ite_eq_left (hz0.mpr h0)] at hs; simp at hs
    have hW : shrOrdArgInt z.toInt o = (shrOrdArg z.abs.toNat o : ℤ) := by
      rw [hzt, shrOrdArgInt_natCast _ _ hng]
    rw [ite_eq_left hs, hW, AzNat.shiftRightRoundWithOrdering_eq _ _ _ _ hng]
    simp [ofInt]
  · -- the exact value is negative
    have hzt : z.toInt = -(z.abs.toNat : ℤ) := by
      unfold toInt
      split_ifs with hsg
      · have : z.abs.limbs.size = 0 := by
          by_contra hne; rw [ite_eq_right hne] at hs; exact hs hsg
        rw [hz0.mp this]; simp
      · rfl
    have hng : ¬(z.abs.toNat = 0 ∧ o.swap = .gt) := by
      rintro ⟨h0, ho⟩
      rw [ite_eq_left (hz0.mpr h0)] at hs
      cases o <;> simp_all [Ordering.swap]
    have hnz : z.abs.toNat = 0 → o = .gt := by
      intro h0
      rw [ite_eq_left (hz0.mpr h0)] at hs
      cases o <;> simp_all
    have hpos : 0 < shrOrdArg z.abs.toNat o.swap := by
      cases o with
      | lt =>
        simp only [shrOrdArg, Ordering.swap]
        rcases Nat.eq_zero_or_pos z.abs.toNat with h0 | h0
        · exact absurd (hnz h0) (by simp)
        · omega
      | gt => simp only [shrOrdArg, Ordering.swap]; omega
      | eq =>
        simp only [shrOrdArg, Ordering.swap]
        rcases Nat.eq_zero_or_pos z.abs.toNat with h0 | h0
        · exact absurd (hnz h0) (by simp)
        · omega
    have hW : shrOrdArgInt z.toInt o = -(shrOrdArg z.abs.toNat o.swap : ℤ) := by
      refine hzt ▸ shrOrdArgInt_neg_natCast _ _ ?_
      rintro ⟨h0, rfl⟩; exact absurd (hnz h0) (by simp)
    rw [ite_eq_right hs, hW, AzNat.shiftRightRoundWithOrdering_eq _ _ _ _ hng]
    have hd : decide (0 ≤ -(shrOrdArg z.abs.toNat o.swap : ℤ)) = false := by
      simp only [decide_eq_false_iff_not, not_le, Left.neg_neg_iff, Nat.cast_pos]; exact hpos
    have hne : shrOrdArg z.abs.toNat o.swap ≠ 0 := by omega
    simp [ofInt, hne]

/-- **Correctness of `AzInt.shiftRightRoundWithOrdering` (value).** The result is the rounding
of `x / 2^sh`, where `x = shrOrdArgInt z o / 4` is the exact value behind `z`. -/
theorem AzInt.toInt_shiftRightRoundWithOrdering (z : AzInt) (sh : ℕ) (mode : RoundingMode)
    (o : Ordering) :
    ((((z.shiftRightRoundWithOrdering sh mode o).1.toInt : ℝ)) : EReal) =
      (round intSet mode ((shrOrdArgInt z.toInt o : ℝ) / 4 / 2 ^ sh)).val := by
  rw [shiftRightRoundWithOrdering_eq, ofInt_toInt_shiftRightRound, div_div,
    show (4 : ℝ) * 2 ^ sh = 2 ^ (sh + 2) by rw [pow_add]; ring]

/-- **Correctness of `AzInt.shiftRightRoundWithOrdering` (ordering).** -/
theorem AzInt.snd_shiftRightRoundWithOrdering (z : AzInt) (sh : ℕ) (mode : RoundingMode)
    (o : Ordering) :
    (z.shiftRightRoundWithOrdering sh mode o).2 =
      Ord.compare (((z.shiftRightRoundWithOrdering sh mode o).1.toInt : ℤ) : ℝ)
        ((shrOrdArgInt z.toInt o : ℝ) / 4 / 2 ^ sh) := by
  rw [shiftRightRoundWithOrdering_eq, snd_shiftRightRound, toInt_ofInt, div_div,
    show (4 : ℝ) * 2 ^ sh = 2 ^ (sh + 2) by rw [pow_add]; ring]

/-- **The `Exact` form.** -/
theorem AzInt.shiftRightExactWithOrdering?_eq_some (z : AzInt) (sh : ℕ) (o : Ordering)
    (m : AzInt) :
    z.shiftRightExactWithOrdering? sh o = some m ↔
      o = .eq ∧ m.toInt * 2 ^ sh = z.toInt := by
  unfold shiftRightExactWithOrdering?
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨ho, hm⟩ := (AzNat.shiftRightExactWithOrdering?_eq_some _ _ _ _).mp ha
    refine ⟨ho, ?_⟩
    rw [AzInt.toInt_mkNorm]
    unfold toInt
    split_ifs <;> push_cast [← hm] <;> ring
  · rintro ⟨ho, hm⟩
    refine ⟨m.abs, (AzNat.shiftRightExactWithOrdering?_eq_some _ _ _ _).mpr ⟨ho, ?_⟩, ?_⟩
    · have : m.toInt.natAbs * 2 ^ sh = z.toInt.natAbs := by
        rw [← hm, Int.natAbs_mul]; simp
      unfold toInt at this; split_ifs at this <;> simpa using this
    · rcases Nat.eq_zero_or_pos m.abs.toNat with h0 | hpos
      · have hm0 : m.abs = 0 := AzNat.toNat_injective (by simpa using h0)
        have := m.zero_sign hm0
        cases m; simp_all [mkNorm]
      · have hzs : z.sign = m.sign := by
          unfold toInt at hm
          have hp : (0 : ℤ) < 2 ^ sh := by positivity
          split_ifs at hm with h1 h2 h2 <;> try rw [h1, h2]
          all_goals first | (exfalso; nlinarith) | simp_all
        rw [hzs]
        cases m with
        | mk s a hz =>
          have ha0 : a ≠ 0 := fun h' => by simp [h'] at hpos
          simp [mkNorm, ha0]

end Azurite
