/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.Cdf.StripedSigned
public import Azurite.Probability.StripedSignedRange
public import Azurite.Probability.StripedNaturalRange

@[expose] public section

/-!
# CDFs of the striped ranges

`striped_random_unsigned_inclusive_range(a, b, m)` keeps the common top bits of `a` and `b` and
draws the `d = rangeDiffBits a b` low bits from the top down, with a state `(tlo, thi, prev)`
(`stripedRangeStep`).  Its CDF follows the bits of `c` from the top down along the same chain
(`stripedRangeCdfStep`): where `c` has a `0` the chain must take the bit `0`; where `c` has a `1`
it may take the bit `0` (and then every completion is `≤ c`: the whole remaining mass, which is
the bit's factor) or the bit `1` and continue.  So the CDF takes `d` steps
(**`natCdf_stripedUnsignedInclusiveRange`**: `0` below `P = ⌊a/2^d⌋ 2^d`, then
`stripedRangeCdfStep m a b d true true none (c − P)`).

The natural ranges are the same generator (`stripedNaturalInclusiveRange`), and the signed ranges
(`stripedSignedInclusiveRange`) are casts, negations and a fair mixture of two unsigned ranges.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Azurite.Probability

/-- The probability that the generator of `stripedRangeStep` produces `i` low bits `≤ c`, from
the state `(tlo, thi, prev)`. -/
noncomputable def stripedRangeCdfStep (m : ℝ) (a b : ℕ) :
    ℕ → Bool → Bool → Option Bool → ℕ → ℝ
  | 0, _, _, _, _ => 1
  | i + 1, tlo, thi, prev, c =>
    if c < 2 ^ i then
      (if (!(tlo && decide (a / 2 ^ i % 2 = 1))) = true then
        (if (!(tlo && decide (a / 2 ^ i % 2 = 1)) && !(thi && !decide (b / 2 ^ i % 2 = 1))) = true
          then stripedBitFactor m prev false else 1)
        * stripedRangeCdfStep m a b i (tlo && (false == decide (a / 2 ^ i % 2 = 1)))
            (thi && (false == decide (b / 2 ^ i % 2 = 1)))
            (if (!(tlo && decide (a / 2 ^ i % 2 = 1))
                && !(thi && !decide (b / 2 ^ i % 2 = 1))) = true then some false else none) c
      else 0)
    else
      (if (!(tlo && decide (a / 2 ^ i % 2 = 1))) = true then
        (if (!(tlo && decide (a / 2 ^ i % 2 = 1)) && !(thi && !decide (b / 2 ^ i % 2 = 1))) = true
          then stripedBitFactor m prev false else 1)
      else 0) +
      (if (!(thi && !decide (b / 2 ^ i % 2 = 1))) = true then
        (if (!(tlo && decide (a / 2 ^ i % 2 = 1)) && !(thi && !decide (b / 2 ^ i % 2 = 1))) = true
          then stripedBitFactor m prev true else 1)
        * stripedRangeCdfStep m a b i (tlo && (true == decide (a / 2 ^ i % 2 = 1)))
            (thi && (true == decide (b / 2 ^ i % 2 = 1)))
            (if (!(tlo && decide (a / 2 ^ i % 2 = 1))
                && !(thi && !decide (b / 2 ^ i % 2 = 1))) = true then some true else none)
            (c - 2 ^ i)
      else 0)

namespace StripedRange

variable {m : ℝ} {a b : ℕ}

/-- **The cumulative probabilities of the chain** are `stripedRangeCdfStep`. -/
theorem sum_step_le : ∀ (i : ℕ) (tlo thi : Bool) (prev : Option Bool) (c : ℕ),
    (tlo = true → thi = true → a % 2 ^ i ≤ b % 2 ^ i) →
    ∑ x ∈ range (min (c + 1) (2 ^ i)), stripedRangeStep m a b i tlo thi prev x =
      stripedRangeCdfStep m a b i tlo thi prev c
  | 0, _, _, _, c, _ => by
    rw [pow_zero, min_eq_right (by omega), sum_range_one, stripedRangeStep, stripedRangeCdfStep]
  | i + 1, tlo, thi, prev, c, hinv => by
    have ha := mod_succ a i
    have hb := mod_succ b i
    have hα := Nat.mod_two_eq_zero_or_one (a / 2 ^ i)
    have hβ := Nat.mod_two_eq_zero_or_one (b / 2 ^ i)
    have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
    have hamod := Nat.mod_lt a hpos
    have hbmod := Nat.mod_lt b hpos
    have inv0 : (!(tlo && decide (a / 2 ^ i % 2 = 1))) = true →
        (tlo && (false == decide (a / 2 ^ i % 2 = 1))) = true →
        (thi && (false == decide (b / 2 ^ i % 2 = 1))) = true → a % 2 ^ i ≤ b % 2 ^ i := by
      intro _ h1 h2
      have h1' : tlo = true ∧ a / 2 ^ i % 2 ≠ 1 := by simpa using h1
      have h2' : thi = true ∧ b / 2 ^ i % 2 ≠ 1 := by simpa using h2
      have := hinv h1'.1 h2'.1
      have e1 : a / 2 ^ i % 2 = 0 := by omega
      have e2 : b / 2 ^ i % 2 = 0 := by omega
      rw [e1, mul_zero, add_zero] at ha
      rw [e2, mul_zero, add_zero] at hb
      omega
    have inv1 : (!(thi && !decide (b / 2 ^ i % 2 = 1))) = true →
        (tlo && (true == decide (a / 2 ^ i % 2 = 1))) = true →
        (thi && (true == decide (b / 2 ^ i % 2 = 1))) = true → a % 2 ^ i ≤ b % 2 ^ i := by
      intro _ h1 h2
      have h1' : tlo = true ∧ a / 2 ^ i % 2 = 1 := by simpa using h1
      have h2' : thi = true ∧ b / 2 ^ i % 2 = 1 := by simpa using h2
      have := hinv h1'.1 h2'.1
      rw [h1'.2, mul_one] at ha
      rw [h2'.2, mul_one] at hb
      omega
    rw [stripedRangeCdfStep]
    by_cases hc : c < 2 ^ i
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), min_eq_left (by rw [pow_succ]; omega),
        sum_congr rfl (fun x hx => step_low tlo thi prev (by have := mem_range.1 hx; omega))]
      generalize hF0 : (!(tlo && decide (a / 2 ^ i % 2 = 1))) = F0 at inv0 ⊢
      cases F0
      · simp only [Bool.false_eq_true, ↓reduceIte, sum_const_zero]
      · simp only [↓reduceIte]
        rw [← mul_sum, ← sum_step_le i _ _ _ c (inv0 rfl), min_eq_left (by omega)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc),
        show min (c + 1) (2 ^ (i + 1)) = 2 ^ i + min (c - 2 ^ i + 1) (2 ^ i) by
          rw [pow_succ]; omega,
        sum_range_add,
        sum_congr rfl (fun x hx => step_low tlo thi prev (mem_range.1 hx)),
        sum_congr rfl (fun x _ => step_high tlo thi prev x)]
      generalize hF0 : (!(tlo && decide (a / 2 ^ i % 2 = 1))) = F0 at inv0 ⊢
      generalize hF1 : (!(thi && !decide (b / 2 ^ i % 2 = 1))) = F1 at inv1 ⊢
      congr 1
      · cases F0
        · simp only [Bool.false_eq_true, ↓reduceIte, sum_const_zero]
        · simp only [↓reduceIte]
          rw [← mul_sum, sum_step i _ _ _ (inv0 rfl), mul_one]
      · cases F1
        · simp only [Bool.false_eq_true, ↓reduceIte, sum_const_zero]
        · simp only [↓reduceIte]
          rw [← mul_sum, ← sum_step_le i _ _ _ (c - 2 ^ i) (inv1 rfl)]

/-- Suffixes beyond `2^d` have probability `0`. -/
theorem suffix_real_singleton_of_ge (hm : 1 < m) {s : ℕ} (hs : 2 ^ rangeDiffBits a b ≤ s) :
    (stripedRangeSuffix a b m).real {s} = 0 := by
  rw [← integral_indicator_one (measurableSet_singleton _), suffix_integral_eq hm]
  refine sum_eq_zero fun t ht => ?_
  rw [Set.indicator_of_notMem (by
    simp only [Set.mem_singleton_iff]; have := mem_range.1 ht; omega), mul_zero]

end StripedRange

namespace Cdf

open StripedRange

variable {m : ℝ}

/-- **`stripedUnsignedInclusiveRange a b m`** (`striped_random_unsigned_inclusive_range`,
`a ≤ b`): with `d = rangeDiffBits a b` and `P = ⌊a/2^d⌋ 2^d`, `0` below `P` and
`stripedRangeCdfStep m a b d true true none (c − P)` from `P` on. -/
theorem natCdf_stripedUnsignedInclusiveRange (hm : 1 < m) {a b : ℕ} (hab : a ≤ b) (c : ℕ) :
    natCdf (stripedUnsignedInclusiveRange a b m) c =
      if c < a / 2 ^ rangeDiffBits a b * 2 ^ rangeDiffBits a b then 0
      else stripedRangeCdfStep m a b (rangeDiffBits a b) true true none
        (c - a / 2 ^ rangeDiffBits a b * 2 ^ rangeDiffBits a b) := by
  rw [stripedUnsignedInclusiveRange, natCdf_map_add]
  split_ifs with h
  · rfl
  · rw [natCdf_eq_sum]
    set k := c - a / 2 ^ rangeDiffBits a b * 2 ^ rangeDiffBits a b
    rw [← sum_step_le _ _ _ _ k (fun _ _ => mod_diffBits_le hab)]
    have hsplit : ∑ x ∈ range (k + 1), (stripedRangeSuffix a b m).real {x} =
        ∑ x ∈ range (min (k + 1) (2 ^ rangeDiffBits a b)), (stripedRangeSuffix a b m).real {x} := by
      rcases le_total (k + 1) (2 ^ rangeDiffBits a b) with h' | h'
      · rw [min_eq_left h']
      · rw [min_eq_right h', ← Finset.sum_range_add_sum_Ico _ h',
          sum_eq_zero (s := Ico (2 ^ rangeDiffBits a b) (k + 1))
            (fun t ht => suffix_real_singleton_of_ge hm (by
            have := (Finset.mem_Ico.1 ht).1; omega)), add_zero]
    rw [hsplit]
    exact sum_congr rfl fun t ht => suffix_real_singleton hm (by
      have := mem_range.1 ht; omega)

/-- **`stripedUnsignedRange a b m`** (`striped_random_unsigned_range`, `a < b`): the inclusive
range on `[a, b − 1]`. -/
theorem natCdf_stripedUnsignedRange (hm : 1 < m) {a b : ℕ} (hab : a < b) (c : ℕ) :
    natCdf (stripedUnsignedRange a b m) c =
      if c < a / 2 ^ rangeDiffBits a (b - 1) * 2 ^ rangeDiffBits a (b - 1) then 0
      else stripedRangeCdfStep m a (b - 1) (rangeDiffBits a (b - 1)) true true none
        (c - a / 2 ^ rangeDiffBits a (b - 1) * 2 ^ rangeDiffBits a (b - 1)) :=
  natCdf_stripedUnsignedInclusiveRange hm (by omega) c

/-- **`stripedNaturalInclusiveRange a b m`** (`striped_random_natural_inclusive_range`). -/
theorem natCdf_stripedNaturalInclusiveRange (hm : 1 < m) {a b : ℕ} (hab : a ≤ b) (c : ℕ) :
    natCdf (stripedNaturalInclusiveRange a b m) c =
      if c < a / 2 ^ rangeDiffBits a b * 2 ^ rangeDiffBits a b then 0
      else stripedRangeCdfStep m a b (rangeDiffBits a b) true true none
        (c - a / 2 ^ rangeDiffBits a b * 2 ^ rangeDiffBits a b) :=
  natCdf_stripedUnsignedInclusiveRange hm hab c

/-- **`stripedNaturalRange a b m`** (`striped_random_natural_range`, `a < b`). -/
theorem natCdf_stripedNaturalRange (hm : 1 < m) {a b : ℕ} (hab : a < b) (c : ℕ) :
    natCdf (stripedNaturalRange a b m) c =
      if c < a / 2 ^ rangeDiffBits a (b - 1) * 2 ^ rangeDiffBits a (b - 1) then 0
      else stripedRangeCdfStep m a (b - 1) (rangeDiffBits a (b - 1)) true true none
        (c - a / 2 ^ rangeDiffBits a (b - 1) * 2 ^ rangeDiffBits a (b - 1)) :=
  natCdf_stripedUnsignedInclusiveRange hm (by omega) c

/-! ### Signed ranges -/

/-- **`stripedSignedInclusiveRange a b m`** (`striped_random_signed_inclusive_range`, `a ≤ b`), in
terms of the unsigned range CDFs `F[x, y]`: for `0 ≤ a`, `F[a, b](c)` from `0` on; for `b < 0`,
`1 − F[−b, −a](−c − 1)`; otherwise the fair mixture `(F[0, b](c) + 1 − F[1, −a](−c − 1))/2`
(with `F(k) = 0` for `k < 0`). -/
theorem intCdf_stripedSignedInclusiveRange (hm : 1 < m) {a b : ℤ} (hab : a ≤ b) (c : ℤ) :
    intCdf (stripedSignedInclusiveRange a b m) c =
      if 0 ≤ a then
        (if c < 0 then 0 else natCdf (stripedUnsignedInclusiveRange a.toNat b.toNat m) c.toNat)
      else if b < 0 then
        (if 0 ≤ c then 1
          else 1 - natCdf (stripedUnsignedInclusiveRange (-b).toNat (-a).toNat m) (-c - 1).toNat)
      else ((if c < 0 then 0 else natCdf (stripedUnsignedInclusiveRange 0 b.toNat m) c.toNat) +
        (if 0 ≤ c then 1
          else 1 - natCdf (stripedUnsignedInclusiveRange 1 (-a).toNat m) (-c - 1).toNat)) / 2 := by
  unfold stripedSignedInclusiveRange
  by_cases ha : 0 ≤ a
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ha), ite_eq_left_of_eq_true _ _ (eq_true ha),
      intCdf_map_natCast]
  rw [ite_eq_right_of_eq_false _ _ (eq_false ha), ite_eq_right_of_eq_false _ _ (eq_false ha)]
  by_cases hb : b < 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hb), ite_eq_left_of_eq_true _ _ (eq_true hb)]
    have := isProbabilityMeasure (m := m) (a := (-b).toNat) (b := (-a).toNat) hm (by omega)
    exact intCdf_map_neg_natCast _ c
  rw [ite_eq_right_of_eq_false _ _ (eq_false hb), ite_eq_right_of_eq_false _ _ (eq_false hb)]
  have := isProbabilityMeasure (m := m) (a := 1) (b := (-a).toNat) hm (by omega)
  have := isProbabilityMeasure (m := m) (a := 0) (b := b.toNat) hm (by omega)
  have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) •
      (stripedUnsignedInclusiveRange 0 b.toNat m).map (Nat.cast : ℕ → ℤ)) :=
    ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
  have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) •
      (stripedUnsignedInclusiveRange 1 (-a).toNat m).map fun n : ℕ => -(n : ℤ)) :=
    ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
  rw [intCdf_add, intCdf_smul, intCdf_smul, intCdf_map_natCast, intCdf_map_neg_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

/-- **`stripedSignedRange a b m`** (`striped_random_signed_range`, `a < b`): the inclusive range
on `[a, b − 1]`. -/
theorem intCdf_stripedSignedRange (a b c : ℤ) :
    intCdf (stripedSignedRange a b m) c = intCdf (stripedSignedInclusiveRange a (b - 1) m) c :=
  rfl

end Cdf

end Azurite.Probability
