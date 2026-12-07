/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.StripedSignedSpecialCases
public import Azurite.Probability.StripedUnsigneds

@[expose] public section

/-!
# The striped distribution on a range of unsigned values

Malachite's `striped_random_unsigned_inclusive_range(a, b, m)` (`a ≤ b`) and
`striped_random_unsigned_range(a, b, m)` (the same on `[a, b − 1]`).

**The generator.** Let `d = rangeDiffBits a b` be the number of low bits in which `a` and `b`
can differ (the least `d` with `⌊a/2^d⌋ = ⌊b/2^d⌋`, the bit length of `a xor b`). The bits above
are the common prefix; the `d` low bits are produced from the top down. A bit is **forced**
when only one value keeps the number in `[a, b]`: while the bits so far equal those of `a`, a
`1` bit of `a` forces a `1`; while they equal those of `b`, a `0` bit of `b` forces a `0`. A
**free** bit repeats the previous bit with probability `1 − 1/m` and differs with `1/m` — but
it is a fair coin when it is the first bit or **when the previous bit was forced**: the
generator restarts the bit source's block there (its `set_previous_bit` call has no effect after
`end_block`). `stripedRangeStep` is this process and `stripedRangeMeasure` its distribution.

**Results.**

* The weights sum to `1` (`sum_step`, `isProbabilityMeasure`) and vanish outside `[a, b]`
  (`step_eq_zero_of_lt`, `step_eq_zero_of_gt`).
* `a = b`: the point mass at `a` (`eq_dirac`).
* **Aligned blocks** `[P · 2^n, P · 2^n + 2^n − 1]`: no bit is ever forced, and the
  distribution is `stripedBits n m` shifted by `P · 2^n` (`aligned_eq`); so the mean is
  `P · 2^n + (2^n − 1)/2` and the central moments are those of `stripedBits n m`
  (`aligned_mean_eq`, `aligned_centralMoment_eq`), with their closed forms. In particular the
  full range `[0, 2^W − 1]` is `stripedUnsigneds W m` (`full_eq`).
* **The medians**, for every `a < b`: the top differing bit is a fair coin, so with
  `c = ⌊a/2^d⌋ 2^d + 2^(d−1)` the values below `c` have probability `1/2`
  (`measureReal_lt_split`), and the medians are exactly the reals in `[c − 1, c]`
  (`isMedian_iff`).

For a general range the mean and the higher moments depend on the bit patterns of `a` and `b`
and have no closed form in `a` and `b`; they are sums over the bits of `a` and `b`
(`Azurite.Probability.StripedUnsignedRangeMoments`: `integral_eq_sums`, `mean_eq`,
`variance_eq`).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Azurite.Probability

theorem exists_div_two_pow_eq (a b : ℕ) : ∃ d, a / 2 ^ d = b / 2 ^ d :=
  ⟨max a b, by
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_right (by norm_num) (le_max_left a b))),
      Nat.div_eq_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self
        (Nat.pow_le_pow_right (by norm_num) (le_max_right a b)))]⟩

/-- The number of low bits in which `a` and `b` can differ: the least `d` with
`⌊a/2^d⌋ = ⌊b/2^d⌋` (the bit length of `a xor b`). -/
def rangeDiffBits (a b : ℕ) : ℕ := Nat.find (exists_div_two_pow_eq a b)

/-- The probability of a free bit `c`: fair when there is no previous free bit, otherwise
`1 − 1/m` to repeat the previous bit and `1/m` to differ. -/
noncomputable def stripedBitFactor (m : ℝ) (prev : Option Bool) (c : Bool) : ℝ :=
  match prev with
  | none => 1 / 2
  | some pb => if c = pb then 1 - 1 / m else 1 / m

/-- The probability that the generator produces the `i` low bits `x < 2^i`, from the state
`(tlo, thi, prev)`: `tlo` (`thi`) says that the bits so far equal those of `a` (`b`), and `prev`
is the previous bit if it was free. -/
noncomputable def stripedRangeStep (m : ℝ) (a b : ℕ) : ℕ → Bool → Bool → Option Bool → ℕ → ℝ
  | 0, _, _, _, _ => 1
  | i + 1, tlo, thi, prev, x =>
    if (if decide (2 ^ i ≤ x) then !(thi && !decide (b / 2 ^ i % 2 = 1))
        else !(tlo && decide (a / 2 ^ i % 2 = 1))) = true then
      (if (!(tlo && decide (a / 2 ^ i % 2 = 1)) && !(thi && !decide (b / 2 ^ i % 2 = 1))) = true
          then stripedBitFactor m prev (decide (2 ^ i ≤ x)) else 1)
        * stripedRangeStep m a b i (tlo && (decide (2 ^ i ≤ x) == decide (a / 2 ^ i % 2 = 1)))
            (thi && (decide (2 ^ i ≤ x) == decide (b / 2 ^ i % 2 = 1)))
            (if (!(tlo && decide (a / 2 ^ i % 2 = 1))
                && !(thi && !decide (b / 2 ^ i % 2 = 1))) = true
              then some (decide (2 ^ i ≤ x)) else none)
            (if decide (2 ^ i ≤ x) then x - 2 ^ i else x)
    else 0

/-- The distribution of the `d = rangeDiffBits a b` low bits. -/
noncomputable def stripedRangeSuffix (a b : ℕ) (m : ℝ) : Measure ℕ :=
  ∑ s ∈ range (2 ^ rangeDiffBits a b),
    ENNReal.ofReal (stripedRangeStep m a b (rangeDiffBits a b) true true none s)
      • Measure.dirac s

/-- Malachite's `striped_random_unsigned_inclusive_range(a, b, m)`, for `a ≤ b`: the common
prefix of `a` and `b` followed by the low bits of `stripedRangeSuffix`. -/
noncomputable def stripedUnsignedInclusiveRange (a b : ℕ) (m : ℝ) : Measure ℕ :=
  (stripedRangeSuffix a b m).map fun y =>
    y + a / 2 ^ rangeDiffBits a b * 2 ^ rangeDiffBits a b

/-- Malachite's `striped_random_unsigned_range(a, b, m)`, for `a < b`: the values in
`[a, b − 1]`. -/
noncomputable def stripedUnsignedRange (a b : ℕ) (m : ℝ) : Measure ℕ :=
  stripedUnsignedInclusiveRange a (b - 1) m

namespace StripedRange

variable {m : ℝ} {a b : ℕ}

theorem factor_add (prev : Option Bool) :
    stripedBitFactor m prev false + stripedBitFactor m prev true = 1 := by
  rcases prev with _ | pb
  · norm_num [stripedBitFactor]
  · cases pb <;> simp [stripedBitFactor]

theorem factor_pos (hm : 1 < m) (prev : Option Bool) (c : Bool) :
    0 < stripedBitFactor m prev c := by
  have h1 := StripedBits.one_div_pos' hm
  have h2 := StripedBits.one_div_lt_one hm
  rcases prev with _ | pb
  · norm_num [stripedBitFactor]
  · simp only [stripedBitFactor]
    split_ifs <;> linarith

/-- The step at a number with top bit `0`. -/
theorem step_low {i : ℕ} (tlo thi : Bool) (prev : Option Bool) {x : ℕ} (hx : x < 2 ^ i) :
    stripedRangeStep m a b (i + 1) tlo thi prev x
      = if (!(tlo && decide (a / 2 ^ i % 2 = 1))) = true then
          (if (!(tlo && decide (a / 2 ^ i % 2 = 1))
              && !(thi && !decide (b / 2 ^ i % 2 = 1))) = true
            then stripedBitFactor m prev false else 1)
          * stripedRangeStep m a b i (tlo && (false == decide (a / 2 ^ i % 2 = 1)))
              (thi && (false == decide (b / 2 ^ i % 2 = 1)))
              (if (!(tlo && decide (a / 2 ^ i % 2 = 1))
                  && !(thi && !decide (b / 2 ^ i % 2 = 1))) = true
                then some false else none) x
        else 0 := by
  have hc : decide (2 ^ i ≤ x) = false := by simpa using hx
  rw [stripedRangeStep]
  simp only [hc, Bool.false_eq_true, ↓reduceIte]

/-- The step at a number with top bit `1`. -/
theorem step_high {i : ℕ} (tlo thi : Bool) (prev : Option Bool) (x : ℕ) :
    stripedRangeStep m a b (i + 1) tlo thi prev (2 ^ i + x)
      = if (!(thi && !decide (b / 2 ^ i % 2 = 1))) = true then
          (if (!(tlo && decide (a / 2 ^ i % 2 = 1))
              && !(thi && !decide (b / 2 ^ i % 2 = 1))) = true
            then stripedBitFactor m prev true else 1)
          * stripedRangeStep m a b i (tlo && (true == decide (a / 2 ^ i % 2 = 1)))
              (thi && (true == decide (b / 2 ^ i % 2 = 1)))
              (if (!(tlo && decide (a / 2 ^ i % 2 = 1))
                  && !(thi && !decide (b / 2 ^ i % 2 = 1))) = true
                then some true else none) x
        else 0 := by
  have hc : decide (2 ^ i ≤ 2 ^ i + x) = true := by simp
  rw [stripedRangeStep]
  simp only [hc, ↓reduceIte, Nat.add_sub_cancel_left]

theorem mod_succ (a i : ℕ) : a % 2 ^ (i + 1) = a % 2 ^ i + 2 ^ i * (a / 2 ^ i % 2) :=
  Nat.mod_pow_succ

/-- **The probabilities sum to `1`**, from every state in which `[a, b]` is not empty. -/
theorem sum_step : ∀ (i : ℕ) (tlo thi : Bool) (prev : Option Bool),
    (tlo = true → thi = true → a % 2 ^ i ≤ b % 2 ^ i) →
    ∑ x ∈ range (2 ^ i), stripedRangeStep m a b i tlo thi prev x = 1
  | 0, _, _, _, _ => by simp [stripedRangeStep]
  | i + 1, tlo, thi, prev, hinv => by
    rw [show 2 ^ (i + 1) = 2 ^ i + 2 ^ i by ring, sum_range_add,
      sum_congr rfl (fun x hx => step_low tlo thi prev (mem_range.mp hx)),
      sum_congr rfl (fun x _ => step_high tlo thi prev x)]
    have ha := mod_succ a i
    have hb := mod_succ b i
    have hα := Nat.mod_two_eq_zero_or_one (a / 2 ^ i)
    have hβ := Nat.mod_two_eq_zero_or_one (b / 2 ^ i)
    have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
    have hamod := Nat.mod_lt a hpos
    have hbmod := Nat.mod_lt b hpos
    have key0 : (!(tlo && decide (a / 2 ^ i % 2 = 1))) = true → ∀ pv,
        ∑ x ∈ range (2 ^ i), stripedRangeStep m a b i
          (tlo && (false == decide (a / 2 ^ i % 2 = 1)))
          (thi && (false == decide (b / 2 ^ i % 2 = 1))) pv x = 1 := by
      intro _ pv
      refine sum_step i _ _ pv fun h1 h2 => ?_
      have h1' : tlo = true ∧ a / 2 ^ i % 2 ≠ 1 := by simpa using h1
      have h2' : thi = true ∧ b / 2 ^ i % 2 ≠ 1 := by simpa using h2
      have := hinv h1'.1 h2'.1
      have e1 : a / 2 ^ i % 2 = 0 := by omega
      have e2 : b / 2 ^ i % 2 = 0 := by omega
      rw [e1, mul_zero, add_zero] at ha
      rw [e2, mul_zero, add_zero] at hb
      omega
    have key1 : (!(thi && !decide (b / 2 ^ i % 2 = 1))) = true → ∀ pv,
        ∑ x ∈ range (2 ^ i), stripedRangeStep m a b i
          (tlo && (true == decide (a / 2 ^ i % 2 = 1)))
          (thi && (true == decide (b / 2 ^ i % 2 = 1))) pv x = 1 := by
      intro _ pv
      refine sum_step i _ _ pv fun h1 h2 => ?_
      have h1' : tlo = true ∧ a / 2 ^ i % 2 = 1 := by simpa using h1
      have h2' : thi = true ∧ b / 2 ^ i % 2 = 1 := by simpa using h2
      have := hinv h1'.1 h2'.1
      rw [h1'.2, mul_one] at ha
      rw [h2'.2, mul_one] at hb
      omega
    have kneg : ¬((!(tlo && decide (a / 2 ^ i % 2 = 1))) = false
        ∧ (!(thi && !decide (b / 2 ^ i % 2 = 1))) = false) := by
      rintro ⟨h1, h2⟩
      have h1' : tlo = true ∧ a / 2 ^ i % 2 = 1 := by simpa using h1
      have h2' : thi = true ∧ b / 2 ^ i % 2 ≠ 1 := by simpa using h2
      have := hinv h1'.1 h2'.1
      have e2 : b / 2 ^ i % 2 = 0 := by omega
      rw [h1'.2, mul_one] at ha
      rw [e2, mul_zero, add_zero] at hb
      omega
    generalize hF0 : (!(tlo && decide (a / 2 ^ i % 2 = 1))) = F0 at key0 kneg ⊢
    generalize hF1 : (!(thi && !decide (b / 2 ^ i % 2 = 1))) = F1 at key1 kneg ⊢
    cases F0 <;> cases F1
    · exact absurd ⟨rfl, rfl⟩ kneg
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, sum_const_zero, zero_add,
        one_mul]
      exact key1 rfl _
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, sum_const_zero, add_zero,
        one_mul]
      exact key0 rfl _
    · simp only [↓reduceIte, Bool.and_self, ← mul_sum]
      rw [key0 rfl, key1 rfl, mul_one, mul_one, factor_add]

/-! ### Support and positivity -/

theorem step_nonneg (hm : 1 < m) : ∀ (i : ℕ) (tlo thi : Bool) (prev : Option Bool) (x : ℕ),
    0 ≤ stripedRangeStep m a b i tlo thi prev x
  | 0, _, _, _, _ => by rw [stripedRangeStep]; norm_num
  | i + 1, tlo, thi, prev, x => by
    rw [stripedRangeStep]
    split_ifs <;> first
      | exact le_rfl
      | exact mul_nonneg (factor_pos hm _ _).le (step_nonneg hm i _ _ _ _)
      | exact mul_nonneg zero_le_one (step_nonneg hm i _ _ _ _)

/-- **The support**: a suffix of nonzero probability respects the bounds that are still
active. -/
theorem step_support : ∀ (i : ℕ) (tlo thi : Bool) (prev : Option Bool) (x : ℕ), x < 2 ^ i →
    stripedRangeStep m a b i tlo thi prev x ≠ 0 →
      (tlo = true → a % 2 ^ i ≤ x) ∧ (thi = true → x ≤ b % 2 ^ i)
  | 0, _, _, _, x, hx, _ => by
    simp only [pow_zero, Nat.mod_one] at hx ⊢
    omega
  | i + 1, tlo, thi, prev, x, hx, hne => by
    have ha := mod_succ a i
    have hb := mod_succ b i
    have hα := Nat.mod_two_eq_zero_or_one (a / 2 ^ i)
    have hβ := Nat.mod_two_eq_zero_or_one (b / 2 ^ i)
    have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
    have hamod := Nat.mod_lt a hpos
    have hbmod := Nat.mod_lt b hpos
    have h2 : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by ring
    by_cases hlt : x < 2 ^ i
    · rw [step_low tlo thi prev hlt] at hne
      by_cases hF : (!(tlo && decide (a / 2 ^ i % 2 = 1))) = true
      · rw [ite_eq_left hF] at hne
        have ih := step_support i _ _ _ x hlt (right_ne_zero_of_mul hne)
        refine ⟨fun ht => ?_, fun ht => ?_⟩
        · have e1 : a / 2 ^ i % 2 ≠ 1 := by simpa [ht] using hF
          have e0 : a / 2 ^ i % 2 = 0 := by omega
          have := ih.1 (by simp [ht, e0])
          rw [e0, mul_zero, add_zero] at ha
          omega
        · rcases hβ with e | e
          · have := ih.2 (by simp [ht, e])
            rw [e, mul_zero, add_zero] at hb
            omega
          · rw [e, mul_one] at hb
            omega
      · rw [ite_eq_right hF] at hne
        exact absurd rfl hne
    · obtain ⟨y, rfl⟩ : ∃ y, x = 2 ^ i + y := ⟨x - 2 ^ i, by omega⟩
      have hy : y < 2 ^ i := by omega
      rw [step_high tlo thi prev y] at hne
      by_cases hF : (!(thi && !decide (b / 2 ^ i % 2 = 1))) = true
      · rw [ite_eq_left hF] at hne
        have ih := step_support i _ _ _ y hy (right_ne_zero_of_mul hne)
        refine ⟨fun ht => ?_, fun ht => ?_⟩
        · rcases hα with e | e
          · rw [e, mul_zero, add_zero] at ha
            omega
          · have := ih.1 (by simp [ht, e])
            rw [e, mul_one] at ha
            omega
        · have e1 : b / 2 ^ i % 2 = 1 := by simpa [ht] using hF
          have := ih.2 (by simp [ht, e1])
          rw [e1, mul_one] at hb
          omega
      · rw [ite_eq_right hF] at hne
        exact absurd rfl hne

/-- The all-ones suffix has positive probability when the upper bound is not active. -/
theorem step_ones_pos (hm : 1 < m) : ∀ (i : ℕ) (tlo : Bool) (prev : Option Bool),
    0 < stripedRangeStep m a b i tlo false prev (2 ^ i - 1)
  | 0, _, _ => by rw [stripedRangeStep]; norm_num
  | i + 1, tlo, prev => by
    have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
    rw [show 2 ^ (i + 1) - 1 = 2 ^ i + (2 ^ i - 1) by rw [pow_succ]; omega, step_high]
    simp only [Bool.false_and, Bool.not_false, ↓reduceIte]
    refine mul_pos ?_ (step_ones_pos hm i _ _)
    split_ifs
    · exact factor_pos hm _ _
    · norm_num

/-- The zero suffix has positive probability when the lower bound is not active. -/
theorem step_zero_pos (hm : 1 < m) : ∀ (i : ℕ) (thi : Bool) (prev : Option Bool),
    0 < stripedRangeStep m a b i false thi prev 0
  | 0, _, _ => by rw [stripedRangeStep]; norm_num
  | i + 1, thi, prev => by
    rw [step_low false thi prev (Nat.two_pow_pos i)]
    simp only [Bool.false_and, Bool.not_false, ↓reduceIte]
    refine mul_pos ?_ (step_zero_pos hm i _ _)
    split_ifs
    · exact factor_pos hm _ _
    · norm_num

/-! ### The top differing bit -/

theorem div_diffBits (a b : ℕ) : a / 2 ^ rangeDiffBits a b = b / 2 ^ rangeDiffBits a b :=
  Nat.find_spec (exists_div_two_pow_eq a b)

theorem mod_diffBits_le (hab : a ≤ b) :
    a % 2 ^ rangeDiffBits a b ≤ b % 2 ^ rangeDiffBits a b := by
  have h1 := Nat.div_add_mod a (2 ^ rangeDiffBits a b)
  have h2 := Nat.div_add_mod b (2 ^ rangeDiffBits a b)
  rw [← div_diffBits a b] at h2
  omega

theorem diffBits_self (a : ℕ) : rangeDiffBits a a = 0 := by
  rw [rangeDiffBits, Nat.find_eq_zero]

/-- For `a < b` there is a top differing bit, `0` in `a` and `1` in `b`. -/
theorem top_bits (hab : a < b) :
    ∃ k, rangeDiffBits a b = k + 1 ∧ a / 2 ^ k % 2 = 0 ∧ b / 2 ^ k % 2 = 1 := by
  have hd : rangeDiffBits a b ≠ 0 := by
    intro h
    rw [rangeDiffBits, Nat.find_eq_zero] at h
    simp only [pow_zero, Nat.div_one] at h
    omega
  obtain ⟨k, hk⟩ : ∃ k, rangeDiffBits a b = k + 1 := ⟨rangeDiffBits a b - 1, by omega⟩
  refine ⟨k, hk, ?_⟩
  have hspec := div_diffBits a b
  have hmin : ¬(a / 2 ^ k = b / 2 ^ k) :=
    Nat.find_min (exists_div_two_pow_eq a b) (show k < rangeDiffBits a b by omega)
  rw [hk, pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hspec
  have hle : a / 2 ^ k ≤ b / 2 ^ k := Nat.div_le_div_right hab.le
  omega

/-! ### The distribution -/

instance : IsFiniteMeasure (stripedRangeSuffix a b m) := by
  unfold stripedRangeSuffix; infer_instance

/-- Integrals against the distribution of the low bits. -/
theorem suffix_integral_eq (hm : 1 < m) (g : ℕ → ℝ) :
    ∫ x, g x ∂(stripedRangeSuffix a b m)
      = ∑ s ∈ range (2 ^ rangeDiffBits a b),
          stripedRangeStep m a b (rangeDiffBits a b) true true none s * g s := by
  unfold stripedRangeSuffix
  rw [integral_finsetSum_measure (fun x _ => (integrable_dirac (by simp)).smul_measure
    ENNReal.ofReal_ne_top)]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (step_nonneg hm _ _ _ _ _), smul_eq_mul]

theorem suffix_isProbabilityMeasure (hm : 1 < m) (hab : a ≤ b) :
    IsProbabilityMeasure (stripedRangeSuffix a b m) := by
  constructor
  rw [← ofReal_measureReal, ← integral_indicator_one MeasurableSet.univ, suffix_integral_eq hm]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [sum_step _ _ _ _ (fun _ _ => mod_diffBits_le hab), ENNReal.ofReal_one]

theorem isProbabilityMeasure (hm : 1 < m) (hab : a ≤ b) :
    IsProbabilityMeasure (stripedUnsignedInclusiveRange a b m) :=
  have := suffix_isProbabilityMeasure (m := m) hm hab
  (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr this

/-- The probability of a suffix. -/
theorem suffix_real_singleton (hm : 1 < m) {s : ℕ} (hs : s < 2 ^ rangeDiffBits a b) :
    (stripedRangeSuffix a b m).real {s}
      = stripedRangeStep m a b (rangeDiffBits a b) true true none s := by
  rw [← integral_indicator_one (measurableSet_singleton _), suffix_integral_eq hm,
    sum_eq_single s]
  · rw [Set.indicator_of_mem (by simp), Pi.one_apply, mul_one]
  · intro t _ hts
    rw [Set.indicator_of_notMem (by simpa using hts), mul_zero]
  · intro h
    exact absurd (mem_range.mpr hs) h

/-- **The values are in `[a, b]`**: a suffix outside it has probability `0`. -/
theorem step_eq_zero_of_lt {s : ℕ} (hs : s < 2 ^ rangeDiffBits a b)
    (hlt : s < a % 2 ^ rangeDiffBits a b) :
    stripedRangeStep m a b (rangeDiffBits a b) true true none s = 0 := by
  by_contra hne
  have := (step_support _ _ _ _ s hs hne).1 rfl
  omega

theorem step_eq_zero_of_gt {s : ℕ} (hs : s < 2 ^ rangeDiffBits a b)
    (hgt : b % 2 ^ rangeDiffBits a b < s) :
    stripedRangeStep m a b (rangeDiffBits a b) true true none s = 0 := by
  by_contra hne
  have := (step_support _ _ _ _ s hs hne).2 rfl
  omega

/-- **`a = b`**: the point mass at `a`. -/
theorem eq_dirac (a : ℕ) (m : ℝ) :
    stripedUnsignedInclusiveRange a a m = Measure.dirac a := by
  unfold stripedUnsignedInclusiveRange stripedRangeSuffix
  rw [diffBits_self]
  simp [stripedRangeStep, Measure.map_dirac]

/-! ### Medians -/

/-- The suffixes with top bit `0` have probability `1/2`: the top differing bit is fair. -/
theorem sum_step_lower_half {k : ℕ}
    (hα : a / 2 ^ k % 2 = 0) (hβ : b / 2 ^ k % 2 = 1) :
    ∑ s ∈ range (2 ^ k), stripedRangeStep m a b (k + 1) true true none s = 1 / 2 := by
  rw [sum_congr rfl (fun x hx => step_low true true none (mem_range.mp hx))]
  simp only [hα, hβ, zero_ne_one, decide_false, decide_true, Bool.and_false, Bool.not_false,
    Bool.not_true, Bool.and_self, ↓reduceIte, ← mul_sum]
  rw [sum_step _ _ _ _ (by simp)]
  norm_num [stripedBitFactor]

/-- **The top differing bit is a fair coin**: for `a < b`, the values below
`c = ⌊a/2^d⌋ 2^d + 2^(d−1)` have probability `1/2`. -/
theorem measureReal_lt_split (hm : 1 < m) (hab : a < b) :
    (stripedUnsignedInclusiveRange a b m).real
        {y | y < a / 2 ^ rangeDiffBits a b * 2 ^ rangeDiffBits a b
          + 2 ^ (rangeDiffBits a b - 1)} = 1 / 2 := by
  obtain ⟨k, hk, hα, hβ⟩ := top_bits hab
  have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  unfold stripedUnsignedInclusiveRange
  rw [map_measureReal_apply (measurable_of_countable _) MeasurableSet.of_discrete,
    ← integral_indicator_one MeasurableSet.of_discrete, suffix_integral_eq hm, hk,
    Nat.add_sub_cancel]
  set P : ℕ := a / 2 ^ (k + 1) * 2 ^ (k + 1) with hP
  rw [h2, sum_range_add, ← sum_step_lower_half (m := m) hα hβ]
  have hz : ∑ x ∈ range (2 ^ k), stripedRangeStep m a b (k + 1) true true none (2 ^ k + x)
      * ((fun y : ℕ => y + P) ⁻¹' {y : ℕ | y < P + 2 ^ k}).indicator 1 (2 ^ k + x) = 0 :=
    sum_eq_zero fun x _ => by
      rw [Set.indicator_of_notMem (by
        simp only [Set.mem_preimage, Set.mem_ofPred_eq]; omega), mul_zero]
  rw [hz, add_zero]
  refine sum_congr rfl fun x hx => ?_
  have := mem_range.mp hx
  rw [Set.indicator_of_mem (by simp only [Set.mem_preimage, Set.mem_ofPred_eq]; omega),
    Pi.one_apply, mul_one]

/-- **The medians**, for `a < b`: with `c = ⌊a/2^d⌋ 2^d + 2^(d−1)` the least value whose top
differing bit is `1`, exactly the reals in `[c − 1, c]`. -/
theorem isMedian_iff (hm : 1 < m) (hab : a < b) (t : ℝ) :
    IsMedian natVal (stripedUnsignedInclusiveRange a b m) t ↔
      ((a / 2 ^ rangeDiffBits a b * 2 ^ rangeDiffBits a b + 2 ^ (rangeDiffBits a b - 1) : ℕ) : ℝ)
          - 1 ≤ t ∧
        t ≤ ((a / 2 ^ rangeDiffBits a b * 2 ^ rangeDiffBits a b
          + 2 ^ (rangeDiffBits a b - 1) : ℕ) : ℝ) := by
  have hlow := measureReal_lt_split (m := m) hm hab
  obtain ⟨k, hk, hα, hβ⟩ := top_bits hab
  have := isProbabilityMeasure (m := m) hm hab.le
  have := suffix_isProbabilityMeasure (m := m) hm hab.le
  have hpk : 0 < 2 ^ k := Nat.two_pow_pos k
  have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
  rw [hk, Nat.add_sub_cancel] at hlow ⊢
  set P : ℕ := a / 2 ^ (k + 1) * 2 ^ (k + 1) with hP
  -- probabilities of the shifted distribution
  have hmap : ∀ S : Set ℕ, (stripedUnsignedInclusiveRange a b m).real S
      = (stripedRangeSuffix a b m).real {y | y + P ∈ S} := by
    intro S
    unfold stripedUnsignedInclusiveRange
    rw [map_measureReal_apply (measurable_of_countable _) MeasurableSet.of_discrete, hk]
    rfl
  have hp1 : 0 < (stripedUnsignedInclusiveRange a b m).real {P + 2 ^ k - 1} := by
    rw [hmap, show {y : ℕ | y + P ∈ ({P + 2 ^ k - 1} : Set ℕ)} = {2 ^ k - 1} by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; omega,
      suffix_real_singleton hm (by rw [hk]; omega), hk, step_low true true none (by omega)]
    simp only [hα, hβ, zero_ne_one, decide_false, decide_true, Bool.and_false, Bool.not_false,
      Bool.not_true, Bool.and_self, ↓reduceIte]
    exact mul_pos (factor_pos hm _ _) (step_ones_pos hm k _ _)
  have hp2 : 0 < (stripedUnsignedInclusiveRange a b m).real {P + 2 ^ k - 1 + 1} := by
    rw [hmap, show {y : ℕ | y + P ∈ ({P + 2 ^ k - 1 + 1} : Set ℕ)} = {2 ^ k + 0} by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; omega,
      suffix_real_singleton hm (by rw [hk]; omega), hk, step_high true true none 0]
    simp only [hα, hβ, zero_ne_one, decide_false, decide_true, Bool.and_false, Bool.not_false,
      Bool.not_true, Bool.and_self, ↓reduceIte]
    exact mul_pos (factor_pos hm _ _) (step_zero_pos hm k _ _)
  have hlow' : (stripedUnsignedInclusiveRange a b m).real {y | y < P + 2 ^ k - 1 + 1}
      = 1 / 2 := by
    rw [show P + 2 ^ k - 1 + 1 = P + 2 ^ k by omega]; exact hlow
  rw [isMedian_iff_of_half_nat hlow' hp1 hp2 t, Nat.cast_sub (by omega)]
  push_cast
  constructor <;> rintro ⟨h1, h3⟩ <;> constructor <;> linarith

/-! ### Aligned blocks -/

/-- With the bit of `a` equal to `0` and that of `b` to `1`, the bit is free. -/
theorem step_free {i : ℕ} (hα : a / 2 ^ i % 2 = 0) (hβ : b / 2 ^ i % 2 = 1) (tlo thi : Bool)
    (prev : Option Bool) (x : ℕ) :
    stripedRangeStep m a b (i + 1) tlo thi prev x
      = stripedBitFactor m prev (decide (2 ^ i ≤ x))
        * stripedRangeStep m a b i (tlo && (decide (2 ^ i ≤ x) == false))
            (thi && (decide (2 ^ i ≤ x) == true)) (some (decide (2 ^ i ≤ x)))
            (if decide (2 ^ i ≤ x) then x - 2 ^ i else x) := by
  rw [stripedRangeStep]
  simp only [hα, hβ, zero_ne_one, decide_false, decide_true, Bool.and_false, Bool.not_false,
    Bool.not_true, Bool.and_self, ↓reduceIte, ite_self]

/-- Peeling the lowest bit, when every bit is free: the weight of `x` is that of `⌊x/2⌋` times
the probability of the last transition. -/
theorem step_peel : ∀ (i : ℕ), (∀ j < i + 2, a / 2 ^ j % 2 = 0 ∧ b / 2 ^ j % 2 = 1) →
    ∀ (tlo thi tlo₂ thi₂ : Bool) (prev : Option Bool) (x : ℕ), x < 2 ^ (i + 2) →
      stripedRangeStep m a b (i + 2) tlo thi prev x
        = stripedRangeStep m a b (i + 1) tlo₂ thi₂ prev (x / 2)
          * (if x % 2 = x / 2 % 2 then 1 - 1 / m else 1 / m)
  | 0, hfree, tlo, thi, tlo₂, thi₂, prev, x, hx => by
    have h0 := hfree 0 (by omega)
    have h1 := hfree 1 (by omega)
    rw [step_free h1.1 h1.2, step_free h0.1 h0.2, step_free h0.1 h0.2]
    simp only [stripedRangeStep, mul_one, pow_zero, pow_one]
    have hx4 : x < 4 := by simpa using hx
    interval_cases x <;> simp [stripedBitFactor]
  | i + 1, hfree, tlo, thi, tlo₂, thi₂, prev, x, hx => by
    have hi2 := hfree (i + 2) (by omega)
    have hi1 := hfree (i + 1) (by omega)
    have hp : 2 ^ (i + 2) = 2 * 2 ^ (i + 1) := by ring
    have hp' : 2 ^ (i + 1 + 2) = 2 * 2 ^ (i + 2) := by ring
    have hp1 : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
    have hpi : 0 < 2 ^ i := Nat.two_pow_pos i
    rw [show i + 1 + 2 = i + 2 + 1 from rfl, step_free hi2.1 hi2.2,
      show i + 1 + 1 = i + 1 + 1 from rfl, step_free hi1.1 hi1.2 tlo₂ thi₂ prev (x / 2)]
    by_cases hc : 2 ^ (i + 2) ≤ x
    · have hc2 : 2 ^ (i + 1) ≤ x / 2 := by omega
      simp only [hc, hc2, decide_true, ↓reduceIte]
      rw [step_peel i (fun j hj => hfree j (by omega)) _ _
        (tlo₂ && (true == false)) (thi₂ && (true == true)) (some true) (x - 2 ^ (i + 2))
        (by omega), show (x - 2 ^ (i + 2)) / 2 = x / 2 - 2 ^ (i + 1) by omega,
        show (x - 2 ^ (i + 2)) % 2 = x % 2 by omega,
        show (x / 2 - 2 ^ (i + 1)) % 2 = x / 2 % 2 by omega]
      ring
    · have hc2 : ¬2 ^ (i + 1) ≤ x / 2 := by omega
      simp only [hc, hc2, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [step_peel i (fun j hj => hfree j (by omega)) _ _
        (tlo₂ && (false == false)) (thi₂ && (false == true)) (some false) x (by omega)]
      ring

/-- **When every bit is free the weights are the striped weights.** -/
theorem step_eq_stripedWeight : ∀ (n : ℕ), (∀ j < n, a / 2 ^ j % 2 = 0 ∧ b / 2 ^ j % 2 = 1) →
    ∀ (tlo thi : Bool) (x : ℕ), x < 2 ^ n →
      stripedRangeStep m a b n tlo thi none x = stripedWeight m n x
  | 0, _, _, _, x, hx => by
    rw [stripedRangeStep, StripedBits.weight_zero, ite_eq_left (by simpa using hx)]
  | 1, hfree, tlo, thi, x, hx => by
    have h0 := hfree 0 (by omega)
    rw [step_free h0.1 h0.2, stripedRangeStep, StripedBits.weight_one,
      ite_eq_left (by simpa using hx)]
    simp [stripedBitFactor]
  | n + 2, hfree, tlo, thi, x, hx => by
    have hp : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
    rw [step_peel n hfree tlo thi true true none x hx, StripedBits.weight_add_two,
      step_eq_stripedWeight (n + 1) (fun j hj => hfree j (by omega)) true true (x / 2)
        (by omega)]

theorem aligned_bits (P n : ℕ) {j : ℕ} (hj : j < n) :
    (P * 2 ^ n) / 2 ^ j % 2 = 0 ∧ (P * 2 ^ n + (2 ^ n - 1)) / 2 ^ j % 2 = 1 := by
  have hdvd : 2 ^ j ∣ P * 2 ^ n := (pow_dvd_pow 2 hj.le).mul_left P
  have h1 : (P * 2 ^ n) / 2 ^ j % 2 = 0 := by
    have : P * 2 ^ n = 2 ^ j * (P * 2 ^ (n - j - 1) * 2) := by
      rw [show n = j + ((n - j - 1) + 1) by omega]
      simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel]
      ring
    rw [this, Nat.mul_div_cancel_left _ (Nat.two_pow_pos j), Nat.mul_mod_left]
  have h2 : (2 ^ n - 1) / 2 ^ j % 2 = 1 := by
    have := Nat.testBit_two_pow_sub_one n j
    rw [Nat.testBit_eq_decide_div_mod_eq] at this
    simpa [hj] using this
  refine ⟨h1, ?_⟩
  rw [Nat.add_div_of_dvd_right hdvd, Nat.add_mod, h1, zero_add, Nat.mod_mod, h2]

theorem aligned_diffBits (P n : ℕ) : rangeDiffBits (P * 2 ^ n) (P * 2 ^ n + (2 ^ n - 1)) = n := by
  rw [rangeDiffBits, Nat.find_eq_iff]
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  refine ⟨?_, fun k hk h => ?_⟩
  · rw [Nat.mul_div_cancel _ hpos, Nat.add_div_of_dvd_right (Dvd.intro_left P rfl),
      Nat.mul_div_cancel _ hpos, Nat.div_eq_of_lt (by omega), add_zero]
  · have hb := (aligned_bits P n hk).2
    have ha := (aligned_bits P n hk).1
    rw [← h] at hb
    omega

/-- **An aligned block**: on `[P · 2^n, P · 2^n + 2^n − 1]` the low bits have the striped
distribution `stripedBits n m`. -/
theorem aligned_suffix_eq (P n : ℕ) (m : ℝ) :
    stripedRangeSuffix (P * 2 ^ n) (P * 2 ^ n + (2 ^ n - 1)) m = stripedBits n m := by
  unfold stripedRangeSuffix stripedBits
  rw [aligned_diffBits]
  refine sum_congr rfl fun s hs => ?_
  rw [step_eq_stripedWeight n (fun j hj => aligned_bits P n hj) true true s (mem_range.mp hs)]

/-- **An aligned block** is the striped distribution shifted by `P · 2^n`. -/
theorem aligned_eq (P n : ℕ) (m : ℝ) :
    stripedUnsignedInclusiveRange (P * 2 ^ n) (P * 2 ^ n + (2 ^ n - 1)) m
      = (stripedBits n m).map fun y => y + P * 2 ^ n := by
  unfold stripedUnsignedInclusiveRange
  rw [aligned_suffix_eq, aligned_diffBits, Nat.mul_div_cancel _ (Nat.two_pow_pos n)]

/-- **The full range** of an unsigned type is `striped_random_unsigneds`. -/
theorem full_eq (W : ℕ) (m : ℝ) :
    stripedUnsignedInclusiveRange 0 (2 ^ W - 1) m = stripedUnsigneds W m := by
  have h := aligned_eq 0 W m
  rw [Nat.zero_mul, Nat.zero_add] at h
  rw [h, stripedUnsigneds]
  simp

/-- Integrals over an aligned block. -/
theorem aligned_integral_eq (hm : 1 < m) (P n : ℕ) (g : ℕ → ℝ) :
    ∫ x, g x ∂(stripedUnsignedInclusiveRange (P * 2 ^ n) (P * 2 ^ n + (2 ^ n - 1)) m)
      = StripedBits.expect m n fun x => g (x + P * 2 ^ n) := by
  rw [aligned_eq, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable, StripedBits.integral_eq hm]

/-- **The mean on an aligned block** is `P · 2^n + (2^n − 1)/2`, the midpoint. -/
theorem aligned_mean_eq (hm : 1 < m) (P : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x, natVal x ∂(stripedUnsignedInclusiveRange (P * 2 ^ n) (P * 2 ^ n + (2 ^ n - 1)) m)
      = P * 2 ^ n + (2 ^ n - 1) / 2 := by
  have hmean := StripedBits.mean_eq (n := n) hm hn
  rw [StripedBits.integral_eq hm] at hmean
  rw [aligned_integral_eq hm, show (fun x : ℕ => natVal (x + P * 2 ^ n))
      = fun x : ℕ => natVal x + (P * 2 ^ n : ℝ) * 1 by
    funext x; simp only [natVal]; push_cast; ring,
    StripedBits.expect_add, StripedBits.expect_const_mul, StripedBits.expect_const, hmean]
  ring

/-- **The central moments on an aligned block** are those of `stripedBits n m`: the variance
`((2 + β)(4^n − 1) − 6β G_{2β})/(12(2 − β))`, zero skewness, and the same kurtosis. -/
theorem aligned_centralMoment_eq (hm : 1 < m) (P : ℕ) {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    centralMoment natVal p
        (stripedUnsignedInclusiveRange (P * 2 ^ n) (P * 2 ^ n + (2 ^ n - 1)) m)
      = centralMoment natVal p (stripedBits n m) := by
  unfold centralMoment
  simp only [Pi.pow_apply, Pi.sub_apply]
  rw [aligned_mean_eq hm P hn, StripedBits.mean_eq hm hn, aligned_integral_eq hm,
    StripedBits.integral_eq hm]
  unfold StripedBits.expect
  refine sum_congr rfl fun x _ => ?_
  beta_reduce
  congr 2
  simp only [natVal]
  push_cast
  ring

/-- **The variance on an aligned block**. -/
theorem aligned_variance_eq (hm : 1 < m) (P : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    variance natVal (stripedUnsignedInclusiveRange (P * 2 ^ n) (P * 2 ^ n + (2 ^ n - 1)) m)
      = ((2 + stripedCorr m) * (4 ^ n - 1)
          - 6 * stripedCorr m * geomSum (2 * stripedCorr m) n) / (12 * (2 - stripedCorr m)) := by
  rw [← centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable,
    aligned_centralMoment_eq hm P hn,
    centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable,
    StripedBits.variance_eq hm hn]

end StripedRange

end Azurite.Probability
