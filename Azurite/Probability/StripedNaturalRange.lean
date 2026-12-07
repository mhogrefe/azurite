/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.StripedUnsignedRangeMoments
public import Azurite.Probability.StripedNaturalWithBits
public import Azurite.Probability.StripedSignedRange

@[expose] public section

/-!
# The striped distribution on a range of naturals

Malachite's `striped_random_natural_inclusive_range(a, b, m)` (`a ≤ b`) and
`striped_random_natural_range(a, b, m)` (the same on `[a, b − 1]`), in `malachite-nz`.

The generator is the one of `striped_random_unsigned_inclusive_range`, without a bound on the
width: the common prefix of `a` and `b`, then the low bits from the top down, a bit being forced
when only one value keeps the number in `[a, b]`, and a free bit following the previous one
unless that one was forced. So `stripedNaturalInclusiveRange a b m` is
`stripedUnsignedInclusiveRange a b m` (`eq_unsigned`), which is already a distribution on `ℕ`
for arbitrary naturals `a ≤ b`, and this file restates its results (`StripedNaturalRange`):

* a probability distribution (`isProbabilityMeasure`) with values in `[a, b]`
  (`real_eq_zero_of_outside`); `a = b` is the point mass (`eq_dirac`);
* **the naturals with `n + 1` bits**: on `[2^n, 2^(n+1) − 1]` the distribution is that of
  `get_striped_random_natural_with_bits(n + 1)` (`eq_withBits`), and on `[0, 2^n − 1]` it is
  `stripedBits n m`, that of `get_striped_random_natural_with_up_to_bits(n)` (`eq_upToBits`);
* **aligned blocks** `[P · 2^n, P · 2^n + 2^n − 1]`: `stripedBits n m` shifted by `P · 2^n`
  (`aligned_eq`), with mean the midpoint and the variance of `stripedBits n m`
  (`aligned_mean_eq`, `aligned_variance_eq`);
* **the medians**, for `a < b`: with `d` the bit length of `a xor b` and
  `c = ⌊a/2^d⌋ 2^d + 2^(d−1)`, the values below `c` have probability `1/2`
  (`measureReal_lt_split`) and the medians are exactly the reals in `[c − 1, c]`
  (`isMedian_iff`);
* **the mean and the variance** for a general range, as sums over the bits of `a` and `b`
  (`mean_eq`, `variance_eq`, `integral_eq_sums`).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Azurite.Probability

/-- Malachite's `striped_random_natural_inclusive_range(a, b, m)`, for `a ≤ b`. -/
noncomputable def stripedNaturalInclusiveRange (a b : ℕ) (m : ℝ) : Measure ℕ :=
  stripedUnsignedInclusiveRange a b m

/-- Malachite's `striped_random_natural_range(a, b, m)`, for `a < b`: the values in
`[a, b − 1]`. -/
noncomputable def stripedNaturalRange (a b : ℕ) (m : ℝ) : Measure ℕ :=
  stripedNaturalInclusiveRange a (b - 1) m

namespace StripedNaturalRange

variable {m : ℝ} {a b : ℕ}

/-- The generator is that of `striped_random_unsigned_inclusive_range`. -/
theorem eq_unsigned (a b : ℕ) (m : ℝ) :
    stripedNaturalInclusiveRange a b m = stripedUnsignedInclusiveRange a b m := rfl

theorem range_eq_unsigned (a b : ℕ) (m : ℝ) :
    stripedNaturalRange a b m = stripedUnsignedRange a b m := rfl

theorem isProbabilityMeasure (hm : 1 < m) (hab : a ≤ b) :
    IsProbabilityMeasure (stripedNaturalInclusiveRange a b m) :=
  StripedRange.isProbabilityMeasure hm hab

/-- **`a = b`**: the point mass at `a`. -/
theorem eq_dirac (a : ℕ) (m : ℝ) : stripedNaturalInclusiveRange a a m = Measure.dirac a :=
  StripedRange.eq_dirac a m

/-- **The values are in `[a, b]`**: a set outside it has probability `0`. -/
theorem real_eq_zero_of_outside (hm : 1 < m) {S : Set ℕ} (hS : ∀ y ∈ S, y < a ∨ b < y) :
    (stripedNaturalInclusiveRange a b m).real S = 0 :=
  StripedRange.real_eq_zero_of_outside hm hS

/-- **The lower end has positive probability.** -/
theorem real_lower_pos (hm : 1 < m) (hab : a ≤ b) :
    0 < (stripedNaturalInclusiveRange a b m).real {a} :=
  StripedRange.real_lower_pos hm hab

/-- **An aligned block** is the striped distribution shifted by `P · 2^n`. -/
theorem aligned_eq (P n : ℕ) (m : ℝ) :
    stripedNaturalInclusiveRange (P * 2 ^ n) (P * 2 ^ n + (2 ^ n - 1)) m
      = (stripedBits n m).map fun y => y + P * 2 ^ n :=
  StripedRange.aligned_eq P n m

/-- **The naturals with `n + 1` bits**: the distribution of
`get_striped_random_natural_with_bits(n + 1)`. -/
theorem eq_withBits (hm : 1 < m) (n : ℕ) :
    stripedNaturalInclusiveRange (2 ^ n) (2 ^ (n + 1) - 1) m
      = stripedNaturalWithBits (n + 1) m := by
  have h := aligned_eq 1 n m
  rw [Nat.one_mul, show 2 ^ n + (2 ^ n - 1) = 2 ^ (n + 1) - 1 by
    have := Nat.two_pow_pos n; rw [pow_succ]; omega] at h
  rw [h, StripedNaturalWithBits.eq_shift hm]

/-- **The naturals with at most `n` bits**: the distribution `stripedBits n m` of
`get_striped_random_natural_with_up_to_bits(n)`. -/
theorem eq_upToBits (n : ℕ) (m : ℝ) :
    stripedNaturalInclusiveRange 0 (2 ^ n - 1) m = stripedBits n m :=
  StripedRange.full_eq n m

/-- **The mean on an aligned block** is `P · 2^n + (2^n − 1)/2`, the midpoint. -/
theorem aligned_mean_eq (hm : 1 < m) (P : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x, natVal x ∂(stripedNaturalInclusiveRange (P * 2 ^ n) (P * 2 ^ n + (2 ^ n - 1)) m)
      = P * 2 ^ n + (2 ^ n - 1) / 2 :=
  StripedRange.aligned_mean_eq hm P hn

/-- **The central moments on an aligned block** are those of `stripedBits n m`. -/
theorem aligned_centralMoment_eq (hm : 1 < m) (P : ℕ) {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    centralMoment natVal p
        (stripedNaturalInclusiveRange (P * 2 ^ n) (P * 2 ^ n + (2 ^ n - 1)) m)
      = centralMoment natVal p (stripedBits n m) :=
  StripedRange.aligned_centralMoment_eq hm P hn p

/-- **The variance on an aligned block**. -/
theorem aligned_variance_eq (hm : 1 < m) (P : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    variance natVal (stripedNaturalInclusiveRange (P * 2 ^ n) (P * 2 ^ n + (2 ^ n - 1)) m)
      = ((2 + stripedCorr m) * (4 ^ n - 1)
          - 6 * stripedCorr m * geomSum (2 * stripedCorr m) n) / (12 * (2 - stripedCorr m)) :=
  StripedRange.aligned_variance_eq hm P hn

/-- **The top differing bit is a fair coin**: for `a < b`, the values below
`c = ⌊a/2^d⌋ 2^d + 2^(d−1)` have probability `1/2`. -/
theorem measureReal_lt_split (hm : 1 < m) (hab : a < b) :
    (stripedNaturalInclusiveRange a b m).real
        {y | y < a / 2 ^ rangeDiffBits a b * 2 ^ rangeDiffBits a b
          + 2 ^ (rangeDiffBits a b - 1)} = 1 / 2 :=
  StripedRange.measureReal_lt_split hm hab

/-- **The medians**, for `a < b`: with `c = ⌊a/2^d⌋ 2^d + 2^(d−1)` the least value whose top
differing bit is `1`, exactly the reals in `[c − 1, c]`. -/
theorem isMedian_iff (hm : 1 < m) (hab : a < b) (t : ℝ) :
    IsMedian natVal (stripedNaturalInclusiveRange a b m) t ↔
      ((a / 2 ^ rangeDiffBits a b * 2 ^ rangeDiffBits a b + 2 ^ (rangeDiffBits a b - 1) : ℕ) : ℝ)
          - 1 ≤ t ∧
        t ≤ ((a / 2 ^ rangeDiffBits a b * 2 ^ rangeDiffBits a b
          + 2 ^ (rangeDiffBits a b - 1) : ℕ) : ℝ) :=
  StripedRange.isMedian_iff hm hab t

/-- **The law as sums over the bits**: for every `g`, `E[g(X)]` is the average of `g(a)` and
`g(b)` plus the sums over the bits where the value leaves the bits of `a` or of `b`. -/
theorem integral_eq_sums (hm : 1 < m) (hab : a < b) (g : ℝ → ℝ) :
    ∫ x, g (natVal x) ∂(stripedNaturalInclusiveRange a b m)
      = (g a + g b) / 2
        + (stripedRangeLowerSum m a (fun j => stripedChainExpect m j (some true)
              fun y => g (a + (2 ^ j - ((a % 2 ^ j : ℕ) : ℝ) + y)) - g a)
              (rangeDiffBits a b - 1)
          + stripedRangeUpperSum m b (fun j => stripedChainExpect m j (some false)
              fun y => g (b - (2 ^ j + ((b % 2 ^ j : ℕ) : ℝ) - y)) - g b)
              (rangeDiffBits a b - 1)) / 2 :=
  StripedRange.integral_eq_sums hm hab g

/-- **The mean** is the midpoint plus a correction: `(a + b)/2 + (L₁ − U₁)/2`. -/
theorem mean_eq (hm : 1 < m) (hab : a < b) :
    ∫ x, natVal x ∂(stripedNaturalInclusiveRange a b m)
      = ((a : ℝ) + b) / 2
        + (stripedRangeLower1 m a (rangeDiffBits a b - 1)
          - stripedRangeUpper1 m b (rangeDiffBits a b - 1)) / 2 :=
  StripedRange.mean_eq hm hab

/-- **The variance**:
`(b − a)²/4 − (b − a)(L₁ + U₁)/2 − (L₁ − U₁)²/4 + (L₂ + U₂)/2`. -/
theorem variance_eq (hm : 1 < m) (hab : a < b) :
    variance natVal (stripedNaturalInclusiveRange a b m)
      = ((b : ℝ) - a) ^ 2 / 4
        - ((b : ℝ) - a) * (stripedRangeLower1 m a (rangeDiffBits a b - 1)
          + stripedRangeUpper1 m b (rangeDiffBits a b - 1)) / 2
        - (stripedRangeLower1 m a (rangeDiffBits a b - 1)
          - stripedRangeUpper1 m b (rangeDiffBits a b - 1)) ^ 2 / 4
        + (stripedRangeLower2 m a (rangeDiffBits a b - 1)
          + stripedRangeUpper2 m b (rangeDiffBits a b - 1)) / 2 :=
  StripedRange.variance_eq hm hab

end StripedNaturalRange

end Azurite.Probability
