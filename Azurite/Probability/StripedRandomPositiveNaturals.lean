/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.StripedRandomNaturals

@[expose] public section

/-!
# Striped random positive naturals

Malachite's `striped_random_positive_naturals(s, m)` (`malachite-nz`), with mean stripe length
`s > 1` and mean bit length `m > 1`: a bit length `b ≥ 1` from the geometric distribution on
`1, 2, 3, …` with mean `m`, then a striped natural with exactly `b` bits. This is
`stripedRandomPositiveNaturals s m = stripedNaturalsWithBits (geometricPos m) s`.

It is to `random_positive_naturals(m)` what `striped_random_naturals` is to `random_naturals`:
the bit length has the same distribution, and inside a binade the natural is striped, not
uniform. With `ρ = (m − 1)/m`:

* **The bit length** is geometric on `1, 2, …` with mean `m` (`map_size`); `0` is never
  generated (`real_singleton_zero`), and the tail is `P(X ≥ 2^j) = ρ^j`
  (`measureReal_ge_two_pow`).
* **Probabilities**: for `x < 2^j`, `P(2^j + x) = ρ^j/m · P_striped(x)`
  (`real_singleton_of_bits`).
* **Which moments exist** (`integrable_pow_iff`): `E[X^k]` is finite exactly when `ρ 2^k < 1`.
* **The mean**, for `m < 2`, is that of `random_positive_naturals`: `(m + 1)/(2 (2 − m))`
  (`mean_eq`).
* **Medians**. With `j = ⌈log 2 / log(1 + 1/(m − 1))⌉ − 1`, `q = (ρ^j − 1/2) m/ρ^j` the level to
  reach inside the binade and `a` the least `j`-bit number whose cumulative striped probability
  reaches `q`, the only median is `2^j + a`, or the medians are `[2^j + a, 2^j + a + 1]` when
  that probability is exactly `q` (`isMedian_iff`). For `m < 2` the only median is `1`
  (`isMedian_iff_of_lt_two`), and for `m = 2` the medians are `[1, 2]`
  (`isMedian_iff_of_eq_two`).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Azurite.Probability

open GeometricZero

/-- Malachite's `striped_random_positive_naturals(s, m)`: the bit length is geometric on
`1, 2, 3, …` with mean `m`, and the natural is striped with mean stripe length `s`. -/
noncomputable def stripedRandomPositiveNaturals (s : ℝ) (m : ℝ≥0) : Measure ℕ :=
  stripedNaturalsWithBits (geometricPos m) s

/-- The level to reach inside the median binade: `q = (ρ^j − 1/2) m/ρ^j`. -/
noncomputable def stripedPositiveMedianLevel (m : ℝ≥0) (j : ℕ) : ℝ :=
  (ratio (m - 1) ^ j - 1 / 2) / (ratio (m - 1) ^ j / m)

namespace StripedRandomPositiveNaturals

variable {s : ℝ} {m : ℝ≥0}

theorem isProbabilityMeasure (hs : 1 < s) :
    IsProbabilityMeasure (stripedRandomPositiveNaturals s m) :=
  StripedNaturalsWithBits.isProbabilityMeasure hs

/-- **The bit length** is geometric on `1, 2, …` with mean `m`. -/
theorem map_size (hs : 1 < s) :
    (stripedRandomPositiveNaturals s m).map Nat.size = geometricPos m :=
  StripedNaturalsWithBits.map_size hs

/-- **`0` is never generated.** -/
theorem real_singleton_zero (hs : 1 < s) : (stripedRandomPositiveNaturals s m).real {0} = 0 := by
  unfold stripedRandomPositiveNaturals
  rw [StripedNaturalsWithBits.real_singleton_zero hs, measureReal_def,
    GeometricPos.measure_singleton_zero, ENNReal.toReal_zero]

/-- **The tail**: `P(X ≥ 2^j) = ρ^j`, as for `random_positive_naturals`. -/
theorem measureReal_ge_two_pow (hs : 1 < s) (j : ℕ) :
    (stripedRandomPositiveNaturals s m).real {n | 2 ^ j ≤ n} = ratio (m - 1) ^ j := by
  unfold stripedRandomPositiveNaturals
  rw [StripedNaturalsWithBits.measureReal_ge_two_pow hs, RandomPositiveNaturals.bits_real_ge]

/-- **The probability of `2^j + x`**, `x < 2^j`: `ρ^j/m` times the striped weight of the low
bits `x`. -/
theorem real_singleton_of_bits (hs : 1 < s) (hm : 1 ≤ m) {j x : ℕ} (hx : x < 2 ^ j) :
    (stripedRandomPositiveNaturals s m).real {x + 2 ^ j}
      = ratio (m - 1) ^ j / m * stripedWeight s j x := by
  unfold stripedRandomPositiveNaturals
  rw [StripedNaturalsWithBits.real_singleton_of_bits hs hx,
    RandomPositiveNaturals.bits_real_singleton_succ, RandomPositiveNaturals.one_add_coe hm]

/-- **Which moments exist**: `X^k` is integrable exactly when `ρ 2^k < 1`. -/
theorem integrable_pow_iff (hs : 1 < s) (k : ℕ) :
    Integrable (fun n => natVal n ^ k) (stripedRandomPositiveNaturals s m)
      ↔ ratio (m - 1) * 2 ^ k < 1 := by
  unfold stripedRandomPositiveNaturals
  rw [integrable_natVal_pow_iff, StripedNaturalsWithBits.lintegral_pow_lt_top_iff_uniform hs,
    ← integrable_natVal_pow_iff, ← RandomPositiveNaturals.integrable_pow_iff]
  rfl

/-- **The mean**, for `1 ≤ m < 2`, is that of `random_positive_naturals`:
`(m + 1)/(2 (2 − m))`. -/
theorem mean_eq (hs : 1 < s) (hm1 : 1 ≤ m) (hm2 : m < 2) :
    ∫ n, natVal n ∂(stripedRandomPositiveNaturals s m)
      = ((m : ℝ) + 1) / (2 * (2 - (m : ℝ))) := by
  unfold stripedRandomPositiveNaturals
  rw [StripedNaturalsWithBits.mean_eq_uniform hs, ← RandomPositiveNaturals.mean_eq hm1 hm2]
  rfl

/-! ### Medians -/

theorem ratio_pos (hm : 1 < m) : 0 < ratio (m - 1) :=
  div_pos (by exact_mod_cast tsub_pos_of_lt hm) (one_add_pos _)

/-- **The medians**: with `j = ⌈log 2 / log(1 + 1/(m − 1))⌉ − 1`, `q` the
`stripedPositiveMedianLevel` and `a = stripedLevel s j q`, the only median is `2^j + a`, or the
medians are `[2^j + a, 2^j + a + 1]` when the cumulative striped probability of `a` is exactly
`q`. -/
theorem isMedian_iff (hs : 1 < s) (hm : 1 < m) (t : ℝ) :
    IsMedian natVal (stripedRandomPositiveNaturals s m) t ↔
      (2 : ℝ) ^ RandomPositiveNaturals.medianBits m
          + stripedLevel s (RandomPositiveNaturals.medianBits m)
            (stripedPositiveMedianLevel m (RandomPositiveNaturals.medianBits m)) ≤ t ∧
        t ≤ 2 ^ RandomPositiveNaturals.medianBits m
          + stripedLevel s (RandomPositiveNaturals.medianBits m)
            (stripedPositiveMedianLevel m (RandomPositiveNaturals.medianBits m))
          + (if stripedCdf s (RandomPositiveNaturals.medianBits m)
                (stripedLevel s (RandomPositiveNaturals.medianBits m)
                  (stripedPositiveMedianLevel m (RandomPositiveNaturals.medianBits m)))
              = stripedPositiveMedianLevel m (RandomPositiveNaturals.medianBits m)
            then 1 else 0) := by
  obtain ⟨h1, h2⟩ := RandomPositiveNaturals.medianBits_spec hm
  have hρ := ratio_pos hm
  have hcoe := RandomPositiveNaturals.one_add_coe hm.le
  have hm0 : (0 : ℝ) < m := by rw [← hcoe]; exact one_add_pos _
  have h := StripedNaturalsWithBits.isMedian_iff (ν := geometricPos m) hs
    (RandomPositiveNaturals.medianBits m)
    (by rw [RandomPositiveNaturals.bits_real_ge]; exact h1)
    (by rw [RandomPositiveNaturals.bits_real_ge]; exact h2)
    (by
      rw [RandomPositiveNaturals.bits_real_singleton_succ, hcoe]
      exact div_pos (pow_pos hρ _) hm0) t
  rw [RandomPositiveNaturals.bits_real_ge, RandomPositiveNaturals.bits_real_singleton_succ,
    hcoe] at h
  exact h

/-- **For `1 < m < 2`** the only median is `1`. -/
theorem isMedian_iff_of_lt_two (hs : 1 < s) (hm1 : 1 < m) (hm2 : m < 2) (t : ℝ) :
    IsMedian natVal (stripedRandomPositiveNaturals s m) t ↔ t = 1 := by
  have := isProbabilityMeasure (m := m) hs
  have hcoe := RandomPositiveNaturals.one_add_coe hm1.le
  have hm2' : (m : ℝ) < 2 := by exact_mod_cast hm2
  have hρ : ratio (m - 1) < 1 / 2 := by
    unfold ratio
    rw [div_lt_iff₀ (one_add_pos _)]
    linarith
  have hlow : (stripedRandomPositiveNaturals s m).real {y | y < 1} < 1 / 2 := by
    rw [show {y : ℕ | y < 1} = {0} by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; omega,
      real_singleton_zero hs]
    norm_num
  have hhigh : (stripedRandomPositiveNaturals s m).real {y | 1 < y} < 1 / 2 := by
    rw [show {y : ℕ | 1 < y} = {n | 2 ^ 1 ≤ n} by
      ext y; simp only [Set.mem_ofPred_eq, pow_one]; omega,
      measureReal_ge_two_pow hs, pow_one]
    exact hρ
  rw [isMedian_iff_eq_nat hlow hhigh t, Nat.cast_one]

/-- **For `m = 2`** the medians are exactly the reals in `[1, 2]`. -/
theorem isMedian_iff_of_eq_two (hs : 1 < s) (t : ℝ) :
    IsMedian natVal (stripedRandomPositiveNaturals s 2) t ↔ 1 ≤ t ∧ t ≤ 2 := by
  have := isProbabilityMeasure (m := 2) hs
  have hρ : ratio (2 - 1) = 1 / 2 := by
    rw [show (2 : ℝ≥0) - 1 = 1 from tsub_eq_of_eq_add (by norm_num)]; unfold ratio; norm_num
  have hlow : (stripedRandomPositiveNaturals s 2).real {y | y < 1 + 1} = 1 / 2 := by
    rw [show {y : ℕ | y < 1 + 1} = {n | 2 ^ 1 ≤ n}ᶜ by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, pow_one]; omega,
      probReal_compl_eq_one_sub MeasurableSet.of_discrete, measureReal_ge_two_pow hs, pow_one,
      hρ]
    norm_num
  have hp1 : 0 < (stripedRandomPositiveNaturals s 2).real {1} := by
    have h := real_singleton_of_bits (m := 2) hs (by norm_num) (j := 0) (x := 0) (by norm_num)
    rw [show 0 + 2 ^ 0 = 1 by norm_num] at h
    rw [h, hρ]
    exact mul_pos (by norm_num) (StripedBits.weight_pos hs _ _ (by norm_num))
  have hp2 : 0 < (stripedRandomPositiveNaturals s 2).real {1 + 1} := by
    have h := real_singleton_of_bits (m := 2) hs (by norm_num) (j := 1) (x := 0) (by norm_num)
    rw [show 0 + 2 ^ 1 = 1 + 1 by norm_num] at h
    rw [h, hρ]
    exact mul_pos (by norm_num) (StripedBits.weight_pos hs _ _ (by norm_num))
  rw [isMedian_iff_of_half_nat hlow hp1 hp2 t]
  norm_num

end StripedRandomPositiveNaturals

end Azurite.Probability
