/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.StripedSigneds

@[expose] public section

/-!
# Striped naturals with a given bit length

Malachite's `get_striped_random_natural_with_bits(bits)` (`malachite-nz`), with mean run length
`m > 1`: `bits` striped bits are drawn (a striped number below `2^bits`,
`stripedBits bits m`), and then the highest of them is set, so that the result has exactly
`bits` bits. For `bits = 0` the result is `0`. This is `stripedNaturalWithBits bits m`, a
distribution on `ℕ`.

Setting the top bit forgets it, and what is left is striped: for `bits = n + 1`,

  `stripedNaturalWithBits (n + 1) m` is `2^n + U` with `U ∼ stripedBits n m` (`eq_shift`),

because the two `(n + 1)`-bit numbers with the same `n` low bits have probabilities adding up
to the striped probability of those low bits (`weight_high`). So, for `bits = n + 1`:

* `P(x + 2^n) = P_striped(x)`, and `P(x) = 0` for `x < 2^n` (`measure_singleton_add`,
  `measure_singleton_of_lt`);
* the modes are `2^n` and `2^(n+1) − 1` for `m > 2`, the two values whose low bits alternate
  for `m < 2`, and all of `[2^n, 2^(n+1))` for `m = 2` (`isMode_iff_of_two_lt`,
  `isMode_iff_of_lt_two`, `isMode_iff_of_eq_two`);
* the medians are the reals in `[2^n + 2^(n−1) − 1, 2^n + 2^(n−1)]` (`isMedian_iff`);
* the mean is `(3 · 2^n − 1)/2` (`mean_eq`), the mean of all the naturals with `n + 1` bits;
* the central moments are those of `stripedBits n m` (`centralMoment_eq`): the variance
  (`variance_eq`), the zero skewness (`skewness_eq`) and the excess kurtosis
  (`excessKurtosis_eq_moment`).

The shift lemmas `map_add_singleton`, `isMode_map_add` and `isMedian_map_add` are for any
distribution on `ℕ`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Azurite.Probability

/-- Malachite's `get_striped_random_natural_with_bits(bits)` with mean run length `m`: a striped
number below `2^bits` with its highest bit set; `0` for `bits = 0`. -/
noncomputable def stripedNaturalWithBits : ℕ → ℝ → Measure ℕ
  | 0, _ => Measure.dirac 0
  | n + 1, m => (stripedBits (n + 1) m).map fun x => if x < 2 ^ n then x + 2 ^ n else x

/-! ### Shifts of a distribution on `ℕ` -/

theorem map_add_apply (μ : Measure ℕ) (c : ℕ) (s : Set ℕ) :
    (μ.map fun y => y + c) s = μ {y | y + c ∈ s} :=
  Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete

theorem map_add_singleton (μ : Measure ℕ) (c x : ℕ) :
    (μ.map fun y => y + c) {x + c} = μ {x} := by
  rw [map_add_apply]
  congr 1
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  omega

theorem map_add_singleton_of_lt (μ : Measure ℕ) {c x : ℕ} (h : x < c) :
    (μ.map fun y => y + c) {x} = 0 := by
  have : {y : ℕ | y + c ∈ ({x} : Set ℕ)} = ∅ := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    omega
  rw [map_add_apply, this, measure_empty]

/-- The modes of a shifted distribution are the shifted modes. -/
theorem isMode_map_add (μ : Measure ℕ) [IsProbabilityMeasure μ] (c x : ℕ) :
    IsMode (μ.map fun y => y + c) x ↔ c ≤ x ∧ IsMode μ (x - c) := by
  unfold IsMode
  rcases Nat.lt_or_ge x c with hx | hx
  · constructor
    · intro h
      exfalso
      have h0 : ∀ k : ℕ, μ {k} = 0 := fun k => by
        have := h (k + c)
        rw [map_add_singleton, map_add_singleton_of_lt μ hx] at this
        exact le_antisymm this zero_le
      have hz : μ = 0 := Measure.ext_of_singleton fun k => by rw [h0 k]; simp
      have := measure_univ (μ := μ)
      rw [hz] at this
      simp at this
    · rintro ⟨h, -⟩; omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hx
    rw [Nat.add_sub_cancel, map_add_singleton]
    constructor
    · rintro h
      refine ⟨hx, fun y => ?_⟩
      rw [← map_add_singleton μ c y]
      exact h _
    · rintro ⟨-, h⟩ y
      rcases Nat.lt_or_ge y c with hy | hy
      · rw [map_add_singleton_of_lt μ hy]; exact zero_le
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hy
        rw [map_add_singleton]
        exact h j

/-- The medians of a shifted distribution are the shifted medians. -/
theorem isMedian_map_add (μ : Measure ℕ) (c : ℕ) (t : ℝ) :
    IsMedian natVal (μ.map fun y => y + c) t ↔ IsMedian natVal μ (t - c) := by
  unfold IsMedian
  rw [map_add_apply, map_add_apply]
  have h1 : {y : ℕ | y + c ∈ {ω : ℕ | natVal ω ≤ t}} = {ω | natVal ω ≤ t - c} := by
    ext y; simp only [Set.mem_ofPred_eq, natVal]; push_cast; constructor <;> intro h <;> linarith
  have h2 : {y : ℕ | y + c ∈ {ω : ℕ | t ≤ natVal ω}} = {ω | t - c ≤ natVal ω} := by
    ext y; simp only [Set.mem_ofPred_eq, natVal]; push_cast; constructor <;> intro h <;> linarith
  rw [h1, h2]

namespace StripedNaturalWithBits

open StripedBits

variable {m : ℝ} {n : ℕ}

/-- **Forgetting the top bit**: the two `(n + 1)`-bit numbers with low bits `x` have
probabilities adding up to the striped probability of `x`. -/
theorem weight_high : ∀ (n x : ℕ), x < 2 ^ n →
    stripedWeight m (n + 1) x + stripedWeight m (n + 1) (x + 2 ^ n) = stripedWeight m n x
  | 0, x, hx => by
    obtain rfl : x = 0 := by simpa using hx
    simp [weight_one, weight_zero]
    norm_num
  | 1, x, hx => by
    have hx' : x < 2 := by simpa using hx
    interval_cases x <;> simp [weight_add_two, weight_one] <;> ring
  | n + 2, x, hx => by
    have h4 : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
    have hp : 0 < 2 ^ (n + 1) := Nat.two_pow_pos _
    have hp1 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    rw [weight_add_two (n + 1) x, weight_add_two (n + 1) (x + 2 ^ (n + 2)),
      show (x + 2 ^ (n + 2)) / 2 = x / 2 + 2 ^ (n + 1) by omega,
      show (x + 2 ^ (n + 2)) % 2 = x % 2 by omega,
      show (x / 2 + 2 ^ (n + 1)) % 2 = x / 2 % 2 by omega, ← add_mul,
      weight_high (n + 1) (x / 2) (by omega), weight_add_two n x]

/-- **Setting the top bit of a striped number leaves the lower bits striped**: the result is
`2^n + U` with `U ∼ stripedBits n m`. -/
theorem eq_shift (hm : 1 < m) (n : ℕ) :
    stripedNaturalWithBits (n + 1) m = (stripedBits n m).map fun y => y + 2 ^ n := by
  have hP : 0 < 2 ^ n := Nat.two_pow_pos n
  have hP1 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  refine Measure.ext_of_singleton fun y => ?_
  rw [stripedNaturalWithBits, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton _)]
  rcases Nat.lt_or_ge y (2 ^ n) with h1 | h1
  · rw [map_add_singleton_of_lt _ h1,
      show (fun x : ℕ => if x < 2 ^ n then x + 2 ^ n else x) ⁻¹' {y} = ∅ by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        split_ifs <;> omega,
      measure_empty]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1
    rw [map_add_singleton, ← ofReal_measureReal, ← ofReal_measureReal]
    congr 1
    rw [measureReal_singleton hm]
    rcases Nat.lt_or_ge k (2 ^ n) with h2 | h2
    · rw [show (fun x : ℕ => if x < 2 ^ n then x + 2 ^ n else x) ⁻¹' {k + 2 ^ n}
          = {k} ∪ {k + 2 ^ n} by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union]
        split_ifs <;> omega,
        measureReal_union (by rw [Set.disjoint_singleton]; omega) (measurableSet_singleton _),
        measureReal_singleton hm, measureReal_singleton hm, weight_high n k h2]
    · rw [show (fun x : ℕ => if x < 2 ^ n then x + 2 ^ n else x) ⁻¹' {k + 2 ^ n}
          = {k + 2 ^ n} by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        split_ifs <;> omega,
        measureReal_singleton hm, weight_eq_zero _ _ (by omega), weight_eq_zero _ _ h2]

theorem isProbabilityMeasure (hm : 1 < m) : ∀ n, IsProbabilityMeasure (stripedNaturalWithBits n m)
  | 0 => by unfold stripedNaturalWithBits; infer_instance
  | n + 1 => by
    have := StripedBits.isProbabilityMeasure (n := n) hm
    rw [eq_shift hm]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr this

/-- Integrals are striped expectations of the shifted function. -/
theorem integral_eq (hm : 1 < m) (g : ℕ → ℝ) :
    ∫ x, g x ∂(stripedNaturalWithBits (n + 1) m)
      = StripedBits.expect m n fun x => g (x + 2 ^ n) := by
  rw [eq_shift hm, integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable, StripedBits.integral_eq hm]

/-- **The point probabilities**: `P(x + 2^n) = P_striped(x)`. -/
theorem measure_singleton_add (hm : 1 < m) (x : ℕ) :
    stripedNaturalWithBits (n + 1) m {x + 2 ^ n} = stripedBits n m {x} := by
  rw [eq_shift hm, map_add_singleton]

/-- **Nothing below `2^n` is generated.** -/
theorem measure_singleton_of_lt (hm : 1 < m) {x : ℕ} (hx : x < 2 ^ n) :
    stripedNaturalWithBits (n + 1) m {x} = 0 := by
  rw [eq_shift hm, map_add_singleton_of_lt _ hx]

/-- **The modes for `m > 2`** are the least and the greatest value, `2^n` and `2^(n+1) − 1`. -/
theorem isMode_iff_of_two_lt (hm : 2 < m) (hn : 1 ≤ n) (x : ℕ) :
    IsMode (stripedNaturalWithBits (n + 1) m) x ↔ x = 2 ^ n ∨ x = 2 ^ (n + 1) - 1 := by
  have := StripedBits.isProbabilityMeasure (n := n) (m := m) (by linarith)
  have hP : 0 < 2 ^ n := Nat.two_pow_pos n
  rw [eq_shift (by linarith), isMode_map_add, StripedBits.isMode_iff_of_two_lt hm hn, pow_succ]
  omega

/-- **The modes for `1 < m < 2`** are the values whose low bits alternate. -/
theorem isMode_iff_of_lt_two (hm1 : 1 < m) (hm2 : m < 2) (hn : 1 ≤ n) (x : ℕ) :
    IsMode (stripedNaturalWithBits (n + 1) m) x
      ↔ x = 2 ^ n / 3 + 2 ^ n ∨ x = 2 ^ (n + 1) / 3 + 2 ^ n := by
  have := StripedBits.isProbabilityMeasure (n := n) hm1
  rw [eq_shift hm1, isMode_map_add, StripedBits.isMode_iff_of_lt_two hm1 hm2 hn]
  omega

/-- **The modes for `m = 2`** are all the values. -/
theorem isMode_iff_of_eq_two (n x : ℕ) :
    IsMode (stripedNaturalWithBits (n + 1) 2) x ↔ 2 ^ n ≤ x ∧ x < 2 ^ (n + 1) := by
  have := StripedBits.isProbabilityMeasure (n := n) (m := 2) (by norm_num)
  rw [eq_shift (by norm_num), isMode_map_add, StripedBits.isMode_iff_of_eq_two, pow_succ]
  omega

/-- **The medians** are exactly the reals in `[2^n + 2^(n−1) − 1, 2^n + 2^(n−1)]`. -/
theorem isMedian_iff (hm : 1 < m) (hn : 1 ≤ n) (t : ℝ) :
    IsMedian natVal (stripedNaturalWithBits (n + 1) m) t
      ↔ 2 ^ n + 2 ^ (n - 1) - 1 ≤ t ∧ t ≤ 2 ^ n + 2 ^ (n - 1) := by
  rw [eq_shift hm, isMedian_map_add, StripedBits.isMedian_iff hm hn]
  push_cast
  constructor <;> rintro ⟨h1, h3⟩ <;> constructor <;> linarith

theorem expect_natVal (hm : 1 < m) :
    ∀ n, StripedBits.expect m n (fun x => natVal x) = (2 ^ n - 1) / 2
  | 0 => by rw [expect_zero]; simp [natVal]
  | n + 1 => by
    rw [← StripedBits.integral_eq hm, StripedBits.mean_eq hm (by omega)]

/-- **The mean** is `(3 · 2^n − 1)/2`, the mean of all the naturals with `n + 1` bits. -/
theorem mean_eq (hm : 1 < m) :
    ∫ x, natVal x ∂(stripedNaturalWithBits (n + 1) m) = (3 * 2 ^ n - 1) / 2 := by
  rw [integral_eq hm, show (fun x : ℕ => natVal (x + 2 ^ n))
      = fun x : ℕ => natVal x + 2 ^ n * 1 by
    funext x; simp only [natVal]; push_cast; ring,
    expect_add, expect_const_mul, expect_const, expect_natVal hm]
  ring

/-- **The central moments** are those of the striped low bits: a shift does not change them. -/
theorem centralMoment_eq (hm : 1 < m) (p : ℕ) :
    centralMoment natVal p (stripedNaturalWithBits (n + 1) m)
      = centralMoment natVal p (stripedBits n m) := by
  unfold centralMoment
  simp only [Pi.pow_apply, Pi.sub_apply]
  rw [mean_eq hm, integral_eq hm, StripedBits.integral_eq hm, StripedBits.integral_eq hm,
    expect_natVal hm]
  unfold StripedBits.expect
  refine sum_congr rfl fun x _ => ?_
  beta_reduce
  congr 2
  simp only [natVal]
  push_cast
  ring

theorem variance_eq_bits (hm : 1 < m) :
    variance natVal (stripedNaturalWithBits (n + 1) m) = variance natVal (stripedBits n m) := by
  rw [← centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable,
    centralMoment_eq hm, centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable]

/-- **The variance** is that of the striped low bits:
`((2 + β)(4^n − 1) − 6β G_{2β})/(12(2 − β))`. -/
theorem variance_eq (hm : 1 < m) (hn : 1 ≤ n) :
    variance natVal (stripedNaturalWithBits (n + 1) m)
      = ((2 + stripedCorr m) * (4 ^ n - 1)
          - 6 * stripedCorr m * geomSum (2 * stripedCorr m) n)
        / (12 * (2 - stripedCorr m)) := by
  rw [variance_eq_bits hm, StripedBits.variance_eq hm hn]

/-- **The skewness** is `0`. -/
theorem skewness_eq (hm : 1 < m) (hn : 1 ≤ n) :
    skewness natVal (stripedNaturalWithBits (n + 1) m) = 0 := by
  rw [skewness, centralMoment_eq hm, StripedBits.centralMoment_three_eq hm hn, zero_div]

/-- The fourth central moment is `M_4(n)/16`. -/
theorem centralMoment_four_eq_moment (hm : 1 < m) (hn : 1 ≤ n) :
    centralMoment natVal 4 (stripedNaturalWithBits (n + 1) m)
      = stripedMoment (stripedCorr m) n 4 / 16 := by
  rw [centralMoment_eq hm, StripedBits.centralMoment_four_eq_moment hm hn]

/-- **The excess kurtosis** is `M_4(n)/M_2(n)² − 3`, that of the striped low bits. -/
theorem excessKurtosis_eq_moment (hm : 1 < m) (hn : 1 ≤ n) :
    excessKurtosis natVal (stripedNaturalWithBits (n + 1) m)
      = stripedMoment (stripedCorr m) n 4 / stripedMoment (stripedCorr m) n 2 ^ 2 - 3 := by
  rw [← StripedBits.excessKurtosis_eq_moment hm hn, excessKurtosis, excessKurtosis,
    stdDev, stdDev, variance_eq_bits hm, centralMoment_eq hm]

end StripedNaturalWithBits

end Azurite.Probability
