/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.RandomNaturals

@[expose] public section

/-!
# Random positive naturals

Malachite's `random_positive_naturals(m)` (`malachite-nz`), `m > 1`: a bit length `b ≥ 1` from
the geometric distribution on `1, 2, 3, …` with mean `m`, then a natural chosen uniformly among
those with `b` bits. `randomPositiveNaturals m = randomNaturalsWithBits (geometricPos m)`.

With `ρ = (m − 1)/m`, the ratio of the bit-length distribution:

* **Probabilities** (`measure_singleton`): `P(0) = 0` and, for `n ≥ 1` with `b` bits,
  `P(n) = ρ^(b−1) / (m 2^(b−1))`. The only mode is `1` (`isMode_iff`).
* **A Pareto tail** (`measureReal_ge_two_pow`, `measureReal_ge_two_pow_pareto`):
  `P(X ≥ 2^j) = ρ^j = (2^j)^(−α)` with tail index `α = log₂(m/(m − 1))`.
* **Which moments exist** (`integrable_pow_iff`): `E[X^k]` is finite exactly when `ρ 2^k < 1`,
  that is, `(m − 1)(2^k − 1) < 1`. The mean exists exactly for `m < 2`
  (`integrable_natVal_iff`) and the variance exactly for `m < 4/3` (`integrable_sq_iff`).
* **The mean**, for `m < 2`: `(m + 1) / (2 (2 − m))` (`mean_eq`).
* **Medians** (`isMedian_iff`): with `j = ⌈log 2 / log(1 + 1/(m − 1))⌉ − 1` (`medianBits`; the
  median bit length is `j + 1`) and `c = (ρ^j − 1/2) m 2^j / ρ^j` (`medianOffset`), exactly the
  reals in `[2^j + ⌈c⌉ − 1, 2^j + ⌊c⌋]`. For `m < 2` this is the single point `1`, and for
  `m = 2` the interval `[1, 2]`.

The first part of the file proves these for `randomNaturalsWithBits ν` with any bit-length
distribution `ν` (`RandomNaturalsWithBits`): the probabilities, the tail, the linear
distribution function inside a binade, the medians (`isMedian_iff`), the moment criterion
(`lintegral_pow_lt_top_iff`: `E[X^k] < ∞` exactly when `∑ 2^(kb) ν{b} < ∞`) and the mean as a sum
over bit lengths (`lintegral_natVal`).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Azurite.Probability

open GeometricZero

/-- The mean of the naturals with `b` bits: `0` for `b = 0`, and `(3 · 2^(b−1) − 1)/2`. -/
noncomputable def bitsMean (b : ℕ) : ℝ := if b = 0 then 0 else (3 * 2 ^ (b - 1) - 1) / 2

theorem bitsMean_nonneg (b : ℕ) : 0 ≤ bitsMean b := by
  unfold bitsMean
  split_ifs
  · exact le_rfl
  · have : (1 : ℝ) ≤ 2 ^ (b - 1) := one_le_pow₀ (by norm_num)
    linarith

namespace RandomNaturalsWithBits

variable {ν : Measure ℕ}

/-- Expectations of a non-negative function: the mean over the bit length of the average over
the naturals of that bit length. -/
theorem lintegral_eq (f : ℕ → ℝ≥0∞) :
    ∫⁻ n, f n ∂(randomNaturalsWithBits ν)
      = ∑' b, (∑ n ∈ bitLengthFinset b, f n) / #(bitLengthFinset b) * ν {b} := by
  unfold randomNaturalsWithBits
  rw [Measure.lintegral_bind (RandomNaturals.aemeasurable_kernel _)
      (measurable_of_countable f).aemeasurable, lintegral_countable']
  refine tsum_congr fun b => ?_
  rw [lintegral_uniformOfFinset]

instance [IsProbabilityMeasure ν] : IsProbabilityMeasure (randomNaturalsWithBits ν) := by
  constructor
  unfold randomNaturalsWithBits
  rw [Measure.bind_apply MeasurableSet.univ (RandomNaturals.aemeasurable_kernel _)]
  simp

/-- **The probability of `n`**: that of its bit length `b`, divided by `2^(b−1)`. -/
theorem measure_singleton (n : ℕ) :
    randomNaturalsWithBits ν {n} = ν {Nat.size n} / 2 ^ (Nat.size n - 1) := by
  unfold randomNaturalsWithBits
  rw [Measure.bind_apply (measurableSet_singleton n) (RandomNaturals.aemeasurable_kernel _),
    lintegral_countable', tsum_eq_single (Nat.size n)]
  · rw [Measure.uniformOfFinset_apply_singleton_of_mem (mem_bitLengthFinset.mpr rfl),
      card_bitLengthFinset, div_eq_mul_inv, mul_comm]
    push_cast
    rfl
  · intro b hb
    rw [Measure.uniformOfFinset_apply_singleton_of_notMem
      (fun h => hb (mem_bitLengthFinset.mp h).symm), zero_mul]

/-- **The tail**: `P(X ≥ 2^j)` is the probability of a bit length above `j`. -/
theorem measure_ge_two_pow (j : ℕ) :
    randomNaturalsWithBits ν {n | 2 ^ j ≤ n} = ν {b | j + 1 ≤ b} := by
  unfold randomNaturalsWithBits
  rw [Measure.bind_apply MeasurableSet.of_discrete (RandomNaturals.aemeasurable_kernel _)]
  have hk : ∀ b : ℕ, Measure.uniformOfFinset (bitLengthFinset b) {n | 2 ^ j ≤ n}
      = ({b : ℕ | j + 1 ≤ b}).indicator (1 : ℕ → ℝ≥0∞) b := by
    intro b
    have hc : (#(bitLengthFinset b) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr (bitLengthFinset_nonempty b)).ne'
    rw [← lintegral_indicator_one MeasurableSet.of_discrete, lintegral_uniformOfFinset]
    by_cases hb : j + 1 ≤ b
    · rw [Set.indicator_of_mem hb, Pi.one_apply, Finset.sum_congr rfl fun n hn => by
        rw [Set.indicator_of_mem (by
          rw [Set.mem_ofPred_eq, ← Nat.lt_size, mem_bitLengthFinset.mp hn]; omega), Pi.one_apply],
        Finset.sum_const, nsmul_eq_mul, mul_one, ENNReal.div_self hc (by simp)]
    · rw [Set.indicator_of_notMem hb, Finset.sum_eq_zero fun n hn => by
        rw [Set.indicator_of_notMem (by
          rw [Set.mem_ofPred_eq, ← Nat.lt_size, mem_bitLengthFinset.mp hn]; omega)],
        ENNReal.zero_div]
  rw [lintegral_congr hk, lintegral_indicator_one MeasurableSet.of_discrete]

theorem measureReal_ge_two_pow (j : ℕ) :
    (randomNaturalsWithBits ν).real {n | 2 ^ j ≤ n} = ν.real {b | j + 1 ≤ b} := by
  rw [measureReal_def, measure_ge_two_pow, measureReal_def]

theorem two_inv_le_iff [IsProbabilityMeasure ν] (s : Set ℕ) :
    (2⁻¹ : ℝ≥0∞) ≤ randomNaturalsWithBits ν s ↔ 1 / 2 ≤ (randomNaturalsWithBits ν).real s := by
  rw [← ofReal_measureReal, show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp,
    ENNReal.ofReal_le_ofReal_iff measureReal_nonneg]

/-- The probability of a natural with `j + 1` bits. -/
theorem measureReal_singleton_of_bits {j n : ℕ} (h1 : 2 ^ j ≤ n) (h2 : n < 2 ^ (j + 1)) :
    (randomNaturalsWithBits ν).real {n} = ν.real {j + 1} / 2 ^ j := by
  have hsz : Nat.size n = j + 1 := by
    have := Nat.lt_size.mpr h1
    have := Nat.size_le.mpr h2
    omega
  rw [measureReal_def, measure_singleton, hsz, Nat.add_sub_cancel, ENNReal.toReal_div,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat, measureReal_def]

/-- **The distribution function inside a binade** is linear: for `0 ≤ i ≤ 2^j`,
`P(X < 2^j + i) = 1 − P(b ≥ j + 1) + i P(b = j + 1)/2^j`. -/
theorem measureReal_lt_of_bits [IsProbabilityMeasure ν] (j : ℕ) : ∀ i : ℕ, i ≤ 2 ^ j →
    (randomNaturalsWithBits ν).real {n | n < 2 ^ j + i}
      = 1 - ν.real {b | j + 1 ≤ b} + i * (ν.real {j + 1} / 2 ^ j)
  | 0, _ => by
    rw [show {n : ℕ | n < 2 ^ j + 0} = {n | 2 ^ j ≤ n}ᶜ by
      ext n; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]; omega,
      probReal_compl_eq_one_sub MeasurableSet.of_discrete, measureReal_ge_two_pow]
    simp
  | i + 1, hi => by
    rw [show {n : ℕ | n < 2 ^ j + (i + 1)} = {n | n < 2 ^ j + i} ∪ {2 ^ j + i} by
      ext n; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]; omega,
      measureReal_union (by simp) (measurableSet_singleton _),
      measureReal_lt_of_bits j i (by omega),
      measureReal_singleton_of_bits (j := j) (n := 2 ^ j + i) (by omega)
        (by rw [pow_succ]; omega)]
    push_cast
    ring

/-- **The medians**, when the median bit length is `j + 1`: if more than half of the mass has
bit length above `j`, at most half above `j + 1`, and the bit length `j + 2` has positive
probability, the medians are exactly the reals in `[2^j + ⌈c⌉ − 1, 2^j + ⌊c⌋]`, with
`c = (P(b ≥ j + 1) − 1/2) 2^j / P(b = j + 1)`. -/
theorem isMedian_iff [IsProbabilityMeasure ν] (j : ℕ) (h1 : 1 / 2 < ν.real {b | j + 1 ≤ b})
    (h2 : ν.real {b | j + 2 ≤ b} ≤ 1 / 2) (h3 : 0 < ν.real {j + 2}) (t : ℝ) :
    IsMedian natVal (randomNaturalsWithBits ν) t ↔
      (2 : ℝ) ^ j + ⌈(ν.real {b | j + 1 ≤ b} - 1 / 2) * 2 ^ j / ν.real {j + 1}⌉ - 1 ≤ t ∧
        t ≤ 2 ^ j + ⌊(ν.real {b | j + 1 ≤ b} - 1 / 2) * 2 ^ j / ν.real {j + 1}⌋ := by
  set T := ν.real {b | j + 1 ≤ b} with hT
  set T' := ν.real {b | j + 2 ≤ b} with hT'
  have hsplit : T = ν.real {j + 1} + T' := by
    rw [hT, hT', show {b : ℕ | j + 1 ≤ b} = {j + 1} ∪ {b | j + 2 ≤ b} by
      ext b; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]; omega,
      measureReal_union (by
        rw [Set.disjoint_singleton_left]; simp) MeasurableSet.of_discrete]
  have hp : 0 < ν.real {j + 1} := by linarith
  set q := ν.real {j + 1} / 2 ^ j with hq
  have hqpos : 0 < q := by positivity
  set c := (T - 1 / 2) * 2 ^ j / ν.real {j + 1} with hc
  have hcq : c * q = T - 1 / 2 := by
    rw [hc, hq]; field_simp
  have hNq : (2 : ℝ) ^ j * q = T - T' := by
    rw [hq, hsplit]; field_simp; ring
  have hc0 : 0 < c := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hqpos.le
    rw [hcq] at this
    linarith
  have hcN : c ≤ 2 ^ j := by
    have : c * q ≤ 2 ^ j * q := by rw [hcq, hNq]; linarith
    exact le_of_mul_le_mul_right this hqpos
  -- the distribution function `G x = P(X < x)`
  set G : ℕ → ℝ := fun x => (randomNaturalsWithBits ν).real {n | n < x} with hG
  have hmono : ∀ x y : ℕ, x ≤ y → G x ≤ G y := fun x y hxy =>
    measureReal_mono fun n (hn : n < x) => lt_of_lt_of_le hn hxy
  have hbin : ∀ i : ℕ, i ≤ 2 ^ j → G (2 ^ j + i) = 1 - T + i * q :=
    fun i hi => measureReal_lt_of_bits j i hi
  have hG0 : G (2 ^ j) = 1 - T := by simpa using hbin 0 (Nat.zero_le _)
  have hG1 : G (2 ^ (j + 1)) = 1 - T' := by
    have := hbin (2 ^ j) le_rfl
    rw [show 2 ^ j + 2 ^ j = 2 ^ (j + 1) by ring] at this
    rw [this]
    push_cast
    linarith
  have hG2 : 1 / 2 < G (2 ^ (j + 1) + 1) := by
    have hpos : 0 < (randomNaturalsWithBits ν).real {2 ^ (j + 1)} := by
      rw [measureReal_singleton_of_bits (j := j + 1) le_rfl
        (Nat.pow_lt_pow_right (by norm_num) (by omega))]
      positivity
    have : G (2 ^ (j + 1) + 1)
        = G (2 ^ (j + 1)) + (randomNaturalsWithBits ν).real {2 ^ (j + 1)} := by
      simp only [hG]
      rw [show {n : ℕ | n < 2 ^ (j + 1) + 1} = {n | n < 2 ^ (j + 1)} ∪ {2 ^ (j + 1)} by
        ext n; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]; omega,
        measureReal_union (by simp) (measurableSet_singleton _)]
    rw [this, hG1]
    linarith
  have hA : ∀ x : ℕ, 1 / 2 ≤ G x ↔ c ≤ (x : ℝ) - 2 ^ j := by
    intro x
    rcases Nat.lt_or_ge (2 ^ j) x with hx | hx
    · rcases Nat.lt_or_ge (2 ^ (j + 1)) x with hx2 | hx2
      · have h := hmono _ _ hx2.le
        have hxr : (2 : ℝ) ^ (j + 1) < x := by exact_mod_cast hx2
        rw [pow_succ] at hxr
        constructor
        · intro _; linarith
        · intro _; rw [hG1] at h; linarith
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hx.le
        rw [hbin i (by rw [pow_succ] at hx2; omega)]
        push_cast
        rw [add_sub_cancel_left]
        constructor
        · intro h
          have : c * q ≤ i * q := by rw [hcq]; linarith
          exact le_of_mul_le_mul_right this hqpos
        · intro h
          have : c * q ≤ i * q := mul_le_mul_of_nonneg_right h hqpos.le
          rw [hcq] at this
          linarith
    · have h := hmono _ _ hx
      have hxr : (x : ℝ) ≤ 2 ^ j := by exact_mod_cast hx
      rw [hG0] at h
      constructor
      · intro _; linarith
      · intro _; linarith
  have hB : ∀ x : ℕ, G x ≤ 1 / 2 ↔ (x : ℝ) - 2 ^ j ≤ c := by
    intro x
    rcases Nat.lt_or_ge (2 ^ j) x with hx | hx
    · rcases Nat.lt_or_ge (2 ^ (j + 1)) x with hx2 | hx2
      · have h := hmono _ _ (show 2 ^ (j + 1) + 1 ≤ x from hx2)
        have hxr : (2 : ℝ) ^ (j + 1) + 1 ≤ x := by exact_mod_cast hx2
        rw [pow_succ] at hxr
        constructor
        · intro _; linarith
        · intro _; linarith
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hx.le
        rw [hbin i (by rw [pow_succ] at hx2; omega)]
        push_cast
        rw [add_sub_cancel_left]
        constructor
        · intro h
          have : i * q ≤ c * q := by rw [hcq]; linarith
          exact le_of_mul_le_mul_right this hqpos
        · intro h
          have : i * q ≤ c * q := mul_le_mul_of_nonneg_right h hqpos.le
          rw [hcq] at this
          linarith
    · have h := hmono _ _ hx
      have hxr : (x : ℝ) ≤ 2 ^ j := by exact_mod_cast hx
      rw [hG0] at h
      constructor
      · intro _; linarith
      · intro _; linarith
  unfold IsMedian
  rw [two_inv_le_iff, two_inv_le_iff]
  have hceil : (1 : ℤ) ≤ ⌈c⌉ := Int.one_le_ceil_iff.mpr hc0
  rcases lt_or_ge t 0 with ht | ht
  · have hempty : {n : ℕ | natVal n ≤ t} = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, natVal]
      exact lt_of_lt_of_le ht (Nat.cast_nonneg n)
    rw [hempty, measureReal_empty]
    have h1' : (1 : ℝ) ≤ ⌈c⌉ := by exact_mod_cast hceil
    have h2' : (0 : ℝ) < 2 ^ j := by positivity
    constructor
    · rintro ⟨h, -⟩; norm_num at h
    · rintro ⟨h, -⟩; linarith
  · have hle : {n : ℕ | natVal n ≤ t} = {n | n < ⌊t⌋₊ + 1} := by
      ext n
      simp only [Set.mem_ofPred_eq, natVal, Nat.lt_succ_iff]
      exact (Nat.le_floor_iff ht).symm
    have hge : {n : ℕ | t ≤ natVal n} = {n | n < ⌈t⌉₊}ᶜ := by
      ext n
      simp only [Set.mem_ofPred_eq, natVal, Set.mem_compl_iff, not_lt]
      exact Nat.ceil_le.symm
    rw [hle, hge, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
    have hfl : ((⌊t⌋₊ : ℕ) : ℝ) = ((⌊t⌋ : ℤ) : ℝ) := natCast_floor_eq_intCast_floor ht
    have hcl : ((⌈t⌉₊ : ℕ) : ℝ) = ((⌈t⌉ : ℤ) : ℝ) := natCast_ceil_eq_intCast_ceil ht
    have hAt := hA (⌊t⌋₊ + 1)
    have hBt := hB ⌈t⌉₊
    simp only [hG] at hAt hBt
    rw [hAt, show (1 : ℝ) / 2 ≤ 1 - (randomNaturalsWithBits ν).real {n | n < ⌈t⌉₊}
        ↔ (randomNaturalsWithBits ν).real {n | n < ⌈t⌉₊} ≤ 1 / 2 by
        constructor <;> intro h <;> linarith,
      hBt]
    push_cast
    rw [hfl, hcl]
    constructor
    · rintro ⟨ha, hb⟩
      constructor
      · have : (⌈c⌉ : ℤ) ≤ ⌊t⌋ + 1 - 2 ^ j := Int.ceil_le.mpr (by push_cast; linarith)
        have h3 : ((2 ^ j + ⌈c⌉ - 1 : ℤ) : ℝ) ≤ t := Int.le_floor.mp (by omega)
        push_cast at h3
        linarith
      · have : (⌈t⌉ : ℤ) - 2 ^ j ≤ ⌊c⌋ := Int.le_floor.mpr (by push_cast; linarith)
        have h3 : t ≤ ((2 ^ j + ⌊c⌋ : ℤ) : ℝ) := Int.ceil_le.mp (by omega)
        push_cast at h3
        linarith
    · rintro ⟨ha, hb⟩
      constructor
      · have h3 : (2 ^ j + ⌈c⌉ - 1 : ℤ) ≤ ⌊t⌋ := Int.le_floor.mpr (by push_cast; linarith)
        have h4 : c ≤ ((⌊t⌋ + 1 - 2 ^ j : ℤ) : ℝ) := Int.ceil_le.mp (by omega)
        push_cast at h4
        linarith
      · have h3 : ⌈t⌉ ≤ (2 ^ j + ⌊c⌋ : ℤ) := Int.ceil_le.mpr (by push_cast; linarith)
        have h4 : ((⌈t⌉ - 2 ^ j : ℤ) : ℝ) ≤ c := Int.le_floor.mp (by omega)
        push_cast at h4
        linarith

theorem tsum_singleton [IsProbabilityMeasure ν] : ∑' b, ν {b} = 1 := by
  have h := lintegral_countable' (μ := ν) fun _ => (1 : ℝ≥0∞)
  simp only [lintegral_const, measure_univ, mul_one, one_mul] at h
  exact h.symm

/-- **Which moments exist**: `E[X^k]` is finite exactly when `∑ 2^(kb) ν{b}` is. -/
theorem lintegral_pow_lt_top_iff [IsProbabilityMeasure ν] (k : ℕ) :
    ∫⁻ n, (n : ℝ≥0∞) ^ k ∂(randomNaturalsWithBits ν) < ⊤
      ↔ ∑' b, ((2 : ℝ≥0∞) ^ b) ^ k * ν {b} < ⊤ := by
  rw [lintegral_eq]
  constructor
  · intro hfin
    have hterm : ∀ b : ℕ, ((2 : ℝ≥0∞) ^ b) ^ k * ν {b}
        ≤ (2 : ℝ≥0∞) ^ k * ((∑ n ∈ bitLengthFinset b, (n : ℝ≥0∞) ^ k) / #(bitLengthFinset b)
          * ν {b}) + ν {b} := by
      intro b
      rcases b with _ | b
      · simp
      · have hcard : (#(bitLengthFinset (b + 1)) : ℝ≥0∞) ≠ 0 := by
          exact_mod_cast (Finset.card_pos.mpr (bitLengthFinset_nonempty (b + 1))).ne'
        have hA : ((2 : ℝ≥0∞) ^ b) ^ k
            ≤ (∑ n ∈ bitLengthFinset (b + 1), (n : ℝ≥0∞) ^ k) / #(bitLengthFinset (b + 1)) := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl hcard) (Or.inl (by simp)), mul_comm,
            ← nsmul_eq_mul]
          refine Finset.card_nsmul_le_sum _ _ _ fun n hn => ?_
          have : 2 ^ b ≤ n := (Finset.mem_Ico.mp hn).1
          exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast this) k
        refine le_trans ?_ le_self_add
        rw [← mul_assoc]
        refine mul_le_mul_left (le_trans (le_of_eq ?_) (mul_le_mul_right hA _)) _
        rw [pow_succ, mul_pow, mul_comm]
    refine lt_of_le_of_lt (tsum_le_tsum hterm) ?_
    rw [tsum_add, ENNReal.tsum_mul_left, tsum_singleton]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) hfin, ENNReal.one_lt_top⟩
  · intro hfin
    refine lt_of_le_of_lt (tsum_le_tsum fun b => mul_le_mul_left ?_ _) hfin
    refine ENNReal.div_le_of_le_mul ?_
    rw [mul_comm, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun n hn => ?_
    have hn' : n < 2 ^ b := by
      have := Nat.lt_size_self n
      rwa [mem_bitLengthFinset.mp hn] at this
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn'.le) k

/-- The mean as a sum over the bit lengths. -/
theorem lintegral_natVal :
    ∫⁻ n, ENNReal.ofReal (natVal n) ∂(randomNaturalsWithBits ν)
      = ∑' b, ENNReal.ofReal (bitsMean b) * ν {b} := by
  rw [lintegral_eq]
  refine tsum_congr fun b => ?_
  congr 1
  rcases b with _ | b
  · simp [bitLengthFinset, natVal, bitsMean]
  · simp only [natVal, bitsMean, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => Nat.cast_nonneg n, card_bitLengthFinset,
      Nat.add_sub_cancel, RandomNaturals.sum_bitLengthFinset_succ,
      show ((2 ^ b : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ b) by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]; push_cast; rfl,
      ← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    field_simp

end RandomNaturalsWithBits

/-- `X^k` is integrable exactly when its expectation is finite. -/
theorem integrable_natVal_pow_iff (μ : Measure ℕ) (k : ℕ) :
    Integrable (fun n => natVal n ^ k) μ ↔ ∫⁻ n, (n : ℝ≥0∞) ^ k ∂μ < ⊤ := by
  have henorm : ∀ n : ℕ, ‖natVal n ^ k‖ₑ = (n : ℝ≥0∞) ^ k := by
    intro n
    rw [Real.eNorm_eq_ofReal (by unfold natVal; positivity), natVal,
      ENNReal.ofReal_pow (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  constructor
  · intro h
    have := h.2
    rw [hasFiniteIntegral_def, lintegral_congr henorm] at this
    exact this
  · intro h
    refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def, lintegral_congr henorm]
    exact h

/-- A geometric series of non-negative terms is finite exactly when its ratio is below `1`. -/
theorem tsum_ofReal_geometric_lt_top_iff {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) :
    ∑' b : ℕ, ENNReal.ofReal (c * r ^ b) < ⊤ ↔ r < 1 := by
  constructor
  · intro hfin
    by_contra h1
    push Not at h1
    have hterm : ∀ b : ℕ, ENNReal.ofReal c ≤ ENNReal.ofReal (c * r ^ b) := fun b =>
      ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hc.le (one_le_pow₀ h1))
    have htop : ∑' _ : ℕ, ENNReal.ofReal c = ⊤ :=
      ENNReal.tsum_const_eq_top_of_ne_zero (by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hc)
    have := tsum_le_tsum hterm
    rw [htop, top_le_iff] at this
    exact hfin.ne this
  · intro h1
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun b => by positivity)
      ((summable_geometric_of_lt_one hr h1).mul_left c)]
    exact ENNReal.ofReal_lt_top

/-! ### Random positive naturals -/

/-- Malachite's `random_positive_naturals(m)`, with mean bit length `m > 1`: the bit length is
geometric on `1, 2, 3, …` with mean `m`, and the natural is uniform among those of that bit
length. -/
noncomputable def randomPositiveNaturals (m : ℝ≥0) : Measure ℕ :=
  randomNaturalsWithBits (geometricPos m)

namespace RandomPositiveNaturals

variable {m : ℝ≥0}

instance : IsProbabilityMeasure (randomPositiveNaturals m) := by
  unfold randomPositiveNaturals; infer_instance

/-! #### The bit-length distribution -/

theorem bits_singleton_succ (b : ℕ) :
    geometricPos m {b + 1} = ENNReal.ofReal (ratio (m - 1) ^ b / (1 + ((m - 1 : ℝ≥0) : ℝ))) := by
  rw [GeometricPos.measure_singleton_succ, GeometricZero.measure_singleton]

theorem bits_real_singleton_succ (b : ℕ) :
    (geometricPos m).real {b + 1} = ratio (m - 1) ^ b / (1 + ((m - 1 : ℝ≥0) : ℝ)) := by
  rw [measureReal_def, bits_singleton_succ, ENNReal.toReal_ofReal (by
    have := ratio_nonneg (m - 1); have := one_add_pos (m - 1); positivity)]

theorem bits_real_ge (j : ℕ) : (geometricPos m).real {b | j + 1 ≤ b} = ratio (m - 1) ^ j := by
  rw [measureReal_def, GeometricPos.measure_apply,
    show (· + 1) ⁻¹' {b : ℕ | j + 1 ≤ b} = {b | j ≤ b} by
      ext b; simp only [Set.mem_preimage, Set.mem_ofPred_eq]; omega,
    ← measureReal_def, GeometricZero.measureReal_ge]

/-- Sums against the bit-length distribution, shifted to start at `0`. -/
theorem tsum_bits (F : ℕ → ℝ≥0∞) :
    ∑' b, F b * geometricPos m {b}
      = ∑' b, F (b + 1) * ENNReal.ofReal (ratio (m - 1) ^ b / (1 + ((m - 1 : ℝ≥0) : ℝ))) := by
  have h := tsum_eq_zero_add' (f := fun b => F b * geometricPos m {b}) CompleteLattice.summable
  beta_reduce at h
  rw [h, GeometricPos.measure_singleton_zero, mul_zero, zero_add]
  exact tsum_congr fun b => by rw [bits_singleton_succ]

theorem one_add_coe (hm : 1 ≤ m) : 1 + ((m - 1 : ℝ≥0) : ℝ) = m := by
  rw [GeometricPos.coe_sub_one hm]; ring

/-! #### Probabilities -/

/-- **`0` is never generated.** -/
theorem measure_singleton_zero : randomPositiveNaturals m {0} = 0 := by
  unfold randomPositiveNaturals
  rw [RandomNaturalsWithBits.measure_singleton, Nat.size_zero,
    GeometricPos.measure_singleton_zero, ENNReal.zero_div]

/-- **The probability of `n ≥ 1`** with `b` bits: `ρ^(b−1) / (m 2^(b−1))`. -/
theorem measure_singleton {n : ℕ} (hn : n ≠ 0) :
    randomPositiveNaturals m {n}
      = ENNReal.ofReal (ratio (m - 1) ^ (Nat.size n - 1) / (1 + ((m - 1 : ℝ≥0) : ℝ)))
        / 2 ^ (Nat.size n - 1) := by
  obtain ⟨b, hb⟩ : ∃ b, Nat.size n = b + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h => hn (Nat.size_eq_zero.mp h)
  unfold randomPositiveNaturals
  rw [RandomNaturalsWithBits.measure_singleton, hb, bits_singleton_succ, Nat.add_sub_cancel]

/-- **The tail**: `P(X ≥ 2^j) = ρ^j`. -/
theorem measureReal_ge_two_pow (j : ℕ) :
    (randomPositiveNaturals m).real {n | 2 ^ j ≤ n} = ratio (m - 1) ^ j := by
  unfold randomPositiveNaturals
  rw [RandomNaturalsWithBits.measureReal_ge_two_pow, bits_real_ge]

/-- **A Pareto tail**: `P(X ≥ x) = x^(−α)` at the powers of two `x = 2^j`, with tail index
`α = log₂(1 + 1/(m − 1)) = log₂(m/(m − 1))`. -/
theorem measureReal_ge_two_pow_pareto (hm : 1 < m) (j : ℕ) :
    (randomPositiveNaturals m).real {n | 2 ^ j ≤ n}
      = ((2 : ℝ) ^ j) ^ (-Real.logb 2 (1 + ((m - 1 : ℝ≥0) : ℝ)⁻¹)) := by
  have hμ : 0 < m - 1 := tsub_pos_of_lt hm
  have hpos : (0 : ℝ) < 1 + ((m - 1 : ℝ≥0) : ℝ)⁻¹ := by positivity
  rw [measureReal_ge_two_pow, ← Real.rpow_natCast 2 j, ← Real.rpow_mul (by norm_num),
    show (j : ℝ) * -Real.logb 2 (1 + ((m - 1 : ℝ≥0) : ℝ)⁻¹)
      = Real.logb 2 (1 + ((m - 1 : ℝ≥0) : ℝ)⁻¹) * -(j : ℝ) by ring,
    Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hpos,
    Real.rpow_neg hpos.le, Real.rpow_natCast, ratio_pow_eq hμ]

/-- **The only mode** is `1`. -/
theorem isMode_iff (n : ℕ) : IsMode (randomPositiveNaturals m) n ↔ n = 1 := by
  have hρ0 := ratio_nonneg (m - 1)
  have hρ1 := ratio_lt_one (m - 1)
  have h1 := one_add_pos (m - 1)
  have hone : randomPositiveNaturals m {1}
      = ENNReal.ofReal (1 / (1 + ((m - 1 : ℝ≥0) : ℝ))) := by
    rw [measure_singleton one_ne_zero]; simp
  have hle : ∀ k : ℕ, randomPositiveNaturals m {k}
      ≤ ENNReal.ofReal (ratio (m - 1) ^ (Nat.size k - 1) / (1 + ((m - 1 : ℝ≥0) : ℝ))) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [measure_singleton_zero]; exact zero_le
    · rw [measure_singleton hk.ne']
      exact ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' (one_le_pow₀ (by norm_num)))
  have hpos : 0 < randomPositiveNaturals m {1} := by
    rw [hone, ENNReal.ofReal_pos]; positivity
  constructor
  · intro h
    by_contra hn
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · have := h 1
      rw [measure_singleton_zero] at this
      exact absurd hpos (not_lt.mpr this)
    · have hsz : Nat.size n - 1 ≠ 0 := by
        have : 1 < Nat.size n := Nat.lt_size.mpr (by omega)
        omega
      have h2 := (h 1).trans (hle n)
      rw [hone, ENNReal.ofReal_le_ofReal_iff (by positivity), div_le_div_iff_of_pos_right h1]
        at h2
      exact absurd (pow_lt_one₀ hρ0 hρ1 hsz) (not_lt.mpr h2)
  · rintro rfl k
    refine (hle k).trans ?_
    rw [hone]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (pow_le_one₀ hρ0 hρ1.le) h1.le)

/-! #### Moments -/

/-- **Which moments exist**: `X^k` is integrable exactly when `ρ 2^k < 1`, that is, when
`(m − 1)(2^k − 1) < 1`. -/
theorem integrable_pow_iff (k : ℕ) :
    Integrable (fun n => natVal n ^ k) (randomPositiveNaturals m) ↔ ratio (m - 1) * 2 ^ k < 1 := by
  have h1 := one_add_pos (m - 1)
  have hρ0 := ratio_nonneg (m - 1)
  unfold randomPositiveNaturals
  rw [integrable_natVal_pow_iff, RandomNaturalsWithBits.lintegral_pow_lt_top_iff, tsum_bits,
    ← tsum_ofReal_geometric_lt_top_iff (c := 2 ^ k / (1 + ((m - 1 : ℝ≥0) : ℝ)))
      (by positivity) (by positivity)]
  refine Eq.to_iff (congrArg (· < ⊤) (tsum_congr fun b => ?_))
  rw [RandomNaturals.two_pow_ennreal, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [pow_succ]
  ring

/-- **The mean exists exactly when `m < 2`.** -/
theorem integrable_natVal_iff (hm : 1 ≤ m) :
    Integrable natVal (randomPositiveNaturals m) ↔ m < 2 := by
  have h := integrable_pow_iff (m := m) 1
  rw [RandomNaturals.ratio_mul_lt_one_iff, GeometricPos.coe_sub_one hm,
    show (fun n => natVal n ^ 1) = natVal by funext n; exact pow_one _] at h
  rw [h]
  constructor
  · intro h'
    have : (m : ℝ) < 2 := by linarith
    exact_mod_cast this
  · intro h'
    have : (m : ℝ) < 2 := by exact_mod_cast h'
    linarith

/-- **The variance exists exactly when `m < 4/3`.** -/
theorem integrable_sq_iff (hm : 1 ≤ m) :
    Integrable (fun n => natVal n ^ 2) (randomPositiveNaturals m) ↔ (m : ℝ) < 4 / 3 := by
  rw [integrable_pow_iff, RandomNaturals.ratio_mul_lt_one_iff, GeometricPos.coe_sub_one hm]
  constructor <;> intro h <;> linarith

/-- **The mean**, for `1 ≤ m < 2`: `(m + 1) / (2 (2 − m))`. -/
theorem mean_eq (hm1 : 1 ≤ m) (hm2 : m < 2) :
    ∫ n, natVal n ∂(randomPositiveNaturals m) = ((m : ℝ) + 1) / (2 * (2 - (m : ℝ))) := by
  have hρ0 := ratio_nonneg (m - 1)
  have hρ1 := ratio_lt_one (m - 1)
  have h1 := one_add_pos (m - 1)
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm2' : (m : ℝ) < 2 := by exact_mod_cast hm2
  have hcoe := GeometricPos.coe_sub_one hm1
  have h2ρ : 2 * ratio (m - 1) < 1 := by
    unfold ratio; rw [← mul_div_assoc, div_lt_one h1, hcoe]; linarith
  set g : ℕ → ℝ := fun b =>
    bitsMean (b + 1) * (ratio (m - 1) ^ b / (1 + ((m - 1 : ℝ≥0) : ℝ))) with hg
  have hg0 : ∀ b, 0 ≤ g b := fun b => mul_nonneg (bitsMean_nonneg _) (by positivity)
  have hfun : g = fun b => 3 / (2 * (1 + ((m - 1 : ℝ≥0) : ℝ))) * (2 * ratio (m - 1)) ^ b
      - 1 / (2 * (1 + ((m - 1 : ℝ≥0) : ℝ))) * ratio (m - 1) ^ b := by
    funext b
    simp only [hg, bitsMean, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [mul_pow]
    field_simp
  have hsum := ((hasSum_geometric_of_lt_one (by positivity) h2ρ).mul_left
      (3 / (2 * (1 + ((m - 1 : ℝ≥0) : ℝ))))).sub
    ((hasSum_geometric_of_lt_one hρ0 hρ1).mul_left (1 / (2 * (1 + ((m - 1 : ℝ≥0) : ℝ)))))
  rw [← hfun] at hsum
  unfold randomPositiveNaturals
  rw [integral_eq_lintegral_of_nonneg_ae (f := natVal)
      (Filter.Eventually.of_forall fun n => Nat.cast_nonneg n)
      (measurable_of_countable _).aestronglyMeasurable,
    RandomNaturalsWithBits.lintegral_natVal, tsum_bits,
    tsum_congr fun b => by rw [← ENNReal.ofReal_mul (bitsMean_nonneg _)],
    ← ENNReal.ofReal_tsum_of_nonneg hg0 hsum.summable,
    ENNReal.toReal_ofReal (tsum_nonneg hg0), hsum.tsum_eq]
  have e1 : 1 - 2 * ratio (m - 1) = (2 - (m : ℝ)) / m := by
    unfold ratio; rw [hcoe]; field_simp; ring
  have e2 : 1 - ratio (m - 1) = 1 / (m : ℝ) := by
    unfold ratio; rw [hcoe]; field_simp; ring
  have hne : (2 : ℝ) - m ≠ 0 := by linarith
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  rw [e1, e2, hcoe]
  field_simp
  ring

/-! #### Medians -/

/-- The median bit length less one: `j = ⌈log 2 / log(1 + 1/(m − 1))⌉ − 1`. -/
noncomputable def medianBits (m : ℝ≥0) : ℕ := ⌈threshold (m - 1)⌉₊ - 1

/-- The offset of the median inside its binade: `c = (ρ^j − 1/2) m 2^j / ρ^j`. -/
noncomputable def medianOffset (m : ℝ≥0) (j : ℕ) : ℝ :=
  (ratio (m - 1) ^ j - 1 / 2) * ((m : ℝ) * 2 ^ j) / ratio (m - 1) ^ j

/-- `j = ⌈log 2 / log(1 + 1/(m − 1))⌉ − 1` has `ρ^j > 1/2 ≥ ρ^(j+1)`. -/
theorem medianBits_spec (hm : 1 < m) :
    1 / 2 < ratio (m - 1) ^ medianBits m ∧ ratio (m - 1) ^ (medianBits m + 1) ≤ 1 / 2 := by
  have hμ : 0 < m - 1 := tsub_pos_of_lt hm
  have hpos : 0 < ⌈threshold (m - 1)⌉₊ := Nat.ceil_pos.mpr (threshold_pos hμ)
  unfold medianBits
  constructor
  · have hlt : ((⌈threshold (m - 1)⌉₊ - 1 : ℕ) : ℝ) < threshold (m - 1) :=
      Nat.lt_ceil.mp (by omega)
    by_contra hle
    exact absurd ((ratio_pow_le_half_iff hμ _).mp (not_lt.mp hle)) (not_le.mpr hlt)
  · rw [show ⌈threshold (m - 1)⌉₊ - 1 + 1 = ⌈threshold (m - 1)⌉₊ by omega]
    exact (ratio_pow_le_half_iff hμ _).mpr (Nat.le_ceil _)

/-- **The medians**, for `m > 1`: with `j = ⌈log 2 / log(1 + 1/(m − 1))⌉ − 1` and
`c = (ρ^j − 1/2) m 2^j / ρ^j`, exactly the reals in `[2^j + ⌈c⌉ − 1, 2^j + ⌊c⌋]`. -/
theorem isMedian_iff (hm : 1 < m) (t : ℝ) :
    IsMedian natVal (randomPositiveNaturals m) t ↔
      (2 : ℝ) ^ medianBits m + ⌈medianOffset m (medianBits m)⌉ - 1 ≤ t ∧
        t ≤ 2 ^ medianBits m + ⌊medianOffset m (medianBits m)⌋ := by
  obtain ⟨h1, h2⟩ := medianBits_spec hm
  have hμ : 0 < m - 1 := tsub_pos_of_lt hm
  have hcoe := one_add_coe hm.le
  have hm0 : (0 : ℝ) < m := by rw [← hcoe]; exact one_add_pos _
  have hR : 0 < ratio (m - 1) ^ medianBits m := by linarith
  have hρ : 0 < ratio (m - 1) := div_pos (by exact_mod_cast hμ) (one_add_pos _)
  have hc : (ratio (m - 1) ^ medianBits m - 1 / 2) * 2 ^ medianBits m
      / (ratio (m - 1) ^ medianBits m / (1 + ((m - 1 : ℝ≥0) : ℝ)))
      = medianOffset m (medianBits m) := by
    rw [medianOffset, hcoe]; field_simp
  have h := RandomNaturalsWithBits.isMedian_iff (ν := geometricPos m) (medianBits m)
    (by rw [bits_real_ge]; exact h1) (by rw [bits_real_ge]; exact h2)
    (by rw [bits_real_singleton_succ]; exact div_pos (pow_pos hρ _) (one_add_pos _)) t
  rw [bits_real_ge, bits_real_singleton_succ, hc] at h
  exact h

end RandomPositiveNaturals

end Azurite.Probability
