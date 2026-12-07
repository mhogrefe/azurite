/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.Geometric
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Data.Nat.Size
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
# Random naturals

Malachite's `random_naturals(m)` (`malachite-nz`): a bit length `b` from the geometric
distribution on `0, 1, 2, …` with mean `m`, then a natural chosen uniformly among those with
`b` bits (`0` for `b = 0`, the naturals of `[2^(b−1), 2^b)` otherwise). `randomNaturals m` is
this distribution, a special case of `randomNaturalsWithBits ν` for a bit-length distribution
`ν`. (The implementation draws the bit length from a `u64` geometric generator, which is
truncated at `2^64`; this is the distribution without that truncation.)

With `ρ = m/(1 + m)`:

* **Probabilities** (`measure_singleton`): `P(0) = 1/(1 + m)` and, for `n ≥ 1` with `b` bits,
  `P(n) = ρ^b / ((1 + m) 2^(b−1))`. The only mode is `0` (`isMode_iff`).
* **A Pareto tail** (`measureReal_ge_two_pow`, `measureReal_ge_two_pow_pareto`):
  `P(X ≥ 2^j) = ρ^(j+1) = ρ · (2^j)^(−α)` with tail index `α = log₂(1 + 1/m)`. Doubling `x`
  multiplies the tail by `ρ`, however large `x` is.
* **Which moments exist** (`integrable_pow_iff`, `lintegral_pow_lt_top_iff`): `E[X^k]` is finite
  exactly when `ρ 2^k < 1`, that is, `m (2^k − 1) < 1`, that is, `k < α`. So the mean exists
  exactly for `m < 1` (`integrable_natVal_iff`; for `m ≥ 1` the expectation is `∞`,
  `lintegral_eq_top`), the variance exactly for `m < 1/3` (`integrable_sq_iff`), and for the
  typical `m ≥ 1` no moment exists.
* **Medians.** For `m < 1` the only median is `0`, and for `m = 1` the medians are `[0, 1]`
  (`isMedian_iff_of_lt_one`, `isMedian_iff_of_eq_one`): `P(0) = 1/(1 + m)`. For `m > 1` let
  `j + 1` be the median bit length, the one with `ρ^(j+1) > 1/2 ≥ ρ^(j+2)`
  (`j + 2 = ⌈log 2 / log(1 + 1/m)⌉`: `medianBits`, `medianBits_spec`). Inside that binade the
  distribution function is linear (`measureReal_lt_of_bits`), and with

    `c = (ρ^(j+1) − 1/2) (1 + m) 2^j / ρ^(j+1)` (`medianOffset`, `0 < c ≤ 2^j`)

  the medians are exactly the reals in `[2^j + ⌈c⌉ − 1, 2^j + ⌊c⌋]` (`isMedian_iff_of_one_lt`,
  from `isMedian_iff`): the single
  natural `2^j + ⌊c⌋` unless `c` is an integer.
* **The mean**, for `m < 1`: `m (m + 2) / (2 (1 − m²))` (`mean_eq`); the naturals with `b + 1`
  bits average `(3 · 2^b − 1)/2`.

Expectations of non-negative functions are sums over the bit length (`lintegral_eq`).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Azurite.Probability

open GeometricZero

/-- The naturals with bit length `b`: `{0}` for `b = 0`, and `[2^(b−1), 2^b)` otherwise. -/
def bitLengthFinset : ℕ → Finset ℕ
  | 0 => {0}
  | b + 1 => Finset.Ico (2 ^ b) (2 ^ (b + 1))

theorem mem_bitLengthFinset {b n : ℕ} : n ∈ bitLengthFinset b ↔ Nat.size n = b := by
  rcases b with _ | b
  · simp [bitLengthFinset, Nat.size_eq_zero]
  · rw [bitLengthFinset, Finset.mem_Ico, ← Nat.lt_size, ← Nat.size_le]
    omega

theorem card_bitLengthFinset (b : ℕ) : #(bitLengthFinset b) = 2 ^ (b - 1) := by
  rcases b with _ | b
  · rfl
  · rw [bitLengthFinset, Nat.card_Ico, Nat.add_sub_cancel, pow_succ]; omega

theorem bitLengthFinset_nonempty (b : ℕ) : (bitLengthFinset b).Nonempty :=
  Finset.card_pos.mp (by rw [card_bitLengthFinset]; exact Nat.two_pow_pos _)

/-- A natural whose bit length is drawn from `ν`, uniform among the naturals of that bit
length. -/
noncomputable def randomNaturalsWithBits (ν : Measure ℕ) : Measure ℕ :=
  ν.bind fun b => Measure.uniformOfFinset (bitLengthFinset b)

/-- Malachite's `random_naturals(m)`, with mean bit length `m`: the bit length is geometric with
mean `m`, and the natural is uniform among those of that bit length. -/
noncomputable def randomNaturals (m : ℝ≥0) : Measure ℕ := randomNaturalsWithBits (geometricZero m)

theorem lintegral_uniformOfFinset (S : Finset ℕ) (f : ℕ → ℝ≥0∞) :
    ∫⁻ n, f n ∂(Measure.uniformOfFinset S) = (∑ n ∈ S, f n) / #S := by
  unfold Measure.uniformOfFinset
  rw [lintegral_finsetSum_measure, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, mul_comm]

instance (b : ℕ) : IsProbabilityMeasure (Measure.uniformOfFinset (bitLengthFinset b)) := by
  have hc : (#(bitLengthFinset b) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (bitLengthFinset_nonempty b)).ne'
  constructor
  rw [← lintegral_one, lintegral_uniformOfFinset]
  simp [ENNReal.div_self hc]

namespace RandomNaturals

variable {m : ℝ≥0}

theorem aemeasurable_kernel (ν : Measure ℕ) :
    AEMeasurable (fun b => Measure.uniformOfFinset (bitLengthFinset b)) ν :=
  (measurable_of_countable _).aemeasurable

/-- Expectations of a non-negative function: the mean over the bit length of the average over
the naturals of that bit length. -/
theorem lintegral_eq (f : ℕ → ℝ≥0∞) :
    ∫⁻ n, f n ∂(randomNaturals m)
      = ∑' b, (∑ n ∈ bitLengthFinset b, f n) / #(bitLengthFinset b)
          * ENNReal.ofReal (ratio m ^ b / (1 + m)) := by
  unfold randomNaturals randomNaturalsWithBits
  rw [Measure.lintegral_bind (aemeasurable_kernel _) (measurable_of_countable f).aemeasurable,
    lintegral_countable']
  refine tsum_congr fun b => ?_
  rw [lintegral_uniformOfFinset, GeometricZero.measure_singleton]

instance : IsProbabilityMeasure (randomNaturals m) := by
  constructor
  unfold randomNaturals randomNaturalsWithBits
  rw [Measure.bind_apply MeasurableSet.univ (aemeasurable_kernel _)]
  simp

/-- **The probability of `n`**: `ρ^b / ((1 + m) 2^(b−1))` with `b` the bit length of `n` and
`ρ = m/(1 + m)`; for `n = 0` this is `1/(1 + m)`. -/
theorem measure_singleton (n : ℕ) :
    randomNaturals m {n}
      = ENNReal.ofReal (ratio m ^ Nat.size n / (1 + m)) / 2 ^ (Nat.size n - 1) := by
  unfold randomNaturals randomNaturalsWithBits
  rw [Measure.bind_apply (measurableSet_singleton n) (aemeasurable_kernel _),
    lintegral_countable', tsum_eq_single (Nat.size n)]
  · rw [Measure.uniformOfFinset_apply_singleton_of_mem (mem_bitLengthFinset.mpr rfl),
      card_bitLengthFinset, GeometricZero.measure_singleton, div_eq_mul_inv, mul_comm]
    push_cast
    rfl
  · intro b hb
    rw [Measure.uniformOfFinset_apply_singleton_of_notMem
      (fun h => hb (mem_bitLengthFinset.mp h).symm), zero_mul]

/-- **The tail**: `P(X ≥ 2^j) = ρ^(j+1)`, the probability of a bit length above `j`. -/
theorem measure_ge_two_pow (j : ℕ) :
    randomNaturals m {n | 2 ^ j ≤ n} = ENNReal.ofReal (ratio m ^ (j + 1)) := by
  classical
  unfold randomNaturals randomNaturalsWithBits
  rw [Measure.bind_apply MeasurableSet.of_discrete (aemeasurable_kernel _)]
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
  rw [lintegral_congr hk, lintegral_indicator_one MeasurableSet.of_discrete,
    ← ofReal_measureReal, GeometricZero.measureReal_ge]

theorem measureReal_ge_two_pow (j : ℕ) :
    (randomNaturals m).real {n | 2 ^ j ≤ n} = ratio m ^ (j + 1) := by
  rw [measureReal_def, measure_ge_two_pow,
    ENNReal.toReal_ofReal (pow_nonneg (ratio_nonneg m) _)]

/-- **A Pareto tail**: `P(X ≥ x) = ρ · x^(−α)` at the powers of two `x = 2^j`, with tail index
`α = log₂(1 + 1/m)`. -/
theorem measureReal_ge_two_pow_pareto (hm : 0 < m) (j : ℕ) :
    (randomNaturals m).real {n | 2 ^ j ≤ n}
      = ratio m * ((2 : ℝ) ^ j) ^ (-Real.logb 2 (1 + (m : ℝ)⁻¹)) := by
  have hpos : (0 : ℝ) < 1 + (m : ℝ)⁻¹ := by positivity
  rw [measureReal_ge_two_pow, pow_succ', ← Real.rpow_natCast 2 j, ← Real.rpow_mul (by norm_num),
    show (j : ℝ) * -Real.logb 2 (1 + (m : ℝ)⁻¹) = Real.logb 2 (1 + (m : ℝ)⁻¹) * -(j : ℝ) by ring,
    Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hpos,
    Real.rpow_neg hpos.le, Real.rpow_natCast, ratio_pow_eq hm]

/-- **The only mode** is `0`. -/
theorem isMode_iff (n : ℕ) : IsMode (randomNaturals m) n ↔ n = 0 := by
  have hρ0 := ratio_nonneg m
  have hρ1 := ratio_lt_one m
  have h1 := one_add_pos m
  have h0 : randomNaturals m {0} = ENNReal.ofReal (1 / (1 + m)) := by
    rw [measure_singleton]; simp
  have hle : ∀ k : ℕ, randomNaturals m {k} ≤ ENNReal.ofReal (ratio m ^ Nat.size k / (1 + m)) := by
    intro k
    rw [measure_singleton]
    refine ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' ?_)
    exact one_le_pow₀ (by norm_num)
  constructor
  · intro h
    by_contra hn
    have hsz : Nat.size n ≠ 0 := fun hz => hn (Nat.size_eq_zero.mp hz)
    have h2 := (h 0).trans (hle n)
    rw [h0, ENNReal.ofReal_le_ofReal_iff (by positivity), div_le_div_iff_of_pos_right h1] at h2
    exact absurd (pow_lt_one₀ hρ0 hρ1 hsz) (not_lt.mpr h2)
  · rintro rfl k
    refine (hle k).trans ?_
    rw [h0]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (pow_le_one₀ hρ0 hρ1.le) h1.le)

/-! ### Moments -/

theorem ratio_mul_lt_one_iff (k : ℕ) : ratio m * 2 ^ k < 1 ↔ (m : ℝ) * (2 ^ k - 1) < 1 := by
  have h := one_add_pos m
  unfold ratio
  rw [div_mul_eq_mul_div, div_lt_one h]
  constructor <;> intro h' <;> linarith

theorem two_pow_ennreal (b k : ℕ) : ((2 : ℝ≥0∞) ^ b) ^ k = ENNReal.ofReal (((2 : ℝ) ^ b) ^ k) := by
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

/-- **The `k`-th moment is finite exactly when `ρ 2^k < 1`.** -/
theorem lintegral_pow_lt_top_iff (k : ℕ) :
    ∫⁻ n, (n : ℝ≥0∞) ^ k ∂(randomNaturals m) < ⊤ ↔ ratio m * 2 ^ k < 1 := by
  have hρ0 := ratio_nonneg m
  have h1 := one_add_pos m
  rw [lintegral_eq]
  constructor
  · intro hfin
    by_contra hr
    push Not at hr
    have hρpos : 0 < ratio m := by
      by_contra h0
      have : ratio m = 0 := le_antisymm (not_lt.mp h0) hρ0
      rw [this, zero_mul] at hr
      linarith
    have hc : ENNReal.ofReal (ratio m / (1 + m)) ≠ 0 := by
      rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
    have hterm : ∀ b : ℕ, ENNReal.ofReal (ratio m / (1 + m))
        ≤ (∑ n ∈ bitLengthFinset (b + 1), (n : ℝ≥0∞) ^ k) / #(bitLengthFinset (b + 1))
          * ENNReal.ofReal (ratio m ^ (b + 1) / (1 + m)) := by
      intro b
      have hcard : (#(bitLengthFinset (b + 1)) : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.mpr (bitLengthFinset_nonempty (b + 1))).ne'
      have hA : ((2 : ℝ≥0∞) ^ b) ^ k
          ≤ (∑ n ∈ bitLengthFinset (b + 1), (n : ℝ≥0∞) ^ k) / #(bitLengthFinset (b + 1)) := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hcard) (Or.inl (by simp)), mul_comm,
          ← nsmul_eq_mul]
        refine Finset.card_nsmul_le_sum _ _ _ fun n hn => ?_
        have : 2 ^ b ≤ n := (Finset.mem_Ico.mp hn).1
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast this) k
      refine le_trans ?_ (mul_le_mul_left hA _)
      rw [two_pow_ennreal, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow : 1 ≤ (ratio m * 2 ^ k) ^ b := one_le_pow₀ hr
      have : ((2 : ℝ) ^ b) ^ k * (ratio m ^ (b + 1) / (1 + m))
          = (ratio m * 2 ^ k) ^ b * (ratio m / (1 + m)) := by ring
      rw [this]
      exact le_mul_of_one_le_left (by positivity) hpow
    have htop : ∑' _ : ℕ, ENNReal.ofReal (ratio m / (1 + m)) = ⊤ :=
      ENNReal.tsum_const_eq_top_of_ne_zero hc
    have := (tsum_le_tsum hterm).trans (tsum_comp_le_tsum_of_injective
      Nat.succ_injective fun b => (∑ n ∈ bitLengthFinset b, (n : ℝ≥0∞) ^ k)
        / #(bitLengthFinset b) * ENNReal.ofReal (ratio m ^ b / (1 + m)))
    rw [htop, top_le_iff] at this
    exact hfin.ne this
  · intro hr
    have hr0 : 0 ≤ ratio m * 2 ^ k := by positivity
    have hsum : Summable fun b : ℕ => (ratio m * 2 ^ k) ^ b / (1 + m) :=
      (summable_geometric_of_lt_one hr0 hr).div_const _
    have hterm : ∀ b : ℕ, (∑ n ∈ bitLengthFinset b, (n : ℝ≥0∞) ^ k) / #(bitLengthFinset b)
          * ENNReal.ofReal (ratio m ^ b / (1 + m))
        ≤ ENNReal.ofReal ((ratio m * 2 ^ k) ^ b / (1 + m)) := by
      intro b
      have hA : (∑ n ∈ bitLengthFinset b, (n : ℝ≥0∞) ^ k) / #(bitLengthFinset b)
          ≤ ((2 : ℝ≥0∞) ^ b) ^ k := by
        refine ENNReal.div_le_of_le_mul ?_
        rw [mul_comm, ← nsmul_eq_mul]
        refine Finset.sum_le_card_nsmul _ _ _ fun n hn => ?_
        have hn' : n < 2 ^ b := by
          have := Nat.lt_size_self n
          rwa [mem_bitLengthFinset.mp hn] at this
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn'.le) k
      refine (mul_le_mul_left hA _).trans ?_
      rw [two_pow_ennreal, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      ring
    refine lt_of_le_of_lt (tsum_le_tsum hterm) ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun b => by positivity) hsum]
    exact ENNReal.ofReal_lt_top

/-- **Which moments exist**: `X^k` is integrable exactly when `ρ 2^k < 1`, that is, when
`m (2^k − 1) < 1`. -/
theorem integrable_pow_iff (k : ℕ) :
    Integrable (fun n => natVal n ^ k) (randomNaturals m) ↔ ratio m * 2 ^ k < 1 := by
  rw [← lintegral_pow_lt_top_iff]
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

/-- **The mean exists exactly when `m < 1`.** -/
theorem integrable_natVal_iff : Integrable natVal (randomNaturals m) ↔ m < 1 := by
  have h := integrable_pow_iff (m := m) 1
  rw [ratio_mul_lt_one_iff, show (fun n => natVal n ^ 1) = natVal by funext n; exact pow_one _]
    at h
  rw [h]
  norm_num

/-- **The variance exists exactly when `m < 1/3`.** -/
theorem integrable_sq_iff :
    Integrable (fun n => natVal n ^ 2) (randomNaturals m) ↔ (m : ℝ) < 1 / 3 := by
  rw [integrable_pow_iff, ratio_mul_lt_one_iff]
  constructor <;> intro h <;> linarith

theorem sum_range_add_cast (c : ℝ) (N : ℕ) :
    ∑ i ∈ range N, (c + (i : ℝ)) = N * c + (N : ℝ) * (N - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- The naturals with `b + 1` bits sum to `2^b (3 · 2^b − 1)/2`. -/
theorem sum_bitLengthFinset_succ (b : ℕ) :
    ∑ n ∈ bitLengthFinset (b + 1), (n : ℝ) = (2 : ℝ) ^ b * (3 * 2 ^ b - 1) / 2 := by
  rw [bitLengthFinset, Finset.sum_Ico_eq_sum_range,
    show 2 ^ (b + 1) - 2 ^ b = 2 ^ b by rw [pow_succ]; omega]
  have := sum_range_add_cast ((2 : ℝ) ^ b) (2 ^ b)
  push_cast at this ⊢
  rw [this]
  ring

/-- **The mean**, for `m < 1`: `m (m + 2) / (2 (1 − m²))`. -/
theorem mean_eq (hm : m < 1) :
    ∫ n, natVal n ∂(randomNaturals m) = (m : ℝ) * (m + 2) / (2 * (1 - (m : ℝ) ^ 2)) := by
  have hρ0 := ratio_nonneg m
  have hρ1 := ratio_lt_one m
  have h1 := one_add_pos m
  have hm' : (m : ℝ) < 1 := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := NNReal.coe_nonneg m
  have h2ρ : 2 * ratio m < 1 := by
    unfold ratio; rw [← mul_div_assoc, div_lt_one h1]; linarith
  -- the mean of the naturals with `b` bits
  set a : ℕ → ℝ := fun b => if b = 0 then 0 else (3 * 2 ^ (b - 1) - 1) / 2 with ha
  have ha0 : ∀ b, 0 ≤ a b := by
    intro b
    simp only [ha]
    split_ifs
    · exact le_rfl
    · have : (1 : ℝ) ≤ 2 ^ (b - 1) := one_le_pow₀ (by norm_num)
      linarith
  have hA : ∀ b : ℕ, (∑ n ∈ bitLengthFinset b, ENNReal.ofReal (natVal n)) / #(bitLengthFinset b)
      = ENNReal.ofReal (a b) := by
    intro b
    rcases b with _ | b
    · simp [bitLengthFinset, natVal, ha]
    · simp only [natVal, ha, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [← ENNReal.ofReal_sum_of_nonneg fun n _ => Nat.cast_nonneg n, card_bitLengthFinset,
        Nat.add_sub_cancel, sum_bitLengthFinset_succ,
        show ((2 ^ b : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ b) by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]; push_cast; rfl,
        ← ENNReal.ofReal_div_of_pos (by positivity)]
      congr 1
      field_simp
  set g : ℕ → ℝ := fun b => a b * (ratio m ^ b / (1 + m)) with hg
  have hg0 : ∀ b, 0 ≤ g b := fun b => mul_nonneg (ha0 b) (by positivity)
  have hshift : (fun b => g (b + 1))
      = fun b => 3 * ratio m / (2 * (1 + m)) * (2 * ratio m) ^ b
        - ratio m / (2 * (1 + m)) * ratio m ^ b := by
    funext b
    simp only [hg, ha, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [mul_pow, pow_succ]
    field_simp
  have hsum1 := (hasSum_geometric_of_lt_one (by positivity) h2ρ).mul_left
    (3 * ratio m / (2 * (1 + m)))
  have hsum2 := (hasSum_geometric_of_lt_one hρ0 hρ1).mul_left (ratio m / (2 * (1 + m)))
  have hsum := hsum1.sub hsum2
  rw [← hshift] at hsum
  have hsum' := (hasSum_nat_add_iff 1).mp hsum
  have hg00 : g 0 = 0 := by simp [hg, ha]
  simp only [Finset.sum_range_one, hg00, add_zero] at hsum'
  rw [integral_eq_lintegral_of_nonneg_ae (f := natVal)
      (Filter.Eventually.of_forall fun n => Nat.cast_nonneg n)
      (measurable_of_countable _).aestronglyMeasurable, lintegral_eq,
    tsum_congr fun b => by rw [hA b, ← ENNReal.ofReal_mul (ha0 b)],
    ← ENNReal.ofReal_tsum_of_nonneg hg0 hsum'.summable,
    ENNReal.toReal_ofReal (tsum_nonneg hg0), hsum'.tsum_eq]
  have e1 : 1 - 2 * ratio m = (1 - (m : ℝ)) / (1 + m) := by unfold ratio; field_simp; ring
  have e2 : 1 - ratio m = 1 / (1 + (m : ℝ)) := by unfold ratio; field_simp; ring
  have hne : (1 : ℝ) - m ≠ 0 := by linarith
  have hne2 : 1 - (m : ℝ) ^ 2 ≠ 0 := by nlinarith
  rw [e1, e2]
  unfold ratio
  field_simp
  ring

/-- **No mean** for `m ≥ 1`: the expectation is infinite. -/
theorem lintegral_eq_top (hm : 1 ≤ m) : ∫⁻ n, (n : ℝ≥0∞) ∂(randomNaturals m) = ⊤ := by
  have h := lintegral_pow_lt_top_iff (m := m) 1
  rw [ratio_mul_lt_one_iff] at h
  simp only [pow_one] at h
  by_contra hne
  have := h.mp (lt_top_iff_ne_top.mpr hne)
  norm_num at this
  exact absurd this (not_lt.mpr hm)

/-! ### Medians -/

theorem two_inv_le_iff (s : Set ℕ) :
    (2⁻¹ : ℝ≥0∞) ≤ randomNaturals m s ↔ 1 / 2 ≤ (randomNaturals m).real s := by
  rw [← ofReal_measureReal, show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp,
    ENNReal.ofReal_le_ofReal_iff measureReal_nonneg]

/-- The probability of a natural with `j + 1` bits. -/
theorem measureReal_singleton_of_bits {j n : ℕ} (h1 : 2 ^ j ≤ n) (h2 : n < 2 ^ (j + 1)) :
    (randomNaturals m).real {n} = ratio m ^ (j + 1) / ((1 + m) * 2 ^ j) := by
  have hsz : Nat.size n = j + 1 := by
    have := Nat.lt_size.mpr h1
    have := Nat.size_le.mpr h2
    omega
  rw [measureReal_def, measure_singleton, hsz, Nat.add_sub_cancel,
    ENNReal.toReal_div, ENNReal.toReal_ofReal (by have := ratio_nonneg m; positivity),
    ENNReal.toReal_pow, ENNReal.toReal_ofNat, div_div]

/-- **The distribution function inside a binade**: for `0 ≤ i ≤ 2^j`,
`P(X < 2^j + i) = 1 − ρ^(j+1) + i ρ^(j+1) / ((1 + m) 2^j)`. -/
theorem measureReal_lt_of_bits (j : ℕ) : ∀ i : ℕ, i ≤ 2 ^ j →
    (randomNaturals m).real {n | n < 2 ^ j + i}
      = 1 - ratio m ^ (j + 1) + i * (ratio m ^ (j + 1) / ((1 + m) * 2 ^ j))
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

/-- The offset of the median inside its binade:
`c = (ρ^(j+1) − 1/2) (1 + m) 2^j / ρ^(j+1)`. -/
noncomputable def medianOffset (m : ℝ≥0) (j : ℕ) : ℝ :=
  (ratio m ^ (j + 1) - 1 / 2) * ((1 + m) * 2 ^ j) / ratio m ^ (j + 1)

/-- **The medians**, when the median bit length is `j + 1` (`ρ^(j+1) > 1/2 ≥ ρ^(j+2)`): exactly
the reals in `[2^j + ⌈c⌉ − 1, 2^j + ⌊c⌋]`, with `c` the `medianOffset`. A single natural when
`c` is not an integer, and two consecutive naturals with the reals between them when it is. -/
theorem isMedian_iff (j : ℕ) (h1 : 1 / 2 < ratio m ^ (j + 1)) (h2 : ratio m ^ (j + 2) ≤ 1 / 2)
    (t : ℝ) :
    IsMedian natVal (randomNaturals m) t ↔
      (2 : ℝ) ^ j + ⌈medianOffset m j⌉ - 1 ≤ t ∧ t ≤ 2 ^ j + ⌊medianOffset m j⌋ := by
  have hρ0 := ratio_nonneg m
  have hρ1 := ratio_lt_one m
  have hm1 := one_add_pos m
  have hR : 0 < ratio m ^ (j + 1) := by linarith
  set q := ratio m ^ (j + 1) / ((1 + m) * 2 ^ j) with hq
  have hqpos : 0 < q := by positivity
  set c := medianOffset m j with hc
  have hcq : c * q = ratio m ^ (j + 1) - 1 / 2 := by
    rw [hc, hq, medianOffset]; field_simp
  have hNq : (2 : ℝ) ^ j * q = ratio m ^ (j + 1) - ratio m ^ (j + 2) := by
    rw [hq, pow_succ (ratio m) (j + 1)]
    unfold ratio
    field_simp
    ring
  have hc0 : 0 < c := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hqpos.le
    rw [hcq] at this
    linarith
  have hcN : c ≤ 2 ^ j := by
    have : c * q ≤ 2 ^ j * q := by rw [hcq, hNq]; linarith
    exact le_of_mul_le_mul_right this hqpos
  -- the distribution function `G x = P(X < x)`
  set G : ℕ → ℝ := fun x => (randomNaturals m).real {n | n < x} with hG
  have hmono : ∀ x y : ℕ, x ≤ y → G x ≤ G y := fun x y hxy =>
    measureReal_mono fun n (hn : n < x) => lt_of_lt_of_le hn hxy
  have hbin : ∀ i : ℕ, i ≤ 2 ^ j → G (2 ^ j + i) = 1 - ratio m ^ (j + 1) + i * q :=
    fun i hi => measureReal_lt_of_bits j i hi
  have hG0 : G (2 ^ j) = 1 - ratio m ^ (j + 1) := by simpa using hbin 0 (Nat.zero_le _)
  have hG1 : G (2 ^ (j + 1)) = 1 - ratio m ^ (j + 2) := by
    have := hbin (2 ^ j) le_rfl
    rw [show 2 ^ j + 2 ^ j = 2 ^ (j + 1) by ring] at this
    rw [this]
    push_cast
    linarith
  have hG2 : 1 / 2 < G (2 ^ (j + 1) + 1) := by
    have hpos : 0 < (randomNaturals m).real {2 ^ (j + 1)} := by
      rw [measureReal_singleton_of_bits (j := j + 1) le_rfl
        (Nat.pow_lt_pow_right (by norm_num) (by omega))]
      have : 0 < ratio m := by
        by_contra h0
        have : ratio m = 0 := le_antisymm (not_lt.mp h0) hρ0
        rw [this, zero_pow (by omega)] at h1
        linarith
      positivity
    have : G (2 ^ (j + 1) + 1) = G (2 ^ (j + 1)) + (randomNaturals m).real {2 ^ (j + 1)} := by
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
    rw [hAt, show (1 : ℝ) / 2 ≤ 1 - (randomNaturals m).real {n | n < ⌈t⌉₊}
        ↔ (randomNaturals m).real {n | n < ⌈t⌉₊} ≤ 1 / 2 by constructor <;> intro h <;> linarith,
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

/-- For `m > 1` the median bit length exists: some `j` has `ρ^(j+1) > 1/2 ≥ ρ^(j+2)`. -/
theorem exists_median_bits (hm : 1 < m) :
    ∃ j : ℕ, 1 / 2 < ratio m ^ (j + 1) ∧ ratio m ^ (j + 2) ≤ 1 / 2 := by
  have hρ0 := ratio_nonneg m
  have hρ1 := ratio_lt_one m
  have h1 := one_add_pos m
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  have hρ : 1 / 2 < ratio m := by
    unfold ratio; rw [lt_div_iff₀ h1]; linarith
  have hex : ∃ n : ℕ, ratio m ^ n ≤ 1 / 2 := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hρ1
    exact ⟨n, hn.le⟩
  classical
  have hspec := Nat.find_spec hex
  set n₀ := Nat.find hex with hn₀
  have h2 : 2 ≤ n₀ := by
    by_contra hlt
    have : n₀ = 0 ∨ n₀ = 1 := by omega
    rcases this with h | h
    · rw [h] at hspec; norm_num at hspec
    · rw [h, pow_one] at hspec; linarith
  refine ⟨n₀ - 2, ?_, ?_⟩
  · exact not_le.mp (Nat.find_min hex (show n₀ - 2 + 1 < n₀ by omega))
  · rwa [show n₀ - 2 + 2 = n₀ by omega]

/-- The median bit length less one, for `m > 1`: `j = ⌈log 2 / log(1 + 1/m)⌉ − 2`. -/
noncomputable def medianBits (m : ℝ≥0) : ℕ := ⌈threshold m⌉₊ - 2

/-- **The median bit length, explicitly**: for `m > 1`, `j = ⌈log 2 / log(1 + 1/m)⌉ − 2` has
`ρ^(j+1) > 1/2 ≥ ρ^(j+2)`. -/
theorem medianBits_spec (hm : 1 < m) :
    1 / 2 < ratio m ^ (medianBits m + 1) ∧ ratio m ^ (medianBits m + 2) ≤ 1 / 2 := by
  have hm0 : 0 < m := lt_trans zero_lt_one hm
  have h1 := one_add_pos m
  have hm' : (1 : ℝ) < m := by exact_mod_cast hm
  have hρ : 1 / 2 < ratio m := by
    unfold ratio; rw [lt_div_iff₀ h1]; linarith
  -- `⌈t⌉ ≥ 2`, since `ρ^0` and `ρ^1` exceed `1/2`
  have h2 : 2 ≤ ⌈threshold m⌉₊ := by
    by_contra hlt
    have hle : threshold m ≤ ((1 : ℕ) : ℝ) :=
      (Nat.ceil_le.mp (show ⌈threshold m⌉₊ ≤ 1 by omega))
    have := (ratio_pow_le_half_iff hm0 1).mpr hle
    rw [pow_one] at this
    linarith
  unfold medianBits
  constructor
  · have hlt : ((⌈threshold m⌉₊ - 2 + 1 : ℕ) : ℝ) < threshold m :=
      Nat.lt_ceil.mp (by omega)
    by_contra hle
    exact absurd ((ratio_pow_le_half_iff hm0 _).mp (not_lt.mp hle)) (not_le.mpr hlt)
  · rw [show ⌈threshold m⌉₊ - 2 + 2 = ⌈threshold m⌉₊ by omega]
    exact (ratio_pow_le_half_iff hm0 _).mpr (Nat.le_ceil _)

/-- **The medians, explicitly**, for `m > 1`: with `j = ⌈log 2 / log(1 + 1/m)⌉ − 2` and
`c = (ρ^(j+1) − 1/2) (1 + m) 2^j / ρ^(j+1)`, exactly the reals in
`[2^j + ⌈c⌉ − 1, 2^j + ⌊c⌋]`. -/
theorem isMedian_iff_of_one_lt (hm : 1 < m) (t : ℝ) :
    IsMedian natVal (randomNaturals m) t ↔
      (2 : ℝ) ^ medianBits m + ⌈medianOffset m (medianBits m)⌉ - 1 ≤ t ∧
        t ≤ 2 ^ medianBits m + ⌊medianOffset m (medianBits m)⌋ :=
  isMedian_iff (medianBits m) (medianBits_spec hm).1 (medianBits_spec hm).2 t

/-- **For `m < 1` the only median is `0`**: more than half of the mass is at `0`. -/
theorem isMedian_iff_of_lt_one (hm : m < 1) (t : ℝ) :
    IsMedian natVal (randomNaturals m) t ↔ t = 0 := by
  have h1 := one_add_pos m
  have hm' : (m : ℝ) < 1 := by exact_mod_cast hm
  have hρ : ratio m < 1 / 2 := by unfold ratio; rw [div_lt_iff₀ h1]; linarith
  have h0 : 1 / 2 < (randomNaturals m).real {0} := by
    rw [measureReal_def, measure_singleton]
    simp only [Nat.size_zero, pow_zero, Nat.zero_sub, div_one]
    rw [ENNReal.toReal_ofReal (by positivity), lt_div_iff₀ h1]
    linarith
  have hge1 : (randomNaturals m).real {n | 2 ^ 0 ≤ n} < 1 / 2 := by
    rw [measureReal_ge_two_pow]; simpa using hρ
  unfold IsMedian
  rw [two_inv_le_iff, two_inv_le_iff]
  constructor
  · rintro ⟨ha, hb⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hempty : {n : ℕ | natVal n ≤ t} = ∅ := by
        ext n
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, natVal]
        exact lt_of_lt_of_le hlt (Nat.cast_nonneg n)
      rw [hempty, measureReal_empty] at ha
      norm_num at ha
    · have := measureReal_mono (μ := randomNaturals m)
        (show {n : ℕ | t ≤ natVal n} ⊆ {n | 2 ^ 0 ≤ n} from fun n hn => by
          have hn' : t ≤ (n : ℝ) := hn
          have : (0 : ℝ) < n := lt_of_lt_of_le hgt hn'
          have : 0 < n := by exact_mod_cast this
          simp only [Set.mem_ofPred_eq, pow_zero]
          omega)
      exact lt_irrefl _ (lt_of_le_of_lt hb (this.trans_lt hge1))
  · rintro rfl
    constructor
    · exact h0.le.trans (measureReal_mono fun n hn => by
        rw [Set.mem_singleton_iff] at hn; simp [hn, natVal])
    · rw [show {n : ℕ | (0 : ℝ) ≤ natVal n} = Set.univ by
        ext n; simp [natVal], probReal_univ]
      norm_num

/-- **For `m = 1` the medians are the reals in `[0, 1]`**: exactly half of the mass is at
`0`. -/
theorem isMedian_iff_of_eq_one (t : ℝ) :
    IsMedian natVal (randomNaturals 1) t ↔ 0 ≤ t ∧ t ≤ 1 := by
  have hρ : ratio 1 = 1 / 2 := by unfold ratio; norm_num
  have h0 : (randomNaturals 1).real {0} = 1 / 2 := by
    rw [measureReal_def, measure_singleton]
    simp only [Nat.size_zero, pow_zero, Nat.zero_sub, div_one]
    rw [ENNReal.toReal_ofReal (by positivity)]
    norm_num
  have hge1 : (randomNaturals 1).real {n | 2 ^ 0 ≤ n} = 1 / 2 := by
    rw [measureReal_ge_two_pow, hρ]; norm_num
  have hge2 : (randomNaturals 1).real {n | 2 ^ 1 ≤ n} = 1 / 4 := by
    rw [measureReal_ge_two_pow, hρ]; norm_num
  unfold IsMedian
  rw [two_inv_le_iff, two_inv_le_iff]
  constructor
  · rintro ⟨ha, hb⟩
    constructor
    · by_contra hlt
      push Not at hlt
      have hempty : {n : ℕ | natVal n ≤ t} = ∅ := by
        ext n
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, natVal]
        exact lt_of_lt_of_le hlt (Nat.cast_nonneg n)
      rw [hempty, measureReal_empty] at ha
      norm_num at ha
    · by_contra hgt
      push Not at hgt
      have := measureReal_mono (μ := randomNaturals 1)
        (show {n : ℕ | t ≤ natVal n} ⊆ {n | 2 ^ 1 ≤ n} from fun n hn => by
          have hn' : t ≤ (n : ℝ) := hn
          have : (1 : ℝ) < n := lt_of_lt_of_le hgt hn'
          have : 1 < n := by exact_mod_cast this
          simp only [Set.mem_ofPred_eq, pow_one]
          omega)
      have h4 := hb.trans this
      rw [hge2] at h4
      norm_num at h4
  · rintro ⟨ha, hb⟩
    constructor
    · rw [← h0]
      exact measureReal_mono fun n hn => by
        rw [Set.mem_singleton_iff] at hn; simpa [hn, natVal] using ha
    · rw [← hge1]
      exact measureReal_mono fun n hn => by
        have hn' : 1 ≤ n := by simpa using hn
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn'
        exact hb.trans this

end RandomNaturals

end Azurite.Probability
