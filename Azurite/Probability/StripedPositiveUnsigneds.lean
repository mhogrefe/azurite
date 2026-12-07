/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.StripedSigneds
public import Azurite.Probability.UniformPositive
public import Mathlib.Probability.ConditionalProbability

@[expose] public section

/-!
# The striped distribution on the positive values of an unsigned type

Malachite's `striped_random_positive_unsigneds` on an unsigned type of width `W ≥ 1`, with mean
run length `m > 1`, is `striped_random_unsigneds` with the zeros dropped: the striped
distribution `stripedBits W m` conditioned on a nonzero value (`eq_cond`); a distribution on
`ℕ`. With
`p = stripedZeroProb m W = (1/2)(1 − 1/m)^(W−1)` the probability of `0` under `stripedBits W m`,
`q = 1 − p`, and `μ = (2^W − 1)/2`, `V`, `μ₄` the mean, variance and fourth central moment of
`stripedBits W m` (`Azurite.Probability.StripedMoments`):

* `P(x) = P_striped(x)/q` for `1 ≤ x < 2^W` (`measureReal_singleton`; `measureReal_eq` for any
  set, `integral_eq` for expectations);
* `m = 2` gives the uniform distribution on the positive values (`eq_positiveUnsigneds`);
* the only mode is the maximum `2^W − 1` for `m > 2` (`isMode_iff_of_two_lt`); for `m < 2` the
  modes are the alternating values `⌊2^W/3⌋` and `⌊2^(W+1)/3⌋` (`isMode_iff_of_lt_two`, `W ≥ 2`);
  for `m = 2` every value (`isMode_iff_of_eq_two`);
* the mean is `μ/q` (`mean_eq`);
* the variance is `V/q − μ² p/q²` (`variance_eq`);
* the third central moment is `μ p (μ² (1 + p) − 3 q V)/q³` (`centralMoment_three_eq`) — the
  symmetry of the striped distribution is lost;
* the fourth central moment is `μ₄/q + 6 μ² p² V/q³ − μ⁴ p (1 + p + p²)/q⁴`
  (`centralMoment_four_eq`);
* medians: dropping `0` moves mass `p` out of the lower half, so the median is at least
  `2^(W−1)`. For `W = 1` the only value, and median, is `1` (`isMedian_iff_one`). For `W ≥ 2`:
  the only median is `2^(W−1)` for `m < 3` (`isMedian_iff_of_lt_three`); the medians are
  `[2^(W−1), 2^(W−1) + 1]` for `m = 3` (`isMedian_iff_of_eq_three`); and every median is at
  least `2^(W−1) + 1` for `m > 3` (`le_of_isMedian_of_three_lt`);
* for every `m`, with `F(a) = stripedCdf m W a = ∑_{x ≤ a} P_striped(x)` the cumulative striped
  probability, the least median is `a = stripedPositiveMedian m W`, the least `a` with
  `F(a) ≥ (1 + p)/2`; it is the only median unless `F(a) = (1 + p)/2`, when the medians are
  `[a, a + 1]` (`isMedian_iff`). It satisfies `2^(W−1) ≤ a ≤ 2^W − 1` (`two_pow_le_median`,
  `median_le_max`).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Azurite.Probability

/-- The probability `(1/2)(1 − 1/m)^(W−1)` of `0` (and of `2^W − 1`) under `stripedBits W m`. -/
noncomputable def stripedZeroProb (m : ℝ) (W : ℕ) : ℝ := 1 / 2 * (1 - 1 / m) ^ (W - 1)

/-- Malachite's `striped_random_positive_unsigneds` on an unsigned type of width `W`, with mean
run length `m`: the striped distribution conditioned on a nonzero value. -/
noncomputable def stripedPositiveUnsigneds (W : ℕ) (m : ℝ) : Measure ℕ :=
  ∑ x ∈ Ico 1 (2 ^ W),
    ENNReal.ofReal (stripedWeight m W x / (1 - stripedZeroProb m W)) • Measure.dirac x

/-- The cumulative striped probability `P(U ≤ a) = ∑_{x ≤ a} P_striped(x)` under
`stripedBits W m`. -/
noncomputable def stripedCdf (m : ℝ) (W a : ℕ) : ℝ := ∑ x ∈ range (a + 1), stripedWeight m W x

/-- The least median of `stripedPositiveUnsigneds W m`: the least `a` whose cumulative striped
probability reaches `(1 + p)/2`, with `p = stripedZeroProb m W` (`isMedian_iff`). -/
noncomputable def stripedPositiveMedian (m : ℝ) (W : ℕ) : ℕ :=
  sInf {a | (1 + stripedZeroProb m W) / 2 ≤ stripedCdf m W a}

/-- If less than half the mass lies below `a` and less than half above it, `a` is the only
median. -/
theorem isMedian_iff_eq {μ : Measure ℤ} [IsProbabilityMeasure μ] {a : ℤ}
    (hlow : μ.real {y | y < a} < 1 / 2) (hhigh : μ.real {y | a < y} < 1 / 2) (t : ℝ) :
    IsMedian intVal μ t ↔ t = a := by
  have h2inv : ∀ s : Set ℤ, (2⁻¹ : ℝ≥0∞) ≤ μ s ↔ 1 / 2 ≤ μ.real s := by
    intro s
    rw [← ofReal_measureReal, show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp,
      ENNReal.ofReal_le_ofReal_iff measureReal_nonneg]
  rw [IsMedian, h2inv, h2inv]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmono := measureReal_mono (μ := μ) (s₁ := {y | intVal y ≤ t}) (s₂ := {y | y < a}) (by
        intro y hy
        simp only [Set.mem_ofPred_eq, intVal] at hy ⊢
        have : (y : ℝ) < (a : ℝ) := hy.trans_lt hlt
        exact_mod_cast this)
      linarith
    · have hmono := measureReal_mono (μ := μ) (s₁ := {y | t ≤ intVal y}) (s₂ := {y | a < y}) (by
        intro y hy
        simp only [Set.mem_ofPred_eq, intVal] at hy ⊢
        have : (a : ℝ) < (y : ℝ) := hgt.trans_le hy
        exact_mod_cast this)
      linarith
  · rintro rfl
    constructor
    · rw [show {y : ℤ | intVal y ≤ (a : ℝ)} = {y | a < y}ᶜ by
        ext y; simp only [Set.mem_ofPred_eq, intVal, Set.mem_compl_iff, not_lt]; exact_mod_cast
          Iff.rfl,
        probReal_compl_eq_one_sub MeasurableSet.of_discrete]
      linarith
    · rw [show {y : ℤ | (a : ℝ) ≤ intVal y} = {y | y < a}ᶜ by
        ext y; simp only [Set.mem_ofPred_eq, intVal, Set.mem_compl_iff, not_lt]; exact_mod_cast
          Iff.rfl,
        probReal_compl_eq_one_sub MeasurableSet.of_discrete]
      linarith

/-- If less than half the mass lies below `a`, every median is at least `a`. -/
theorem le_of_isMedian {μ : Measure ℤ} [IsProbabilityMeasure μ] {a : ℤ}
    (hlow : μ.real {y | y < a} < 1 / 2) {t : ℝ} (ht : IsMedian intVal μ t) : (a : ℝ) ≤ t := by
  have h1 : 1 / 2 ≤ μ.real {y | intVal y ≤ t} := by
    have := ht.1
    rwa [← ofReal_measureReal, show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp,
      ENNReal.ofReal_le_ofReal_iff measureReal_nonneg] at this
  by_contra hlt
  push Not at hlt
  have hmono := measureReal_mono (μ := μ) (s₁ := {y | intVal y ≤ t}) (s₂ := {y | y < a}) (by
    intro y hy
    simp only [Set.mem_ofPred_eq, intVal] at hy ⊢
    have : (y : ℝ) < (a : ℝ) := hy.trans_lt hlt
    exact_mod_cast this)
  linarith

/-! ### The same criteria for distributions on the naturals -/

theorem isMode_iff_measureReal_nat {μ : Measure ℕ} [IsFiniteMeasure μ] (x : ℕ) :
    IsMode μ x ↔ ∀ y, μ.real {y} ≤ μ.real {x} := by
  unfold IsMode
  refine forall_congr' fun y => ?_
  rw [← ofReal_measureReal (μ := μ) (s := {y}), ← ofReal_measureReal (μ := μ) (s := {x}),
    ENNReal.ofReal_le_ofReal_iff measureReal_nonneg]

/-- If less than half the mass lies below `a` and less than half above it, `a` is the only
median. -/
theorem isMedian_iff_eq_nat {μ : Measure ℕ} [IsProbabilityMeasure μ] {a : ℕ}
    (hlow : μ.real {y | y < a} < 1 / 2) (hhigh : μ.real {y | a < y} < 1 / 2) (t : ℝ) :
    IsMedian natVal μ t ↔ t = a := by
  rw [← NatCast.isMedian_map]
  have h := isMedian_iff_eq (μ := μ.map (Nat.cast : ℕ → ℤ)) (a := (a : ℤ))
    (by rw [NatCast.real_map]; simpa using hlow) (by rw [NatCast.real_map]; simpa using hhigh) t
  simpa using h

/-- If less than half the mass lies below `a`, every median is at least `a`. -/
theorem le_of_isMedian_nat {μ : Measure ℕ} [IsProbabilityMeasure μ] {a : ℕ}
    (hlow : μ.real {y | y < a} < 1 / 2) {t : ℝ} (ht : IsMedian natVal μ t) : (a : ℝ) ≤ t := by
  rw [← NatCast.isMedian_map] at ht
  have h := le_of_isMedian (μ := μ.map (Nat.cast : ℕ → ℤ)) (a := (a : ℤ))
    (by rw [NatCast.real_map]; simpa using hlow) ht
  simpa using h

/-- If the naturals up to `a` have probability `1/2` and `a`, `a + 1` have positive
probability, the medians are exactly the reals in `[a, a + 1]`. -/
theorem isMedian_iff_of_half_nat {μ : Measure ℕ} [IsProbabilityMeasure μ] {a : ℕ}
    (hlow : μ.real {y | y < a + 1} = 1 / 2) (hp1 : 0 < μ.real {a}) (hp2 : 0 < μ.real {a + 1})
    (t : ℝ) : IsMedian natVal μ t ↔ (a : ℝ) ≤ t ∧ t ≤ a + 1 := by
  rw [← NatCast.isMedian_map]
  have hs : ∀ x : ℕ, (μ.map (Nat.cast : ℕ → ℤ)).real {(x : ℤ)} = μ.real {x} := fun x => by
    rw [measureReal_def, NatCast.map_singleton, measureReal_def]
  have h := isMedian_iff_of_half (μ := μ.map (Nat.cast : ℕ → ℤ)) (a := ((a + 1 : ℕ) : ℤ))
    (by
      rw [NatCast.real_map]
      simpa using hlow)
    (by
      rw [show ((a + 1 : ℕ) : ℤ) - 1 = (a : ℤ) by push_cast; ring, hs]; exact hp1)
    (by rw [hs]; exact hp2) t
  rw [h]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

namespace StripedBits

variable {m : ℝ}

/-- The numbers with top bit `0` have probability `1/2`. -/
theorem measureReal_lower_half (hm : 1 < m) (k : ℕ) :
    (stripedBits (k + 1) m).real {y | y < 2 ^ k} = 1 / 2 := by
  rw [← integral_indicator_one MeasurableSet.of_discrete, integral_eq hm]
  unfold expect
  rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by ring, sum_range_add, ← sum_weight_lower_half (m := m) k]
  have h2 : ∑ x ∈ range (2 ^ k), stripedWeight m (k + 1) (2 ^ k + x)
      * ({y : ℕ | y < 2 ^ k} : Set ℕ).indicator 1 (2 ^ k + x) = 0 :=
    sum_eq_zero fun x _ => by
      rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq]; omega), mul_zero]
  rw [h2, add_zero]
  refine sum_congr rfl fun x hx => ?_
  have := mem_range.mp hx
  rw [Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq]; omega), Pi.one_apply, mul_one]

/-- `P(2^(n−1)) = (1/2)(1/m)(1 − 1/m)^(n−2)`: the least number with top bit `1`. -/
theorem weight_at_half : ∀ k : ℕ,
    stripedWeight m (k + 2) (2 ^ (k + 1)) = 1 / 2 * (1 / m) * (1 - 1 / m) ^ k
  | 0 => by norm_num [weight_add_two, weight_one]
  | k + 1 => by
    have h2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    have h1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [weight_add_two, show 2 ^ (k + 1 + 1) / 2 = 2 ^ (k + 1) by omega, weight_at_half k,
      ite_eq_left (by omega), pow_succ]
    ring

end StripedBits

namespace StripedPositiveUnsigneds

open StripedBits

variable {W : ℕ} {m : ℝ}

/-! ### The probability of zero -/

theorem weight_zero_eq (hW : 1 ≤ W) : stripedWeight m W 0 = stripedZeroProb m W := by
  obtain ⟨k, rfl⟩ : ∃ k, W = k + 1 := ⟨W - 1, by omega⟩
  rw [weight_at_zero, stripedZeroProb, Nat.add_sub_cancel]

theorem zeroProb_pos (hm : 1 < m) : 0 < stripedZeroProb m W := by
  have := one_div_lt_one hm
  unfold stripedZeroProb
  have : 0 < 1 - 1 / m := by linarith
  positivity

theorem zeroProb_le_half (hm : 1 < m) : stripedZeroProb m W ≤ 1 / 2 := by
  have h1 := one_div_lt_one hm
  have h2 := one_div_pos' hm
  unfold stripedZeroProb
  have : (1 - 1 / m) ^ (W - 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  linarith

theorem one_sub_zeroProb_pos (hm : 1 < m) : 0 < 1 - stripedZeroProb m W := by
  have := zeroProb_le_half (W := W) hm
  linarith

/-! ### Expectations and probabilities -/

instance : IsFiniteMeasure (stripedPositiveUnsigneds W m) := by
  unfold stripedPositiveUnsigneds; infer_instance

/-- Expectations: those of the striped distribution without the value `0`, divided by `q`. -/
theorem integral_eq (hm : 1 < m) (hW : 1 ≤ W) (g : ℕ → ℝ) :
    ∫ x, g x ∂(stripedPositiveUnsigneds W m)
      = (StripedBits.expect m W g - stripedZeroProb m W * g 0)
        / (1 - stripedZeroProb m W) := by
  have hq := one_sub_zeroProb_pos (W := W) hm
  have hsplit : StripedBits.expect m W g
      = stripedZeroProb m W * g 0 + ∑ x ∈ Ico 1 (2 ^ W), stripedWeight m W x * g x := by
    unfold StripedBits.expect
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.two_pow_pos W), weight_zero_eq hW]
  rw [hsplit, add_sub_cancel_left, sum_div]
  unfold stripedPositiveUnsigneds
  rw [integral_finsetSum_measure (fun x _ => (integrable_dirac (by simp)).smul_measure
    ENNReal.ofReal_ne_top)]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (div_nonneg (weight_nonneg hm W x) hq.le), smul_eq_mul]
  ring

theorem isProbabilityMeasure (hm : 1 < m) (hW : 1 ≤ W) :
    IsProbabilityMeasure (stripedPositiveUnsigneds W m) := by
  have hq := one_sub_zeroProb_pos (W := W) hm
  constructor
  rw [← ofReal_measureReal, ← integral_indicator_one MeasurableSet.univ, integral_eq hm hW]
  simp only [Set.indicator_univ, Pi.one_apply]
  rw [show (1 : ℕ → ℝ) = fun _ => 1 from rfl, expect_const, mul_one, div_self hq.ne',
    ENNReal.ofReal_one]

/-- **The probability of a set**: its striped probability, less that of `0` if it contains `0`,
divided by `q`. -/
theorem measureReal_eq (hm : 1 < m) (hW : 1 ≤ W) (s : Set ℕ) :
    (stripedPositiveUnsigneds W m).real s
      = ((stripedBits W m).real s - stripedZeroProb m W * s.indicator 1 0)
        / (1 - stripedZeroProb m W) := by
  rw [← integral_indicator_one MeasurableSet.of_discrete,
    ← integral_indicator_one (μ := stripedBits W m) (s := s) MeasurableSet.of_discrete,
    integral_eq hm hW, StripedBits.integral_eq hm]

/-- **The point probabilities**: the striped weights divided by `q = 1 − p`. -/
theorem measureReal_singleton (hm : 1 < m) (hW : 1 ≤ W) (x : ℕ) :
    (stripedPositiveUnsigneds W m).real {x}
      = if 1 ≤ x then stripedWeight m W x / (1 - stripedZeroProb m W) else 0 := by
  rw [measureReal_eq hm hW, StripedBits.measureReal_singleton hm]
  by_cases h1 : 1 ≤ x
  · rw [ite_eq_left h1,
      Set.indicator_of_notMem (by simp only [Set.mem_singleton_iff]; omega), mul_zero, sub_zero]
  · obtain rfl : x = 0 := by omega
    rw [ite_eq_right h1, weight_zero_eq hW, Set.indicator_of_mem (by simp), Pi.one_apply,
      mul_one, sub_self, zero_div]

/-- **The distribution is the striped one conditioned on a nonzero value.** -/
theorem eq_cond (hm : 1 < m) (hW : 1 ≤ W) :
    stripedPositiveUnsigneds W m = (stripedBits W m)[|({0} : Set ℕ)ᶜ] := by
  have := StripedBits.isProbabilityMeasure (n := W) hm
  have hq := one_sub_zeroProb_pos (W := W) hm
  have hs : (stripedBits W m) ({0} : Set ℕ)ᶜ = ENNReal.ofReal (1 - stripedZeroProb m W) := by
    rw [← ofReal_measureReal, probReal_compl_eq_one_sub (measurableSet_singleton _),
      StripedBits.measureReal_singleton hm, weight_zero_eq hW]
  refine Measure.ext_iff_singleton.mpr fun x => ?_
  rw [cond_apply MeasurableSet.of_discrete, hs, ← ofReal_measureReal,
    measureReal_singleton hm hW]
  by_cases h0 : x = 0
  · subst h0
    rw [ite_eq_right (by norm_num), show ({0} : Set ℕ)ᶜ ∩ {0} = ∅ by simp, measure_empty,
      mul_zero, ENNReal.ofReal_zero]
  · rw [show ({0} : Set ℕ)ᶜ ∩ {x} = {x} by
      ext y; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
      constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨h0, rfl⟩,
      ← ofReal_measureReal (μ := stripedBits W m), StripedBits.measureReal_singleton hm,
      ← ENNReal.ofReal_inv_of_pos hq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hq.le),
      ite_eq_left (by omega), div_eq_inv_mul]

/-- The probability of `0` for `m = 2` is `2^(−W)`. -/
theorem zeroProb_two (hW : 1 ≤ W) : stripedZeroProb 2 W = (1 / 2) ^ W := by
  rw [← weight_zero_eq hW, weight_two, ite_eq_left (by positivity)]

/-- **`m = 2` is the uniform distribution** on the positive values (`random_positive_unsigneds`). -/
theorem eq_positiveUnsigneds (hW : 1 ≤ W) :
    stripedPositiveUnsigneds W 2 = positiveUnsigneds W := by
  refine Measure.ext_iff_singleton.mpr fun x => ?_
  have h2W : (2 : ℝ) ≤ 2 ^ W :=
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ W := pow_le_pow_right₀ (by norm_num) hW
  have hval : (1 / 2 : ℝ) ^ W / (1 - (1 / 2) ^ W) = (((2 ^ W - 1 : ℕ) : ℝ))⁻¹ := by
    rw [Nat.cast_sub Nat.one_le_two_pow, one_div, inv_pow]
    push_cast
    have h1 : (2 : ℝ) ^ W ≠ 0 := by positivity
    have h3 : (2 : ℝ) ^ W - 1 ≠ 0 := by linarith
    field_simp
  have hpos : (0 : ℝ) < ((2 ^ W - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; linarith
  rw [PositiveUnsigneds.measure_singleton hW, ← ofReal_measureReal,
    measureReal_singleton (by norm_num) hW, zeroProb_two hW]
  by_cases h1 : 1 ≤ x
  · rw [ite_eq_left h1, weight_two]
    by_cases h2 : x < 2 ^ W
    · rw [ite_eq_left (show 1 ≤ x ∧ x < 2 ^ W from ⟨h1, h2⟩),
        ite_eq_left h2, hval, ENNReal.ofReal_inv_of_pos hpos,
        ENNReal.ofReal_natCast]
    · rw [ite_eq_right (show ¬(1 ≤ x ∧ x < 2 ^ W) by tauto),
        ite_eq_right h2, zero_div, ENNReal.ofReal_zero]
  · rw [ite_eq_right h1, ite_eq_right (show ¬(1 ≤ x ∧ x < 2 ^ W) by tauto), ENNReal.ofReal_zero]

/-! ### Modes -/

/-- If `V` is the largest striped weight of a positive value, the modes are the positive values
of weight `V`. -/
theorem isMode_iff_weight (hm : 1 < m) (hW : 1 ≤ W) {V : ℝ} (hV : 0 < V)
    (hle : ∀ k, stripedWeight m W k ≤ V) {k₀ : ℕ} (hk1 : 1 ≤ k₀)
    (hk₀ : stripedWeight m W k₀ = V) (x : ℕ) :
    IsMode (stripedPositiveUnsigneds W m) x ↔ 1 ≤ x ∧ stripedWeight m W x = V := by
  have hq := one_sub_zeroProb_pos (W := W) hm
  rw [isMode_iff_measureReal_nat]
  constructor
  · intro h
    have h0 := h k₀
    rw [measureReal_singleton hm hW, measureReal_singleton hm hW, ite_eq_left hk1, hk₀] at h0
    by_cases hx : 1 ≤ x
    · rw [ite_eq_left hx, div_le_div_iff_of_pos_right hq] at h0
      exact ⟨hx, le_antisymm (hle _) h0⟩
    · rw [ite_eq_right hx] at h0
      have : 0 < V / (1 - stripedZeroProb m W) := div_pos hV hq
      linarith
  · rintro ⟨hx, hv⟩ y
    rw [measureReal_singleton hm hW, measureReal_singleton hm hW, ite_eq_left hx, hv]
    split_ifs
    · exact (div_le_div_iff_of_pos_right hq).mpr (hle _)
    · exact (div_pos hV hq).le

/-- **The only mode for `m > 2`** is the maximum `2^W − 1`. -/
theorem isMode_iff_of_two_lt (hm : 2 < m) (hW : 1 ≤ W) (x : ℕ) :
    IsMode (stripedPositiveUnsigneds W m) x ↔ x = 2 ^ W - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, W = k + 1 := ⟨W - 1, by omega⟩
  have hm1 : 1 < m := by linarith
  have hF : 0 < 1 - 1 / m := by have := one_div_lt_one hm1; linarith
  have h1 : 1 ≤ 2 ^ (k + 1) - 1 := by
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  rw [isMode_iff_weight hm1 hW (by positivity : (0 : ℝ) < 1 / 2 * (1 - 1 / m) ^ k)
    (fun j => (weight_max_long hm k j).1) h1 ((weight_max_long hm k _).2.mpr (Or.inr rfl)),
    (weight_max_long hm k _).2]
  omega

/-- **The modes for `1 < m < 2`** (`W ≥ 2`) are the alternating values `⌊2^W/3⌋` and
`⌊2^(W+1)/3⌋`. -/
theorem isMode_iff_of_lt_two (hm1 : 1 < m) (hm2 : m < 2) (hW : 2 ≤ W) (x : ℕ) :
    IsMode (stripedPositiveUnsigneds W m) x ↔ x = 2 ^ W / 3 ∨ x = 2 ^ (W + 1) / 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, W = k + 2 := ⟨W - 2, by omega⟩
  have h1 := one_div_pos' hm1
  have hs : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
  have hs' : 2 ^ (k + 1 + 2) = 8 * 2 ^ k := by ring
  have hs1 : 2 ^ (k + 1 + 1) = 4 * 2 ^ k := by ring
  have hs2 : 2 ^ (k + 2 + 1) = 8 * 2 ^ k := by ring
  have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [isMode_iff_weight hm1 (by omega) (by positivity : (0 : ℝ) < 1 / 2 * (1 / m) ^ (k + 1))
    (fun j => (weight_max_short hm1 hm2 (k + 1) j).1) (k₀ := 2 ^ (k + 1 + 1) / 3) (by omega)
    ((weight_max_short hm1 hm2 (k + 1) _).2.mpr (Or.inl rfl)),
    (weight_max_short hm1 hm2 (k + 1) _).2]
  omega

/-- **The modes for `m = 2`** are all the values. -/
theorem isMode_iff_of_eq_two (hW : 1 ≤ W) (x : ℕ) :
    IsMode (stripedPositiveUnsigneds W 2) x ↔ 1 ≤ x ∧ x < 2 ^ W := by
  rw [eq_positiveUnsigneds hW]; exact UniformPositiveBits.isMode_iff hW x

/-! ### Mean and central moments -/

/-- **The mean** is `μ/q = (2^W − 1)/(2(1 − p))`. -/
theorem mean_eq (hm : 1 < m) (hW : 1 ≤ W) :
    ∫ x, natVal x ∂(stripedPositiveUnsigneds W m)
      = (2 ^ W - 1) / (2 * (1 - stripedZeroProb m W)) := by
  rw [integral_eq hm hW, ← StripedBits.integral_eq hm, StripedBits.mean_eq hm hW]
  simp only [natVal, Nat.cast_zero, mul_zero, sub_zero]
  rw [div_div]

/-- The central moments: with `c` the centred striped value and `d = μ p/q` the shift of the
mean, `X − μ/q = c/2 − d`, and the value `0` is removed. -/
theorem centralMoment_eq (hm : 1 < m) (hW : 1 ≤ W) (j : ℕ) :
    centralMoment natVal j (stripedPositiveUnsigneds W m)
      = (StripedBits.expect m W (fun x => (centered W x / 2
            - (2 ^ W - 1) / 2 * stripedZeroProb m W / (1 - stripedZeroProb m W)) ^ j)
          - stripedZeroProb m W * (-((2 ^ W - 1) / (2 * (1 - stripedZeroProb m W)))) ^ j)
        / (1 - stripedZeroProb m W) := by
  have hq := (one_sub_zeroProb_pos (W := W) hm).ne'
  unfold centralMoment
  simp only [Pi.pow_apply, Pi.sub_apply]
  rw [mean_eq hm hW, integral_eq hm hW]
  congr 2
  · unfold StripedBits.expect
    refine sum_congr rfl fun x _ => ?_
    beta_reduce
    congr 2
    simp only [natVal, centered]
    field_simp
    ring
  · simp only [natVal, Nat.cast_zero, zero_sub]

/-- `E[c²] = 4V` for the striped distribution. -/
theorem expect_centered_sq (hm : 1 < m) (hW : 1 ≤ W) :
    StripedBits.expect m W (fun x => centered W x ^ 2) = 4 * variance natVal (stripedBits W m) := by
  rw [← centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable,
    StripedBits.centralMoment_eq hm hW]
  ring

/-- `E[c⁴] = 16 μ₄` for the striped distribution. -/
theorem expect_centered_pow_four (hm : 1 < m) (hW : 1 ≤ W) :
    StripedBits.expect m W (fun x => centered W x ^ 4)
      = 16 * centralMoment natVal 4 (stripedBits W m) := by
  rw [StripedBits.centralMoment_eq hm hW]
  ring

/-- **The variance** is `V/q − μ² p/q²`. -/
theorem variance_eq (hm : 1 < m) (hW : 1 ≤ W) :
    variance natVal (stripedPositiveUnsigneds W m)
      = variance natVal (stripedBits W m) / (1 - stripedZeroProb m W)
        - ((2 ^ W - 1) / 2) ^ 2 * stripedZeroProb m W / (1 - stripedZeroProb m W) ^ 2 := by
  have hq := (one_sub_zeroProb_pos (W := W) hm).ne'
  rw [← centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable,
    centralMoment_eq hm hW]
  have hfun : (fun x : ℕ => (centered W x / 2
        - (2 ^ W - 1) / 2 * stripedZeroProb m W / (1 - stripedZeroProb m W)) ^ 2)
      = fun x => 1 / 4 * centered W x ^ 2
        + (-((2 ^ W - 1) / 2 * stripedZeroProb m W / (1 - stripedZeroProb m W)) * centered W x
          + ((2 ^ W - 1) / 2 * stripedZeroProb m W / (1 - stripedZeroProb m W)) ^ 2 * 1) := by
    funext x; ring
  rw [hfun, expect_add, expect_add, expect_const_mul, expect_const_mul, expect_const_mul,
    expect_const, expect_centered', expect_centered_sq hm hW]
  generalize variance natVal (stripedBits W m) = V
  generalize stripedZeroProb m W = p at hq ⊢
  generalize (2 : ℝ) ^ W = T
  field_simp
  ring

/-- **The third central moment** is `μ p (μ² (1 + p) − 3 q V)/q³`. -/
theorem centralMoment_three_eq (hm : 1 < m) (hW : 1 ≤ W) :
    centralMoment natVal 3 (stripedPositiveUnsigneds W m)
      = (2 ^ W - 1) / 2 * stripedZeroProb m W
        * (((2 ^ W - 1) / 2) ^ 2 * (1 + stripedZeroProb m W)
          - 3 * (1 - stripedZeroProb m W) * variance natVal (stripedBits W m))
        / (1 - stripedZeroProb m W) ^ 3 := by
  have hq := (one_sub_zeroProb_pos (W := W) hm).ne'
  rw [centralMoment_eq hm hW]
  have hfun : (fun x : ℕ => (centered W x / 2
        - (2 ^ W - 1) / 2 * stripedZeroProb m W / (1 - stripedZeroProb m W)) ^ 3)
      = fun x => 1 / 8 * centered W x ^ 3
        + (-(3 / 4 * ((2 ^ W - 1) / 2 * stripedZeroProb m W / (1 - stripedZeroProb m W)))
            * centered W x ^ 2
          + (3 / 2 * ((2 ^ W - 1) / 2 * stripedZeroProb m W / (1 - stripedZeroProb m W)) ^ 2
              * centered W x
            + -((2 ^ W - 1) / 2 * stripedZeroProb m W / (1 - stripedZeroProb m W)) ^ 3 * 1)) := by
    funext x; ring
  rw [hfun, expect_add, expect_add, expect_add, expect_const_mul, expect_const_mul,
    expect_const_mul, expect_const_mul, expect_const, expect_centered', expect_centered_cube',
    expect_centered_sq hm hW]
  generalize variance natVal (stripedBits W m) = V
  generalize stripedZeroProb m W = p at hq ⊢
  generalize (2 : ℝ) ^ W = T
  field_simp
  ring

/-- **The fourth central moment** is `μ₄/q + 6 μ² p² V/q³ − μ⁴ p (1 + p + p²)/q⁴`. -/
theorem centralMoment_four_eq (hm : 1 < m) (hW : 1 ≤ W) :
    centralMoment natVal 4 (stripedPositiveUnsigneds W m)
      = centralMoment natVal 4 (stripedBits W m) / (1 - stripedZeroProb m W)
        + 6 * ((2 ^ W - 1) / 2) ^ 2 * stripedZeroProb m W ^ 2
          * variance natVal (stripedBits W m) / (1 - stripedZeroProb m W) ^ 3
        - ((2 ^ W - 1) / 2) ^ 4 * stripedZeroProb m W
          * (1 + stripedZeroProb m W + stripedZeroProb m W ^ 2)
          / (1 - stripedZeroProb m W) ^ 4 := by
  have hq := (one_sub_zeroProb_pos (W := W) hm).ne'
  rw [centralMoment_eq hm hW]
  have hfun : (fun x : ℕ => (centered W x / 2
        - (2 ^ W - 1) / 2 * stripedZeroProb m W / (1 - stripedZeroProb m W)) ^ 4)
      = fun x => 1 / 16 * centered W x ^ 4
        + (-(1 / 2 * ((2 ^ W - 1) / 2 * stripedZeroProb m W / (1 - stripedZeroProb m W)))
            * centered W x ^ 3
          + (3 / 2 * ((2 ^ W - 1) / 2 * stripedZeroProb m W / (1 - stripedZeroProb m W)) ^ 2
              * centered W x ^ 2
            + (-(2 * ((2 ^ W - 1) / 2 * stripedZeroProb m W / (1 - stripedZeroProb m W)) ^ 3)
                * centered W x
              + ((2 ^ W - 1) / 2 * stripedZeroProb m W / (1 - stripedZeroProb m W)) ^ 4
                * 1))) := by
    funext x; ring
  rw [hfun, expect_add, expect_add, expect_add, expect_add, expect_const_mul, expect_const_mul,
    expect_const_mul, expect_const_mul, expect_const_mul, expect_const, expect_centered',
    expect_centered_cube', expect_centered_sq hm hW, expect_centered_pow_four hm hW]
  generalize variance natVal (stripedBits W m) = V
  generalize centralMoment natVal 4 (stripedBits W m) = M
  generalize stripedZeroProb m W = p at hq ⊢
  generalize (2 : ℝ) ^ W = T
  field_simp
  ring

/-- The excess kurtosis in terms of the fourth central moment and the variance. -/
theorem excessKurtosis_eq (W : ℕ) (m : ℝ) :
    excessKurtosis natVal (stripedPositiveUnsigneds W m)
      = centralMoment natVal 4 (stripedPositiveUnsigneds W m)
        / variance natVal (stripedPositiveUnsigneds W m) ^ 2 - 3 := by
  rw [excessKurtosis, stdDev, show (4 : ℕ) = 2 * 2 from rfl, pow_mul,
    Real.sq_sqrt (variance_nonneg _ _)]

/-! ### Medians -/

/-- The values below `2^(W−1)` have probability `(1/2 − p)/q`, less than `1/2`. -/
theorem measureReal_lt_half (hm : 1 < m) (k : ℕ) :
    (stripedPositiveUnsigneds (k + 1) m).real {y | y < 2 ^ k}
      = (1 / 2 - stripedZeroProb m (k + 1)) / (1 - stripedZeroProb m (k + 1)) := by
  rw [measureReal_eq hm (by omega), measureReal_lower_half hm,
    Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq]; exact Nat.two_pow_pos k),
    Pi.one_apply, mul_one]

/-- The values up to `2^(W−1)` have probability `(1/2 + P_striped(2^(W−1)) − p)/q`. -/
theorem measureReal_le_half (hm : 1 < m) (k : ℕ) :
    (stripedPositiveUnsigneds (k + 1) m).real {y | y < 2 ^ k + 1}
      = (1 / 2 + stripedWeight m (k + 1) (2 ^ k) - stripedZeroProb m (k + 1))
        / (1 - stripedZeroProb m (k + 1)) := by
  have hU : (stripedBits (k + 1) m).real {y | y < 2 ^ k + 1}
      = 1 / 2 + stripedWeight m (k + 1) (2 ^ k) := by
    rw [show {y : ℕ | y < 2 ^ k + 1} = {y | y < 2 ^ k} ∪ {2 ^ k} by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]; omega,
      measureReal_union (by
        rw [Set.disjoint_singleton_right]; simp only [Set.mem_ofPred_eq]; omega)
        (measurableSet_singleton _),
      measureReal_lower_half hm, StripedBits.measureReal_singleton hm]
  rw [measureReal_eq hm (by omega), hU,
    Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq]; positivity), Pi.one_apply, mul_one]

/-- **For `W = 1`** the only value, and the only median, is `1`. -/
theorem isMedian_iff_one (hm : 1 < m) (t : ℝ) :
    IsMedian natVal (stripedPositiveUnsigneds 1 m) t ↔ t = 1 := by
  have := isProbabilityMeasure (W := 1) hm le_rfl
  have hp : stripedZeroProb m 1 = 1 / 2 := by simp [stripedZeroProb]
  have hlow := measureReal_lt_half hm 0
  have hle := measureReal_le_half hm 0
  rw [zero_add, hp] at hlow hle
  rw [weight_one, ite_eq_left (by norm_num)] at hle
  simp only [pow_zero] at hlow hle
  rw [sub_self, zero_div] at hlow
  rw [show ((1 : ℝ) / 2 + 1 / 2 - 1 / 2) / (1 - 1 / 2) = 1 by norm_num] at hle
  have hhigh : (stripedPositiveUnsigneds 1 m).real {y | 1 < y} = 0 := by
    rw [show {y : ℕ | 1 < y} = {y | y < 1 + 1}ᶜ by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]; omega,
      probReal_compl_eq_one_sub MeasurableSet.of_discrete, hle, sub_self]
  have h := isMedian_iff_eq_nat (μ := stripedPositiveUnsigneds 1 m) (a := 1)
    (by rw [hlow]; norm_num) (by rw [hhigh]; norm_num) t
  simpa using h

/-- The probability of `0` and of `2^(W−1)` for `W = k + 2`, with the common factor
`r = (1/2)(1 − 1/m)^k`: `p = r (1 − 1/m)` and `P_striped(2^(W−1)) = r/m`. -/
theorem zeroProb_add_two (k : ℕ) :
    stripedZeroProb m (k + 2) = 1 / 2 * (1 - 1 / m) ^ k * (1 - 1 / m) := by
  rw [stripedZeroProb, show k + 2 - 1 = k + 1 by omega, pow_succ]; ring

/-- **The only median for `m < 3`** (`W ≥ 2`) is `2^(W−1)`. -/
theorem isMedian_iff_of_lt_three (hm : 1 < m) (hm3 : m < 3) (hW : 2 ≤ W) (t : ℝ) :
    IsMedian natVal (stripedPositiveUnsigneds W m) t ↔ t = 2 ^ (W - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, W = k + 2 := ⟨W - 2, by omega⟩
  have := isProbabilityMeasure (W := k + 2) hm (by omega)
  have hq := one_sub_zeroProb_pos (W := k + 2) hm
  have hp := zeroProb_pos (W := k + 2) hm
  have h1 := one_div_lt_one hm
  have h1' := one_div_pos' hm
  have hr : 0 < 1 / 2 * (1 - 1 / m) ^ k := by
    have : 0 < 1 - 1 / m := by linarith
    positivity
  have h3 : 1 - 1 / m < 2 * (1 / m) := by
    rw [one_div, ← sub_pos]
    have hm0 : 0 < m := by linarith
    have : 2 * m⁻¹ - (1 - m⁻¹) = (3 - m) / m := by field_simp; ring
    rw [this]; exact div_pos (by linarith) hm0
  have hlow := measureReal_lt_half hm (k + 1)
  have hle := measureReal_le_half hm (k + 1)
  rw [show k + 1 + 1 = k + 2 from rfl] at hlow hle
  rw [weight_at_half] at hle
  have hhigh : (stripedPositiveUnsigneds (k + 2) m).real {y | 2 ^ (k + 1) < y} < 1 / 2 := by
    rw [show {y : ℕ | 2 ^ (k + 1) < y} = {y | y < 2 ^ (k + 1) + 1}ᶜ by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]; omega,
      probReal_compl_eq_one_sub MeasurableSet.of_discrete, hle, sub_lt_comm,
      lt_div_iff₀ hq, zeroProb_add_two]
    nlinarith
  have h := isMedian_iff_eq_nat (μ := stripedPositiveUnsigneds (k + 2) m) (a := 2 ^ (k + 1))
    (by rw [hlow, div_lt_iff₀ hq]; linarith) hhigh t
  simpa using h

/-- **The medians for `m = 3`** (`W ≥ 2`) are exactly the reals in `[2^(W−1), 2^(W−1) + 1]`. -/
theorem isMedian_iff_of_eq_three (hW : 2 ≤ W) (t : ℝ) :
    IsMedian natVal (stripedPositiveUnsigneds W 3) t
      ↔ 2 ^ (W - 1) ≤ t ∧ t ≤ 2 ^ (W - 1) + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, W = k + 2 := ⟨W - 2, by omega⟩
  have hm : (1 : ℝ) < 3 := by norm_num
  have := isProbabilityMeasure (W := k + 2) hm (by omega)
  have hq := one_sub_zeroProb_pos (W := k + 2) hm
  have hs : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
  have hk : 2 ≤ 2 ^ (k + 1) := by
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  have hle := measureReal_le_half hm (k + 1)
  rw [show k + 1 + 1 = k + 2 from rfl, weight_at_half] at hle
  have hlow : (stripedPositiveUnsigneds (k + 2) 3).real {y | y < 2 ^ (k + 1) + 1}
      = 1 / 2 := by
    rw [hle, div_eq_iff hq.ne', zeroProb_add_two]; ring
  have hp1 : 0 < (stripedPositiveUnsigneds (k + 2) 3).real {2 ^ (k + 1)} := by
    rw [measureReal_singleton hm (by omega), ite_eq_left (by omega)]
    exact div_pos (weight_pos hm _ _ (by omega)) hq
  have hp2 : 0 < (stripedPositiveUnsigneds (k + 2) 3).real {2 ^ (k + 1) + 1} := by
    rw [measureReal_singleton hm (by omega), ite_eq_left (by omega)]
    exact div_pos (weight_pos hm _ _ (by omega)) hq
  have h := isMedian_iff_of_half_nat hlow hp1 hp2 t
  simpa using h

/-- **For `m > 3`** (`W ≥ 2`) every median is at least `2^(W−1) + 1`. -/
theorem le_of_isMedian_of_three_lt (hm3 : 3 < m) (hW : 2 ≤ W) {t : ℝ}
    (ht : IsMedian natVal (stripedPositiveUnsigneds W m) t) : 2 ^ (W - 1) + 1 ≤ t := by
  obtain ⟨k, rfl⟩ : ∃ k, W = k + 2 := ⟨W - 2, by omega⟩
  have hm : 1 < m := by linarith
  have := isProbabilityMeasure (W := k + 2) hm (by omega)
  have hq := one_sub_zeroProb_pos (W := k + 2) hm
  have hr : 0 < 1 / 2 * (1 - 1 / m) ^ k := by
    have := one_div_lt_one hm
    have : 0 < 1 - 1 / m := by linarith
    positivity
  have h3 : 2 * (1 / m) < 1 - 1 / m := by
    rw [one_div, ← sub_pos]
    have hm0 : 0 < m := by linarith
    have : 1 - m⁻¹ - 2 * m⁻¹ = (m - 3) / m := by field_simp; ring
    rw [this]; exact div_pos (by linarith) hm0
  have hle := measureReal_le_half hm (k + 1)
  rw [show k + 1 + 1 = k + 2 from rfl, weight_at_half] at hle
  have hlow : (stripedPositiveUnsigneds (k + 2) m).real {y | y < 2 ^ (k + 1) + 1}
      < 1 / 2 := by
    rw [hle, div_lt_iff₀ hq, zeroProb_add_two]
    nlinarith
  have h := le_of_isMedian_nat hlow ht
  simpa using h

/-! ### The median in general

For every `m`, the least median is the least `a` with `P_striped(U ≤ a) ≥ (1 + p)/2`
(`stripedPositiveMedian`), and it is the only median unless the cumulative probability hits
`(1 + p)/2` exactly, when the medians are `[a, a + 1]`. -/

/-- The striped probability of the naturals below `n` is the sum of the weights below `n`. -/
theorem bits_measureReal_lt (hm : 1 < m) (n : ℕ) :
    (stripedBits W m).real {y | y < n} = ∑ x ∈ range n, stripedWeight m W x := by
  rw [← integral_indicator_one MeasurableSet.of_discrete, StripedBits.integral_eq hm]
  unfold StripedBits.expect
  have h1 : ∀ x ∈ range (2 ^ W), stripedWeight m W x
        * ({y : ℕ | y < n} : Set ℕ).indicator (1 : ℕ → ℝ) x
      = if x < n then stripedWeight m W x else 0 := by
    intro x _
    by_cases hx : x < n
    · rw [ite_eq_left hx, Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq]; omega),
        Pi.one_apply, mul_one]
    · rw [ite_eq_right hx, Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq]; omega),
        mul_zero]
  rw [sum_congr rfl h1, ← sum_filter,
    ← sum_filter_of_ne (s := range n) (p := fun x => x < 2 ^ W) (fun x _ hx => by
      by_contra hlt
      exact hx (weight_eq_zero W x (by omega)))]
  congr 1
  ext x
  simp only [mem_filter, mem_range]
  tauto

theorem cdf_mono (hm : 1 < m) {a b : ℕ} (hab : a ≤ b) : stripedCdf m W a ≤ stripedCdf m W b :=
  sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun x _ _ => weight_nonneg hm W x

/-- The cumulative probability reaches `1` at the maximum. -/
theorem cdf_max (W : ℕ) : stripedCdf m W (2 ^ W - 1) = 1 := by
  have h := expect_const (m := m) 1 W
  unfold StripedBits.expect at h
  simp only [mul_one] at h
  rw [stripedCdf, Nat.sub_add_cancel Nat.one_le_two_pow, h]

/-- The probability of the values below `n ≥ 1`. -/
theorem measureReal_lt (hm : 1 < m) (hW : 1 ≤ W) {n : ℕ} (hn : 1 ≤ n) :
    (stripedPositiveUnsigneds W m).real {y | y < n}
      = (stripedCdf m W (n - 1) - stripedZeroProb m W) / (1 - stripedZeroProb m W) := by
  rw [measureReal_eq hm hW, bits_measureReal_lt hm,
    Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq]; omega), Pi.one_apply, mul_one,
    stripedCdf, Nat.sub_add_cancel hn]

theorem median_mem (hm : 1 < m) :
    (1 + stripedZeroProb m W) / 2 ≤ stripedCdf m W (stripedPositiveMedian m W) := by
  have hne : {a | (1 + stripedZeroProb m W) / 2 ≤ stripedCdf m W a}.Nonempty :=
    ⟨2 ^ W - 1, by
      have := zeroProb_le_half (W := W) hm
      simp only [Set.mem_ofPred_eq, cdf_max]; linarith⟩
  exact Nat.sInf_mem hne

theorem cdf_lt_of_lt_median {b : ℕ} (hb : b < stripedPositiveMedian m W) :
    stripedCdf m W b < (1 + stripedZeroProb m W) / 2 := by
  have := Nat.notMem_of_lt_sInf hb
  simpa using this

theorem median_le_max (hm : 1 < m) : stripedPositiveMedian m W ≤ 2 ^ W - 1 :=
  Nat.sInf_le (by
    have := zeroProb_le_half (W := W) hm
    simp only [Set.mem_ofPred_eq, cdf_max]; linarith)

theorem one_le_median (hm : 1 < m) (hW : 1 ≤ W) : 1 ≤ stripedPositiveMedian m W := by
  by_contra h
  have h0 : stripedPositiveMedian m W = 0 := by omega
  have hmem := median_mem (W := W) hm
  have hp := zeroProb_le_half (W := W) hm
  rw [h0, stripedCdf, zero_add, sum_range_one, weight_zero_eq hW] at hmem
  linarith

/-- The least median is at least `2^(W−1)`: the lower half has striped probability `1/2`. -/
theorem two_pow_le_median (hm : 1 < m) (hW : 1 ≤ W) :
    2 ^ (W - 1) ≤ stripedPositiveMedian m W := by
  obtain ⟨k, rfl⟩ : ∃ k, W = k + 1 := ⟨W - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  by_contra h
  push Not at h
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hle := cdf_mono (W := k + 1) hm (show stripedPositiveMedian m (k + 1) ≤ 2 ^ k - 1 by omega)
  have hmem := median_mem (W := k + 1) hm
  have hp := zeroProb_pos (W := k + 1) hm
  have hhalf : stripedCdf m (k + 1) (2 ^ k - 1) = 1 / 2 := by
    rw [stripedCdf, Nat.sub_add_cancel h1, sum_weight_lower_half]
  linarith

/-- **The medians, for every `m`**: with `a = stripedPositiveMedian m W` the least value whose
cumulative striped probability reaches `(1 + p)/2`, the only median is `a`, unless that
probability is exactly `(1 + p)/2`, when the medians are the reals in `[a, a + 1]`. -/
theorem isMedian_iff (hm : 1 < m) (hW : 1 ≤ W) (t : ℝ) :
    IsMedian natVal (stripedPositiveUnsigneds W m) t ↔
      (stripedPositiveMedian m W : ℝ) ≤ t ∧
        t ≤ stripedPositiveMedian m W
          + (if stripedCdf m W (stripedPositiveMedian m W) = (1 + stripedZeroProb m W) / 2
              then 1 else 0) := by
  have := isProbabilityMeasure (W := W) hm hW
  have hq := one_sub_zeroProb_pos (W := W) hm
  have hp := zeroProb_le_half (W := W) hm
  set a := stripedPositiveMedian m W with ha
  have ha1 : 1 ≤ a := one_le_median hm hW
  have hamax : a ≤ 2 ^ W - 1 := median_le_max hm
  have h2W : 1 ≤ 2 ^ W := Nat.one_le_two_pow
  have hmem := median_mem (W := W) hm
  rw [← ha] at hmem
  have hlow : (stripedPositiveUnsigneds W m).real {y | y < a} < 1 / 2 := by
    rw [measureReal_lt hm hW ha1, div_lt_iff₀ hq]
    have := cdf_lt_of_lt_median (m := m) (W := W) (b := a - 1) (by omega)
    linarith
  have hB : (stripedPositiveUnsigneds W m).real {y | y < a + 1}
      = (stripedCdf m W a - stripedZeroProb m W) / (1 - stripedZeroProb m W) := by
    have := measureReal_lt (m := m) hm hW (n := a + 1) (by omega)
    rwa [Nat.add_sub_cancel] at this
  by_cases heq : stripedCdf m W a = (1 + stripedZeroProb m W) / 2
  · rw [ite_eq_left heq]
    have ha2 : a + 1 < 2 ^ W := by
      by_contra hcon
      have : a = 2 ^ W - 1 := by omega
      rw [this, cdf_max] at heq
      linarith
    have hlow' : (stripedPositiveUnsigneds W m).real {y | y < a + 1} = 1 / 2 := by
      rw [hB, heq, div_eq_iff hq.ne']; ring
    have hp1 : 0 < (stripedPositiveUnsigneds W m).real {a} := by
      rw [measureReal_singleton hm hW, ite_eq_left (by omega)]
      exact div_pos (weight_pos hm _ _ (by omega)) hq
    have hp2 : 0 < (stripedPositiveUnsigneds W m).real {a + 1} := by
      rw [measureReal_singleton hm hW, ite_eq_left (by omega)]
      exact div_pos (weight_pos hm _ _ (by omega)) hq
    exact isMedian_iff_of_half_nat hlow' hp1 hp2 t
  · rw [ite_eq_right heq, add_zero]
    have hgt : (1 + stripedZeroProb m W) / 2 < stripedCdf m W a := lt_of_le_of_ne hmem (Ne.symm heq)
    have hhigh : (stripedPositiveUnsigneds W m).real {y | a < y} < 1 / 2 := by
      rw [show {y : ℕ | a < y} = {y | y < a + 1}ᶜ by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]; omega,
        probReal_compl_eq_one_sub MeasurableSet.of_discrete, hB, sub_lt_comm, lt_div_iff₀ hq]
      linarith
    have h := isMedian_iff_eq_nat hlow hhigh t
    rw [h]
    constructor
    · rintro rfl; exact ⟨by simp, by simp⟩
    · rintro ⟨h1, h2⟩; exact le_antisymm (by simpa using h2) (by simpa using h1)

end StripedPositiveUnsigneds

end Azurite.Probability
