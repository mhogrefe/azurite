/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.StripedUnsignedRange

@[expose] public section

/-!
# The striped distribution on a range of signed values

Malachite's `striped_random_signed_inclusive_range(a, b, m)` (`a ≤ b`) and
`striped_random_signed_range(a, b, m)` (the same on `[a, b − 1]`).

**The generator** works on magnitudes, with `U(a, b) = stripedUnsignedInclusiveRange a b m` (a
distribution on `ℕ`):

* `0 ≤ a`: the value is `U(a, b)`;
* `b < 0`: the value is `−U(−b, −a)`;
* `a < 0 ≤ b`: a fair coin picks the sign; the value is `U(0, b)` or `−U(1, −a)`. The two halves
  have probability `1/2` each whatever their sizes, so the range `[−1, 1000]` gives `−1` half of
  the time.

**Results** (`stripedSignedInclusiveRange a b m`, `1 < m`, `a ≤ b`).

* A probability distribution (`isProbabilityMeasure`) with values in `[a, b]`
  (`real_eq_zero_of_outside`); `a = b` is the point mass (`eq_dirac`).
* Expectations (`integral_of_nonneg`, `integral_of_neg`, `integral_of_mixed`) and probabilities
  (`real_of_nonneg`, `real_of_neg`, `real_of_mixed`) in terms of the unsigned distributions.
* **Mean**: that of `U(a, b)`; minus that of `U(−b, −a)`; and for a range containing both signs
  `(μ₊ − μ₋)/2`, with `μ₊`, `μ₋` the means of `U(0, b)` and `U(1, −a)` (`mean_of_mixed`).
* **Variance**: that of the unsigned distribution in the one-sign cases (`variance_of_nonneg`,
  `variance_of_neg`), and
  `(V₊ + V₋)/2 + (μ₊ + μ₋)²/4` for a range containing both signs (`variance_of_mixed`).
* **Medians**: for `0 ≤ a` those of `U(a, b)` (`isMedian_iff_of_nonneg`); for `b < 0` the
  negated medians of `U(−b, −a)` (`isMedian_iff_of_neg`); for
  `a < 0 ≤ b` exactly the reals in `[−1, 0]` (`isMedian_iff_of_mixed`), since the sign is a fair
  coin and both `−1` and `0` have positive probability.

The unsigned means and variances are the sums over bits of
`Azurite.Probability.StripedUnsignedRangeMoments`, or the closed forms of
`StripedRange.aligned_mean_eq` on aligned blocks.

Also here, for the unsigned distribution: every function is integrable
(`StripedRange.integrable`), probabilities as sums (`StripedRange.real_eq_sum`), the values are
in `[a, b]` at the level of the measure (`StripedRange.real_eq_zero_of_outside`), and the lower
end has positive probability (`StripedRange.real_lower_pos`).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Azurite.Probability

/-- Malachite's `striped_random_signed_inclusive_range(a, b, m)`. -/
noncomputable def stripedSignedInclusiveRange (a b : ℤ) (m : ℝ) : Measure ℤ :=
  if 0 ≤ a then (stripedUnsignedInclusiveRange a.toNat b.toNat m).map (Nat.cast : ℕ → ℤ)
  else if b < 0 then
    (stripedUnsignedInclusiveRange (-b).toNat (-a).toNat m).map fun n : ℕ => -(n : ℤ)
  else (2⁻¹ : ℝ≥0∞) • (stripedUnsignedInclusiveRange 0 b.toNat m).map (Nat.cast : ℕ → ℤ)
    + (2⁻¹ : ℝ≥0∞) • (stripedUnsignedInclusiveRange 1 (-a).toNat m).map fun n : ℕ => -(n : ℤ)

/-- Malachite's `striped_random_signed_range(a, b, m)`: the values of `[a, b − 1]`. -/
noncomputable def stripedSignedRange (a b : ℤ) (m : ℝ) : Measure ℤ :=
  stripedSignedInclusiveRange a (b - 1) m

/-! ### Negated magnitudes -/

theorem map_negCast_apply (μ : Measure ℕ) (s : Set ℤ) :
    (μ.map fun n : ℕ => -(n : ℤ)) s = μ {n | -(n : ℤ) ∈ s} :=
  Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete

theorem integral_map_negCast (μ : Measure ℕ) (g : ℤ → ℝ) :
    ∫ x, g x ∂(μ.map fun n : ℕ => -(n : ℤ)) = ∫ n, g (-(n : ℤ)) ∂μ :=
  integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable

/-- The medians of the negated magnitudes are the negated medians. -/
theorem isMedian_map_negCast (μ : Measure ℕ) (t : ℝ) :
    IsMedian intVal (μ.map fun n : ℕ => -(n : ℤ)) t ↔ IsMedian natVal μ (-t) := by
  unfold IsMedian
  rw [map_negCast_apply, map_negCast_apply]
  have h1 : {n : ℕ | -(n : ℤ) ∈ {ω : ℤ | intVal ω ≤ t}} = {n | -t ≤ natVal n} := by
    ext n
    simp only [Set.mem_ofPred_eq, intVal, natVal]
    push_cast
    constructor <;> intro h <;> linarith
  have h2 : {n : ℕ | -(n : ℤ) ∈ {ω : ℤ | t ≤ intVal ω}} = {n | natVal n ≤ -t} := by
    ext n
    simp only [Set.mem_ofPred_eq, intVal, natVal]
    push_cast
    constructor <;> intro h <;> linarith
  rw [h1, h2, and_comm]

/-- The second moment about any point. -/
theorem integral_sub_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hint : ∀ g : Ω → ℝ, Integrable g μ) (c : ℝ) :
    ∫ x, (X x - c) ^ 2 ∂μ = variance X μ + (∫ x, X x ∂μ - c) ^ 2 := by
  rw [← centralMoment_two_eq_variance (hint X).aemeasurable]
  unfold centralMoment
  simp only [Pi.pow_apply, Pi.sub_apply]
  set E := ∫ x, X x ∂μ with hE
  have hfun : (fun x : Ω => (X x - c) ^ 2)
      = fun x => (X x - E) ^ 2 + (2 * (E - c) * X x + (c ^ 2 - E ^ 2)) := by
    funext x; ring
  rw [hfun, integral_add (hint _) (hint _), integral_add (hint _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul, ← hE]
  ring

namespace StripedRange

variable {m : ℝ} {a b : ℕ}

/-! ### More on the unsigned distribution -/

/-- Every function is integrable: the distribution has finitely many values. -/
theorem integrable (g : ℕ → ℝ) : Integrable g (stripedUnsignedInclusiveRange a b m) := by
  unfold stripedUnsignedInclusiveRange
  rw [integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable]
  unfold stripedRangeSuffix
  exact integrable_finsetSum_measure.mpr fun x _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Probabilities as sums over the suffixes. -/
theorem real_eq_sum (hm : 1 < m) (S : Set ℕ) :
    (stripedUnsignedInclusiveRange a b m).real S
      = ∑ s ∈ range (2 ^ rangeDiffBits a b),
          stripedRangeStep m a b (rangeDiffBits a b) true true none s
            * S.indicator 1 (s + a / 2 ^ rangeDiffBits a b * 2 ^ rangeDiffBits a b) := by
  unfold stripedUnsignedInclusiveRange
  rw [map_measureReal_apply (measurable_of_countable _) MeasurableSet.of_discrete,
    ← integral_indicator_one MeasurableSet.of_discrete, suffix_integral_eq hm]
  refine sum_congr rfl fun s _ => ?_
  congr 1

/-- **The values are in `[a, b]`**: a set outside it has probability `0`. -/
theorem real_eq_zero_of_outside (hm : 1 < m) {S : Set ℕ}
    (hS : ∀ y ∈ S, y < a ∨ b < y) :
    (stripedUnsignedInclusiveRange a b m).real S = 0 := by
  rw [real_eq_sum hm]
  refine sum_eq_zero fun s hs => ?_
  have hs' := mem_range.mp hs
  have ha := Nat.div_add_mod a (2 ^ rangeDiffBits a b)
  have hb := Nat.div_add_mod b (2 ^ rangeDiffBits a b)
  rw [← div_diffBits a b] at hb
  rw [mul_comm] at ha hb
  set P : ℕ := a / 2 ^ rangeDiffBits a b * 2 ^ rangeDiffBits a b with hP
  by_cases h1 : s < a % 2 ^ rangeDiffBits a b
  · rw [step_eq_zero_of_lt hs' h1, zero_mul]
  by_cases h2 : b % 2 ^ rangeDiffBits a b < s
  · rw [step_eq_zero_of_gt hs' h2, zero_mul]
  rw [Set.indicator_of_notMem (fun hmem => by
    rcases hS _ hmem with h | h <;> omega), mul_zero]

/-- The suffix of `a` has positive probability while the lower bound is active. -/
theorem step_lower_pos (hm : 1 < m) : ∀ (i : ℕ) (thi : Bool) (prev : Option Bool),
    (thi = true → a % 2 ^ i ≤ b % 2 ^ i) →
    0 < stripedRangeStep m a b i true thi prev (a % 2 ^ i)
  | 0, _, _, _ => by rw [stripedRangeStep]; norm_num
  | i + 1, thi, prev, hinv => by
    have ha := mod_succ a i
    have hb := mod_succ b i
    have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
    have hamod := Nat.mod_lt a hpos
    have hbmod := Nat.mod_lt b hpos
    have hβ := Nat.mod_two_eq_zero_or_one (b / 2 ^ i)
    rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ i) with hα | hα
    · rw [hα, mul_zero, add_zero] at ha
      rw [ha, step_low true thi prev hamod]
      have h1 : (!(true && decide (a / 2 ^ i % 2 = 1))) = true := by simp [hα]
      have h2 : (true && (false == decide (a / 2 ^ i % 2 = 1))) = true := by simp [hα]
      rw [ite_eq_left h1, h2]
      refine mul_pos ?_ (step_lower_pos hm i _ _ fun h => ?_)
      · split_ifs
        · exact factor_pos hm _ _
        · norm_num
      · have h' : thi = true ∧ b / 2 ^ i % 2 ≠ 1 := by simpa using h
        have := hinv h'.1
        have e2 : b / 2 ^ i % 2 = 0 := by omega
        rw [e2, mul_zero, add_zero] at hb
        omega
    · rw [hα, mul_one] at ha
      rw [ha, show a % 2 ^ i + 2 ^ i = 2 ^ i + a % 2 ^ i from Nat.add_comm _ _, step_high]
      have h1 : (!(thi && !decide (b / 2 ^ i % 2 = 1))) = true := by
        by_contra hc
        have h' : thi = true ∧ b / 2 ^ i % 2 ≠ 1 := by simpa using hc
        have := hinv h'.1
        have e2 : b / 2 ^ i % 2 = 0 := by omega
        rw [e2, mul_zero, add_zero] at hb
        omega
      have h2 : (true && (true == decide (a / 2 ^ i % 2 = 1))) = true := by simp [hα]
      rw [ite_eq_left h1, h2]
      refine mul_pos ?_ (step_lower_pos hm i _ _ fun h => ?_)
      · split_ifs
        · exact factor_pos hm _ _
        · norm_num
      · have h' : thi = true ∧ b / 2 ^ i % 2 = 1 := by simpa using h
        have := hinv h'.1
        rw [h'.2, mul_one] at hb
        omega

/-- **The lower end has positive probability.** -/
theorem real_lower_pos (hm : 1 < m) (hab : a ≤ b) :
    0 < (stripedUnsignedInclusiveRange a b m).real {a} := by
  rw [real_eq_sum hm]
  have ha := Nat.div_add_mod a (2 ^ rangeDiffBits a b)
  rw [mul_comm] at ha
  set P : ℕ := a / 2 ^ rangeDiffBits a b * 2 ^ rangeDiffBits a b with hP
  have hlt : a % 2 ^ rangeDiffBits a b < 2 ^ rangeDiffBits a b :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [sum_eq_single (a % 2 ^ rangeDiffBits a b)]
  · rw [Set.indicator_of_mem (by simp only [Set.mem_singleton_iff]; omega), Pi.one_apply,
      mul_one]
    exact step_lower_pos hm _ _ _ fun _ => mod_diffBits_le hab
  · intro s _ hne
    rw [Set.indicator_of_notMem (by simp only [Set.mem_singleton_iff]; omega), mul_zero]
  · intro h
    exact absurd (mem_range.mpr hlt) h

end StripedRange

namespace StripedSignedRange

variable {m : ℝ} {a b : ℤ}

/-! ### The three cases -/

theorem of_nonneg (ha : 0 ≤ a) :
    stripedSignedInclusiveRange a b m
      = (stripedUnsignedInclusiveRange a.toNat b.toNat m).map (Nat.cast : ℕ → ℤ) := by
  rw [stripedSignedInclusiveRange, ite_eq_left ha]

theorem of_neg (hb : b < 0) (hab : a ≤ b) :
    stripedSignedInclusiveRange a b m
      = (stripedUnsignedInclusiveRange (-b).toNat (-a).toNat m).map fun n : ℕ => -(n : ℤ) := by
  rw [stripedSignedInclusiveRange, ite_eq_right (by omega), ite_eq_left hb]

theorem of_mixed (ha : a < 0) (hb : 0 ≤ b) :
    stripedSignedInclusiveRange a b m
      = (2⁻¹ : ℝ≥0∞) • (stripedUnsignedInclusiveRange 0 b.toNat m).map (Nat.cast : ℕ → ℤ)
        + (2⁻¹ : ℝ≥0∞)
          • (stripedUnsignedInclusiveRange 1 (-a).toNat m).map fun n : ℕ => -(n : ℤ) := by
  rw [stripedSignedInclusiveRange, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem isProbabilityMeasure (hm : 1 < m) (hab : a ≤ b) :
    IsProbabilityMeasure (stripedSignedInclusiveRange a b m) := by
  by_cases ha : 0 ≤ a
  · rw [of_nonneg ha]
    have := StripedRange.isProbabilityMeasure (m := m) (a := a.toNat) (b := b.toNat) hm
      (by omega)
    exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
      this
  by_cases hb : b < 0
  · rw [of_neg hb hab]
    have := StripedRange.isProbabilityMeasure (m := m) (a := (-b).toNat) (b := (-a).toNat) hm
      (by omega)
    exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
      this
  · rw [of_mixed (by omega) (by omega)]
    have h1 := StripedRange.isProbabilityMeasure (m := m) (a := 0) (b := b.toNat) hm (by omega)
    have h2 := StripedRange.isProbabilityMeasure (m := m) (a := 1) (b := (-a).toNat) hm
      (by omega)
    have h3 := (Measure.isProbabilityMeasure_map_iff
      (f := (Nat.cast : ℕ → ℤ)) (measurable_of_countable _).aemeasurable).mpr h1
    have h4 := (Measure.isProbabilityMeasure_map_iff
      (f := fun n : ℕ => -(n : ℤ)) (measurable_of_countable _).aemeasurable).mpr h2
    constructor
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two

/-- Every function is integrable: the distribution has finitely many values. -/
theorem integrable (g : ℤ → ℝ) : Integrable g (stripedSignedInclusiveRange a b m) := by
  have hpos : ∀ c d : ℕ, Integrable g
      ((stripedUnsignedInclusiveRange c d m).map (Nat.cast : ℕ → ℤ)) := fun c d =>
    (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
      (measurable_of_countable _).aemeasurable).mpr (StripedRange.integrable _)
  have hneg : ∀ c d : ℕ, Integrable g
      ((stripedUnsignedInclusiveRange c d m).map fun n : ℕ => -(n : ℤ)) := fun c d =>
    (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
      (measurable_of_countable _).aemeasurable).mpr (StripedRange.integrable _)
  unfold stripedSignedInclusiveRange
  split_ifs
  · exact hpos _ _
  · exact hneg _ _
  · exact ((hpos _ _).smul_measure (by simp)).add_measure ((hneg _ _).smul_measure (by simp))

/-! ### Expectations and probabilities -/

theorem integral_of_nonneg (ha : 0 ≤ a) (g : ℤ → ℝ) :
    ∫ x, g x ∂(stripedSignedInclusiveRange a b m)
      = ∫ n, g (n : ℤ) ∂(stripedUnsignedInclusiveRange a.toNat b.toNat m) := by
  rw [of_nonneg ha, NatCast.integral_map]

theorem integral_of_neg (hb : b < 0) (hab : a ≤ b) (g : ℤ → ℝ) :
    ∫ x, g x ∂(stripedSignedInclusiveRange a b m)
      = ∫ n, g (-(n : ℤ)) ∂(stripedUnsignedInclusiveRange (-b).toNat (-a).toNat m) := by
  rw [of_neg hb hab, integral_map_negCast]

/-- A range containing both signs: the average over the two halves. -/
theorem integral_of_mixed (ha : a < 0) (hb : 0 ≤ b) (g : ℤ → ℝ) :
    ∫ x, g x ∂(stripedSignedInclusiveRange a b m)
      = (∫ n, g (n : ℤ) ∂(stripedUnsignedInclusiveRange 0 b.toNat m)
        + ∫ n, g (-(n : ℤ)) ∂(stripedUnsignedInclusiveRange 1 (-a).toNat m)) / 2 := by
  have hi := integrable (m := m) (a := a) (b := b) g
  rw [of_mixed ha hb] at hi ⊢
  rw [integral_add_measure (integrable_add_measure.mp hi).1 (integrable_add_measure.mp hi).2,
    integral_smul_measure, integral_smul_measure, integral_map_negCast, NatCast.integral_map]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

theorem real_of_nonneg (ha : 0 ≤ a) (S : Set ℤ) :
    (stripedSignedInclusiveRange a b m).real S
      = (stripedUnsignedInclusiveRange a.toNat b.toNat m).real {n | (n : ℤ) ∈ S} := by
  rw [of_nonneg ha, NatCast.real_map]

theorem real_of_neg (hb : b < 0) (hab : a ≤ b) (S : Set ℤ) :
    (stripedSignedInclusiveRange a b m).real S
      = (stripedUnsignedInclusiveRange (-b).toNat (-a).toNat m).real {n | -(n : ℤ) ∈ S} := by
  rw [of_neg hb hab, map_measureReal_apply (measurable_of_countable _)
    MeasurableSet.of_discrete]
  rfl

/-- A range containing both signs: the average of the two halves' probabilities. -/
theorem real_of_mixed (hm : 1 < m) (ha : a < 0) (hb : 0 ≤ b) (S : Set ℤ) :
    (stripedSignedInclusiveRange a b m).real S
      = ((stripedUnsignedInclusiveRange 0 b.toNat m).real {n | (n : ℤ) ∈ S}
        + (stripedUnsignedInclusiveRange 1 (-a).toNat m).real {n | -(n : ℤ) ∈ S}) / 2 := by
  have := isProbabilityMeasure (m := m) hm (show a ≤ b by omega)
  have h1 := StripedRange.isProbabilityMeasure (m := m) (a := 0) (b := b.toNat) hm (by omega)
  have h2 := StripedRange.isProbabilityMeasure (m := m) (a := 1) (b := (-a).toNat) hm
    (by omega)
  rw [← integral_indicator_one MeasurableSet.of_discrete, integral_of_mixed ha hb,
    ← integral_indicator_one (s := {n : ℕ | (n : ℤ) ∈ S}) MeasurableSet.of_discrete,
    ← integral_indicator_one (s := {n : ℕ | -(n : ℤ) ∈ S}) MeasurableSet.of_discrete]
  rfl

/-- **The values are in `[a, b]`**: a set outside it has probability `0`. -/
theorem real_eq_zero_of_outside (hm : 1 < m) (hab : a ≤ b) {S : Set ℤ}
    (hS : ∀ y ∈ S, y < a ∨ b < y) : (stripedSignedInclusiveRange a b m).real S = 0 := by
  by_cases ha : 0 ≤ a
  · rw [real_of_nonneg ha]
    exact StripedRange.real_eq_zero_of_outside hm fun n hn => by
      rcases hS (n : ℤ) hn with h | h <;> omega
  by_cases hb : b < 0
  · rw [real_of_neg hb hab]
    exact StripedRange.real_eq_zero_of_outside hm fun n hn => by
      rcases hS (-(n : ℤ)) hn with h | h <;> omega
  · rw [real_of_mixed hm (by omega) (by omega),
      StripedRange.real_eq_zero_of_outside hm (S := {n : ℕ | (n : ℤ) ∈ S}) fun n hn => by
        rcases hS (n : ℤ) hn with h | h <;> omega,
      StripedRange.real_eq_zero_of_outside hm (S := {n : ℕ | -(n : ℤ) ∈ S}) fun n hn => by
        rcases hS (-(n : ℤ)) hn with h | h <;> omega]
    norm_num

/-- **`a = b`**: the point mass at `a`. -/
theorem eq_dirac (a : ℤ) (m : ℝ) : stripedSignedInclusiveRange a a m = Measure.dirac a := by
  by_cases ha : 0 ≤ a
  · rw [of_nonneg ha, StripedRange.eq_dirac, Measure.map_dirac' (measurable_of_countable _),
      Int.toNat_of_nonneg ha]
  · rw [of_neg (by omega) le_rfl, StripedRange.eq_dirac,
      Measure.map_dirac' (measurable_of_countable _), Int.toNat_of_nonneg (by omega), neg_neg]

/-! ### Mean and variance -/

/-- A non-negative range: the mean of the unsigned distribution. -/
theorem mean_of_nonneg (ha : 0 ≤ a) :
    ∫ x, intVal x ∂(stripedSignedInclusiveRange a b m)
      = ∫ n, natVal n ∂(stripedUnsignedInclusiveRange a.toNat b.toNat m) := by
  rw [of_nonneg ha, NatCast.mean_map]

/-- A negative range: minus the mean of the magnitudes. -/
theorem mean_of_neg (hb : b < 0) (hab : a ≤ b) :
    ∫ x, intVal x ∂(stripedSignedInclusiveRange a b m)
      = -∫ n, natVal n ∂(stripedUnsignedInclusiveRange (-b).toNat (-a).toNat m) := by
  rw [integral_of_neg hb hab, ← integral_neg]
  congr 1
  funext x
  simp [intVal, natVal]

/-- **A range containing both signs**: the mean is `(μ₊ − μ₋)/2`. -/
theorem mean_of_mixed (ha : a < 0) (hb : 0 ≤ b) :
    ∫ x, intVal x ∂(stripedSignedInclusiveRange a b m)
      = (∫ n, natVal n ∂(stripedUnsignedInclusiveRange 0 b.toNat m)
        - ∫ n, natVal n ∂(stripedUnsignedInclusiveRange 1 (-a).toNat m)) / 2 := by
  rw [integral_of_mixed ha hb, sub_eq_add_neg, ← integral_neg]
  simp only [intVal, natVal, Int.cast_neg, Int.cast_natCast]

/-- A non-negative range: the variance of the unsigned distribution. -/
theorem variance_of_nonneg (ha : 0 ≤ a) :
    variance intVal (stripedSignedInclusiveRange a b m)
      = variance natVal (stripedUnsignedInclusiveRange a.toNat b.toNat m) := by
  rw [of_nonneg ha, NatCast.variance_map]

/-- A negative range: the variance of the magnitudes. -/
theorem variance_of_neg (hb : b < 0) (hab : a ≤ b) :
    variance intVal (stripedSignedInclusiveRange a b m)
      = variance natVal (stripedUnsignedInclusiveRange (-b).toNat (-a).toNat m) := by
  rw [← centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable,
    ← centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable]
  unfold centralMoment
  simp only [Pi.pow_apply, Pi.sub_apply]
  rw [mean_of_neg hb hab, integral_of_neg hb hab]
  congr 1
  funext x
  simp only [intVal, natVal]
  push_cast
  ring

/-- **A range containing both signs**: the variance is `(V₊ + V₋)/2 + (μ₊ + μ₋)²/4`. -/
theorem variance_of_mixed (hm : 1 < m) (ha : a < 0) (hb : 0 ≤ b) :
    variance intVal (stripedSignedInclusiveRange a b m)
      = (variance natVal (stripedUnsignedInclusiveRange 0 b.toNat m)
          + variance natVal (stripedUnsignedInclusiveRange 1 (-a).toNat m)) / 2
        + (∫ n, natVal n ∂(stripedUnsignedInclusiveRange 0 b.toNat m)
          + ∫ n, natVal n ∂(stripedUnsignedInclusiveRange 1 (-a).toNat m)) ^ 2 / 4 := by
  have h1 := StripedRange.isProbabilityMeasure (m := m) (a := 0) (b := b.toNat) hm (by omega)
  have h2 := StripedRange.isProbabilityMeasure (m := m) (a := 1) (b := (-a).toNat) hm
    (by omega)
  rw [← centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable]
  unfold centralMoment
  simp only [Pi.pow_apply, Pi.sub_apply]
  rw [mean_of_mixed ha hb, integral_of_mixed ha hb]
  set M₁ := ∫ n, natVal n ∂(stripedUnsignedInclusiveRange 0 b.toNat m) with hM₁
  set M₂ := ∫ n, natVal n ∂(stripedUnsignedInclusiveRange 1 (-a).toNat m) with hM₂
  have hfun1 : (fun n : ℕ => (intVal (n : ℤ) - (M₁ - M₂) / 2) ^ 2)
      = fun n => (natVal n - (M₁ - M₂) / 2) ^ 2 := by
    funext n
    simp only [intVal, natVal]
    push_cast
    ring
  have hfun2 : (fun n : ℕ => (intVal (-(n : ℤ)) - (M₁ - M₂) / 2) ^ 2)
      = fun n => (natVal n - -((M₁ - M₂) / 2)) ^ 2 := by
    funext n
    simp only [intVal, natVal]
    push_cast
    ring
  rw [hfun1, hfun2, integral_sub_sq StripedRange.integrable,
    integral_sub_sq StripedRange.integrable, ← hM₁, ← hM₂]
  ring

/-! ### Medians -/

/-- A non-negative range: the medians of the unsigned distribution. -/
theorem isMedian_iff_of_nonneg (ha : 0 ≤ a) (t : ℝ) :
    IsMedian intVal (stripedSignedInclusiveRange a b m) t ↔
      IsMedian natVal (stripedUnsignedInclusiveRange a.toNat b.toNat m) t := by
  rw [of_nonneg ha, NatCast.isMedian_map]

/-- A negative range: the negated medians of the magnitudes. -/
theorem isMedian_iff_of_neg (hb : b < 0) (hab : a ≤ b) (t : ℝ) :
    IsMedian intVal (stripedSignedInclusiveRange a b m) t ↔
      IsMedian natVal (stripedUnsignedInclusiveRange (-b).toNat (-a).toNat m) (-t) := by
  rw [of_neg hb hab, isMedian_map_negCast]

/-- **A range containing both signs**: the sign is a fair coin, and the medians are exactly the
reals in `[−1, 0]`. -/
theorem isMedian_iff_of_mixed (hm : 1 < m) (ha : a < 0) (hb : 0 ≤ b) (t : ℝ) :
    IsMedian intVal (stripedSignedInclusiveRange a b m) t ↔ -1 ≤ t ∧ t ≤ 0 := by
  have := isProbabilityMeasure (m := m) hm (show a ≤ b by omega)
  have h1 := StripedRange.isProbabilityMeasure (m := m) (a := 0) (b := b.toNat) hm (by omega)
  have h2 := StripedRange.isProbabilityMeasure (m := m) (a := 1) (b := (-a).toNat) hm
    (by omega)
  have hp0 := StripedRange.real_lower_pos (m := m) (a := 0) (b := b.toNat) hm (by omega)
  have hp1 := StripedRange.real_lower_pos (m := m) (a := 1) (b := (-a).toNat) hm (by omega)
  have hlow : (stripedSignedInclusiveRange a b m).real {y | y < 0} = 1 / 2 := by
    rw [real_of_mixed hm ha hb,
      show {n : ℕ | (n : ℤ) ∈ {y : ℤ | y < 0}} = ∅ by
        ext n
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        omega,
      measureReal_empty,
      show {n : ℕ | -(n : ℤ) ∈ {y : ℤ | y < 0}} = ({0} : Set ℕ)ᶜ by
        ext n; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]; omega,
      probReal_compl_eq_one_sub MeasurableSet.of_discrete,
      StripedRange.real_eq_zero_of_outside hm (S := ({0} : Set ℕ)) fun y hy => by
        left
        have : y = 0 := hy
        omega]
    norm_num
  have hq1 : 0 < (stripedSignedInclusiveRange a b m).real {(0 : ℤ) - 1} := by
    rw [real_of_mixed hm ha hb,
      show {n : ℕ | -(n : ℤ) ∈ ({(0 : ℤ) - 1} : Set ℤ)} = {1} by
        ext n; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; omega]
    exact div_pos (add_pos_of_nonneg_of_pos measureReal_nonneg hp1) two_pos
  have hq2 : 0 < (stripedSignedInclusiveRange a b m).real {(0 : ℤ)} := by
    rw [real_of_mixed hm ha hb,
      show {n : ℕ | (n : ℤ) ∈ ({(0 : ℤ)} : Set ℤ)} = {0} by
        ext n; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; omega]
    exact div_pos (add_pos_of_pos_of_nonneg hp0 measureReal_nonneg) two_pos
  have h := isMedian_iff_of_half hlow hq1 hq2 t
  simpa using h

end StripedSignedRange

end Azurite.Probability
