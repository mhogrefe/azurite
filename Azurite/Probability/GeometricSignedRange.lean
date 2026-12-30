/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.GeometricUnsignedRange
public import Azurite.Probability.UniformInt

@[expose] public section

/-!
# The truncated geometric distribution on a signed range `[a, b)`

`geometricSignedRange a b m` is the distribution of Malachite's
`geometric_random_signed_range(a, b, m)` (`a < b`, unadjusted mean `m`; with `b + 1` for `b`, of
`geometric_random_signed_inclusive_range(a, b, m)`). Its generator has three forms:

* `0 ≤ a`: the unsigned range generator, so `X ∼ geometricUnsignedRange a b m`
  (`nonneg_eq`); the statistics are those of `GeometricUnsignedRange` (`mean_of_nonneg`, …);
* `b ≤ 1`: the reflection, counting down from `b − 1`, so `−X ∼ geometricUnsignedRange (1 − b)
  (1 − a) m` (`nonpos_eq`); the mean and the odd central moments change sign (`mean_of_nonpos`,
  …), and the medians reflect;
* `a < 0 < 1 < b`: the double geometric generator (as `geometric_random_signeds`) restricted to
  `[a, b)` by rejection: with `p = 1/(1 + m)`, `ρ = 1 − p`,

    `P(n) = ρ^|n| p / D`, `D = 2 − p − ρ^(1 − a) − ρ^b`, for `a ≤ n < b`

  (`measureReal_singleton_mixed`). The only mode is `0` (`isMode_iff_mixed`), and the raw moments
  are `E[X^k] = (S_k(b) + (−1)^k (S_k(1 − a) − 0^k/(1 + m)))/D` (`integral_pow_mixed`), where
  `S_k(L) = ∑_{j<L} j^k ρ^j/(1 + m)` is the truncated power sum `powSum 0 L m k` (closed form
  `powSum_eq`). The mean, variance and central moments follow (`mean_mixed`,
  `variance_mixed`, `centralMoment_three_mixed`, `centralMoment_four_mixed`).
  The medians: with `c₊ = ρ^b + D/2`, if `c₊ ≤ ρ` (`P(X ≥ 1) ≥ 1/2`) they are exactly
  `[⌈t⌉ − 1, ⌊t⌋]`, `t = log(1/c₊)/log(1/ρ)` (`isMedian_iff_mixed_pos`); the mirror case uses the
  reflection on `[1 − b, 1 − a)` (`isMedian_iff_mixed_neg`); otherwise the only median is `0`
  (`isMedian_iff_mixed_zero`).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Azurite.Probability

open GeometricZero GeometricUnsignedRange

/-- The normalizer `D = 2 − p − ρ^(1 − a) − ρ^b` of the mixed-sign form, `p = 1/(1 + m)`. -/
noncomputable def mixedDen (a b : ℤ) (m : ℝ≥0) : ℝ :=
  2 - (1 + (m : ℝ))⁻¹ - ratio m ^ (1 - a).toNat - ratio m ^ b.toNat

/-- The mixed-sign probabilities `ρ^|n| p / D`. -/
noncomputable def mixedProb (a b : ℤ) (m : ℝ≥0) (n : ℤ) : ℝ :=
  ratio m ^ n.natAbs / ((1 + (m : ℝ)) * mixedDen a b m)

/-- Malachite's `geometric_random_signed_range(a, b, m)`. -/
noncomputable def geometricSignedRange (a b : ℤ) (m : ℝ≥0) : Measure ℤ :=
  if 0 ≤ a then (geometricUnsignedRange a.toNat b.toNat m).map (fun n : ℕ => (n : ℤ))
  else if b ≤ 1 then
    (geometricUnsignedRange (1 - b).toNat (1 - a).toNat m).map (fun n : ℕ => -(n : ℤ))
  else ∑ n ∈ Finset.Ico a b, ENNReal.ofReal (mixedProb a b m n) • Measure.dirac n

namespace GeometricSignedRange

variable {a b : ℤ} {m : ℝ≥0}

/-! ### Transport along `ℕ → ℤ` -/

section Transport

variable (ν : Measure ℕ)

theorem integral_map_cast (f : ℤ → ℝ) :
    ∫ x, f x ∂(ν.map fun n : ℕ => (n : ℤ)) = ∫ n, f n ∂ν :=
  integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable

theorem integral_map_neg (f : ℤ → ℝ) :
    ∫ x, f x ∂(ν.map fun n : ℕ => -(n : ℤ)) = ∫ n, f (-(n : ℤ)) ∂ν :=
  integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable

theorem mean_map_cast :
    ∫ x, intVal x ∂(ν.map fun n : ℕ => (n : ℤ)) = ∫ n, natVal n ∂ν := by
  rw [integral_map_cast]; rfl

theorem mean_map_neg :
    ∫ x, intVal x ∂(ν.map fun n : ℕ => -(n : ℤ)) = -∫ n, natVal n ∂ν := by
  rw [integral_map_neg, ← integral_neg]
  congr 1; funext n; simp [intVal, natVal]

theorem centralMoment_map_cast (p : ℕ) :
    centralMoment intVal p (ν.map fun n : ℕ => (n : ℤ)) = centralMoment natVal p ν := by
  unfold centralMoment
  simp only [Pi.pow_apply, Pi.sub_apply]
  rw [mean_map_cast, integral_map_cast]
  rfl

theorem centralMoment_map_neg (p : ℕ) :
    centralMoment intVal p (ν.map fun n : ℕ => -(n : ℤ))
      = (-1) ^ p * centralMoment natVal p ν := by
  unfold centralMoment
  simp only [Pi.pow_apply, Pi.sub_apply]
  rw [mean_map_neg, integral_map_neg, ← integral_const_mul]
  congr 1; funext n
  simp only [intVal, natVal, Int.cast_neg, Int.cast_natCast]
  rw [← mul_pow]; ring_nf

theorem variance_map_cast :
    variance intVal (ν.map fun n : ℕ => (n : ℤ)) = variance natVal ν := by
  rw [← centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable,
    ← centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable,
    centralMoment_map_cast]

theorem variance_map_neg :
    variance intVal (ν.map fun n : ℕ => -(n : ℤ)) = variance natVal ν := by
  rw [← centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable,
    ← centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable,
    centralMoment_map_neg]
  ring

theorem skewness_map_cast :
    skewness intVal (ν.map fun n : ℕ => (n : ℤ)) = skewness natVal ν := by
  rw [skewness, skewness, stdDev, stdDev, centralMoment_map_cast, variance_map_cast]

theorem skewness_map_neg :
    skewness intVal (ν.map fun n : ℕ => -(n : ℤ)) = -skewness natVal ν := by
  rw [skewness, skewness, stdDev, stdDev, centralMoment_map_neg, variance_map_neg]
  ring

theorem excessKurtosis_map_cast :
    excessKurtosis intVal (ν.map fun n : ℕ => (n : ℤ)) = excessKurtosis natVal ν := by
  rw [excessKurtosis, excessKurtosis, stdDev, stdDev, centralMoment_map_cast, variance_map_cast]

theorem excessKurtosis_map_neg :
    excessKurtosis intVal (ν.map fun n : ℕ => -(n : ℤ)) = excessKurtosis natVal ν := by
  rw [excessKurtosis, excessKurtosis, stdDev, stdDev, centralMoment_map_neg, variance_map_neg]
  ring

theorem isMedian_map_cast (t : ℝ) :
    IsMedian intVal (ν.map fun n : ℕ => (n : ℤ)) t ↔ IsMedian natVal ν t := by
  rw [IsMedian, IsMedian,
    Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
    Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  rfl

theorem isMedian_map_neg (t : ℝ) :
    IsMedian intVal (ν.map fun n : ℕ => -(n : ℤ)) t ↔ IsMedian natVal ν (-t) := by
  rw [IsMedian, IsMedian,
    Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
    Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
    show (fun n : ℕ => -(n : ℤ)) ⁻¹' {x | intVal x ≤ t} = {n | -t ≤ natVal n} by
      ext n; simp only [Set.mem_preimage, Set.mem_ofPred_eq, intVal, natVal, Int.cast_neg,
        Int.cast_natCast]; constructor <;> intro h <;> linarith,
    show (fun n : ℕ => -(n : ℤ)) ⁻¹' {x | t ≤ intVal x} = {n | natVal n ≤ -t} by
      ext n; simp only [Set.mem_preimage, Set.mem_ofPred_eq, intVal, natVal, Int.cast_neg,
        Int.cast_natCast]; constructor <;> intro h <;> linarith]
  exact and_comm

theorem map_singleton_cast (n : ℕ) :
    (ν.map fun n : ℕ => (n : ℤ)) {(n : ℤ)} = ν {n} := by
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  congr 1; ext k; simp

theorem map_singleton_neg (n : ℕ) :
    (ν.map fun n : ℕ => -(n : ℤ)) {-(n : ℤ)} = ν {n} := by
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  congr 1; ext k; simp

theorem map_singleton_cast_of_neg {x : ℤ} (hx : x < 0) :
    (ν.map fun n : ℕ => (n : ℤ)) {x} = 0 := by
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  convert measure_empty (μ := ν)
  ext k; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
    iff_false]; omega

theorem map_singleton_neg_of_pos {x : ℤ} (hx : 0 < x) :
    (ν.map fun n : ℕ => -(n : ℤ)) {x} = 0 := by
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  convert measure_empty (μ := ν)
  ext k; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
    iff_false]; omega

/-- The modes of a push-forward along `n ↦ n`, when `ν` has the unique mode `n₀`. -/
theorem isMode_map_cast_iff (n₀ : ℕ) (hmode : ∀ n, IsMode ν n ↔ n = n₀) (hpos : ν {n₀} ≠ 0)
    (x : ℤ) : IsMode (ν.map fun n : ℕ => (n : ℤ)) x ↔ x = n₀ := by
  have h0 : IsMode ν n₀ := (hmode n₀).mpr rfl
  constructor
  · intro h
    by_cases hx : 0 ≤ x
    · have hm : IsMode ν x.toNat := fun y => by
        have := h y
        rwa [map_singleton_cast, show x = (x.toNat : ℤ) by omega, map_singleton_cast] at this
      have := (hmode _).mp hm
      omega
    · have := h n₀
      rw [map_singleton_cast, map_singleton_cast_of_neg ν (by omega)] at this
      exact absurd (nonpos_iff_eq_zero.mp this) hpos
  · rintro rfl y
    by_cases hy : 0 ≤ y
    · rw [show y = (y.toNat : ℤ) by omega, map_singleton_cast, map_singleton_cast]
      exact h0 _
    · rw [map_singleton_cast_of_neg ν (by omega)]; exact zero_le

/-- The modes of a push-forward along `n ↦ −n`, when `ν` has the unique mode `n₀`. -/
theorem isMode_map_neg_iff (n₀ : ℕ) (hmode : ∀ n, IsMode ν n ↔ n = n₀) (hpos : ν {n₀} ≠ 0)
    (x : ℤ) : IsMode (ν.map fun n : ℕ => -(n : ℤ)) x ↔ x = -(n₀ : ℤ) := by
  have h0 : IsMode ν n₀ := (hmode n₀).mpr rfl
  constructor
  · intro h
    by_cases hx : x ≤ 0
    · have hm : IsMode ν (-x).toNat := fun y => by
        have := h (-(y : ℤ))
        rwa [map_singleton_neg, show x = -((-x).toNat : ℤ) by omega, map_singleton_neg] at this
      have := (hmode _).mp hm
      omega
    · have := h (-(n₀ : ℤ))
      rw [map_singleton_neg, map_singleton_neg_of_pos ν (by omega)] at this
      exact absurd (nonpos_iff_eq_zero.mp this) hpos
  · rintro rfl y
    by_cases hy : y ≤ 0
    · rw [show y = -((-y).toNat : ℤ) by omega, map_singleton_neg, map_singleton_neg]
      exact h0 _
    · rw [map_singleton_neg_of_pos ν (by omega)]; exact zero_le

end Transport

/-! ### The one-signed forms -/

/-- For `0 ≤ a`, the distribution is the unsigned range distribution. -/
theorem nonneg_eq (ha : 0 ≤ a) :
    geometricSignedRange a b m
      = (geometricUnsignedRange a.toNat b.toNat m).map fun n : ℕ => (n : ℤ) := by
  rw [geometricSignedRange, ite_eq_left ha]

/-- For `b ≤ 1` and `a < 0`, the distribution is the reflection of the unsigned range distribution
on `[1 − b, 1 − a)`. -/
theorem nonpos_eq (ha : a < 0) (hb : b ≤ 1) :
    geometricSignedRange a b m
      = (geometricUnsignedRange (1 - b).toNat (1 - a).toNat m).map fun n : ℕ => -(n : ℤ) := by
  rw [geometricSignedRange, ite_eq_right (by omega), ite_eq_left hb]

theorem singleton_pos {a' b' : ℕ} (h : a' < b') : geometricUnsignedRange a' b' m {a'} ≠ 0 := by
  rw [← ofReal_measureReal, measureReal_singleton, ite_eq_left ⟨le_rfl, h⟩, Nat.sub_self]
  have h1 := one_add_pos (rangeOffset a' m)
  have hQ := wrapRatio_lt_one (m := m) h
  have : 0 < 1 - wrapRatio a' b' m := by linarith
  simp only [truncProb, pow_zero]
  exact ENNReal.ofReal_pos.mpr (by positivity) |>.ne'

/-- **Mode, `0 ≤ a`**: only `a`. -/
theorem isMode_iff_of_nonneg (ha : 0 ≤ a) (hab : a < b) (x : ℤ) :
    IsMode (geometricSignedRange a b m) x ↔ x = a := by
  have h : a.toNat < b.toNat := by omega
  rw [nonneg_eq ha, isMode_map_cast_iff _ a.toNat (GeometricUnsignedRange.isMode_iff h)
    (singleton_pos h)]
  omega

/-- **Mode, `b ≤ 1`**: only `b − 1`. -/
theorem isMode_iff_of_nonpos (ha : a < 0) (hab : a < b) (hb : b ≤ 1) (x : ℤ) :
    IsMode (geometricSignedRange a b m) x ↔ x = b - 1 := by
  have h : (1 - b).toNat < (1 - a).toNat := by omega
  rw [nonpos_eq ha hb, isMode_map_neg_iff _ (1 - b).toNat
    (GeometricUnsignedRange.isMode_iff h) (singleton_pos h)]
  omega

/-- **Medians, `0 ≤ a`**: those of `geometricUnsignedRange`. -/
theorem isMedian_iff_of_nonneg (ha : 0 ≤ a) (t : ℝ) :
    IsMedian intVal (geometricSignedRange a b m) t
      ↔ IsMedian natVal (geometricUnsignedRange a.toNat b.toNat m) t := by
  rw [nonneg_eq ha, isMedian_map_cast]

/-- **Medians, `b ≤ 1`**: the reflections of those of `geometricUnsignedRange (1 − b) (1 − a)`. -/
theorem isMedian_iff_of_nonpos (ha : a < 0) (hb : b ≤ 1) (t : ℝ) :
    IsMedian intVal (geometricSignedRange a b m) t
      ↔ IsMedian natVal (geometricUnsignedRange (1 - b).toNat (1 - a).toNat m) (-t) := by
  rw [nonpos_eq ha hb, isMedian_map_neg]

/-- **Mean, `0 ≤ a`**: `a + μ − Lν` with `μ = m − a`, `L = b − a` (`GeometricUnsignedRange`). -/
theorem mean_of_nonneg (ha : 0 ≤ a) :
    ∫ x, intVal x ∂(geometricSignedRange a b m)
      = ∫ n, natVal n ∂(geometricUnsignedRange a.toNat b.toNat m) := by
  rw [nonneg_eq ha, mean_map_cast]

/-- **Mean, `b ≤ 1`**: minus that of `geometricUnsignedRange (1 − b) (1 − a) m`. -/
theorem mean_of_nonpos (ha : a < 0) (hb : b ≤ 1) :
    ∫ x, intVal x ∂(geometricSignedRange a b m)
      = -∫ n, natVal n ∂(geometricUnsignedRange (1 - b).toNat (1 - a).toNat m) := by
  rw [nonpos_eq ha hb, mean_map_neg]

/-- **Central moments, `0 ≤ a`**: those of `geometricUnsignedRange`. -/
theorem centralMoment_of_nonneg (ha : 0 ≤ a) (p : ℕ) :
    centralMoment intVal p (geometricSignedRange a b m)
      = centralMoment natVal p (geometricUnsignedRange a.toNat b.toNat m) := by
  rw [nonneg_eq ha, centralMoment_map_cast]

/-- **Central moments, `b ≤ 1`**: those of the reflection, times `(−1)^p`. -/
theorem centralMoment_of_nonpos (ha : a < 0) (hb : b ≤ 1) (p : ℕ) :
    centralMoment intVal p (geometricSignedRange a b m)
      = (-1) ^ p
        * centralMoment natVal p (geometricUnsignedRange (1 - b).toNat (1 - a).toNat m) := by
  rw [nonpos_eq ha hb, centralMoment_map_neg]

theorem variance_of_nonneg (ha : 0 ≤ a) :
    variance intVal (geometricSignedRange a b m)
      = variance natVal (geometricUnsignedRange a.toNat b.toNat m) := by
  rw [nonneg_eq ha, variance_map_cast]

theorem variance_of_nonpos (ha : a < 0) (hb : b ≤ 1) :
    variance intVal (geometricSignedRange a b m)
      = variance natVal (geometricUnsignedRange (1 - b).toNat (1 - a).toNat m) := by
  rw [nonpos_eq ha hb, variance_map_neg]

theorem skewness_of_nonneg (ha : 0 ≤ a) :
    skewness intVal (geometricSignedRange a b m)
      = skewness natVal (geometricUnsignedRange a.toNat b.toNat m) := by
  rw [nonneg_eq ha, skewness_map_cast]

theorem skewness_of_nonpos (ha : a < 0) (hb : b ≤ 1) :
    skewness intVal (geometricSignedRange a b m)
      = -skewness natVal (geometricUnsignedRange (1 - b).toNat (1 - a).toNat m) := by
  rw [nonpos_eq ha hb, skewness_map_neg]

theorem excessKurtosis_of_nonneg (ha : 0 ≤ a) :
    excessKurtosis intVal (geometricSignedRange a b m)
      = excessKurtosis natVal (geometricUnsignedRange a.toNat b.toNat m) := by
  rw [nonneg_eq ha, excessKurtosis_map_cast]

theorem excessKurtosis_of_nonpos (ha : a < 0) (hb : b ≤ 1) :
    excessKurtosis intVal (geometricSignedRange a b m)
      = excessKurtosis natVal (geometricUnsignedRange (1 - b).toNat (1 - a).toNat m) := by
  rw [nonpos_eq ha hb, excessKurtosis_map_neg]

/-! ### The mixed-sign form -/

theorem mixed_eq (ha : a < 0) (hb : 1 < b) :
    geometricSignedRange a b m
      = ∑ n ∈ Finset.Ico a b, ENNReal.ofReal (mixedProb a b m n) • Measure.dirac n := by
  rw [geometricSignedRange, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem rangeOffset_zero : rangeOffset 0 m = m := by simp [rangeOffset]

theorem mixedDen_pos (ha : a < 0) (hb : 1 < b) : 0 < mixedDen a b m := by
  have h0 := ratio_nonneg m
  have h1 := ratio_lt_one m
  have hp : (1 + (m : ℝ))⁻¹ = 1 - ratio m := by
    rw [one_sub_ratio]; simp
  have hA : ratio m ^ (1 - a).toNat ≤ ratio m ^ 2 :=
    pow_le_pow_of_le_one h0 h1.le (by omega)
  have hB : ratio m ^ b.toNat ≤ ratio m ^ 2 :=
    pow_le_pow_of_le_one h0 h1.le (by omega)
  rw [mixedDen, hp]
  nlinarith

theorem mixedProb_nonneg (ha : a < 0) (hb : 1 < b) (n : ℤ) : 0 ≤ mixedProb a b m n :=
  div_nonneg (pow_nonneg (ratio_nonneg m) _)
    (mul_nonneg (one_add_pos m).le (mixedDen_pos ha hb).le)

instance (x : ℝ) (y : ℤ) : IsFiniteMeasure (ENNReal.ofReal x • Measure.dirac y) :=
  ⟨by simp [ENNReal.ofReal_lt_top]⟩

/-- Integrals in the mixed form are finite sums over `[a, b)`. -/
theorem integral_mixed (ha : a < 0) (hb : 1 < b) (f : ℤ → ℝ) :
    ∫ x, f x ∂(geometricSignedRange a b m) = ∑ n ∈ Finset.Ico a b, mixedProb a b m n * f n := by
  rw [mixed_eq ha hb, integral_finsetSum_measure (fun n _ =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (mixedProb_nonneg ha hb n),
    smul_eq_mul]

/-- `[a, b)` splits into `0, …, b − 1` and `−1, …, a`. -/
theorem sum_Ico_split (ha : a < 0) (hb : 1 < b) (g : ℤ → ℝ) :
    ∑ n ∈ Finset.Ico a b, g n
      = ∑ j ∈ range b.toNat, g j + ∑ j ∈ range (-a).toNat, g (-((j : ℤ) + 1)) := by
  rw [← Finset.Ico_union_Ico_eq_Ico (show a ≤ 0 by omega) (show (0 : ℤ) ≤ b by omega),
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a 0 b), add_comm]
  congr 1
  · refine Finset.sum_nbij' (fun n => n.toNat) (fun j => (j : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Ico, mem_range] at hn ⊢; omega
    · intro j hj; simp only [Finset.mem_Ico, mem_range] at hj ⊢; omega
    · intro n hn; simp only [Finset.mem_Ico] at hn; show ((n.toNat : ℕ) : ℤ) = n; omega
    · intro j _; simp
    · intro n hn; simp only [Finset.mem_Ico] at hn; congr 1; omega
  · refine Finset.sum_nbij' (fun n => (-n - 1).toNat) (fun j => -((j : ℤ) + 1)) ?_ ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Ico, mem_range] at hn ⊢; omega
    · intro j hj; simp only [Finset.mem_Ico, mem_range] at hj ⊢; omega
    · intro n hn; simp only [Finset.mem_Ico] at hn; show -((((-n - 1).toNat : ℕ) : ℤ) + 1) = n
      omega
    · intro j _; show (-(-((j : ℤ) + 1)) - 1).toNat = j; omega
    · intro n hn; simp only [Finset.mem_Ico] at hn; congr 1; omega

/-- **The raw moments**: `E[X^k] = (S_k(b) + (−1)^k (S_k(1 − a) − 0^k/(1 + m)))/D`, with the
truncated power sums `S_k(L) = powSum 0 L m k = ∑_{j<L} j^k ρ^j/(1 + m)`. -/
theorem integral_pow_mixed (ha : a < 0) (hb : 1 < b) (k : ℕ) :
    ∫ x, intVal x ^ k ∂(geometricSignedRange a b m)
      = (powSum 0 b.toNat m k
          + (-1) ^ k * (powSum 0 (1 - a).toNat m k - 0 ^ k / (1 + (m : ℝ)))) / mixedDen a b m := by
  have h1 := one_add_pos m
  have hD := mixedDen_pos (m := m) ha hb
  rw [integral_mixed ha hb, sum_Ico_split ha hb]
  have hA : (1 - a).toNat = (-a).toNat + 1 := by omega
  have hpos : ∑ j ∈ range b.toNat, mixedProb a b m j * intVal j ^ k
      = powSum 0 b.toNat m k / mixedDen a b m := by
    rw [powSum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mixedProb, intVal, Int.natAbs_natCast, Int.cast_natCast, rangeOffset_zero]
    field_simp
  have hshift : powSum 0 (1 - a).toNat m k - 0 ^ k / (1 + (m : ℝ))
      = ∑ j ∈ range (-a).toNat, ((j : ℝ) + 1) ^ k * (ratio m ^ (j + 1) / (1 + (m : ℝ))) := by
    rw [powSum, Nat.sub_zero, hA, Finset.sum_range_succ', rangeOffset_zero]
    push_cast
    ring
  have hneg : ∑ j ∈ range (-a).toNat,
        mixedProb a b m (-((j : ℤ) + 1)) * intVal (-((j : ℤ) + 1)) ^ k
      = (-1) ^ k * (powSum 0 (1 - a).toNat m k - 0 ^ k / (1 + (m : ℝ))) / mixedDen a b m := by
    rw [hshift, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (-((j : ℤ) + 1)).natAbs = j + 1 := by omega
    simp only [mixedProb, intVal, hj]
    rw [show ((-((j : ℤ) + 1) : ℤ) : ℝ) = (-1) * ((j : ℝ) + 1) by push_cast; ring, mul_pow]
    field_simp
  rw [hpos, hneg]
  ring

/-- The raw moment `E[X^k]` of the mixed form (`integral_pow_mixed`). -/
noncomputable def mixedMoment (a b : ℤ) (m : ℝ≥0) (k : ℕ) : ℝ :=
  (powSum 0 b.toNat m k + (-1) ^ k * (powSum 0 (1 - a).toNat m k - 0 ^ k / (1 + (m : ℝ))))
    / mixedDen a b m

theorem mixedMoment_zero (ha : a < 0) (hb : 1 < b) : mixedMoment a b m 0 = 1 := by
  have h1 := one_add_pos m
  have hD := mixedDen_pos (m := m) ha hb
  rw [mixedMoment, powSum_zero, powSum_zero, div_eq_one_iff_eq hD.ne', mixedDen, wrapRatio,
    wrapRatio, rangeOffset_zero, Nat.sub_zero, Nat.sub_zero]
  field_simp
  ring

/-- **The probabilities sum to `1`**, so the mixed form is a probability measure. -/
theorem isProbabilityMeasure_mixed (ha : a < 0) (hb : 1 < b) :
    IsProbabilityMeasure (geometricSignedRange a b m) := by
  have hm := integral_pow_mixed (m := m) ha hb 0
  rw [← mixedMoment, mixedMoment_zero ha hb] at hm
  simp only [pow_zero, integral_const, smul_eq_mul, mul_one] at hm
  have : IsFiniteMeasure (geometricSignedRange a b m) := by rw [mixed_eq ha hb]; infer_instance
  constructor
  rw [← ofReal_measureReal, hm, ENNReal.ofReal_one]

/-- **The point probabilities** `ρ^|n| p/D` on `[a, b)`. -/
theorem measureReal_singleton_mixed (ha : a < 0) (hb : 1 < b) (n : ℤ) :
    (geometricSignedRange a b m).real {n}
      = if a ≤ n ∧ n < b then mixedProb a b m n else 0 := by
  rw [← integral_indicator_one (measurableSet_singleton n), integral_mixed ha hb]
  have : ∀ x ∈ Finset.Ico a b, mixedProb a b m x * ({n} : Set ℤ).indicator 1 x
      = if n = x then mixedProb a b m x else 0 := by
    intro x _
    by_cases hx : x = n
    · subst hx; simp
    · rw [Set.indicator_of_notMem (by simpa using hx), mul_zero, ite_eq_right (Ne.symm hx)]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
  simp only [Finset.mem_Ico]

/-- **The only mode** of the mixed form is `0`. -/
theorem isMode_iff_mixed (ha : a < 0) (hb : 1 < b) (x : ℤ) :
    IsMode (geometricSignedRange a b m) x ↔ x = 0 := by
  have h1 := one_add_pos m
  have hD := mixedDen_pos (m := m) ha hb
  have : IsFiniteMeasure (geometricSignedRange a b m) := by rw [mixed_eq ha hb]; infer_instance
  have h0 : mixedProb a b m 0 = 1 / ((1 + (m : ℝ)) * mixedDen a b m) := by simp [mixedProb]
  have hpos : 0 < mixedProb a b m 0 := by rw [h0]; positivity
  have hle : ∀ y, (geometricSignedRange a b m).real {y}
      ≤ (geometricSignedRange a b m).real {0} := by
    intro y
    rw [measureReal_singleton_mixed ha hb, measureReal_singleton_mixed ha hb,
      ite_eq_left (show a ≤ 0 ∧ (0 : ℤ) < b by omega)]
    split_ifs
    · rw [h0]; unfold mixedProb
      exact div_le_div_of_nonneg_right (pow_le_one₀ (ratio_nonneg m) (ratio_lt_one m).le)
        (by positivity)
    · exact hpos.le
  simp only [IsMode]
  constructor
  · intro h
    by_contra hx
    have := h 0
    rw [← ofReal_measureReal, ← ofReal_measureReal,
      ENNReal.ofReal_le_ofReal_iff measureReal_nonneg, measureReal_singleton_mixed ha hb,
      measureReal_singleton_mixed ha hb, ite_eq_left (show a ≤ 0 ∧ (0 : ℤ) < b by omega)] at this
    split_ifs at this
    · rw [h0] at this; unfold mixedProb at this
      rw [div_le_div_iff_of_pos_right (by positivity)] at this
      exact absurd (pow_lt_one₀ (ratio_nonneg m) (ratio_lt_one m)
        (Int.natAbs_ne_zero.mpr hx)) (not_lt.mpr this)
    · linarith
  · rintro rfl y
    rw [← ofReal_measureReal, ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (hle y)

/-- **The mean** of the mixed form is `E[X]`. -/
theorem mean_mixed (ha : a < 0) (hb : 1 < b) :
    ∫ x, intVal x ∂(geometricSignedRange a b m) = mixedMoment a b m 1 := by
  have := integral_pow_mixed (m := m) ha hb 1
  simp only [pow_one] at this
  rw [this, mixedMoment]; simp

theorem centralMoment_mixed (ha : a < 0) (hb : 1 < b) (p : ℕ) :
    centralMoment intVal p (geometricSignedRange a b m)
      = ∑ i ∈ range (p + 1), (p.choose i : ℝ) * (-mixedMoment a b m 1) ^ (p - i)
          * mixedMoment a b m i := by
  unfold centralMoment
  simp only [Pi.pow_apply, Pi.sub_apply]
  rw [mean_mixed ha hb]
  have hmom : ∀ i, mixedMoment a b m i
      = ∑ n ∈ Finset.Ico a b, mixedProb a b m n * intVal n ^ i := by
    intro i; rw [← integral_mixed ha hb, integral_pow_mixed ha hb, mixedMoment]
  simp_rw [hmom]
  rw [integral_mixed ha hb]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **The variance** of the mixed form is `E[X²] − E[X]²`. -/
theorem variance_mixed (ha : a < 0) (hb : 1 < b) :
    variance intVal (geometricSignedRange a b m)
      = mixedMoment a b m 2 - mixedMoment a b m 1 ^ 2 := by
  have h0 := mixedMoment_zero (m := m) ha hb
  rw [← centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable,
    centralMoment_mixed ha hb]
  simp only [sum_range_succ, sum_range_zero, h0]
  norm_num
  ring

/-- The third central moment of the mixed form is `E[X³] − 3E[X]E[X²] + 2E[X]³`. -/
theorem centralMoment_three_mixed (ha : a < 0) (hb : 1 < b) :
    centralMoment intVal 3 (geometricSignedRange a b m)
      = mixedMoment a b m 3 - 3 * mixedMoment a b m 1 * mixedMoment a b m 2
        + 2 * mixedMoment a b m 1 ^ 3 := by
  have h0 := mixedMoment_zero (m := m) ha hb
  rw [centralMoment_mixed ha hb]
  simp only [sum_range_succ, sum_range_zero, h0]
  norm_num [Nat.choose]
  ring

/-- The fourth central moment of the mixed form is
`E[X⁴] − 4E[X]E[X³] + 6E[X]²E[X²] − 3E[X]⁴`. -/
theorem centralMoment_four_mixed (ha : a < 0) (hb : 1 < b) :
    centralMoment intVal 4 (geometricSignedRange a b m)
      = mixedMoment a b m 4 - 4 * mixedMoment a b m 1 * mixedMoment a b m 3
        + 6 * mixedMoment a b m 1 ^ 2 * mixedMoment a b m 2 - 3 * mixedMoment a b m 1 ^ 4 := by
  have h0 := mixedMoment_zero (m := m) ha hb
  rw [centralMoment_mixed ha hb]
  simp only [sum_range_succ, sum_range_zero, h0]
  norm_num [Nat.choose]
  ring

/-! ### Medians of the mixed-sign form -/

theorem sum_range_ite_lt (f : ℕ → ℝ) (K L : ℕ) :
    ∑ j ∈ range L, (if j < K then f j else 0) = ∑ j ∈ range (min K L), f j := by
  rw [← Finset.sum_filter]
  congr 1
  ext j; simp only [Finset.mem_filter, mem_range]; omega

/-- `∑_{j<L} ρ^j/((1 + m)D) = (1 − ρ^L)/D`. -/
theorem sum_mixed_pos (L : ℕ) :
    ∑ j ∈ range L, ratio m ^ j / ((1 + (m : ℝ)) * mixedDen a b m)
      = (1 - ratio m ^ L) / mixedDen a b m := by
  have h1 := one_add_pos m
  have hρ := ratio_lt_one m
  have e : (1 + (m : ℝ)) * (1 - ratio m) = 1 := by rw [one_sub_ratio]; field_simp
  have hs : ∑ j ∈ range L, ratio m ^ j / (1 + (m : ℝ)) = 1 - ratio m ^ L := by
    have hne : (ratio m - 1) * (1 + (m : ℝ)) ≠ 0 :=
      mul_ne_zero (by linarith) h1.ne'
    rw [← Finset.sum_div, geom_sum_eq hρ.ne, div_div, div_eq_iff hne]
    linear_combination (1 - ratio m ^ L) * e
  rw [← hs, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [div_div]

/-- `P(X ≥ k) = (ρ^min(k, b) − ρ^b)/D` for `k ≥ 1`. -/
theorem measureReal_ge_mixed (ha : a < 0) (hb : 1 < b) (k : ℕ) (hk : 1 ≤ k) :
    (geometricSignedRange a b m).real {x | (k : ℤ) ≤ x}
      = (ratio m ^ min k b.toNat - ratio m ^ b.toNat) / mixedDen a b m := by
  rw [← integral_indicator_one MeasurableSet.of_discrete, integral_mixed ha hb,
    sum_Ico_split ha hb]
  have hneg : ∑ j ∈ range (-a).toNat, mixedProb a b m (-((j : ℤ) + 1))
      * ({x : ℤ | (k : ℤ) ≤ x} : Set ℤ).indicator 1 (-((j : ℤ) + 1)) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq]; omega), mul_zero]
  rw [hneg, add_zero]
  have hsplit : ∀ j ∈ range b.toNat, mixedProb a b m (j : ℤ)
      * ({x : ℤ | (k : ℤ) ≤ x} : Set ℤ).indicator 1 (j : ℤ)
      = ratio m ^ j / ((1 + (m : ℝ)) * mixedDen a b m)
        - if j < k then ratio m ^ j / ((1 + (m : ℝ)) * mixedDen a b m) else 0 := by
    intro j _
    rw [mixedProb, Int.natAbs_natCast]
    by_cases hj : j < k
    · rw [Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq]; omega), mul_zero,
        ite_eq_left hj, sub_self]
    · rw [Set.indicator_of_mem (by simp only [Set.mem_ofPred_eq]; omega), Pi.one_apply,
        mul_one, ite_eq_right hj, sub_zero]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, sum_range_ite_lt, sum_mixed_pos,
    sum_mixed_pos]
  ring

/-- `P(X ≥ 1) = (ρ − ρ^b)/D`. -/
theorem measureReal_ge_one_mixed (ha : a < 0) (hb : 1 < b) :
    (geometricSignedRange a b m).real {y | 1 ≤ y}
      = (ratio m - ratio m ^ b.toNat) / mixedDen a b m := by
  have h := measureReal_ge_mixed (m := m) ha hb 1 le_rfl
  rw [min_eq_left (by omega), pow_one] at h
  simpa using h

theorem two_inv_le_iff_mixed (μ : Measure ℤ) [IsFiniteMeasure μ] (s : Set ℤ) :
    (2⁻¹ : ℝ≥0∞) ≤ μ s ↔ 1 / 2 ≤ μ.real s := by
  rw [← ofReal_measureReal, show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp,
    ENNReal.ofReal_le_ofReal_iff measureReal_nonneg]

/-- The level `c₊ = ρ^b + D/2`: `P(X ≥ k) ≥ 1/2` exactly when `c₊ ≤ ρ^k`. -/
noncomputable def posLevel (a b : ℤ) (m : ℝ≥0) : ℝ := ratio m ^ b.toNat + mixedDen a b m / 2

/-- The threshold `log(1/c₊)/log(1/ρ)`. -/
noncomputable def posThreshold (a b : ℤ) (m : ℝ≥0) : ℝ :=
  Real.log (posLevel a b m)⁻¹ / Real.log (1 + (m : ℝ)⁻¹)

/-- The reflection `x ↦ −x` maps the mixed form on `[a, b)` to the one on `[1 − b, 1 − a)`. -/
theorem map_neg_mixed (ha : a < 0) (hb : 1 < b) :
    (geometricSignedRange a b m).map (fun x => -x) = geometricSignedRange (1 - b) (1 - a) m := by
  have := isProbabilityMeasure_mixed (m := m) ha hb
  have := isProbabilityMeasure_mixed (m := m) (a := 1 - b) (b := 1 - a) (by omega) (by omega)
  refine Measure.ext_iff_singleton.mpr fun x => ?_
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
    show (fun x : ℤ => -x) ⁻¹' {x} = {-x} by ext; simp,
    ← ofReal_measureReal, ← ofReal_measureReal, measureReal_singleton_mixed ha hb,
    measureReal_singleton_mixed (by omega) (by omega)]
  congr 1
  have hden : mixedDen (1 - b) (1 - a) m = mixedDen a b m := by
    rw [mixedDen, mixedDen, show 1 - (1 - b) = b by ring]; ring
  by_cases h : a ≤ -x ∧ -x < b
  · rw [ite_eq_left h, ite_eq_left (by omega), mixedProb, mixedProb, hden, Int.natAbs_neg]
  · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem isMedian_map_negZ (μ : Measure ℤ) (t : ℝ) :
    IsMedian intVal (μ.map fun x => -x) t ↔ IsMedian intVal μ (-t) := by
  rw [IsMedian, IsMedian,
    Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
    Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
    show (fun x : ℤ => -x) ⁻¹' {x | intVal x ≤ t} = {x | -t ≤ intVal x} by
      ext; simp only [Set.mem_preimage, Set.mem_ofPred_eq, intVal, Int.cast_neg]
      constructor <;> intro h <;> linarith,
    show (fun x : ℤ => -x) ⁻¹' {x | t ≤ intVal x} = {x | intVal x ≤ -t} by
      ext; simp only [Set.mem_preimage, Set.mem_ofPred_eq, intVal, Int.cast_neg]
      constructor <;> intro h <;> linarith]
  exact and_comm

theorem le_set_eq {t : ℝ} (ht : 0 ≤ t) :
    {x : ℤ | intVal x ≤ t} = {x : ℤ | (((⌊t⌋₊ + 1 : ℕ)) : ℤ) ≤ x}ᶜ := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le, intVal]
  constructor
  · intro h
    by_contra hx; push Not at hx
    have : (((⌊t⌋₊ + 1 : ℕ) : ℤ) : ℝ) ≤ x := by exact_mod_cast hx
    push_cast at this
    linarith [Nat.lt_floor_add_one t]
  · intro h
    have : x ≤ (⌊t⌋₊ : ℤ) := by push_cast at h; omega
    have : (x : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast this
    linarith [Nat.floor_le ht]

theorem ge_set_eq {t : ℝ} (ht : 0 < t) :
    {x : ℤ | t ≤ intVal x} = {x : ℤ | ((⌈t⌉₊ : ℕ) : ℤ) ≤ x} := by
  ext x
  simp only [Set.mem_ofPred_eq, intVal]
  constructor
  · intro h
    have hx : 0 ≤ x := by
      have : (0 : ℝ) < x := ht.trans_le h
      exact_mod_cast this.le
    have : t ≤ ((x.toNat : ℕ) : ℝ) := by
      rw [show ((x.toNat : ℕ) : ℝ) = ((x.toNat : ℤ) : ℝ) by push_cast; rfl,
        Int.toNat_of_nonneg hx]; exact h
    have := Nat.ceil_le.mpr this
    omega
  · intro h
    have : ((⌈t⌉₊ : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast h
    linarith [Nat.le_ceil t]

/-- **The medians, positive side** (`c₊ ≤ ρ`, i.e. `P(X ≥ 1) ≥ 1/2`): exactly the reals in
`[⌈t⌉ − 1, ⌊t⌋]`, `t = log(1/c₊)/log(1/ρ)`, `c₊ = ρ^b + D/2`. -/
theorem isMedian_iff_mixed_pos (ha : a < 0) (hb : 1 < b) (hP : posLevel a b m ≤ ratio m)
    (x : ℝ) :
    IsMedian intVal (geometricSignedRange a b m) x ↔
      (⌈posThreshold a b m⌉₊ : ℝ) - 1 ≤ x ∧ x ≤ ⌊posThreshold a b m⌋₊ := by
  have := isProbabilityMeasure_mixed (m := m) ha hb
  have hD := mixedDen_pos (m := m) ha hb
  have h0 := ratio_nonneg m
  have hρ := ratio_lt_one m
  have hb0 : 0 ≤ ratio m ^ b.toNat := pow_nonneg h0 _
  set c := posLevel a b m with hcdef
  have hcb : ratio m ^ b.toNat < c := by rw [hcdef, posLevel]; linarith
  have hc0 : 0 < c := by linarith
  have hρpos : 0 < ratio m := by linarith
  have hμ : 0 < m := by
    by_contra h; push Not at h
    have : m = 0 := le_antisymm h zero_le
    rw [this, ratio] at hρpos; simp at hρpos
  have hth1 : 1 ≤ posThreshold a b m := by
    have := (le_ratio_pow_iff hμ hc0 1).mp (by rw [pow_one]; exact hP)
    rw [posThreshold, ← hcdef]; exact_mod_cast this
  have hceil : 1 ≤ ⌈posThreshold a b m⌉₊ := Nat.one_le_iff_ne_zero.mpr
    (Nat.ceil_pos.mpr (by linarith)).ne'
  have hle_iff : ∀ K : ℕ, ratio m ^ min K b.toNat ≤ c ↔ ⌈posThreshold a b m⌉₊ ≤ K := by
    intro K
    rw [Nat.ceil_le, posThreshold, ← hcdef, ← ratio_pow_le_iff hμ hc0]
    rcases le_total K b.toNat with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]
      exact ⟨fun _ => (pow_le_pow_of_le_one h0 hρ.le h).trans hcb.le, fun _ => hcb.le⟩
  have hge_iff : ∀ K : ℕ, c ≤ ratio m ^ min K b.toNat ↔ K ≤ ⌊posThreshold a b m⌋₊ := by
    intro K
    rw [Nat.le_floor_iff (by linarith), posThreshold, ← hcdef, ← le_ratio_pow_iff hμ hc0]
    rcases le_total K b.toNat with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]
      constructor
      · intro h'; linarith
      · intro h'; linarith [pow_le_pow_of_le_one h0 hρ.le h]
  have hge1 : 1 / 2 ≤ (geometricSignedRange a b m).real {y | 1 ≤ y} := by
    rw [measureReal_ge_one_mixed ha hb, le_div_iff₀ hD]
    rw [hcdef, posLevel] at hP; linarith
  have hz : 0 < (geometricSignedRange a b m).real {0} := by
    rw [measureReal_singleton_mixed ha hb, ite_eq_left (by omega)]
    simp only [mixedProb, Int.natAbs_zero, pow_zero]
    have := one_add_pos m; positivity
  have hneg1 : (geometricSignedRange a b m).real {y | y ≤ -1} < 1 / 2 := by
    have hu := measureReal_union (μ := geometricSignedRange a b m)
      (s₁ := {y | y ≤ -1} ∪ {0}) (s₂ := {y | 1 ≤ y})
      (by rw [Set.disjoint_left]; intro y hy; simp at hy ⊢; omega) MeasurableSet.of_discrete
    have hu2 := measureReal_union (μ := geometricSignedRange a b m)
      (s₁ := {y | y ≤ -1}) (s₂ := {0}) (by simp) (measurableSet_singleton 0)
    have := measureReal_le_one (μ := geometricSignedRange a b m)
      (s := {y | y ≤ -1} ∪ {0} ∪ {y | 1 ≤ y})
    linarith
  rw [IsMedian, two_inv_le_iff_mixed, two_inv_le_iff_mixed]
  have hA : 1 / 2 ≤ (geometricSignedRange a b m).real {y | intVal y ≤ x}
      ↔ (⌈posThreshold a b m⌉₊ : ℝ) - 1 ≤ x := by
    rcases lt_or_ge x 0 with hx | hx
    · have hm := measureReal_mono (μ := geometricSignedRange a b m)
        (s₁ := {y | intVal y ≤ x}) (s₂ := {y | y ≤ -1}) fun y hy => by
          simp only [Set.mem_ofPred_eq, intVal] at hy ⊢
          have : (y : ℝ) < 0 := hy.trans_lt hx
          have : y < 0 := by exact_mod_cast this
          omega
      have hc1 : (1 : ℝ) ≤ ⌈posThreshold a b m⌉₊ := by exact_mod_cast hceil
      constructor
      · intro h; exact absurd (h.trans hm) (not_le.mpr hneg1)
      · intro h; linarith
    · rw [le_set_eq hx, probReal_compl_eq_one_sub MeasurableSet.of_discrete,
        measureReal_ge_mixed ha hb _ (by omega),
        show 1 / 2 ≤ 1 - (ratio m ^ min (⌊x⌋₊ + 1) b.toNat - ratio m ^ b.toNat) / mixedDen a b m
          ↔ ratio m ^ min (⌊x⌋₊ + 1) b.toNat ≤ c by
          rw [hcdef, posLevel, le_sub_comm, div_le_iff₀ hD]
          constructor <;> intro h <;> linarith,
        hle_iff]
      constructor
      · intro h
        have : ⌈posThreshold a b m⌉₊ - 1 ≤ ⌊x⌋₊ := by omega
        have h3 := (Nat.le_floor_iff hx).mp this
        push_cast [Nat.cast_sub hceil] at h3
        exact h3
      · intro h
        have : ⌈posThreshold a b m⌉₊ - 1 ≤ ⌊x⌋₊ := by
          apply Nat.le_floor
          push_cast [Nat.cast_sub hceil]
          exact h
        omega
  have hB : 1 / 2 ≤ (geometricSignedRange a b m).real {y | x ≤ intVal y}
      ↔ x ≤ ⌊posThreshold a b m⌋₊ := by
    rcases le_or_gt x 0 with hx | hx
    · have hm := measureReal_mono (μ := geometricSignedRange a b m)
        (s₁ := {y | 1 ≤ y}) (s₂ := {y | x ≤ intVal y}) fun y hy => by
          simp only [Set.mem_ofPred_eq, intVal] at hy ⊢
          have : (1 : ℝ) ≤ y := by exact_mod_cast hy
          linarith
      have h0f : (0 : ℝ) ≤ ⌊posThreshold a b m⌋₊ := Nat.cast_nonneg _
      constructor
      · intro _; linarith
      · intro _; exact hge1.trans hm
    · have hc : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx).ne'
      rw [ge_set_eq hx, measureReal_ge_mixed ha hb _ hc,
        show 1 / 2 ≤ (ratio m ^ min ⌈x⌉₊ b.toNat - ratio m ^ b.toNat) / mixedDen a b m
          ↔ c ≤ ratio m ^ min ⌈x⌉₊ b.toNat by
          rw [hcdef, posLevel, le_div_iff₀ hD]
          constructor <;> intro h <;> linarith,
        hge_iff, Nat.ceil_le]
  rw [hA, hB]

/-- **The medians, negative side** (`c₋ ≤ ρ` with `c₋ = ρ^(1 − a) + D/2`, the level of the
reflection on `[1 − b, 1 − a)`): exactly the reals in `[−⌊t⌋, 1 − ⌈t⌉]`, `t` the threshold of the
reflection. -/
theorem isMedian_iff_mixed_neg (ha : a < 0) (hb : 1 < b)
    (hN : posLevel (1 - b) (1 - a) m ≤ ratio m) (x : ℝ) :
    IsMedian intVal (geometricSignedRange a b m) x ↔
      -(⌊posThreshold (1 - b) (1 - a) m⌋₊ : ℝ) ≤ x
        ∧ x ≤ 1 - ⌈posThreshold (1 - b) (1 - a) m⌉₊ := by
  have e := map_neg_mixed (m := m) (a := 1 - b) (b := 1 - a) (by omega) (by omega)
  rw [show 1 - (1 - a) = a by ring, show 1 - (1 - b) = b by ring] at e
  rw [← e, isMedian_map_negZ, isMedian_iff_mixed_pos (by omega) (by omega) hN]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **The medians, neither side** (`ρ < c₊` and `ρ < c₋`): the only median is `0`. -/
theorem isMedian_iff_mixed_zero (ha : a < 0) (hb : 1 < b)
    (hP : ratio m < posLevel a b m) (hN : ratio m < posLevel (1 - b) (1 - a) m) (x : ℝ) :
    IsMedian intVal (geometricSignedRange a b m) x ↔ x = 0 := by
  have := isProbabilityMeasure_mixed (m := m) ha hb
  have := isProbabilityMeasure_mixed (m := m) (a := 1 - b) (b := 1 - a) (by omega) (by omega)
  have hD := mixedDen_pos (m := m) ha hb
  have hge1 : (geometricSignedRange a b m).real {y | 1 ≤ y} < 1 / 2 := by
    rw [measureReal_ge_one_mixed ha hb, div_lt_iff₀ hD]
    rw [posLevel] at hP; linarith
  have hle1 : (geometricSignedRange a b m).real {y | y ≤ -1} < 1 / 2 := by
    have e := map_neg_mixed (m := m) (a := 1 - b) (b := 1 - a) (by omega) (by omega)
    rw [show 1 - (1 - a) = a by ring, show 1 - (1 - b) = b by ring] at e
    have hD' := mixedDen_pos (m := m) (a := 1 - b) (b := 1 - a) (by omega) (by omega)
    rw [← e, measureReal_def, Measure.map_apply (measurable_of_countable _)
      MeasurableSet.of_discrete, show (fun x : ℤ => -x) ⁻¹' {y | y ≤ -1}
        = {y | 1 ≤ y} by ext; simp, ← measureReal_def,
      measureReal_ge_one_mixed (by omega) (by omega), div_lt_iff₀ hD']
    rw [posLevel] at hN; linarith
  rw [IsMedian, two_inv_le_iff_mixed, two_inv_le_iff_mixed]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hx
    rcases lt_or_gt_of_ne hx with hx | hx
    · have := measureReal_mono (μ := geometricSignedRange a b m)
        (s₁ := {y | intVal y ≤ x}) (s₂ := {y | y ≤ -1}) fun y hy => by
          simp only [Set.mem_ofPred_eq, intVal] at hy ⊢
          have : (y : ℝ) < 0 := hy.trans_lt hx
          have : y < 0 := by exact_mod_cast this
          omega
      exact absurd (h1.trans this) (not_le.mpr hle1)
    · have := measureReal_mono (μ := geometricSignedRange a b m)
        (s₁ := {y | x ≤ intVal y}) (s₂ := {y | 1 ≤ y}) fun y hy => by
          simp only [Set.mem_ofPred_eq, intVal] at hy ⊢
          have : (0 : ℝ) < y := hx.trans_le hy
          have : 0 < y := by exact_mod_cast this
          omega
      exact absurd (h2.trans this) (not_le.mpr hge1)
  · rintro rfl
    constructor
    · rw [show {y : ℤ | intVal y ≤ 0} = {y | 1 ≤ y}ᶜ by
          ext y; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, intVal, not_le]
          constructor
          · intro h; have : y ≤ 0 := by exact_mod_cast h
            omega
          · intro h; exact_mod_cast (show y ≤ 0 by omega),
        probReal_compl_eq_one_sub MeasurableSet.of_discrete]
      exact le_sub_comm.mpr (by norm_num; exact hge1.le)
    · rw [show {y : ℤ | 0 ≤ intVal y} = {y | y ≤ -1}ᶜ by
          ext y; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, intVal, not_le]
          constructor
          · intro h; have : 0 ≤ y := by exact_mod_cast h
            omega
          · intro h; exact_mod_cast (show 0 ≤ y by omega),
        probReal_compl_eq_one_sub MeasurableSet.of_discrete]
      exact le_sub_comm.mpr (by norm_num; exact hle1.le)

end GeometricSignedRange

end Azurite.Probability
