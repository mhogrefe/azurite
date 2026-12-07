/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.Moments

@[expose] public section

/-!
# Distributions on the naturals, seen on the integers

The distributions of unsigned values and of `Natural`s are measures on `ℕ`, and those of signed
values are measures on `ℤ`. A signed generator that produces non-negative values is the image
`μ.map (↑)` of a distribution `μ` on `ℕ` under the cast `ℕ → ℤ`. This file transfers the summary
statistics across the cast (`NatCast`):

* the point probabilities (`map_singleton`, `map_singleton_of_neg`, `map_singleton_eq`);
* integrals and the mean (`integral_map`, `mean_map`);
* the central moments, variance, standard deviation, skewness and excess kurtosis
  (`centralMoment_map`, `variance_map`, `stdDev_map`, `skewness_map`, `excessKurtosis_map`);
* the medians (`isMedian_map`) and the modes (`isMode_map`, `isMode_map_natCast`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Azurite.Probability

namespace NatCast

variable (μ : Measure ℕ)

theorem map_apply (s : Set ℤ) : μ.map (Nat.cast : ℕ → ℤ) s = μ {n | (n : ℤ) ∈ s} :=
  Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete

theorem real_map (s : Set ℤ) :
    (μ.map (Nat.cast : ℕ → ℤ)).real s = μ.real {n | (n : ℤ) ∈ s} := by
  rw [measureReal_def, map_apply, measureReal_def]

/-- The point probabilities of the non-negative integers are those of the naturals. -/
theorem map_singleton (x : ℕ) : μ.map (Nat.cast : ℕ → ℤ) {(x : ℤ)} = μ {x} := by
  rw [map_apply]
  congr 1
  ext n
  simp

/-- The negative integers have probability `0`. -/
theorem map_singleton_of_neg {x : ℤ} (hx : x < 0) : μ.map (Nat.cast : ℕ → ℤ) {x} = 0 := by
  have : {n : ℕ | (n : ℤ) ∈ ({x} : Set ℤ)} = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    omega
  rw [map_apply, this, measure_empty]

theorem map_singleton_eq (x : ℤ) :
    μ.map (Nat.cast : ℕ → ℤ) {x} = if 0 ≤ x then μ {x.toNat} else 0 := by
  split_ifs with h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [map_singleton, Int.toNat_natCast]
  · exact map_singleton_of_neg μ (not_le.mp h)

instance [IsProbabilityMeasure μ] : IsProbabilityMeasure (μ.map (Nat.cast : ℕ → ℤ)) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
    inferInstance

instance [IsFiniteMeasure μ] : IsFiniteMeasure (μ.map (Nat.cast : ℕ → ℤ)) := by
  infer_instance

/-- Integrals against the image are integrals of the function at the casts. -/
theorem integral_map (g : ℤ → ℝ) :
    ∫ x, g x ∂(μ.map (Nat.cast : ℕ → ℤ)) = ∫ n, g (n : ℤ) ∂μ :=
  MeasureTheory.integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable

theorem intVal_natCast (n : ℕ) : intVal (n : ℤ) = natVal n := by
  simp [intVal, natVal]

/-- The mean is unchanged. -/
theorem mean_map : ∫ x, intVal x ∂(μ.map (Nat.cast : ℕ → ℤ)) = ∫ n, natVal n ∂μ := by
  rw [integral_map]
  simp only [intVal_natCast]

/-- The central moments are unchanged. -/
theorem centralMoment_map (p : ℕ) :
    centralMoment intVal p (μ.map (Nat.cast : ℕ → ℤ)) = centralMoment natVal p μ := by
  unfold centralMoment
  simp only [Pi.pow_apply, Pi.sub_apply]
  rw [mean_map, integral_map]
  simp only [intVal_natCast]

/-- The variance is unchanged. -/
theorem variance_map : variance intVal (μ.map (Nat.cast : ℕ → ℤ)) = variance natVal μ := by
  rw [← centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable,
    centralMoment_map, centralMoment_two_eq_variance (measurable_of_countable _).aemeasurable]

theorem stdDev_map : stdDev intVal (μ.map (Nat.cast : ℕ → ℤ)) = stdDev natVal μ := by
  rw [stdDev, stdDev, variance_map]

/-- The skewness is unchanged. -/
theorem skewness_map : skewness intVal (μ.map (Nat.cast : ℕ → ℤ)) = skewness natVal μ := by
  rw [skewness, skewness, centralMoment_map, stdDev_map]

/-- The excess kurtosis is unchanged. -/
theorem excessKurtosis_map :
    excessKurtosis intVal (μ.map (Nat.cast : ℕ → ℤ)) = excessKurtosis natVal μ := by
  rw [excessKurtosis, excessKurtosis, centralMoment_map, stdDev_map]

/-- The medians are unchanged. -/
theorem isMedian_map (t : ℝ) :
    IsMedian intVal (μ.map (Nat.cast : ℕ → ℤ)) t ↔ IsMedian natVal μ t := by
  unfold IsMedian
  rw [map_apply, map_apply]
  simp only [Set.mem_ofPred_eq, intVal_natCast]

/-- The modes among the non-negative integers are the modes among the naturals. -/
theorem isMode_map_natCast [IsProbabilityMeasure μ] (x : ℕ) :
    IsMode (μ.map (Nat.cast : ℕ → ℤ)) (x : ℤ) ↔ IsMode μ x := by
  unfold IsMode
  rw [map_singleton]
  constructor
  · intro h y
    rw [← map_singleton]
    exact h y
  · intro h y
    rw [map_singleton_eq]
    split_ifs
    · exact h _
    · exact zero_le

/-- The modes are the casts of the modes. -/
theorem isMode_map [IsProbabilityMeasure μ] (x : ℤ) :
    IsMode (μ.map (Nat.cast : ℕ → ℤ)) x ↔ 0 ≤ x ∧ IsMode μ x.toNat := by
  rcases lt_or_ge x 0 with hx | hx
  · constructor
    · intro h
      exfalso
      have h0 : ∀ k : ℕ, μ {k} = 0 := fun k => by
        have := h k
        rw [map_singleton, map_singleton_of_neg μ hx] at this
        exact le_antisymm this zero_le
      have hz : μ = 0 := Measure.ext_of_singleton fun k => by rw [h0 k]; simp
      have := measure_univ (μ := μ)
      rw [hz] at this
      simp at this
    · rintro ⟨h, -⟩; omega
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hx
    rw [isMode_map_natCast, Int.toNat_natCast]
    simp
