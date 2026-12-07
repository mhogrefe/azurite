/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Probability.GeometricSignedRange
public import Azurite.Probability.GeometricUnsigneds

@[expose] public section

/-!
# The one-signed truncated geometric generators on signed types

Three of Malachite's generators on a signed type of width `W`, as special cases of
`geometricSignedRange`; each is the unsigned distribution of width `W − 1` on `ℤ`, or its
reflection:

* `geometric_random_natural_signeds`: `geometricNaturalSigneds W m` on `[0, 2^(W−1))`, the
  push-forward of `geometricUnsigneds (W − 1) m` (`geometricNaturalSigneds_eq`);
* `geometric_random_positive_signeds`: `geometricPositiveSigneds W m` on `[1, 2^(W−1))`, the
  push-forward of `geometricPositiveUnsigneds (W − 1) m` (`geometricPositiveSigneds_eq`);
* `geometric_random_negative_signeds`: `geometricNegativeSigneds W m` on `[−2^(W−1), 0)`, the
  reflection of `geometricUnsignedRange 1 (2^(W−1) + 1) m` (`geometricNegativeSigneds_eq`).

Each comes with its modes, medians, mean, variance, skewness and excess kurtosis in terms of the
unsigned distribution (the mean and skewness change sign under the reflection).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Azurite.Probability

open GeometricSignedRange

/-- Malachite's `geometric_random_natural_signeds` on a signed type of width `W`. -/
noncomputable def geometricNaturalSigneds (W : ℕ) (m : ℝ≥0) : Measure ℤ :=
  geometricSignedRange 0 (2 ^ (W - 1)) m

/-- Malachite's `geometric_random_positive_signeds` on a signed type of width `W`. -/
noncomputable def geometricPositiveSigneds (W : ℕ) (m : ℝ≥0) : Measure ℤ :=
  geometricSignedRange 1 (2 ^ (W - 1)) m

/-- Malachite's `geometric_random_negative_signeds` on a signed type of width `W`. -/
noncomputable def geometricNegativeSigneds (W : ℕ) (m : ℝ≥0) : Measure ℤ :=
  geometricSignedRange (-2 ^ (W - 1)) 0 m

theorem toNat_pow (W : ℕ) : ((2 : ℤ) ^ (W - 1)).toNat = 2 ^ (W - 1) := by
  rw [show (2 : ℤ) ^ (W - 1) = ((2 ^ (W - 1) : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]

theorem geometricNaturalSigneds_eq (W : ℕ) (m : ℝ≥0) :
    geometricNaturalSigneds W m = (geometricUnsigneds (W - 1) m).map fun n : ℕ => (n : ℤ) := by
  rw [geometricNaturalSigneds, nonneg_eq le_rfl, toNat_pow]; rfl

theorem geometricPositiveSigneds_eq (W : ℕ) (m : ℝ≥0) :
    geometricPositiveSigneds W m
      = (geometricPositiveUnsigneds (W - 1) m).map fun n : ℕ => (n : ℤ) := by
  rw [geometricPositiveSigneds, nonneg_eq (by norm_num), toNat_pow]; rfl

theorem geometricNegativeSigneds_eq (W : ℕ) (m : ℝ≥0) :
    geometricNegativeSigneds W m
      = (geometricUnsignedRange 1 (2 ^ (W - 1) + 1) m).map fun n : ℕ => -(n : ℤ) := by
  have : (1 - -(2 : ℤ) ^ (W - 1)).toNat = 2 ^ (W - 1) + 1 := by
    rw [show 1 - -(2 : ℤ) ^ (W - 1) = ((2 ^ (W - 1) + 1 : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast]
  have hpos : (0 : ℤ) < 2 ^ (W - 1) := by positivity
  rw [geometricNegativeSigneds, nonpos_eq (by omega) (by norm_num), this]
  rfl

namespace GeometricNaturalSigneds

variable {W : ℕ} {m : ℝ≥0}

/-- The only mode is `0`. -/
theorem isMode_iff (x : ℤ) : IsMode (geometricNaturalSigneds W m) x ↔ x = 0 := by
  rw [geometricNaturalSigneds_eq, isMode_map_cast_iff _ 0
    (fun n => GeometricUnsigneds.isMode_iff n) (singleton_pos (Nat.two_pow_pos _))]
  simp

theorem isMedian_iff (t : ℝ) :
    IsMedian intVal (geometricNaturalSigneds W m) t
      ↔ IsMedian natVal (geometricUnsigneds (W - 1) m) t := by
  rw [geometricNaturalSigneds_eq, isMedian_map_cast]

theorem mean_eq :
    ∫ x, intVal x ∂(geometricNaturalSigneds W m)
      = ∫ n, natVal n ∂(geometricUnsigneds (W - 1) m) := by
  rw [geometricNaturalSigneds_eq, mean_map_cast]

theorem variance_eq :
    variance intVal (geometricNaturalSigneds W m)
      = variance natVal (geometricUnsigneds (W - 1) m) := by
  rw [geometricNaturalSigneds_eq, variance_map_cast]

theorem skewness_eq :
    skewness intVal (geometricNaturalSigneds W m)
      = skewness natVal (geometricUnsigneds (W - 1) m) := by
  rw [geometricNaturalSigneds_eq, skewness_map_cast]

theorem excessKurtosis_eq :
    excessKurtosis intVal (geometricNaturalSigneds W m)
      = excessKurtosis natVal (geometricUnsigneds (W - 1) m) := by
  rw [geometricNaturalSigneds_eq, excessKurtosis_map_cast]

end GeometricNaturalSigneds

namespace GeometricPositiveSigneds

variable {W : ℕ} {m : ℝ≥0}

/-- The only mode is `1` (`W ≥ 2`). -/
theorem isMode_iff (hW : 2 ≤ W) (x : ℤ) : IsMode (geometricPositiveSigneds W m) x ↔ x = 1 := by
  have h : 1 < 2 ^ (W - 1) := Nat.one_lt_two_pow (by omega)
  rw [geometricPositiveSigneds_eq, isMode_map_cast_iff _ 1
    (fun n => GeometricPositiveUnsigneds.isMode_iff (by omega) n) (singleton_pos h)]
  simp

theorem isMedian_iff (t : ℝ) :
    IsMedian intVal (geometricPositiveSigneds W m) t
      ↔ IsMedian natVal (geometricPositiveUnsigneds (W - 1) m) t := by
  rw [geometricPositiveSigneds_eq, isMedian_map_cast]

theorem mean_eq :
    ∫ x, intVal x ∂(geometricPositiveSigneds W m)
      = ∫ n, natVal n ∂(geometricPositiveUnsigneds (W - 1) m) := by
  rw [geometricPositiveSigneds_eq, mean_map_cast]

theorem variance_eq :
    variance intVal (geometricPositiveSigneds W m)
      = variance natVal (geometricPositiveUnsigneds (W - 1) m) := by
  rw [geometricPositiveSigneds_eq, variance_map_cast]

theorem skewness_eq :
    skewness intVal (geometricPositiveSigneds W m)
      = skewness natVal (geometricPositiveUnsigneds (W - 1) m) := by
  rw [geometricPositiveSigneds_eq, skewness_map_cast]

theorem excessKurtosis_eq :
    excessKurtosis intVal (geometricPositiveSigneds W m)
      = excessKurtosis natVal (geometricPositiveUnsigneds (W - 1) m) := by
  rw [geometricPositiveSigneds_eq, excessKurtosis_map_cast]

end GeometricPositiveSigneds

namespace GeometricNegativeSigneds

variable {W : ℕ} {m : ℝ≥0}

/-- The only mode is `−1`. -/
theorem isMode_iff (x : ℤ) : IsMode (geometricNegativeSigneds W m) x ↔ x = -1 := by
  have h : 1 < 2 ^ (W - 1) + 1 := by have := Nat.two_pow_pos (W - 1); omega
  rw [geometricNegativeSigneds_eq, isMode_map_neg_iff _ 1
    (GeometricUnsignedRange.isMode_iff h) (singleton_pos h)]
  simp

theorem isMedian_iff (t : ℝ) :
    IsMedian intVal (geometricNegativeSigneds W m) t
      ↔ IsMedian natVal (geometricUnsignedRange 1 (2 ^ (W - 1) + 1) m) (-t) := by
  rw [geometricNegativeSigneds_eq, isMedian_map_neg]

theorem mean_eq :
    ∫ x, intVal x ∂(geometricNegativeSigneds W m)
      = -∫ n, natVal n ∂(geometricUnsignedRange 1 (2 ^ (W - 1) + 1) m) := by
  rw [geometricNegativeSigneds_eq, mean_map_neg]

theorem variance_eq :
    variance intVal (geometricNegativeSigneds W m)
      = variance natVal (geometricUnsignedRange 1 (2 ^ (W - 1) + 1) m) := by
  rw [geometricNegativeSigneds_eq, variance_map_neg]

theorem skewness_eq :
    skewness intVal (geometricNegativeSigneds W m)
      = -skewness natVal (geometricUnsignedRange 1 (2 ^ (W - 1) + 1) m) := by
  rw [geometricNegativeSigneds_eq, skewness_map_neg]

theorem excessKurtosis_eq :
    excessKurtosis intVal (geometricNegativeSigneds W m)
      = excessKurtosis natVal (geometricUnsignedRange 1 (2 ^ (W - 1) + 1) m) := by
  rw [geometricNegativeSigneds_eq, excessKurtosis_map_neg]

end GeometricNegativeSigneds

end Azurite.Probability
