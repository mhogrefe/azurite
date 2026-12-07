/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Probability.Moments.Basic

@[expose] public section

/-!
# Summary statistics of real random variables

Mathlib has the mean (`∫ x, X x ∂μ`), `ProbabilityTheory.variance` and
`ProbabilityTheory.centralMoment`; this file adds the remaining standard summaries:

* `IsMode μ x`: `x` is a mode of a discrete distribution `μ`, i.e. no point has more mass;
* `IsMedian X μ m`: `m` is a median of `X`, i.e. `P(X ≤ m) ≥ 1/2` and `P(X ≥ m) ≥ 1/2`;
* `stdDev X μ = √Var[X]`;
* `skewness X μ = E[(X − E X)³] / σ³`;
* `excessKurtosis X μ = E[(X − E X)⁴] / σ⁴ − 3` (zero for a normal distribution).

`natVal` and `intVal` are the values of a natural number and of an integer as real random
variables.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Azurite.Probability

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- `x` is a mode of the distribution `μ`: no point has more mass than `x` (the notion for discrete
distributions, where the mass function is `fun y => μ {y}`). -/
def IsMode {α : Type*} [MeasurableSpace α] (μ : Measure α) (x : α) : Prop :=
  ∀ y, μ {y} ≤ μ {x}

/-- `m` is a median of `X` under `μ`: at least half the mass lies at or below `m` and at least
half at or above it. -/
def IsMedian (X : Ω → ℝ) (μ : Measure Ω) (m : ℝ) : Prop :=
  (2⁻¹ : ℝ≥0∞) ≤ μ {ω | X ω ≤ m} ∧ (2⁻¹ : ℝ≥0∞) ≤ μ {ω | m ≤ X ω}

/-- The value of a natural number, as a real random variable. -/
def natVal (n : ℕ) : ℝ := n

/-- The value of an integer, as a real random variable. -/
def intVal (k : ℤ) : ℝ := k

/-- The standard deviation `√Var[X]`. -/
noncomputable def stdDev (X : Ω → ℝ) (μ : Measure Ω) : ℝ := Real.sqrt (variance X μ)

/-- The skewness `E[(X − E X)³] / σ³`. -/
noncomputable def skewness (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  centralMoment X 3 μ / stdDev X μ ^ 3

/-- The excess kurtosis `E[(X − E X)⁴] / σ⁴ − 3`. -/
noncomputable def excessKurtosis (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  centralMoment X 4 μ / stdDev X μ ^ 4 - 3

end Azurite.Probability
