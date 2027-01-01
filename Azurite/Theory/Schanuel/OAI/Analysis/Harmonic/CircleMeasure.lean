/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/Analysis/Harmonic/CircleMeasure.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.CircleAverage

set_option linter.all false -- as in the upstream build

/-!
# Haar probability measure on Circle and circle averages
-/

@[expose] public section
noncomputable section
namespace OAI.Analysis.Harmonic

open Set Metric Real Filter MeasureTheory
open scoped Topology ComplexConjugate

scoped instance : MeasurableSpace Circle := inferInstanceAs (MeasurableSpace (sphere (0 : ℂ) 1))
scoped instance : BorelSpace Circle := inferInstanceAs (BorelSpace (sphere (0 : ℂ) 1))

local instance circleFactPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

local notation "asc" => AddCircle.homeomorphCircle Real.two_pi_pos.ne'

/-- Haar probability measure on Circle. -/
def circleMeasure : Measure Circle := AddCircle.haarAddCircle.map asc

instance : IsProbabilityMeasure circleMeasure :=
  (Measure.isProbabilityMeasure_map_iff (asc).continuous.measurable.aemeasurable).mpr inferInstance

instance : circleMeasure.IsHaarMeasure := by
  have hm : MeasurePreserving asc AddCircle.haarAddCircle circleMeasure :=
    ⟨(asc).continuous.measurable, rfl⟩
  have : circleMeasure.IsMulLeftInvariant := by
    constructor
    intro z
    obtain ⟨x, rfl⟩ := (asc).surjective z
    rw [← hm.map_eq, Measure.map_map (by fun_prop) hm.measurable]
    have he : (fun y ↦ asc x * y) ∘ asc = asc ∘ (x + ·) :=
      funext (fun y ↦ by simp [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add])
    rw [he, (hm.comp (measurePreserving_add_left _ x)).map_eq, hm.map_eq]
  exact ⟨⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_circleMeasure (f : Circle → E) :
    ∫ z, f z ∂circleMeasure =
    (2 * π)⁻¹ • ∫ t in 0..(2 * π), f (Circle.exp t) := by
  rw [circleMeasure, (asc).measurableEmbedding.integral_map, AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage _ 0]
  simp_rw [zero_add, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk,
    div_self Real.two_pi_pos.ne', one_mul]

theorem avg_eq_integral (f : ℂ → E) (c : ℂ) (r : ℝ) :
    circleAverage f c r = ∫ z : Circle, f (c + ↑r * (z : ℂ)) ∂circleMeasure := by
  rw [integral_circleMeasure]
  rfl

theorem avg_eq_integral_one (f : ℂ → E) :
    circleAverage f 0 1 = ∫ z : Circle, f ↑z ∂circleMeasure := by
  simp [avg_eq_integral]

end OAI.Analysis.Harmonic
