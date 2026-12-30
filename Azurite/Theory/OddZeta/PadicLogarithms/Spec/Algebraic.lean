/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Spec/Algebraic.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module
public import Azurite.Theory.OddZeta.PadicLogarithms.Spec.Main
public import Mathlib.NumberTheory.Height.NumberField

set_option linter.all false -- as in the upstream build

/-! Specification: complement to the measure theorem. -/

@[expose] public section

namespace OAI.NumberTheory.ZetaValues.PadicLogarithms
open PadicComplex MvPolynomial

/-- `setup:algebraic`, uniformity in bounded-degree coefficients.

The hypothesis uses mathlib's multiplicative height in `K`. As usual, the
absolute multiplicative Weil height is the dth root of this height, where
d is the degree of K. -/
def AlgebraicMeasureBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Finite ι] (a : ι → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) → LinearIndependent ℚ (log ∘ a) →
    ∀ k : ℕ, 2 ≤ k → ∀ D : ℕ,
      ∃ C > (0 : ℝ), ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H →
        ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ_[p]),
          Module.finrank ℚ K ≤ D → ∀ A : MvPolynomial ι K, A ≠ 0 → A.totalDegree ≤ k →
          (∀ m, Height.mulHeight₁ (A.coeff m) ≤ H ^ Module.finrank ℚ K) →
            let v := eval₂ σ (log ∘ a) A
            v ≠ 0 ∧ -Real.logb 2 ‖v‖ ≤ (2 : ℝ) ^ (Real.logb 2 H ^ C)

end OAI.NumberTheory.ZetaValues.PadicLogarithms
