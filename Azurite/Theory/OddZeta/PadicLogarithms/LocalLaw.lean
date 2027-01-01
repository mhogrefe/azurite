/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/PadicLogarithms/LocalLaw.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module
public import Azurite.Theory.OddZeta.PadicLogarithms.Log.Def
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.all false -- as in the upstream build

/-! Interface between the engine and consequences. -/

@[expose] public section

namespace OAI.NumberTheory.ZetaValues.PadicLogarithms

/-- Quantitative measure for logarithms of algebraic numbers close to one.
(The multiplicative independence hypothesis also holds if the logarithms
are rationally independent.) -/
def LocalLaw : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (s : ℕ) (_ : 0 < s) (a : Fin s → ℂ_[p]),
    (∀ i, IsAlgebraic ℚ (a i)) →
    (∀ i, ‖a i - 1‖ < ((p : ℝ) ^ 4)⁻¹) →
    (∀ n : Fin s → ℤ, ∏ i, a i ^ n i = 1 → n = 0) →
    ∀ d : ℕ, 2 ≤ d →
    ∃ C > (0 : ℝ), ∀ H : ℝ, 2 ≤ H → ∀ A : MvPolynomial (Fin s) ℤ, A ≠ 0 →
      A.totalDegree ≤ d → (∀ m, ‖A.coeff m‖ ≤ H) →
      H ^ (-C) ≤ ‖MvPolynomial.aeval (PadicComplex.log ∘ a) A‖

end OAI.NumberTheory.ZetaValues.PadicLogarithms
