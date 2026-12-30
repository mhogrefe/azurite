/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/PadicLogarithms/Spec/Main.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module
public import Azurite.Theory.OddZeta.PadicLogarithms.Log.Def
public import Azurite.Theory.OddZeta.PadicLogarithms.Log.Disc
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

set_option linter.all false -- as in the upstream build

/-! Specifications: main theorem of paper 5, measure, four exponentials. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.ZetaValues.PadicLogarithms
open PadicComplex MvPolynomial

/-- The algebraic numbers, realized inside Cp. -/
abbrev cpAlg (p : ℕ) [Fact p.Prime] := algebraicClosure ℚ ℂ_[p]

/-- Theorem `thm:main`, independence. -/
def Independence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) (a : ι → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) → LinearIndependent ℚ (log ∘ a) →
    AlgebraicIndependent (cpAlg p) (log ∘ a)

/-- Theorem `thm:main`, ideal of relations (including empty list). -/
def Relations : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] (a : ι → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) →
    RingHom.ker (aeval (R := cpAlg p) (log ∘ a)).toRingHom =
      Ideal.span {A | ∃ n : ι → ℤ, A = ∑ i : ι, (n i : MvPolynomial ι (cpAlg p)) * X i ∧
        ∃ m : ℕ, 0 < m ∧ ∃ z : ℤ, (∏ i, a i ^ n i)^m = (p : ℂ_[p]) ^ z}

/-- Theorem `thm:measure`, explicit bound. Pairing with nonvanishing so
the logarithm in the bound has the intended meaning. -/
def MeasureBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Finite ι] (a : ι → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) → LinearIndependent ℚ (log ∘ a) →
    ∀ k : ℕ, 2 ≤ k → ∃ C > (0 : ℝ), ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H →
      ∀ A : MvPolynomial ι ℤ, A ≠ 0 → A.totalDegree ≤ k → (∀ m, ‖A.coeff m‖ ≤ H) →
        aeval (log ∘ a) A ≠ 0 ∧
        -Real.logb 2 ‖aeval (log ∘ a) A‖ ≤ (2 : ℝ) ^ (Real.logb 2 H ^ C)

/-- `cor:four`, p-adic four exponentials. -/
def FourExponentials : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (x y : Fin 2 → ℂ_[p]),
    LinearIndependent ℚ x → LinearIndependent ℚ y →
    (∀ i j, ‖x i * y j‖ < expRadius p) →
    ∃ i j, Transcendental ℚ (NormedSpace.exp (x i * y j))

end OAI.NumberTheory.ZetaValues.PadicLogarithms
