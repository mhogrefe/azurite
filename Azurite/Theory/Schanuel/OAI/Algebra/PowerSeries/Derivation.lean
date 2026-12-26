/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/Algebra/PowerSeries/Derivation.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.RingTheory.PowerSeries.Derivative

set_option linter.all false -- as in the upstream build

/-!
# Coefficientwise derivation

A derivation of the coefficient ring extends to a derivation of the power series ring
that kills the variable and commutes with formal differentiation.
-/

@[expose] public noncomputable section

namespace OAI.Algebra.PowerSeries

open _root_.PowerSeries

variable {R K : Type*} [CommSemiring R] [CommSemiring K] [Algebra R K]
variable (D : Derivation R K K)

/-- Apply a derivation to each coefficient of a formal power series. -/
def coeffDeriv : Derivation R K⟦X⟧ K⟦X⟧ where
  toFun f := mk fun n => D (coeff n f)
  map_add' f g := by ext; simp
  map_smul' r f := by ext; simp
  map_one_eq_zero' := by ext; simp [coeff_one, apply_ite D]
  leibniz' f g := by
    change mk (fun n => D (coeff n (f * g))) =
      f * mk (fun n => D (coeff n g)) + g * mk (fun n => D (coeff n f))
    rw [mul_comm g]
    ext n
    simp only [map_add, coeff_mul, coeff_mk, map_sum, D.leibniz, smul_eq_mul,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros
    rw [mul_comm _ (D (coeff _ f))]

lemma coeff_coeffDeriv (f : K⟦X⟧) (n : ℕ) : coeff n (coeffDeriv D f) = D (coeff n f) :=
  coeff_mk n (fun i => D (coeff i f))

lemma constantCoeff_coeffDeriv (f : K⟦X⟧) :
    constantCoeff (coeffDeriv D f) = D (constantCoeff f) := by
  simpa using coeff_coeffDeriv D f 0

lemma coeffDeriv_C (x : K) : coeffDeriv D (C x) = C (D x) := by
  ext
  simp [coeff_coeffDeriv, coeff_C, apply_ite D]

lemma coeffDeriv_X : coeffDeriv D X = 0 := by
  ext
  simp [coeff_coeffDeriv, coeff_X, apply_ite D]

/-- Coefficientwise derivation commutes with differentiation in the variable. -/
lemma derivative_coeffDeriv (f : K⟦X⟧) :
    derivative (coeffDeriv D f) = coeffDeriv D (derivative f) := by
  ext
  simp [coeff_coeffDeriv, coeff_derivative, D.leibniz, mul_comm]

end OAI.Algebra.PowerSeries
