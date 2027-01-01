/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Exponential/ME/Spec.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Basic
public import Azurite.Theory.OddZeta.Arith.AlgHeight.Defs
public import Azurite.Theory.GammaValues.Exponential.ME.Columns
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.all false -- as in the upstream build

/-!
# Binomial exclusion inputs (papers 3,4)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ZetaValues.Exponential.ME

/-- Separation from algebraic numbers of fixed but arbitrary bounded degree,
at a cost linear in logarithmic height. -/
def Separated (z : ℂ) : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ κ : qbar, (minpoly ℚ κ).natDegree ≤ d →
    Real.exp (-C * (1 + Arith.height κ)) ≤ ‖z - κ‖

/-- The mixed binomial exclusion for exponentials and (powers of)
the Tate period, in the basic case of Tate degree one. Other nonzero
degrees follow using roots. -/
def TateSeparation : Prop :=
  ∀ α : qbar, Separated ((2 * Real.pi * Complex.I) * Complex.exp α)

def ExpSeparation : Prop :=
  ∀ α : qbar, α ≠ 0 → Separated (Complex.exp α)

def LindemannWeierstrass : Prop :=
  LinearIndependent qbar (fun x : qbar => Complex.exp x)

/-- Arithmetic auxiliary-function part of binomial exclusions, both
Tate and CM versions. -/
def Auxiliary : Prop :=
  ∀ θ : ℂ, θ ≠ 0 → Obstruction θ → ∀ α : qbar, Separated (Complex.exp α / θ)

lemma Separated.transcendental {z : ℂ} (hz : Separated z) : Transcendental qbar z := by
  intro h
  have hm := mem_algebraicClosure_iff.mpr h
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure qbar ℂ),
    IntermediateField.mem_bot] at hm
  obtain ⟨κ, hκ⟩ := hm
  change (κ : ℂ) = z at hκ
  obtain ⟨C, _, hb⟩ := hz (minpoly ℚ κ).natDegree
  have := hb κ le_rfl
  rw [hκ, sub_self, norm_zero] at this
  exact (Real.exp_pos _).not_ge this

end OAI.NumberTheory.ZetaValues.Exponential.ME
