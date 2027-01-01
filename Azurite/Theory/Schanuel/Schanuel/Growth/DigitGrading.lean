/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Growth/DigitGrading.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Register.Grading
public import Azurite.Theory.Schanuel.Schanuel.Growth.DiscInterpolation

set_option linter.all false -- as in the upstream build

/-!
# Low and high digit gradings on discs
-/

public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open scoped Alphabet
open Growth Register

variable {ι : Type*} [StateSpace.Facts] {B : ScaledFamily ι}
variable {n m : ι → ℕ} {α : Type} [Finite α]

variable {K : Type*} [TopologicalSpace K] {x : (ι → K) → LimitState B (fun i => ComplexDigits (n i) α)}
variable {y : (ι → ClosedUnitDisc) → LimitState B (fun i => ComplexDigits (n i) α)}

theorem Growth.SuperDisc.lowBits (hy : SuperDisc y) (h : m ≤ n) :
    SuperDisc (fun z => Register.lowBits m (y z)) := by
  simp_rw [lowBits_grade h]
  exact hy.gradeQuotient (tile_bitsChart _)

theorem Growth.Disc.lowBits (hy : Disc y) (h : m ≤ n)
    {a : RealGerm B.U} (hl : ∀ z, (Register.lowBits m (y z)).length = a) :
    Disc (fun z => Register.lowBits m (y z)) :=
  (hy.superDisc.lowBits h).disc hl

theorem Register.discContraction_lowBits (h : m ≤ n) :
    DiscContraction (fun a : LimitState B (fun i => ComplexDigits (n i) α) => lowBits m a) := by
  simp_rw [lowBits_grade h]
  exact (tile_bitsChart _).discContraction_gradeQuotient

theorem Growth.HasContinuousRep.highBits (hx : HasContinuousRep x) (h : m ≤ n) :
    HasContinuousRep (fun z => Register.highBits m (x z)) := by
  simp_rw [highBits_grade h]
  exact hx.gradeKernel (tile_bitsChart _)

theorem Register.discContraction_highBits (h : m ≤ n) :
    DiscContraction (fun a : LimitState B (fun i => ComplexDigits (n i) α) => highBits m a) := by
  simp_rw [highBits_grade h]
  exact (tile_bitsChart _).discContraction_gradeKernel
