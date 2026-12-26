/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/DiskDiagram/Bandwidth.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.DiskDiagram.Calibration
public import Azurite.Theory.Schanuel.Schanuel.Register.Digits

set_option linter.all false -- as in the upstream build

/-!
Digit band as calibrated reference wire.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram

open Filter Growth
open scoped Alphabet

variable {ι J : Type}

/-- Digit counts define narrow wires on this venue. -/
def Bandwidth (R : DiagramScale ι J) (b : ℕ → ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in R.U, R.weight i * b (R.k i) ≤ C

namespace Bandwidth

variable {R : DiagramScale ι J} {a b : ℕ → ℕ}

theorem mono (h : Bandwidth R b) (h' : ∀ᶠ i in R.U, a (R.k i) ≤ b (R.k i)) : Bandwidth R a :=
  h.imp fun _ h => (h.and h').mono fun _ hi =>
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi.2) (R.nonneg _)).trans hi.1

abbrev wire (h : Bandwidth R b) (α : Type) [Finite α] : Wire R where
  carrier k := ComplexDigits (b k) α
  narrow := by
    obtain ⟨C,hC⟩ := h
    refine ⟨Nat.card α * (2 * C * Real.log 2), hC.mono fun i hi => ?_⟩
    rw [ComplexDigits.width_eq, mul_left_comm, ← mul_assoc _ _ (Real.log _), mul_left_comm _ 2]
    gcongr

end Bandwidth
end OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram
