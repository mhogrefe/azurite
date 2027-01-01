/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Register/Products.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Growth.FiniteProduct
public import Azurite.Theory.Schanuel.Schanuel.Growth.ChangeOfLabels
public import Azurite.Theory.Schanuel.Schanuel.Register.Basic

set_option linter.all false -- as in the upstream build

/-!
Registers of slots as products of coordinate registers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Register
open Growth

variable {ι J : Type} [StateSpace.Facts] {B : ScaledFamily ι} {n : ι → ℕ} [Finite J]

/-- Coordinate registers to a slot register. -/
def lineup (x : J → Register B n Unit) : Register B n J :=
  LimitState.relabel (fun _ => (ComplexDigits.singles ..).symm.toEquiv) (LimitState.packPi x)

/-- Arbitrary blocks of coordinate registers. -/
def deck {α : J → Type} [∀ j, Finite (α j)]
    (x : ∀ j, Register B n (α j)) : Register B n (Sigma α) :=
  LimitState.relabel (fun _ => (ComplexDigits.sigma ..).symm.toEquiv) (LimitState.packPi x)

end OAI.NumberTheory.Transcendence.Schanuel.Register
