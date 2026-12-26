/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/FullRegister/Liftable.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.FullRegister.Pairing
public import Azurite.Theory.Schanuel.Schanuel.Microstates.Maxwell

set_option linter.all false -- as in the upstream build

/-!
# Plates liftable to Maxwell pad states

The macro calculus only needs *existence* of representing exact Maxwell
pad states, not a canonical lift or length comparisons on the pad.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Schanuel.FullRegister

/-- A macro plate has an exact Maxwell lift to the micro pads (i.e. is paired
with a family of exact Maxwell states). Pairing asks just for scaled metric
proximity of representatives, as opposed to exact reconstruction. -/
def Liftable [StateSpace.Facts] [Microstates.Ready] {ι α : Type} {M : DigitScale ι} [Finite α]
    (x : FullRegister M α) : Prop :=
  ∃ z : M.Micro α, Pairs x z ∧ ∀ i, Microstates.Maxwell (z i)

end OAI.NumberTheory.Transcendence.Schanuel.FullRegister
