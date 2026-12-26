/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/ScalarTest/Lifting.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.ScalarTest.Basic
public import Azurite.Theory.Schanuel.Schanuel.FullRegister.Liftable

set_option linter.all false -- as in the upstream build

/-!
# Digital Maxwell lift of the activations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

/-- Auxiliary endpoint for fullTest. -/
class ScalarTest.Lift : Prop where
  fullTest_liftable {ι : Type} {M : DigitScale ι} [StateSpace.Facts] [Microstates.Ready]
    (W : ScalarTest M) (s : Bool) : FullRegister.Liftable (W.fullTest s)

namespace ScalarTest

export ScalarTest.Lift (fullTest_liftable)

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel
