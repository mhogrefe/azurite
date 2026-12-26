/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/EllipticTest/Uniformity.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Register.Basic
public import Azurite.Theory.Schanuel.Schanuel.EllipticReturn.Calibration

set_option linter.all false -- as in the upstream build

/-!
# Uniform elliptic calibration

The same calibration parameters must work at almost every scale along the ultrafilter.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Schanuel

open EllipticReturn Filter

def Lit {ι : Type} (M : DigitScale ι) [∀ i, (M.arena i).Buffered] : Prop :=
  ∃ R, ∀ᶠ i in M.U, HasCalibration R (M.arena i) (M.k i)

end OAI.NumberTheory.Transcendence.Schanuel
