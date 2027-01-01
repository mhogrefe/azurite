/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Presentation/CellInstances.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Presentation.CellGeometry

set_option linter.all false -- as in the upstream build

/-!
# Fallback instance match for spaces

Instance search for a register with reducible constructor (e.g. product)
can fail due to reduction of a structure projection pointwise.
Here we explicitly suppress discrimination on such a parameter.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace Presentation

open ShiftedLattice

variable {ι : Type} [Sound]

instance (priority := low) originFlex (W : Env ι) (X : Reg ι) :
    IsOrigin (X := no_index (Floor W X)) (origin W X) :=
  inferInstanceAs (IsOrigin (origin W X))

instance (priority := low) spaceFlex (W : Env ι) (X : Reg ι) :
    CAT.Space (Component (X := no_index (Floor W X)) (origin W X)) :=
  inferInstanceAs (CAT.Space (Space W X))
