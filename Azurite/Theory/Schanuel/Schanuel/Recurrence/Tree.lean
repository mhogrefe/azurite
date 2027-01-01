/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Recurrence/Tree.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Topology.UnitInterval

set_option linter.all false -- as in the upstream build

/-!
# Orbit trees
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Recurrence

open scoped unitInterval

inductive Tree (A : Type*)
| leaf
| node (a : A) (child : Tree A)
| chord (left right : Tree A) (t : I)

def Tree.run {A X : Type*} (node' : A → X → X) (chord' : X → X → I → X) (x : X) :
    Tree A → X
  | .leaf => x
  | .node a child => node' a (child.run node' chord' x)
  | .chord left right t => chord' (left.run node' chord' x) (right.run node' chord' x) t

end OAI.NumberTheory.Transcendence.Schanuel.Recurrence
