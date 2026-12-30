/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Shared/ProdRightComm.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Logic.Equiv.Prod

set_option linter.all false -- as in the upstream build

/-! # Swapping the last two coordinates of a triple -/

@[expose] public section

namespace OAI.NumberTheory.ZetaValues

variable (A B C : Type*)

/-- Flip the last two coordinates. -/
def prodRightComm : (A × B) × C ≃ (A × C) × B :=
  (Equiv.prodAssoc ..).trans
    ((Equiv.prodCongr (.refl _) (Equiv.prodComm ..)).trans (Equiv.prodAssoc ..).symm)

lemma prodRightComm_symm : (prodRightComm A B C).symm = prodRightComm A C B := rfl

lemma prodRightComm_apply (x : (A × B) × C) :
    prodRightComm A B C x = ((x.1.1, x.2), x.1.2) := rfl

end OAI.NumberTheory.ZetaValues
