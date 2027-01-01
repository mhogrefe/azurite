/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Interpolation/Horizontal.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module
public import Azurite.Theory.Schanuel.Schanuel.Interpolation.Disk
public import Azurite.Theory.Schanuel.Schanuel.FullRegister.Liftable
public import Azurite.Theory.Schanuel.Schanuel.Growth.Recurrence

set_option linter.all false -- as in the upstream build

/-!
# Horizontal disk interpolation

For a descending chain satisfying normality and symmetry hypotheses, interpolation on Veronese
disks implies interpolation on horizontal disks with uniformly shrinking frame variations.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open FullRegister Register Growth
open scoped Alphabet

/-- Veronese-to-horizontal upgrade. -/
def HorizontalExtension : Prop :=
  ∀ [StateSpace.Facts] [Microstates.Ready] {ι : Type} {M : DigitScale ι} {d : ℕ}
    (x : Fin d → FullRegister M Unit), d ≠ 0 →
    Antitone x →
    (∀ i, Tight (x i)) →
    (∀ i, Maxwell M (x i)) →
    (∀ i, Liftable (x i)) →
    (∀ i j, LimitState.Normal (x i) (x j)) →
    VeroneseDisk x → Flow x

end OAI.NumberTheory.Transcendence.Schanuel.Interpolation
