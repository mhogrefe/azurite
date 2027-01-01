/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Microstates/Lifting.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.FullRegister.Liftable
public import Azurite.Theory.Schanuel.Schanuel.Microstates.ShearTest

set_option linter.all false -- as in the upstream build

/-!
# Pad interface port for macro use

Assume `[StateSpace.Facts] [Microstates.Port]` (and typically `[DigitScale.Facts]`
for other macro properties). Here we also add basic sources for
liftability: the marker, and a test criterion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth

namespace Microstates
/-- Sources of liftability. -/
class Seed : Prop where
  tested [StateSpace.Facts] [Ready] {ι : Type} {M : DigitScale ι} {x : FullRegister M Unit}
      (hb : LimitState.Band 0 1 x) (a : StateFamily M.toScaledFamily fun i => Line (M.N i))
      (ha : StateFamily.Caps 0 1 a) (hs : StateFamily.sq x.rep (M.addHot a) = 0)
      (hu : M.Tested a) : FullRegister.Liftable x

end Microstates

namespace FullRegister

variable [StateSpace.Facts] [Microstates.Ready] [Microstates.Seed] {ι : Type}

/-- For scalar plates: a finite shear test at half width suffices.
See `DigitScale.Tested`; no length control on the extension is required. -/
theorem liftable_of_low {M : DigitScale ι} {x : FullRegister M Unit} (hb : LimitState.Band 0 1 x)
    (a : StateFamily M.toScaledFamily fun i => Line (M.N i)) (ha : StateFamily.Caps 0 1 a)
    (hs : StateFamily.sq x.rep (M.addHot a) = 0)
    (hu : M.Tested a) : Liftable x :=
  Microstates.Seed.tested hb a ha hs hu

end FullRegister

end OAI.NumberTheory.Transcendence.Schanuel
