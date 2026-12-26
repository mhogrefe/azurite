/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/GridData/Basic.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.ThermalSystem.Calibration
public import Azurite.Theory.Schanuel.Schanuel.Broadcast.Transmission
public import Azurite.Theory.Schanuel.Schanuel.MovingFlags.Filtration

set_option linter.all false -- as in the upstream build

/-!
# Grid interpolation

Given a transmission at each scale and the specified growth condition on `N`,
the grid theorem produces an active filtration for every `0 < β < 1`.
The lower bound `(1 - β) / 3` is independent of the scales.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Filter Topology

structure GridData (A : StateSpace) (k : ℝ) where
  index : Type
  thermalScale : Presentation.ThermalScale index
  temp : thermalScale.temp = thermalScale.eps
  E : ThermalSystem thermalScale
  kit : E.Kit
  P : Pattern thermalScale
  k_eq : P.k = k
  B : Broadcast
  T : Transmission E P B A

/-- An active filtration exists for each admissible parameter. -/
def GridData.FiltrationExists : Prop :=
  ∀ [StateSpace.Facts] {ι : Type} (M : DigitScale ι),
    Tendsto (fun i => (M.N i : ℝ) / (M.k i * √(M.r i))) M.U (𝓝 0) →
    (∀ i, Nonempty (GridData (M.arena i) (M.k i))) →
    ∀ β : ℝ, 0 < β → β < 1 →
    Nonempty (MovingFlags.ActiveFiltration M β ((1 - β) / 3))

end OAI.NumberTheory.Transcendence.Schanuel
