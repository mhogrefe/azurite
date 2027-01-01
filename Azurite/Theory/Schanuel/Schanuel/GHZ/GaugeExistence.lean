/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/GHZ/GaugeExistence.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.GHZ.Probes
public import Azurite.Theory.Schanuel.PeriodRelations.Score.Sectors

set_option linter.all false -- as in the upstream build

/-!
GaugeExistence hypothesis for template selection.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ

open Presentation Places Tensor Tensor.Flat

/-- For tight conic profiles admitting a source, there is a gauge
(cold models and arithmetic probe agreement), and all the batches of
warm samples give qualified models. -/
def GaugeExistence : Prop :=
  ∀ [Sound] [Frames] [HasCellAction] {v : Profile}, v.Tight → PeriodRelations.Score.Conic v →
    (∃ μ, Source v μ) → Nonempty (Gauge v) ∧
      (∀ {ι : Type} (s : Season ι) (a : Batch s v), (s.warm a).OK)

end OAI.NumberTheory.Transcendence.Schanuel.GHZ
