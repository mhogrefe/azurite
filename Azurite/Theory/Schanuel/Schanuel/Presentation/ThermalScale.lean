/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Presentation/ThermalScale.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Presentation.Parameters
public import Azurite.Theory.Schanuel.Schanuel.Presentation.MatrixIso

set_option linter.all false -- as in the upstream build

/-!
# Temperature and growth scales
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

variable {ι : Type}

/-- Temperature and growth scales of a presentation. -/
abbrev Env.thermalScale (W : Env ι) : ThermalScale ι where
  U := W.U
  temp := W.t
  eps := W.eps
  eps_pos := W.eps_pos
  eps_lim := W.eps_zero
  temp_le := W.t_le
  temp_pos := W.t_pos

instance : CoeOut (Env ι) (ThermalScale ι) := ⟨Env.thermalScale⟩
