/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Presentation/Parameters.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Presentation.Growth
public import Azurite.Theory.Schanuel.Schanuel.Presentation.Site
public import Azurite.Theory.Schanuel.Schanuel.ThermalPrice.Defs
public import Azurite.Theory.Schanuel.Schanuel.Presentation.Operations

set_option linter.all false -- as in the upstream build

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation
open Filter Topology

/-- A family of temperatures λ (here `t`), archimedean prices, and hub
directions, as the large parameter goes to infinity along an ultrafilter.
We distinguish `eps` (typically the inverse square root of the replication
parameter) from the temperature, which may be even smaller. -/
structure Env (ι : Type) extends Pace ι where
  t : ι → ℝ
  price : ∀ i, ThermalPrice.Thermal (t i)
  side : ι → Side
  t_le (i) : t i ≤ eps i

variable {ι : Type}

namespace Env

variable (W : Env ι)

lemma t_pos (i) : 0 < W.t i := (W.price i).tpos

lemma t_zero : Tendsto W.t W.U (𝓝 0) :=
  squeeze_zero (fun i => (W.t_pos i).le) W.t_le W.eps_zero
