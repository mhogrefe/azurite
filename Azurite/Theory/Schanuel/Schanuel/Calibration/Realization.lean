/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Calibration/Realization.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.DiskDiagram.Calibration
public import Azurite.Theory.Schanuel.Schanuel.Calibration.Pattern
public import Azurite.Theory.Schanuel.Schanuel.Broadcast.Transmission
public import Azurite.Theory.Schanuel.Schanuel.Pairing.Closure

set_option linter.all false -- as in the upstream build

/-!
# Calibration venue

The context for specializing arithmetic diagrams: given a foam,
engines and a family of transmissions, we aim at a séance on this
venue (seeing positive-primitive correspondences between packets).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Calibration

open DiskDiagram Pairing

variable {p : Plan}

abbrev SelectedScales.venue (f : SelectedScales p) (A : f.I → p.P → StateSpace) : DiagramScale f.I p.P where
  toScale := f.scale
  k := f.n
  arena s i := A i s

abbrev SelectedScales.lens (f : SelectedScales p) (w : Waist p) : Lens f.I where
  Phase := Phase
  sample i := Phase.shrink (w.S (f.n i))
  mem i q := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact Phase.norm_shrink_le_one (w.S_pos _).le q
  tiny i C := Real.exp (-C * p.K (f.n i))
  anti i := fun _ _ h => Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg h) (p.K_pos _).le)

abbrev Relay (f : SelectedScales p) (E : StateFamily f)
    (B : f.I → p.P → Broadcast) (A : f.I → p.P → StateSpace) :=
  ∀ i s, Transmission (E i s) (p.pattern (f.n i)) (B i s) (A i s)

end OAI.NumberTheory.Transcendence.Schanuel.Calibration
