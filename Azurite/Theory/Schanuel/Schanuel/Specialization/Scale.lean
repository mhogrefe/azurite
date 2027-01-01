/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Specialization/Scale.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.WeightCut.Shift
public import Azurite.Theory.Schanuel.Schanuel.PathTransport.Twists

set_option linter.all false -- as in the upstream build

/-!
# Scales and widths for specialization

The selected indices give a growth scale and a specialization scale. At fixed measurement
radius, the width of the interval of weights satisfies the logarithmic bound required for path
transport.
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization

open Calibration MovingFlags Filter

variable {p : Plan}

abbrev ramp (f : SelectedScales p) : LogScale f.V where
  height i := p.K (f.n i)
  grows := f.K_grows

abbrev special (f : SelectedScales p) (w : Waist p) : LogScale f.V where
  height i := w.S (f.n i)
  grows := w.S_grows.comp f.tendsto

abbrev band (p : Plan) (R n : ℕ) := WeightCut.band R (p.K n)

lemma fitsBand (p : Plan) (R : ℕ) : PathTransport.BandFits p (band p R) := by
  obtain ⟨c, hc⟩ := exists_gt (2 * (R : ℝ))
  refine ⟨c / Real.log 2, ?_⟩
  filter_upwards [((WeightCut.band_tendsto R).comp p.K_grows).eventually
    (ge_mem_nhds hc)] with n hn
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (Real.log_pos one_lt_two)).mpr
    ((div_le_iff₀ (p.log_K_pos n)).mp hn)

end OAI.NumberTheory.Transcendence.Schanuel.Specialization
