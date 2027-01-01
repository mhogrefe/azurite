/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Shared/PadicMod.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Instances.ZMod

set_option linter.all false -- as in the upstream build

/-! # Continuity and norm comparison for finite quotients of ℤ_[p] -/

public section

namespace PadicInt

open Filter Topology

variable {p : ℕ} [Fact p.Prime]

lemma toZModPow_eq_iff_norm (e : ℕ) (x y : ℤ_[p]) :
    toZModPow e x = toZModPow e y ↔ ‖x - y‖ ≤ (p : ℝ)⁻¹ ^ e := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, ker_toZModPow]
  simpa using (norm_le_pow_iff_mem_span_pow (x-y) e).symm

lemma continuous_toZModPow (e : ℕ) : Continuous (toZModPow (p := p) e) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  change Tendsto _ _ _
  apply tendsto_nhds_of_eventually_eq
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  filter_upwards [Metric.closedBall_mem_nhds x (pow_pos (inv_pos.mpr hp) e)] with y hy
  rwa [toZModPow_eq_iff_norm, ← dist_eq_norm]

end PadicInt
