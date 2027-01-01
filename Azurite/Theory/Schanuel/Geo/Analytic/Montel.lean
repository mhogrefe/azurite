/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Geo/Analytic/Montel.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Geo.Analytic.SCV
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Complex.LocallyUniformLimit

set_option linter.all false -- as in the upstream build


/-!
# Local Montel arguments

* Locally uniform limits preserve analyticity.
* Pointwise ultralimits with joint local boundedness preserve analyticity;
  the limits are intrinsic and convergence joint (via Schwarz).

In finite-dimensional complex vector spaces. The local formulation is useful also
on manifolds with transition functions.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Filter Metric Set
open scoped Topology

variable {X E ι : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℂ X]
variable [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {x : X} {s : Set X} {g : ι → X → E} {f : X → E}

/-- Weierstrass limit theorem. -/
theorem analyticOnNhd_of_limit [FiniteDimensional ℂ X] [CompleteSpace E]
    {l : Filter ι} [l.NeBot] (hf : TendstoLocallyUniformlyOn g f l s)
    (hg : ∀ᶠ i in l, DifferentiableOn ℂ (g i) s) (hs : IsOpen s) :
    AnalyticOnNhd ℂ f s := by
  have hc := hf.continuousOn (hg.mono fun _ h ↦ h.continuousOn).frequently
  intro x hx
  refine analyticAt_of_lines ?_
  filter_upwards [hs.mem_nhds hx] with y hy
  refine ⟨hc.continuousAt (hs.mem_nhds hy), fun v ↦ ?_⟩
  let φ (z : ℂ) := y + z • v
  have hd : Differentiable ℂ φ := by unfold φ; fun_prop
  have ho := hs.preimage hd.continuous
  have ht : MapsTo φ (φ ⁻¹' s) s := fun _ h ↦ h
  have hlim := (hf.comp φ ht hd.continuous.continuousOn).differentiableOn
    (hg.mono fun _ h ↦ h.comp hd.differentiableOn ht) ho
  exact hlim.differentiableAt (ho.mem_nhds (show φ 0 ∈ s by simpa [φ] using hy))

end OAI.NumberTheory.Transcendence.Analytic
