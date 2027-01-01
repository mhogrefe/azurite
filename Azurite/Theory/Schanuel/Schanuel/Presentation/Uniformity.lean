/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Presentation/Uniformity.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Presentation.Small
public import Azurite.Theory.Schanuel.Schanuel.Presentation.Volume
public import Azurite.Theory.Schanuel.Schanuel.Spectrum.SingularValues

set_option linter.all false -- as in the upstream build

/-!
# A hub estimate for small generators
-/

@[expose] public noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace TensorBound

/-- Uniform estimate for the approach to the volume.

The finite-hub expression is at most the volume plus a small error,
uniformly for generators with the same port layout, bounded log singular values,
and a smallness certificate. The error is on the scale of the smallness
error, port layout radius, and temperature, times the size allowance.

Cf. MH §B4: the complementary bound, here applied in particular
asymmetrically between two different hub distances. -/
def Uniform : Prop :=
  ∀ (m : PortLayout) (X : Type) [Fintype X] [DecidableEq X] (t K : ℝ), 0 < t →
    ∀ᶠ h : ℝ in atTop,
      ∀ (b : VolumeData), b.t = t →
        ∀ (g : Gen X), g.portLayout = m →
          ∀ s : Spectrum.LogSVD g.mat, (∀ i, |s.pitch i| ≤ K) →
            ∀ a d : ℝ, g.Small a d →
              (Fintype.card X : ℝ) * g.fee b h ≤ g.total b + 100 * d * (a + m.rad + b.t)
