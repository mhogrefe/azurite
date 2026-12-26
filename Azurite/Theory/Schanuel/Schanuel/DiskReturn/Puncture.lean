/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/DiskReturn/Puncture.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.DiskReturn.Basic
public import Azurite.Theory.Schanuel.Schanuel.PathProfiles.Basis

set_option linter.all false -- as in the upstream build

/-!
# Returning disks for a moving path basis
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.DiskReturn

open Metric Set Real PathProfiles Holonomy
open scoped Topology Matrix.Norms.L2Operator

/-- The two punctures, as complex numbers. -/
def puncture (p : Pole) (i : Bool) : ℂ := p.emb i

/-- Base-disk conclusion with one varying endpoint and comparison matrix
controlled in the moving basis (scale H to the degree). -/
def PathReturns : Prop :=
  ∀ (p : Pole) (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι],
    ∀ A : ℝ, 1 ≤ A → ∀ ε : ℝ, 0 < ε →
      ∃ B : ℝ, 1 ≤ B ∧
        ∀ H : ℝ, 1 ≤ H → ∀ (x : Holonomy.Site p ι) (i : Coord ι) (t : ℂ),
          Clear (puncture p) (A * H) (x i).z → dist (x i).z t ≤ exp (A * H) →
          ‖(moving n H x).val‖ ≤ A →
            ∃ d : ℂ → Dot p,
              (∀ z ∈ closedBall 0 1, ∀ᶠ w in 𝓝 z, ContinuousAt d w) ∧
              d 0 = x i ∧
              (∀ z ∈ closedBall 0 1, ‖(moving n H (x.slot i (d z))).val‖ ≤ B) ∧
              Returns (puncture p) H B ε (x i).z t (Dot.z ∘ d)

end OAI.NumberTheory.Transcendence.Schanuel.DiskReturn
