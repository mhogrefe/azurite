/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Exponential/PathCharacterObstruction.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.GammaValues.Exponential.CharObstruction
public import Azurite.Theory.OddZeta.Curves.Integrals.Frame
public import Azurite.Theory.GammaValues.Groups.Motion.Defs

set_option linter.all false -- as in the upstream build

/-!
# Path character obstruction

A stronger setting for the loop-system theorem of paper 4.
We need tensor generation from path systems, and only motion
(not bounded index or residual independence).
-/

@[expose] public section

namespace OAI.NumberTheory.ZetaValues.Exponential

open Matrix Groups Curves

/-- Comparison is generic in its torsor; only characters can explain
exponential dependencies. Both statements for all scales. -/
def PathCharacterObstruction : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (S : Set Nat.Primes)
    {ι : Type} [DecidableEq ι] [Fintype ι] (X : RSys qbar (↥S × ↥(GK K)) ι),
    PathGenerated X → Sᶜ.Finite →
    ∀ G : Subgroup (GL ι ℂ), Motion G S X.T →
      ZClosed (G : Set (GL ι ℂ)) → ZConnected (G : Set (GL ι ℂ)) →
      DefinedOver qbar (G : Set (GL ι ℂ)) →
      TorsorCharObstruction G X.P

end OAI.NumberTheory.ZetaValues.Exponential
