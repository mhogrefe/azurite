/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Exponential/Loop.lean`),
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
public import Azurite.Theory.OddZeta.Arith.Diophantine.Bounds

set_option linter.all false -- as in the upstream build

@[expose] public section

namespace OAI.NumberTheory.ZetaValues.Exponential

open Curves Matrix Groups Arith

/-- Character obstruction theorem for loop-presented systems. -/
def LoopTheorem : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
    (S : Set Nat.Primes) (_ : Sᶜ.Finite)
    {n : Type} [Fintype n] [DecidableEq n]
    (X : RSys qbar (↥S × ↥(GK K)) n),
    PathGenerated X →
    ∀ G : Subgroup (GL n ℂ),
      ZClosed (G : Set (GL n ℂ)) → ZConnected (G : Set (GL n ℂ)) →
      DefinedOver ℚ (G : Set (GL n ℂ)) → ResidualBoundedIndex G S X.T →
      TorsorCharObstruction G X.P

/-- Growing degree bound and branches for loop-presented systems. -/
def LoopGrowing : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
    (S : Set Nat.Primes)
    {n : Type} [Fintype n] [DecidableEq n]
    (X : RSys qbar (↥S × ↥(GK K)) n),
    PathGenerated X →
    ∀ p : GL n ℂ, IsRationalPoint qbar (X.P * p⁻¹) →
    ∀ {ι : Type} [Finite ι] (x : ι → ℂ),
      (∀ i, IsAlgebraic (matrixField qbar p) (x i)) →
      HasGrowingMeasure x ∧ HasGrowingBranchMeasure x

end OAI.NumberTheory.ZetaValues.Exponential
