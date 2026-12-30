/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/MixedTate/LoopD/Drive.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Drive.Defs
public import Azurite.Theory.OddZeta.MixedTate.LoopD.Rep
public import Azurite.Theory.OddZeta.MixedTate.LoopD.Lower

set_option linter.all false -- as in the upstream build

/-! # Drive rigidity: outputs for the orbit and measure arguments -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ZetaValues.LoopD

open Drive MixedTate.Kalman

/-- Qualitative regime: for fixed degree test and prime, the rigidity test
holds (at all large scales and then all large height budgets). -/
def DRigid : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
    (ι : Type) [DecidableEq ι] [Fintype ι] (V : Vertex K ι),
    V.Ready False → Continuous V.gal →
    ∀ (d : ℕ) (p : Nat.Primes),
      ∀ᶠ s in Filter.atTop, ∀ᶠ B in Filter.atTop,
        Rigid s p K (rho d V.P) ((rho d).comp (V.galMod (level s p))) B

/-- Lower bounds at all large height budgets. If `Q`, the regime is
quantitative: there is no initial height threshold. The scale threshold
is polynomial in degree. -/
def DAmp : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
    (ι : Type) [DecidableEq ι] [Fintype ι] (V : Vertex K ι)
    (Q : Prop), V.Ready Q → Continuous V.gal →
    ∃ c : ℕ, ∀ d s : ℕ, (d+2)^c ≤ s →
      ∃ B₀ : ℝ, 1 ≤ B₀ ∧ (Q → B₀ = 1) ∧
      ∀ B ≥ B₀, ∀ (L : IntermediateField ℚ ℂ) [NumberField L],
        K ≤ L → Lower s L (rho d V.P) B

end OAI.NumberTheory.ZetaValues.LoopD
