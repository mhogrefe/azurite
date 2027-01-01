/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/PhaseTest/Attainment.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.MatrixAction.PhaseCost
public import Azurite.Theory.Schanuel.Schanuel.StateSpace.Laws
public import Azurite.Theory.Schanuel.Schanuel.Circuit.Bundle

set_option linter.all false -- as in the upstream build

/-!
# Simultaneous phase and length bounds

One state controls the phase cost, length and squared distance from the
origin. Its finite tensor powers also control phases approximated by a
weighted sum of the original phases and a separated correction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.PhaseTest

open StateSpace Circuit

def PhaseAttainment : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ K : ℝ, 1 ≤ K ∧
  ∀ {A : StateSpace} {k : ℝ} (T : MatrixAction A k C)
    {X : Type} [Alphabet X] (p : X → ℂ),
    (∀ i, ‖p i‖ ≤ 8) →
    ∃ x : A X, Lower 0 x ∧
      dist x (A.anchor X 0) ^ 2 ≤ Real.log k + K ∧
      A.length x ≤ Real.log k + K ∧
      T.pay x p ≤ K ∧
      ∀ {ι : Type} [Fintype ι] (a : ι → ℂ), (∑ i, ‖a i‖ ^ 2) ≤ 1 →
        ∀ q : (ι → X) → ℂ, (∀ y, ‖q y‖ ≤ 8) →
        ∀ d : (ι → X) → ℂ, (∀ y z, d y ≠ d z → 1/2 ≤ dist (d y) (d z)) →
          (∀ y, ‖q y - (∑ i, a i * p (y i)) - d y‖ ≤ Real.exp (-4*k)) →
          T.pay (packPi (fun _ : ι => x)) q ≤ K

end OAI.NumberTheory.Transcendence.Schanuel.PhaseTest
