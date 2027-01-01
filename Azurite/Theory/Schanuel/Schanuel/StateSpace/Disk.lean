/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/StateSpace/Disk.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.StateSpace.Basic
public import Azurite.Theory.Schanuel.Schanuel.CAT.Busemann

set_option linter.all false -- as in the upstream build

/-! W disk operations, shift and length. -/

public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.StateSpace

open CAT MeasureTheory

variable (A : StateSpace) {X : Type}

theorem length_wCenter (u : C(Circle, A X)) :
    A.length (wCenter u) = ∫ z, A.length (u z) ∂circleMeasure := by
  let := A.alphabet (wCenter u)
  simp only [A.length_def, integral_neg]
  rw [Line.bus_wCenter _ (fun _ => A.parallel _)]

theorem wMap_shift (t : ℝ) : WMap (fun x : A X => A.shift x t) where
  continuous := (A.isometry_shift t).continuous
  map u v h :=
    letI := A.alphabet (wCenter u)
    ((A.anchorLine X).wMap_shift A.parallel t).map u v h

end OAI.NumberTheory.Transcendence.Schanuel.StateSpace
