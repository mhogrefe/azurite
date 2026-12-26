/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Presentation/Stabilization.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Presentation.ActionLaws
public import Azurite.Theory.Schanuel.Schanuel.Circuit.Stable
import Azurite.Theory.Schanuel.Schanuel.Circuit.Retraction

set_option linter.all false -- as in the upstream build

/-!
# Gate laws persist in stabilization
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso

open Filter Matrix Circuit ShiftedLattice
open scoped BigOperators Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι}

universe v

variable (X : ThermalReg w → Type v) [Wires X] [∀ a, Lattice (X a)] [∀ a, Book (X a)]
    [∀ a, MetricSpace (X a)] [LatticeAction X] [∀ a, Priced (X a)]
    [∀ a, CAT.Space (X a)] [Anchor X] [Gallery X] [Stabilize.{1,v}]

instance : Gallery (Stable X) where
  span := by
    intro A B d g h k r s t hm x
    rw [← shift_zero (run d x)]
    refine Stable.shift_run_le_sup3 d g h k _ _ _ _ ?_ x
    intro C y
    rw [shift_zero]
    refine Gallery.span _ _ _ _ _ _ _ ?_ y
    filter_upwards [hm] with i hi
    obtain ⟨a,b,c,ha,hb,hc,e⟩ := hi
    exact ⟨a,b,c,ha,hb,hc, by simp only [e, add_kronecker, smul_kronecker]⟩
  origin := by
    intro A B d r h
    rw [← Stable.pure_basePt, ← Stable.pure_basePt (A := B),
      ← Stable.pure_run, ← Stable.pure_shift, Stable.pure_le]
    exact Gallery.origin d r h
