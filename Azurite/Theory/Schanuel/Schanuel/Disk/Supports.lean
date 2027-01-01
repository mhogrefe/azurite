/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Disk/Supports.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Presentation.CellRelations
public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Azurite.Theory.Schanuel.Schanuel.Presentation.BoundedInverse

set_option linter.all false -- as in the upstream build

/-!
# Pads

A pad is a holomorphic family, obtained from a fixed cell by holomorphic
output matrices. These will serve as approximate supports of the solution
of a disk problem.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Disk
open Presentation Metric

variable {ι : Type} [Sound]

/-- A family of cells on the closed disk.

The output matrix at each index must be holomorphic through the boundary.
It must also map the fixed source cell onto the output cell, with bounded
fare and bounded-fare right inverse. The latter conditions on the matrix
are cloud conditions, imposed allowing even index-dependent disk arguments.
-/
structure Pad (W : Env ι) (A : ThermalReg W.thermalScale) where
  val : (ι → ℂ) → Cell W A
  src : ThermalReg W.thermalScale
  x : Cell W src
  mat : ∀ i, ℂ → Matrix (A i) (src i) ℂ
  hol : ∀ i j k, AnalyticOnNhd ℂ (fun z => mat i z j k) (closedBall 0 1)
  cost : ℝ
  boundedSurj : ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) → BoundedSurj W.thermalScale src A (fun i => mat i (z i)) cost
  pushes : ∀ z : ι → ℂ, (∀ i, ‖z i‖ ≤ 1) → Pushes x (val z) (fun i => mat i (z i))

namespace Pad
variable {W : Env ι} {A : ThermalReg W.thermalScale} (S : Pad W A)

instance : CoeFun (Pad W A) (fun _ => (ι → ℂ) → Cell W A) := ⟨val⟩

theorem diff_entry (i j k) :
    DiffContOnCl ℂ (fun z => S.mat i z j k) (ball 0 1) :=
  (S.hol i j k).differentiableOn.diffContOnCl_ball Set.Subset.rfl

theorem peer : ComparableDims W.thermalScale S.src A :=
  (S.pushes 0 (by simp)).peer

theorem surj (i) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Surj (S.mat i z) :=
  (S.pushes (fun _ => z) (fun _ => hz)).surj i

end Pad
end OAI.NumberTheory.Transcendence.Schanuel.Disk
