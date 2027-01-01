/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Interpolation/Disk.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Interpolation.Veronese
public import Azurite.Theory.Schanuel.Schanuel.Growth.Disc
public import Azurite.Theory.Schanuel.Schanuel.Register.Products
public import Azurite.Theory.Schanuel.Schanuel.Register.Operations

set_option linter.all false -- as in the upstream build

/-!
# Disk interpolation conditions for a descending chain
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open Growth MovingFlags Filter Topology
open scoped Alphabet

variable {ι : Type} [StateSpace.Facts] {M : DigitScale ι} {d : ℕ}

/-- Veronese interpolation on the string register. -/
def VeroneseDisk (x : Fin d → FullRegister M Unit) : Prop :=
  ∀ r : ι → ℝ, (∀ i, 0 < r i) → Tendsto r M.U (𝓝 0) →
    Disc (fun z => Register.push
      (matrixGerm M.U fun i => vine d (r i * (z i : ℂ)))
      (Register.lineup x))

/-- Horizontal disk interpolation. -/
def Flow (x : Fin d → FullRegister M Unit) : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] (deg : α → Fin d)
    {g : ι → ℂ → Matrix α α ℂ},
    ShrinkingDisk M.U (fun j => ((deg j).val : ℤ)) g →
    Disc (fun z => Register.push
      (matrixGerm M.U fun i => g i (z i))
      (Register.lineup fun j => x (deg j)))
