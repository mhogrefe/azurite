/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/FullRegister/Action.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.FullRegister.Pairing
public import Azurite.Theory.Schanuel.Schanuel.Microstates.LinearAction
public import Azurite.Theory.Schanuel.Schanuel.Register.Operations

set_option linter.all false -- as in the upstream build

/-!
# GL actions on pairs

Compatibility across layers, including unbounded (Wide) actions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth MovingFlags

namespace Microstates

open FullRegister

class Paired : Prop where
  push
    [StateSpace.Facts] [Ready] {ι α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {M : DigitScale ι} {x : FullRegister M α} {z : M.Micro α}
    {g : ι → Matrix β α ℂ} {h : Matrix α β (UltraGerm M.U ℂ)}
    (hx : Pairs x z) (hb : LimitState.Band 0 1 x)
    (he : M.SmallGL (matrixGerm M.U g) h) :
    Pairs (Register.push (matrixGerm M.U g) x) (fun i => (M.microstates i).gl (g i) (z i))
  turn
    [StateSpace.Facts] [Ready] {ι α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {M : DigitScale ι} {x : FullRegister M α} {z : M.Micro α}
    {g : ι → Matrix β α ℂ} {h : Matrix α β (UltraGerm M.U ℂ)}
    (hx : Pairs x z) (hb : Padded x)
    (he : M.WideGL (matrixGerm M.U g) h) :
    Pairs (turn (matrixGerm M.U g) x) (fun i => (M.microstates i).gl (g i) (z i))

end Microstates

namespace FullRegister.Pairs

variable [StateSpace.Facts] [Microstates.Ready] [Microstates.Paired]
variable {ι α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable {M : DigitScale ι} {x : FullRegister M α} {z : M.Micro α}
variable {g : ι → Matrix β α ℂ} {h : Matrix α β (UltraGerm M.U ℂ)}

theorem push (hx : Pairs x z) (hb : LimitState.Band 0 1 x)
    (he : M.SmallGL (matrixGerm M.U g) h) :
    Pairs (Register.push (matrixGerm M.U g) x) (fun i => (M.microstates i).gl (g i) (z i)) :=
  Microstates.Paired.push hx hb he

theorem turn (hx : Pairs x z) (hb : Padded x)
    (he : M.WideGL (matrixGerm M.U g) h) :
    Pairs (turn (matrixGerm M.U g) x) (fun i => (M.microstates i).gl (g i) (z i)) :=
  Microstates.Paired.turn hx hb he

end FullRegister.Pairs

end OAI.NumberTheory.Transcendence.Schanuel
