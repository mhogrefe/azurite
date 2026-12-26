/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/GHZ/TailBounds.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.CAT.Tail
public import Azurite.Theory.Schanuel.Schanuel.ShiftedLattice.Interpolation
public import Azurite.Theory.Schanuel.Schanuel.Circuit.Lattice
public import Azurite.Theory.Schanuel.Schanuel.Leakage.RowMaps
public import Azurite.Theory.Schanuel.Schanuel.Circuit.CenterMap
public import Azurite.Theory.Schanuel.Schanuel.Presentation.ActionLaws
public import Azurite.Theory.Schanuel.Schanuel.CAT.TailLimit
public import Azurite.Theory.Schanuel.Schanuel.GHZ.CoreStates
public import Azurite.Theory.Schanuel.Schanuel.StateSpace.TailBounds
import Azurite.Theory.Schanuel.Schanuel.ShiftedLattice.TailDecay
public import Azurite.Theory.Schanuel.Schanuel.Circuit.CoreTail

set_option linter.all false -- as in the upstream build

/-!
# Tail estimates for thermal systems

The templates' exponential call estimates imply decay of fees;
we use the fees themselves, not the underlying lattice,
for abstract transport.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.System
open CAT
open scoped unitInterval

open Presentation ShiftedLattice Circuit

variable {ι : Type} {W : Env ι} [Sound] [HasCellAction] [Stabilize.{1,1}]
    [Disk.HasSystem] [Disk.AtHeat W] (T : System W)

@[implicit_reducible]
def buffered : T.motor.Buffered where
  tail X := CoreState.coreFee (X := Stable (Cell W)) (A := X)
  wTail X := CoreState.wFee
  massTail := CoreState.massFee
  tailNorm_ghz {X} hw {b t b' t'} h h' s := by
    let x := Stable.pure (T.ghz X b t)
    let y := Stable.pure (T.ghz X b' t')
    change s * dist x (clip x y (max s 0)) ≤ 100 * dist x y ^ 2
    refine le_trans (mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg)
      (decay_clip ?_ ?_ _)
    · unfold x y
      rw [Stable.call_pure, Stable.dist_pure]
      exact T.call_decay hw h h'
    · unfold x y
      rw [Stable.call_pure, Stable.dist_pure]
      exact T.call_decay hw h' h
  dist_run_close d _ hs h x :=
    CoreState.dist_run_close d hs h x

lemma exists_rowMaps :
    letI := T.buffered
    ∃ P : Leakage.RowMaps T.motor.cold, P.Tailed (fun x y t => tailNorm x y t) :=
  CoreState.rowMapFee (X := Stable (Cell W))

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.System
