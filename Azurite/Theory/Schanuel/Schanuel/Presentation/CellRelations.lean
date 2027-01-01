/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Presentation/CellRelations.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Presentation.Cell
public import Azurite.Theory.Schanuel.Schanuel.Presentation.DimensionRatio

set_option linter.all false -- as in the upstream build

/-!
# Arrows on the cell space

`Sends x y M`: x maps into y by M.
`Pushes x y M`: M surjective, y the image lattice.
`Pulls x y M`: M injective, x the pullback lattice.
Always the same argument order (as `Lat.Arrow`), M is in the direction x to y.
Always include `ComparableDims` (mutual dimension ratio bound).

Import `Basic` for universal properties; further modules for e.g.
existence of pushes for all x if the map satisfies `BoundedSurj`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

variable {ι : Type} [Sound] {W : Env ι} {X Y : ThermalReg W.thermalScale}

structure Sends (x : Cell W X) (y : Cell W Y) (M : Mats Y.toFrame X) : Prop where
  peer : ComparableDims W.thermalScale X Y
  arrow : (x.val.rescale peer.fits).Arrow y.val M

structure Pushes (x : Cell W X) (y : Cell W Y) (M : Mats Y.toFrame X) : Prop where
  peer : ComparableDims W.thermalScale X Y
  surj : ∀ i, Surj (M i)
  push : (x.val.rescale peer.fits).push Y.toFrame M surj = y.val

structure Pulls (x : Cell W X) (y : Cell W Y) (M : Mats Y.toFrame X) : Prop where
  peer : ComparableDims W.thermalScale X Y
  inj : ∀ i, Inj (M i)
  pull : (y.val.rescale peer.back).pull X.toFrame M inj = x.val
