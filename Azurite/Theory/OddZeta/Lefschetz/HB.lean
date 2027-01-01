/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Lefschetz/HB.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Lefschetz.An
public import Azurite.Theory.OddZeta.Geo.Betti.Scalar

set_option linter.all false -- as in the upstream build

/-! # Betti cohomology of a cell

Abbreviations for Betti cohomology of a cell of schemes at a complex point.
For module instances, also import the scalar-action API on Cell.
-/
@[expose] public section
noncomputable section

open AlgebraicGeometry

namespace OAI.NumberTheory.ZetaValues.Cell

variable {S : Scheme.{0}}

/-- Betti cochains of a cell. -/
abbrev CB (X : Cell (SFT S)) (s : S.pt ℂ) (A : Type) [AddCommGroup A] : Cx.{0} :=
  X.CS (SFT.anFunctor s) A

/-- Betti cohomology of a cell. -/
abbrev HB (X : Cell (SFT S)) (s : S.pt ℂ) (A : Type) [AddCommGroup A] (i : ℤ) :
    AddCommGrpCat.{0} :=
  X.HS (SFT.anFunctor s) A i

end OAI.NumberTheory.ZetaValues.Cell
