/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 4eaee87,
`lean/OAI/NumberTheory/Catalan/FiniteMatrices/FixedLiteralBaseRelationsRows24To25.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.CatalanIrrational.FiniteMatrices.FixedLiteralBaseRelationsRows0To1
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String

@[expose] public section

namespace OAI

section

namespace InternalCatalan

theorem fixedLiteralBaseMod_plus_row_24 : ∀ k : Fin 48,
    fixedLiteralBaseMod (24 : Fin 48).castSucc k +
      fixedLiteralBaseMod (24 : Fin 48).succ k = fixedLiteralModPlus 24 k := by
  decide +kernel

theorem fixedLiteralBaseMod_minus_row_24 : ∀ k : Fin 48,
    fixedLiteralBaseMod (24 : Fin 48).castSucc k -
      fixedLiteralBaseMod (24 : Fin 48).succ k = fixedLiteralModMinus 24 k := by
  decide +kernel

theorem fixedLiteralBaseMod_plus_row_25 : ∀ k : Fin 48,
    fixedLiteralBaseMod (25 : Fin 48).castSucc k +
      fixedLiteralBaseMod (25 : Fin 48).succ k = fixedLiteralModPlus 25 k := by
  decide +kernel

theorem fixedLiteralBaseMod_minus_row_25 : ∀ k : Fin 48,
    fixedLiteralBaseMod (25 : Fin 48).castSucc k -
      fixedLiteralBaseMod (25 : Fin 48).succ k = fixedLiteralModMinus 25 k := by
  decide +kernel

end InternalCatalan

end

end OAI
