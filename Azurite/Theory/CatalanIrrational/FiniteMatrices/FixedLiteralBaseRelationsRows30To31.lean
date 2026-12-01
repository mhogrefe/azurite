/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 4eaee87,
`lean/OAI/NumberTheory/Catalan/FiniteMatrices/FixedLiteralBaseRelationsRows30To31.lean`),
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

theorem fixedLiteralBaseMod_plus_row_30 : ∀ k : Fin 48,
    fixedLiteralBaseMod (30 : Fin 48).castSucc k +
      fixedLiteralBaseMod (30 : Fin 48).succ k = fixedLiteralModPlus 30 k := by
  decide +kernel

theorem fixedLiteralBaseMod_minus_row_30 : ∀ k : Fin 48,
    fixedLiteralBaseMod (30 : Fin 48).castSucc k -
      fixedLiteralBaseMod (30 : Fin 48).succ k = fixedLiteralModMinus 30 k := by
  decide +kernel

theorem fixedLiteralBaseMod_plus_row_31 : ∀ k : Fin 48,
    fixedLiteralBaseMod (31 : Fin 48).castSucc k +
      fixedLiteralBaseMod (31 : Fin 48).succ k = fixedLiteralModPlus 31 k := by
  decide +kernel

theorem fixedLiteralBaseMod_minus_row_31 : ∀ k : Fin 48,
    fixedLiteralBaseMod (31 : Fin 48).castSucc k -
      fixedLiteralBaseMod (31 : Fin 48).succ k = fixedLiteralModMinus 31 k := by
  decide +kernel

end InternalCatalan

end

end OAI
