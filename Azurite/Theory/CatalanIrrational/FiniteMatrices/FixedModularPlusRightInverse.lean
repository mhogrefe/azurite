/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 4eaee87,
`lean/OAI/NumberTheory/Catalan/FiniteMatrices/FixedModularPlusRightInverse.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Tactic.FinCases
public import Azurite.Theory.CatalanIrrational.FiniteMatrices.FixedModularPlusProductRows40To41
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

theorem fixedLiteralModPlus_rightInverse_row_42 : ∀ k : Fin 48,
    (fixedLiteralModPlus * fixedLiteralInvPlus) 42 k =
      (1 : Matrix (Fin 48) (Fin 48) (ZMod 101)) 42 k := by
  decide +kernel

theorem fixedLiteralModPlus_rightInverse_row_43 : ∀ k : Fin 48,
    (fixedLiteralModPlus * fixedLiteralInvPlus) 43 k =
      (1 : Matrix (Fin 48) (Fin 48) (ZMod 101)) 43 k := by
  decide +kernel

end InternalCatalan

end

section

namespace InternalCatalan

theorem fixedLiteralModPlus_rightInverse_row_44 : ∀ k : Fin 48,
    (fixedLiteralModPlus * fixedLiteralInvPlus) 44 k =
      (1 : Matrix (Fin 48) (Fin 48) (ZMod 101)) 44 k := by
  decide +kernel

theorem fixedLiteralModPlus_rightInverse_row_45 : ∀ k : Fin 48,
    (fixedLiteralModPlus * fixedLiteralInvPlus) 45 k =
      (1 : Matrix (Fin 48) (Fin 48) (ZMod 101)) 45 k := by
  decide +kernel

end InternalCatalan

end

section

namespace InternalCatalan

theorem fixedLiteralModPlus_rightInverse_row_46 : ∀ k : Fin 48,
    (fixedLiteralModPlus * fixedLiteralInvPlus) 46 k =
      (1 : Matrix (Fin 48) (Fin 48) (ZMod 101)) 46 k := by
  decide +kernel

theorem fixedLiteralModPlus_rightInverse_row_47 : ∀ k : Fin 48,
    (fixedLiteralModPlus * fixedLiteralInvPlus) 47 k =
      (1 : Matrix (Fin 48) (Fin 48) (ZMod 101)) 47 k := by
  decide +kernel

end InternalCatalan

end

section

namespace InternalCatalan

theorem fixedLiteralModPlus_rightInverse_row_4 : ∀ k : Fin 48,
    (fixedLiteralModPlus * fixedLiteralInvPlus) 4 k =
      (1 : Matrix (Fin 48) (Fin 48) (ZMod 101)) 4 k := by
  decide +kernel

theorem fixedLiteralModPlus_rightInverse_row_5 : ∀ k : Fin 48,
    (fixedLiteralModPlus * fixedLiteralInvPlus) 5 k =
      (1 : Matrix (Fin 48) (Fin 48) (ZMod 101)) 5 k := by
  decide +kernel

end InternalCatalan

end

section

namespace InternalCatalan

theorem fixedLiteralModPlus_rightInverse_row_6 : ∀ k : Fin 48,
    (fixedLiteralModPlus * fixedLiteralInvPlus) 6 k =
      (1 : Matrix (Fin 48) (Fin 48) (ZMod 101)) 6 k := by
  decide +kernel

theorem fixedLiteralModPlus_rightInverse_row_7 : ∀ k : Fin 48,
    (fixedLiteralModPlus * fixedLiteralInvPlus) 7 k =
      (1 : Matrix (Fin 48) (Fin 48) (ZMod 101)) 7 k := by
  decide +kernel

end InternalCatalan

end

section

namespace InternalCatalan

theorem fixedLiteralModPlus_rightInverse_row_8 : ∀ k : Fin 48,
    (fixedLiteralModPlus * fixedLiteralInvPlus) 8 k =
      (1 : Matrix (Fin 48) (Fin 48) (ZMod 101)) 8 k := by
  decide +kernel

theorem fixedLiteralModPlus_rightInverse_row_9 : ∀ k : Fin 48,
    (fixedLiteralModPlus * fixedLiteralInvPlus) 9 k =
      (1 : Matrix (Fin 48) (Fin 48) (ZMod 101)) 9 k := by
  decide +kernel

end InternalCatalan

end

section

namespace InternalCatalan

theorem fixedLiteralModPlus_rightInverse :
    fixedLiteralModPlus * fixedLiteralInvPlus =
      (1 : Matrix (Fin 48) (Fin 48) (ZMod 101)) := by
  ext r k
  fin_cases r
  · exact fixedLiteralModPlus_rightInverse_row_0 k
  · exact fixedLiteralModPlus_rightInverse_row_1 k
  · exact fixedLiteralModPlus_rightInverse_row_2 k
  · exact fixedLiteralModPlus_rightInverse_row_3 k
  · exact fixedLiteralModPlus_rightInverse_row_4 k
  · exact fixedLiteralModPlus_rightInverse_row_5 k
  · exact fixedLiteralModPlus_rightInverse_row_6 k
  · exact fixedLiteralModPlus_rightInverse_row_7 k
  · exact fixedLiteralModPlus_rightInverse_row_8 k
  · exact fixedLiteralModPlus_rightInverse_row_9 k
  · exact fixedLiteralModPlus_rightInverse_row_10 k
  · exact fixedLiteralModPlus_rightInverse_row_11 k
  · exact fixedLiteralModPlus_rightInverse_row_12 k
  · exact fixedLiteralModPlus_rightInverse_row_13 k
  · exact fixedLiteralModPlus_rightInverse_row_14 k
  · exact fixedLiteralModPlus_rightInverse_row_15 k
  · exact fixedLiteralModPlus_rightInverse_row_16 k
  · exact fixedLiteralModPlus_rightInverse_row_17 k
  · exact fixedLiteralModPlus_rightInverse_row_18 k
  · exact fixedLiteralModPlus_rightInverse_row_19 k
  · exact fixedLiteralModPlus_rightInverse_row_20 k
  · exact fixedLiteralModPlus_rightInverse_row_21 k
  · exact fixedLiteralModPlus_rightInverse_row_22 k
  · exact fixedLiteralModPlus_rightInverse_row_23 k
  · exact fixedLiteralModPlus_rightInverse_row_24 k
  · exact fixedLiteralModPlus_rightInverse_row_25 k
  · exact fixedLiteralModPlus_rightInverse_row_26 k
  · exact fixedLiteralModPlus_rightInverse_row_27 k
  · exact fixedLiteralModPlus_rightInverse_row_28 k
  · exact fixedLiteralModPlus_rightInverse_row_29 k
  · exact fixedLiteralModPlus_rightInverse_row_30 k
  · exact fixedLiteralModPlus_rightInverse_row_31 k
  · exact fixedLiteralModPlus_rightInverse_row_32 k
  · exact fixedLiteralModPlus_rightInverse_row_33 k
  · exact fixedLiteralModPlus_rightInverse_row_34 k
  · exact fixedLiteralModPlus_rightInverse_row_35 k
  · exact fixedLiteralModPlus_rightInverse_row_36 k
  · exact fixedLiteralModPlus_rightInverse_row_37 k
  · exact fixedLiteralModPlus_rightInverse_row_38 k
  · exact fixedLiteralModPlus_rightInverse_row_39 k
  · exact fixedLiteralModPlus_rightInverse_row_40 k
  · exact fixedLiteralModPlus_rightInverse_row_41 k
  · exact fixedLiteralModPlus_rightInverse_row_42 k
  · exact fixedLiteralModPlus_rightInverse_row_43 k
  · exact fixedLiteralModPlus_rightInverse_row_44 k
  · exact fixedLiteralModPlus_rightInverse_row_45 k
  · exact fixedLiteralModPlus_rightInverse_row_46 k
  · exact fixedLiteralModPlus_rightInverse_row_47 k

theorem fixedLiteralModPlus_det_ne_zero : fixedLiteralModPlus.det ≠ 0 := by
  intro hz
  have h := congrArg Matrix.det fixedLiteralModPlus_rightInverse
  rw [Matrix.det_mul, Matrix.det_one, hz, zero_mul] at h
  have hzero_ne_one : (0 : ZMod 101) ≠ 1 := by decide
  exact hzero_ne_one h

end InternalCatalan

end

end OAI
