/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Shared/Matrix/BlockDiagonal.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.Matrix.Block

set_option linter.all false -- as in the upstream build

/-!
# Block diagonals with uniform index type

`glBlockDiagonal` is the induced map on `GL`.
-/

@[expose] public section

namespace Matrix

variable {m n I R S : Type*} [DecidableEq I] [Fintype I] [Semiring R]

lemma mulVec_blockDiagonal [Fintype n] (A : I → Matrix m n R) (x : n × I → R)
    (a : m) (i : I) :
    (blockDiagonal A *ᵥ x) (a, i) = (A i *ᵥ fun b => x (b, i)) a := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]

variable [DecidableEq m] [Fintype m]

/-- Finite direct sum of invertible matrices with uniform index type. -/
def glBlockDiagonal : (I → GL m R) →* GL (m × I) R :=
  MonoidHom.toHomUnits
    { toFun := fun x => blockDiagonal fun i => (x i).val
      map_one' := blockDiagonal_one
      map_mul' := fun _ _ => blockDiagonal_mul _ _ }

@[simp] lemma glBlockDiagonal_val (x : I → GL m R) :
    (glBlockDiagonal x).val = blockDiagonal fun i => (x i).val := rfl

@[simp] lemma glBlockDiagonal_inv_val (x : I → GL m R) :
    (glBlockDiagonal x)⁻¹.val = blockDiagonal fun i => (x i)⁻¹.val := rfl

end Matrix
