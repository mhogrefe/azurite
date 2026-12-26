/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Shared/Matrix/ShiftMore.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Shared.Matrix.Shift

set_option linter.all false -- as in the upstream build

/-! # More lemmas for matrices on ℤ-graded groups -/

public section
namespace OAI.NumberTheory.Transcendence
open Matrix

variable {m n l R S : Type*} {d : m → ℤ} {e : n → ℤ} {f : l → ℤ} {a b : ℤ}
variable {M : Matrix m n R} {N : Matrix n l R}

section
variable [Zero R] [Zero S]

variable {F : Type*} [FunLike F R S] [ZeroHomClass F R S]

theorem ShiftGE.map (h : ShiftGE d e a M) (g : F) :
    ShiftGE d e a (M.map g) :=
  h.map' g (map_zero g)

end

section
variable [Fintype n] [NonUnitalNonAssocSemiring R]

theorem ShiftHomog.part_mul_left (h : ShiftHomog d e 0 M) (N : Matrix n l R) :
    shiftPart d f b (M*N) = M * shiftPart e f b N := by
  ext i j
  simp only [shiftPart_apply, Matrix.mul_apply, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases heq : d i = e k
  · rw [heq, mul_ite_zero]
  · rw [h (sub_ne_zero.mpr heq)]
    simp

theorem ShiftHomog.part_mul_right (h : ShiftHomog e f 0 N) (M : Matrix m n R) :
    shiftPart d f a (M*N) = shiftPart d e a M * N := by
  ext i j
  simp only [shiftPart_apply, Matrix.mul_apply, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases heq : e k = f j
  · rw [heq, ite_zero_mul]
  · rw [h (sub_ne_zero.mpr heq)]
    simp

end

end OAI.NumberTheory.Transcendence
