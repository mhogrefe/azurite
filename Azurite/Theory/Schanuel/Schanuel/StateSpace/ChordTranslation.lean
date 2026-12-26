/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/StateSpace/ChordTranslation.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.StateSpace.Basic

set_option linter.all false -- as in the upstream build

/-!
# Translation of chords in the state space
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.StateSpace

open CAT
open scoped unitInterval

variable (A : StateSpace) {X : Type}

private theorem shifts (x y : A X) (u v : ℝ) :
    dist (A.shift x u) (A.shift y v) ^ 2 =
      dist x y ^ 2 + 2 * (u-v) * (A.length x - A.length y) + (u-v)^2 * width X := by
  rw [← A.dist_shift_shift _ _ (-v)]
  simpa [sub_eq_add_neg] using A.dist_shift_sq x y (u-v)

theorem chord_shift (x y : A X) (u v : ℝ) (t : I) :
    chord (A.shift x u) (A.shift y v) t =
      A.shift (chord x y t) ((1 - t : ℝ) * u + t * v) := by
  symm
  apply eq_chord
  · apply le_of_sq_le_sq _ (mul_nonneg t.2.1 dist_nonneg)
    rw [mul_pow, shifts, shifts, length_chord, dist_chord_left]
    exact le_of_eq (by ring)
  · apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr t.2.2) dist_nonneg)
    rw [mul_pow, shifts, shifts, length_chord, dist_chord_right]
    exact le_of_eq (by ring)
