/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/ScalarTest/Metric.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.ScalarTest.IntegerBand
import Azurite.Theory.Schanuel.Schanuel.ScalarTest.Permutation
import Azurite.Theory.Schanuel.Schanuel.Growth.Contractions

set_option linter.all false -- as in the upstream build

/-!
# Metric realization by spark
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter Register
open scoped Alphabet

namespace ScalarTest

variable {ι : Type} {M : DigitScale ι}
  (W : ScalarTest M) (s : Bool) {L : ι → ℕ}

variable [StateSpace.Facts] [DigitScale.Facts] [DigitPhase.DecodingBounds]

open Growth.LimitState

local notation "boundary" => step M.toScaledFamily (L + M.N) Unit L

variable (hL : Broad M L)
include hL

local notation "qid" => qIso_bitsChart M Unit (Eq.refl (L + M.N))

theorem day_glint : (W.day s L).rep.sq (W.spark s L) = 0 := by
  rw [spark_eq_run, StateFamily.sq_comm]
  have h := ((W.wick_represents s hL).run (fun i => (ComplexDigits.unit (L i)).symm)).pack
    (StateFamily.represents_anchor _ (fun i => ComplexDigits (M.N i) Unit) 1)
  exact h.close_run (qid).symm (W.day s L).represents

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel
