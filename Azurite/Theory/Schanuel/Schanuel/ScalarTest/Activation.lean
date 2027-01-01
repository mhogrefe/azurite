/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/ScalarTest/Activation.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.ScalarTest.Basic
public import Azurite.Theory.Schanuel.Schanuel.Signs.Defs

set_option linter.all false -- as in the upstream build

/-!
# Signed scalar witnesses and their properties
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter MovingFlags
open scoped Alphabet

/-- Activation conclusions, assembly node. -/
class ScalarTest.Bounds : Prop where
  fullTest_maxwell {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M) (s : Bool) :
    Register.Maxwell M (W.fullTest s)
  fullTest_tight {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M) (s : Bool) :
    FullRegister.Tight (W.fullTest s)
  fullTest_conj {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M) (s : Bool) :
    Register.conj (W.fullTest s) = W.fullTest (!s)
  fullTest_length {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M) (s : Bool) :
    (W.fullTest s).length = (FullRegister.marker M Unit).length + 1
  fullTest_inf {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M) :
    W.fullTest true ⊓ W.fullTest false = FullRegister.marker M Unit

  fullTest_pos {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M) :
    Signs.Pos (FullRegister.marker M Unit) (W.fullTest true)
  fullTest_band {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M) (s : Bool) :
    LimitState.Band 0 1 (W.fullTest s)
  fullTest_edge {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M) (s : Bool)
      {β : ℝ} (hp : 0 < β) (hb : β < 1) {t : ι → ℂ}
      (ht : ∀ᶠ i in M.U, Real.exp (-(M.k i ^ β)) ≤ ‖t i‖ ∧ ‖t i‖ ≤ 1) :
    algebraMap ℝ (RealGerm M.U) ((1 - β) / 3) ≤
      Signs.active (FullRegister.marker M Unit) (W.fullTest s) (seqGerm M.U t)
  fullTest_glint {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M) (s : Bool) :
    StateFamily.sq (W.fullTest s).rep (W.spark s M.N) = 0
  high_fullTest_glint {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M) (s : Bool)
      {L : ι → ℕ} (h : L ≤ M.N) (hk : ∀ᶠ i in M.U, M.k i ≤ 2 ^ L i) :
    StateFamily.sq (Register.highBits (L + M.N) (W.fullTest s)).rep (W.spark s L) = 0
  low_fullTest {ι : Type} {M : DigitScale ι} [StateSpace.Facts] (W : ScalarTest M)
      {L : ι → ℕ} (h : L ≤ M.N) (hk : ∀ᶠ i in M.U, M.k i ≤ 2 ^ L i) :
    Register.lowBits (M.N - L) (W.fullTest true ⊔ W.fullTest false) = LimitState.anchor _ _ 0

namespace ScalarTest

export ScalarTest.Bounds
  (fullTest_maxwell fullTest_tight fullTest_conj fullTest_length fullTest_inf
  fullTest_pos fullTest_band fullTest_edge fullTest_glint high_fullTest_glint low_fullTest)

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel
