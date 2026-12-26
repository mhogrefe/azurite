/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/ThermalSystem/TemperaturePair.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.MatrixAction.Basic
public import Azurite.Theory.Schanuel.Schanuel.Broadcast.Pattern

set_option linter.all false -- as in the upstream build

/-!
# Transvection estimate at two temperatures

An ThermalSystem-scale estimate for three bits, the input for activating a
Ghost MatrixAction. Only needed when temp = eps.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace ThermalSystem

open Presentation Circuit MatrixAction

variable {ι : Type} {w : ThermalScale ι}

/-- Thermal bit estimate, raw additive gate between two temperatures. -/
structure TwoTempBound (E : ThermalSystem w) (C : ℝ) : Prop where
  one_le : 1 ≤ C
  bound (te : w.temp = w.eps) (P : Pattern w)
    {u t : ℝ} (hu : |u| ≤ 2) (ht : |t| ≤ 2)
    {a : ℝ} (ha : 0 ≤ a)
    {p q : Quart} {i j : Fin 2} (hp : p ≠ q) (hi : i ≠ j)
    (d : P.block Quart ◇ P.block (Fin 2) ⇝ P.block Quart ◇ P.block (Fin 2)) :
    let h : (p,i) ≠ (q,j) := fun e => hp (congrArg Prod.fst e)
    let g := ComplexGL.additive h (Real.exp (-a * P.k))
    let x := P.ghz E Quart u u ⊠ P.ghz E (Fin 2) t t
    (∀ b r s, d.mat b r s =
      ∏ l, g.val (r.1 l, r.2 l) (s.1 l, s.2 l)) →
    dist (run d x) x * √(Real.log P.k) ≤ C * Real.exp (-a / C)

end ThermalSystem
end OAI.NumberTheory.Transcendence.Schanuel
