/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Exponential/Peak/Facts.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.GammaValues.Exponential.Peak.Defs

set_option linter.all false -- as in the upstream build

/-!
# Peak letter backing theorem

Summary statement for the constructions needed to interpret peak letters
of EP §R.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ZetaValues.Exponential
open AlgebraicGeometry Module Drive Peak

def PeakFacts : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (ι : Type) [DecidableEq ι] [Fintype ι],
    (∀ (G : AGp (Sp K)) (hg : G.Good) (r : ℕ) (j : (Fin r → ℤ) →+ G.ratPt),
      AGp.IsExp (G.exp (fiber K)) ∧
      Module.Free ℤ (G.Lambda j (fiber K)) ∧
      Module.Finite ℤ (G.Lambda j (fiber K)) ∧
      ∀ (h : Function.Bijective (AGp.Lambda.comparison G j (fiber K)))
        (d : Basis ι K G.ratLie), ∃ b, (Peak.mk G hg r j h b d).Adapted) ∧
    ∀ P : Peak K ι,
      (∃! V, P.IsLambda V) ∧ (∃! W, P.IsLetter W) ∧
      (∀ V, P.IsLambda V → Continuous V.gal) ∧
      (∀ W, P.IsLetter W → Continuous W.gal) ∧
      ∀ (n : ℕ) [NeZero n],
        (∀ x : ι → ZMod n, P.Rep x (P.grid x) (P.tag x) ∧ P.smallTag n (P.tag x)) ∧
        (∀ a u, n • a = P.jBar u ↔ ∃ x : ι → ZMod n, P.Rep x a u) ∧
        ∀ (x y : ι → ZMod n) (a b : P.Points) (u v : P.L),
          P.Rep x a u → P.Rep y b v →
            (x = y ↔ ∃ w, b = a + P.jBar w ∧ v = u + n • w)

end OAI.NumberTheory.ZetaValues.Exponential
