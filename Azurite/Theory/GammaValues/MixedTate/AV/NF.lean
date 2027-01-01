/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/MixedTate/AV/NF.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Arith.Galois
public import Azurite.Theory.GammaValues.MixedTate.AV.Lift

set_option linter.all false -- as in the upstream build

/-!
# Fields of definition

Descent from qbar to number fields. We keep only two interfaces needed:
arbitrary good groups with finitely many marked points (for peak letters),
and AVs with all endomorphisms (for CM arguments).
-/

public section

open AlgebraicGeometry

namespace OAI.NumberTheory.ZetaValues.AGp

class NFTheory : Prop where
  desc_marks {G : AGp (Sp qbar)} (h : G.Good) {ι : Type} [Finite ι]
    (j : (ι → ℤ) →+ G.ratPt) :
    ∃ K₀ : IntermediateField ℚ ℂ, NumberField K₀ ∧
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K], K₀ ≤ K →
        ∃ (H : AGp (Sp K)) (b : Cart (Sp.map (inclQbar K).toRingHom) G H)
          (j' : (ι → ℤ) →+ H.ratPt), H.Good ∧ ∀ x, b.liftRat (j' x) = j x
  desc_av {A : AGp (Sp qbar)} (h : A.AbVar) :
    ∃ K₀ : IntermediateField ℚ ℂ, NumberField K₀ ∧
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K], K₀ ≤ K →
        ∃ (B : AGp (Sp K)) (b : Cart (Sp.map (inclQbar K).toRingHom) A B),
          B.AbVar ∧ Function.Bijective b.liftEnd

end OAI.NumberTheory.ZetaValues.AGp
