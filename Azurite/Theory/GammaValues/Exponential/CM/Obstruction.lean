/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Exponential/CM/Obstruction.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.GammaValues.Exponential.CM.Theory
public import Azurite.Theory.GammaValues.Exponential.CM.Values

import Azurite.Theory.GammaValues.Groups.Group.Basic
import Azurite.Theory.GammaValues.Groups.Affine.Units

set_option linter.all false -- as in the upstream build

/-!
# The giant obstruction target

What we will need from the lower-bound (motion and character obstruction)
argument. It suffices to deal with the giant CM types. `P` will be the
comparison matrix.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ZetaValues.Exponential

open Matrix Module MClass CMTorus Groups

def GiantObstruction : Prop :=
  ∀ (G : GiantField) (D : CMData G.K), D.HasType G.giant →
    ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (b : Basis n ℚ G.K) (P : GL n ℂ),
      TorsorCharObstruction (torus b) P ∧
      ∀ x z, D.Eigenperiod x z → ∀ i, Has ((P.val *ᵥ (x ∘ b)) i) (mclass z)

/-- Separate input. -/
def CMConjugation : Prop :=
  ∀ x ∈ cmSpace, MClass.conj x = x

lemma GiantField.zConnected_torus {n : Type} [Fintype n] [DecidableEq n]
    (G : GiantField) (b : Basis n ℚ G.K) : ZConnected (torus b : Set (GL n ℂ)) := by
  let H := zIdentityComponent (torus b)
  refine zConnected_iff_le_zIdentityComponent.mpr
    (G.torus_induction b H H.one_mem (fun h hh g u => H.mul_mem hh ?_))
  have hc := (regular_cochar b (G.giant.shift g)).zConnected_monoidHom_range
    zIrreducible_univ_units.zConnected
  refine hc.le_zIdentityComponent ?_ ⟨u, rfl⟩
  rintro _ ⟨_, rfl⟩
  exact cochar_mem ..

end OAI.NumberTheory.ZetaValues.Exponential
