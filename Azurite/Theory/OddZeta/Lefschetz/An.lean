/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Lefschetz/An.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Lefschetz.Space
public import Azurite.Theory.OddZeta.Geo.An.Basic
public import Azurite.Theory.OddZeta.Geo.Point.SFT

set_option linter.all false -- as in the upstream build

/-! # Complex points as spaces

For schemes over a base, we get spaces over the base's space of
complex points, and in particular a functor to topological spaces
(`SFT.anFunctor`) at each complex base point.
-/
@[expose] public section
noncomputable section

open CategoryTheory OAI.NumberTheory.ZetaValues.Betti

namespace AlgebraicGeometry.SFT

variable {S : Scheme.{0}}

/-- Space over the base's space of complex points. -/
def anOver (S : Scheme.{0}) : SFT S ⥤ SpaceOver (S.pt ℂ) where
  obj A := ⟨A.X.pt ℂ, ⟨_, A.π.continuous_pt⟩⟩
  map f := ⟨⟨_, f.hom.continuous_pt⟩, f.pt_over⟩
  map_id _ := SpaceOver.Hom.ext (ContinuousMap.ext Scheme.pt.pt_id)
  map_comp f g := SpaceOver.Hom.ext (ContinuousMap.ext (Scheme.pt.pt_comp f.hom g.hom))

/-- Space of complex points over a point. -/
abbrev anFunctor (s : S.pt ℂ) : SFT S ⥤ TopCat :=
  anOver S ⋙ SpaceOver.fiber s

lemma anFunctor_obj (s : S.pt ℂ) (A : SFT S) :
    (anFunctor s).obj A = TopCat.of (A.pt s) := rfl

lemma anFunctor_map_apply (s : S.pt ℂ) {A B : SFT S} (f : A ⟶ B) (x : A.pt s) :
    (anFunctor s).map f x = f.pt x := rfl

end AlgebraicGeometry.SFT
