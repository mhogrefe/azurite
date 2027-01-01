/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Geo/An/Arrow.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Geo.An.Basic
public import Azurite.Theory.OddZeta.Geo.Point.SFT

set_option linter.all false -- as in the upstream build

/-! # Bundled analytic arrow of an SFT morphism -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.SFT

variable {S : Scheme.{0}} {X Y Z W : SFT S}

/-- The induced continuous map on analytic fibers. -/
@[implicit_reducible]
def Hom.an (f : X ⟶ Y) (s : S.pt ℂ) : C(X.pt s, Y.pt s) :=
  ⟨f.pt, f.hom.continuous_an f.over⟩

lemma Hom.an_apply (f : X ⟶ Y) (s : S.pt ℂ) (x : X.pt s) :
    f.an s x = f.pt x := rfl

@[simp] lemma id_an (X : SFT S) (s : S.pt ℂ) :
    Hom.an (𝟙 X) s = .id (X.pt s) :=
  ContinuousMap.ext pt_id

@[simp] lemma comp_an (f : X ⟶ Y) (g : Y ⟶ Z) (s : S.pt ℂ) :
    (f ≫ g).an s = (g.an s).comp (f.an s) :=
  ContinuousMap.ext (pt_comp f g)

lemma an_comm (s : S.pt ℂ) {f : X ⟶ Y} {g : Y ⟶ Z} {u : X ⟶ W} {v : W ⟶ Z}
    (e : f ≫ g = u ≫ v) :
    (g.an s).comp (f.an s) = (v.an s).comp (u.an s) := by
  rw [← comp_an, ← comp_an, e]

end AlgebraicGeometry.SFT
