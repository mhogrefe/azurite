/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Deep/Et/Map.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Geo.Topos.Diagram
public import Azurite.Theory.OddZeta.Geo.Topos.OverMap
public import Azurite.Theory.OddZeta.Deep.Et.Site

set_option linter.all false -- as in the upstream build

/-!
# Induced morphism of small étale sites

We write `EtSite.map f` for the geometric morphism
`etSites.map f`, induced by a scheme morphism `f`.
See `OverMap` for API.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry
noncomputable section

namespace OAI.NumberTheory.ZetaValues

variable {X Y Z : Scheme.{0}}

abbrev etSites : Sites Scheme.{0} where
  obj := EtSite
  map := OverSite.map _ _
  map_id _ := OverSite.map_id ..
  map_comp := OverSite.map_comp _ _

namespace EtSite

abbrev map (f : X ⟶ Y) : Geom (EtSite X) (EtSite Y) := OverSite.map _ _ f

@[simp]
lemma map_id : map (𝟙 X) = Geom.id (EtSite X) :=
  etSites.map_id X

lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    map (f ≫ g) = (map g).comp (map f) :=
  etSites.map_comp f g

@[simp] lemma map_pt (f : X ⟶ Y) (x : X.GeomPtZ) : map f x = x.push f := rfl

end EtSite

lemma etSites_map (f : X ⟶ Y) : etSites.map f = EtSite.map f := rfl

end OAI.NumberTheory.ZetaValues
