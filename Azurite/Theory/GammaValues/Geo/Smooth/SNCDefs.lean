/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Geo/Smooth/SNCDefs.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.GammaValues.Geo.Ideal.Defs
public import Azurite.Theory.OddZeta.Geo.Smooth.Defs

set_option linter.all false -- as in the upstream build

/-! # Relative strict normal crossings

The divisor is encoded by a finite family of ideal sheaves. Labels may be
disconnected or empty; each individual closed subscheme must locally be
a coordinate divisor, and at any point all the labels whose supports meet
it must use distinct coordinates in a common system over the base.
-/

@[expose] public section
noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {ι : Type*}

/-- Relative strict normal crossings (including smoothness of `f`). -/
structure SNC (f : X ⟶ S) (D : ι → X.IdealSheafData) : Prop where
  finite : Finite ι
  smooth : Smooth f
  fg (i : ι) : (D i).FG
  coord (x : X) : ∃ z : {i // x ∈ (D i).support} → X.Os x,
    f.Coord x z ∧ ∀ i : {i // x ∈ (D i).support}, (D i).stalk x = Ideal.span {z i}

end AlgebraicGeometry.Scheme.Hom
