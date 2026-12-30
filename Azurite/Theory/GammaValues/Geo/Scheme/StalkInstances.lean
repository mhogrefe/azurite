/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Geo/Scheme/StalkInstances.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Geo.Scheme.Stalk
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.FunctionField

set_option linter.all false -- as in the upstream build

/-! # Stalk instances -/

public section

namespace AlgebraicGeometry.Scheme

universe u
variable {X : Scheme.{u}}

instance (x : X) [IsLocallyNoetherian X] : IsNoetherianRing (X.Os x) :=
  inferInstanceAs (IsNoetherianRing (X.presheaf.stalk x))

instance (x : X) [IsReduced X] : _root_.IsReduced (X.Os x) :=
  inferInstanceAs (_root_.IsReduced (X.presheaf.stalk x))

instance (x : X) [IsIntegral X] : IsDomain (X.Os x) :=
  inferInstanceAs (IsDomain (X.presheaf.stalk x))

end AlgebraicGeometry.Scheme
