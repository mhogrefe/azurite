/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Geo/Limit/BasicFacts.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.GammaValues.Geo.Limit.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

set_option linter.all false -- as in the upstream build

/-! # Basic approximation theorems: interface -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
namespace OAI.NumberTheory.ZetaValues.Spread
universe u

/-- Package of approximation theorems. -/
class BasicFacts : Prop extends Approximation.{u} where
  iso : Spreads (MorphismProperty.isomorphisms Scheme.{u})
  mono : Spreads (MorphismProperty.monomorphisms Scheme.{u})
  affine : Spreads @IsAffineHom.{u}
  separated : Spreads @IsSeparated.{u}
  openImm : Spreads @IsOpenImmersion.{u}
  closedImm : Spreads @IsClosedImmersion.{u}
  immersion : Spreads @IsImmersion.{u}
  surjective : Spreads @Surjective.{u}
  formallyUnramified : Spreads @FormallyUnramified.{u}
  smooth : Spreads @Smooth.{u}
  etale : Spreads @Etale.{u}

namespace BasicFacts

attribute [instance] iso mono affine separated openImm closedImm immersion surjective
  formallyUnramified smooth etale

instance [BasicFacts.{u}] : Spreads (@IsIso Scheme.{u} _) := iso

instance [BasicFacts.{u}] : Spreads (@Mono Scheme.{u} _) := mono

end BasicFacts

end OAI.NumberTheory.ZetaValues.Spread
