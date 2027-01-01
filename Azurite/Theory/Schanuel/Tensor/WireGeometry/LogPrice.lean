/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Tensor/WireGeometry/LogPrice.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Tensor.WireGeometry.Defs
public import Azurite.Theory.Schanuel.Tensor.Price

set_option linter.all false -- as in the upstream build

/-! # Geometry interface: deriving the laws from prices -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

/-- Log prices at finitely many sites. Values on zero tensors don't matter. -/
structure LogPrice (S : Type) where
  val : ∀ {X : Type} [Finite X], Layout S X → (X → ℂ) → ℝ
  d : Distance S
  penalty : ℝ
  penalty_nonneg : 0 ≤ penalty
  restriction : ∀ {X Y : Type} [Finite X] [Finite Y]
    {L : Layout S X} {T : X → ℂ} {M : Layout S Y} {U : Y → ℂ},
    U ≠ 0 → L.Res T M U → val M U ≤ val L T
  prod : ∀ {X Y : Type} [Finite X] [Finite Y] (L : Layout S X) (M : Layout S Y)
    {T : X → ℂ} {U : Y → ℂ},
    T ≠ 0 → U ≠ 0 → val (L.prod M) (tmul T U) = val L T + val M U
  pow : ∀ {X : Type} [Finite X] (L : Layout S X) {T : X → ℂ},
    T ≠ 0 → ∀ n, val (L.pow n) (tpow T n) = n * val L T
  wire : ∀ (s t : S) (X : Type) [Finite X] [Nonempty X],
    val (Layout.wire s t X) (wire X ℂ) = d s t * bits X
  add : ∀ {X : Type} [Finite X] (L : Layout S X) {T U : X → ℂ},
    T ≠ 0 → U ≠ 0 → T + U ≠ 0 → val L (T + U) ≤ max (val L T) (val L U) + penalty

class PriceGeometry : Prop where
  laws {S : Type} [Finite S] [Nonempty S] (P : LogPrice S) : WireLaws P.d

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
