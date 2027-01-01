/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Geo/An/AffSpace.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.GammaValues.Geo.An.Affine
public import Azurite.Theory.GammaValues.Geo.Point.AffSpace
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Convex.Contractible

set_option linter.all false -- as in the upstream build

/-! # Analytification of affine space in SFT -/

@[expose] public section

noncomputable section

namespace AlgebraicGeometry.SFT

variable {S : Scheme.{0}}

/-- Analytic affine space identifies with complex coordinate space. -/
abbrev affSpacePtHomeo (n : Type) [Finite n] (s : S.pt ℂ) :
    (affSpace n S).pt s ≃ₜ (n → ℂ) :=
  AffineSpace.anHomeomorph n s

lemma contractibleSpace_affSpace (n : Type) [Finite n] (s : S.pt ℂ) :
    ContractibleSpace ((affSpace n S).pt s) :=
  (affSpacePtHomeo n s).contractibleSpace

end AlgebraicGeometry.SFT
