/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/MixedTate/Elliptic/CM.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Shared.TatePeriod
public import Azurite.Theory.GammaValues.MixedTate.AV.LieMap
public import Azurite.Theory.GammaValues.MixedTate.Elliptic.EllipticSpec
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic

set_option linter.all false -- as in the upstream build

/-!
# Normalization property for CM elliptic holomorphic periods: interface

A nonzero period, on Lie with respect to an algebraic coordinate, scales
E₄ and E₆ at an imaginary quadratic argument to algebraic numbers.
-/

@[expose] public section

open UpperHalfPlane ModularForm

namespace OAI.NumberTheory.ZetaValues.MixedTate.Elliptic

class CMNormalization : Prop where
  normalize {A} (h : EllipticCurve A) (hCM : ¬ NonCM A)
    (v : A.ratLie) (hv : v ≠ 0) (p : ℂ) (hp : p ≠ 0)
    (hl : p • A.extend fiber v ∈ A.lattice fiber) :
    ∃ τ : ℍ, (minpoly ℚ (τ : ℂ)).natDegree = 2 ∧
      E₄ τ / (p / tatePeriod)^4 ∈ qbar ∧ E₆ τ / (p / tatePeriod)^6 ∈ qbar

end OAI.NumberTheory.ZetaValues.MixedTate.Elliptic
