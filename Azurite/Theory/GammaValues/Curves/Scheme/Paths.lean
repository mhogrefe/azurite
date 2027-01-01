/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Curves/Scheme/Paths.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Curves.Basic
public import Azurite.Theory.OddZeta.Curves.AlgebraDefs
public import Azurite.Theory.OddZeta.Geo.An.SolAff
public import Azurite.Theory.GammaValues.Geo.Point.RatPt
public import Azurite.Theory.OddZeta.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Topology.Connected.PathConnected

set_option linter.all false -- as in the upstream build

/-! # Generating paths by curves -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry SFT Topology

namespace OAI.NumberTheory.ZetaValues.Curves

variable {k : Type} [Field k] (ι : k →+* ℂ)
variable {X : SchFT k} {x y : X.ratPt}

/-- Realization of a path class by a smooth affine curve: some path in
the class lifts to the curve, between distinct marked points. -/
def ViaCurve (γ : πpath (X.ratMap (Sp.pt ι) x) (X.ratMap (Sp.pt ι) y)) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra k A) (_ : SmoothCurve k A)
    (f : aff k A ⟶ X) (a b : Sol (.id k) A)
    (δ : Path (a.map ι : Sol ι A) (b.map ι)) (p : Path _ _),
    PathConnectedSpace (Sol ι A) ∧ a ≠ b ∧ f.pt a.affPt = x ∧ f.pt b.affPt = y ∧
    (Path.Homotopic.Quotient.mk p = γ) ∧ (∀ t, f.pt (δ t).affPt = p t)

local notation "iQ" => algebraMap qbar ℂ
local notation "q" => Sp.pt iQ

/-- Path generation by curves: locally (single curve) and globally (composites). -/
class CurvePathGeneration : Prop where
  local_viaCurve (X : SchFT qbar) [Smooth X.π] (z : X.pt q) :
    ∃ U ∈ 𝓝 z, ∀ x y : X.ratPt, ∀ p : Path (X.ratMap q x) (X.ratMap q y),
      Set.range p ⊆ U → ViaCurve iQ (.mk p)
  induction (X : SchFT qbar) [Smooth X.π]
    (P : ∀ x y : X.ratPt, πpath (X.ratMap q x) (X.ratMap q y) → Prop)
    (curve : ∀ x y γ, ViaCurve iQ γ → P x y γ)
    (trans : ∀ x y z γ δ, P x y γ → P y z δ → P x z (γ.trans δ)) :
    ∀ x y γ, P x y γ

end OAI.NumberTheory.ZetaValues.Curves
