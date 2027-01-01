/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Deep/ProjectiveLine/Induction.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Azurite.Theory.OddZeta.Geo.Point.SFT
public import Azurite.Theory.GammaValues.Geo.Proj.Defs

set_option linter.all false -- as in the upstream build

/-!
# Reduction to smooth projective varieties

We set up a geometry-only induction useful for comparisons of cohomology
theories (P1). Roughly: a comparison for ordinary cohomology on smooth
projective varieties propagates to all varieties, assuming each side
satisfies affine line homotopy invariance and excision (Nisnevich and
proper). We formulate this at the level of predicates on **morphisms**,
e.g. “comparison holds on the mapping cone”.

This file contains the interface and not the proof.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace AlgebraicGeometry

universe u

variable {Z X Y : Scheme.{u}}

/-- Pointwise excision condition: `f` is bijective away from `i`, tested on
points over arbitrary fields. -/
def ExcisionOnPoints (i : Z ⟶ X) (f : Y ⟶ X) : Prop :=
  ∀ {K : Type u} [Field K] (x : X.pt K), x ∉ Set.range i.pt → ∃! y, f.pt y = x

/-- Generalized abstract blowup. -/
structure IsProperExcision (i : Z ⟶ X) (f : Y ⟶ X) : Prop where
  closed : IsClosedImmersion i
  proper : IsProper f
  lifts : ExcisionOnPoints i f

/-- Pair underlying a Nisnevich excision square. -/
structure IsNisExcision (i : Z ⟶ X) (f : Y ⟶ X) : Prop where
  openImm : IsOpenImmersion i
  etale : Etale f
  lifts : ExcisionOnPoints i f

/-- Pair underlying an open cover square. -/
structure IsOpenExcision (i : Z ⟶ X) (f : Y ⟶ X) : Prop where
  left : IsOpenImmersion i
  right : IsOpenImmersion f
  lifts : ExcisionOnPoints i f

/-- Pair for proper or Nisnevich excision. -/
def IsExcision (i : Z ⟶ X) (f : Y ⟶ X) : Prop :=
  IsProperExcision i f ∨ IsNisExcision i f

/-- Pair for proper or open excision. -/
def IsMVExcision (i : Z ⟶ X) (f : Y ⟶ X) : Prop :=
  IsProperExcision i f ∨ IsOpenExcision i f

variable {i : Z ⟶ X} {f : Y ⟶ X}

theorem IsOpenExcision.isNisExcision (h : IsOpenExcision i f) : IsNisExcision i f := by
  have := h.right
  exact ⟨h.left, inferInstance, h.lifts⟩

theorem IsMVExcision.isExcision (h : IsMVExcision i f) : IsExcision i f :=
  Or.imp_right IsOpenExcision.isNisExcision h

end AlgebraicGeometry

namespace OAI.NumberTheory.ZetaValues

open AlgebraicGeometry

/-- Hypotheses for induction on pairs. -/
structure SchFTInductionHyp {K : Type} [Field K]
    (P : MorphismProperty (SchFT K)) : Prop where
  isom {X Y} (f : X ⟶ Y) : IsIso f → P f
  twoThree : P.HasTwoOutOfThreeProperty
  /-- `P(Z→X) ↔ P(Z ×ₓ Y → Y)` under the excision condition for
  `(i : Z → X, f : Y → X)`. -/
  excision {Z X Y W : SchFT K}
    (i : Z ⟶ X) (f : Y ⟶ X) (g : W ⟶ Z) (j : W ⟶ Y) :
    IsExcision i.hom f.hom → IsPullback g.hom j.hom i.hom f.hom → (P i ↔ P j)
  homotopy {X Y : SchFT K} (f : X ⟶ Y) (e : X.X ≅ 𝔸(Unit; Y.X)) :
    e.hom ≫ 𝔸(Unit; Y.X) ↘ Y.X = f.hom → P f
  projective {X Y : SchFT K} (f : X ⟶ Y) :
    IsEmpty X.X → IsProjective Y.π → Smooth Y.π → P f

/-- Over fields of characteristic zero all morphisms of separated finite
type schemes are generated under two-out-of-three and excision by
isomorphisms, affine line projections, and maps from the empty scheme into
smooth projective schemes. -/
class SchFTInduction : Prop where
  complete {K : Type} [Field K] [CharZero K] (P : MorphismProperty (SchFT K)) :
    SchFTInductionHyp P → ∀ {X Y} (f : X ⟶ Y), P f

end OAI.NumberTheory.ZetaValues
