/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Exponential/Peak/Geometry.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.GammaValues.Exponential.Peak.Basic
public import Azurite.Theory.GammaValues.Exponential.Peak.Coverage
public import Azurite.Theory.GammaValues.MixedTate.AV.NF
public import Azurite.Theory.GammaValues.MixedTate.AV.Geom
public import Azurite.Theory.GammaValues.MixedTate.AV.Exp
import Azurite.Theory.GammaValues.MixedTate.AV.FieldDescent
import Azurite.Theory.GammaValues.MixedTate.AV.BasePeriod
import Azurite.Theory.GammaValues.MixedTate.AV.CoverageDimension

set_option linter.all false -- as in the upstream build

/-!
# Peak geometry from algebraic group theory
-/

@[expose] public section

namespace OAI.NumberTheory.ZetaValues.Exponential

open AlgebraicGeometry CategoryTheory AGp

theorem PeakGeometry.assemblyStep [ExpTheory] : PeakGeometry where
  of_good h := {
    isExp := exp_isExp _ _
    exp_surj := h.exp_surjective _
    free := inferInstance
    finite := inferInstance
    division := fun a b h => exists_map_of_division _ Peak.bar_complex a b h
    geom_good := h.baseChange _
    geom_exp := fun v => Cart.pt_exp _ _ v
  }

namespace Peak

variable {G H : AGp (Sp qbar)}

lemma Shape.iso (h : Shape G) (e : H ≅ G) : Shape H := by
  obtain ⟨V, T, A, hV, hT, hA, i, p, hp⟩ := h
  exact ⟨_, _, _, hV, hT, hA, _, _, hp.of_cart
    ((Cart.id _).comm_liftMap (Cart.ofIso e) i)
    ((Cart.ofIso e).comm_liftMap (Cart.id _) p)⟩

lemma Shape.good [GeometryTheory] (h : Shape G) : G.Good := by
  obtain ⟨_, _, _, hV, hT, hA, _, _, hp⟩ := h
  exact hp.good (hV.good.prod hT.good) hA.toGood

end Peak

theorem PeakCoverage.assemblyStep [GeometryTheory] [ExpTheory] [NFTheory] :
    PeakCoverage where
  good h := Cart.desc_good (AGp.cart _ _) h.good
  model G hs _ j hb := by
    obtain ⟨K, hk, h⟩ := NFTheory.desc_marks hs.good j
    refine ⟨K, hk, fun L _ hL => ?_⟩
    obtain ⟨H, b, j', _, e⟩ := h L hL
    exact ⟨H, b, j', e, hs.iso ((H.cart _).iso b),
      (b.bijective_comparison_iff Peak.geom_fiber e).mp hb⟩

end OAI.NumberTheory.ZetaValues.Exponential
