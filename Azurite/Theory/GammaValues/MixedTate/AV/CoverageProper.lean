/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/MixedTate/AV/CoverageProper.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.GammaValues.MixedTate.AV.CoverageGroupObj
public import Azurite.Theory.GammaValues.MixedTate.AV.Motive
import Azurite.Theory.GammaValues.MixedTate.AV.CoverageProjective
import Azurite.Theory.GammaValues.MixedTate.AV.CoverageDimension
import Azurite.Theory.GammaValues.Geo.Smooth.PD
import Mathlib.AlgebraicGeometry.Group.Smooth
import Azurite.Theory.GammaValues.Geo.Smooth.DimensionSmooth

set_option linter.all false -- as in the upstream build

/-!
# Abelian varieties over fields

`AGp.AbVar` agrees with proper geometrically integral group scheme.
See `abVar_iff_of_field` and `covered`.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.ZetaValues.AGp

variable {k : Type} [Field k] (G : AGp (Sp k))

theorem good_iff_of_field : G.Good ↔ GeometricallyIntegral G.alg.π := by
  let : GrpObj (Over.mk G.alg.π) := G.overGrp
  refine ⟨Good.geomIntegral, fun h => ⟨smooth_of_grpObj _, ⟨?_⟩⟩⟩
  intro K _ s Z i p hp
  have : IsIntegral Z := h.1 _ _ _ hp
  infer_instance

theorem abVar_iff_of_field :
    G.AbVar ↔ IsProper G.alg.π ∧ GeometricallyIntegral G.alg.π := by
  refine ⟨fun h => ⟨h.proper, h.toGood.geomIntegral⟩, ?_⟩
  rintro ⟨_,h⟩
  have hg := G.good_iff_of_field.mpr h
  have := hg.smooth
  have := GeometricallyIntegral.isIntegral_of_subsingleton G.alg.π
  refine ⟨hg, Coverage.projective_of_factorial G fun x => ?_⟩
  have := G.alg.π.isRegularLocalRing x
  exact IsRegularLocalRing.uniqueFactorizationMonoid _

/-- Every proper geom. integral group over k comes within scope,
including commutativity. -/
theorem covered (X : Over (Sp k)) [grp : GrpObj X]
    [IsProper X.hom] [GeometricallyIntegral X.hom] :
    ∃ G : AGp (Sp k), G.AbVar ∧ ∃ e : G.over = X, (e ▸ G.overGrp : GrpObj X) = grp := by
  have := isCommMonObj_of_isProper_of_geometricallyIntegral X
  have := isSFT_of_over_field X
  exact ⟨fromCommOver X, (abVar_iff_of_field _).mpr
    (show IsProper X.hom ∧ GeometricallyIntegral X.hom from ⟨inferInstance, inferInstance⟩),
    rfl, overGrp_fromCommOver X⟩

end OAI.NumberTheory.ZetaValues.AGp
