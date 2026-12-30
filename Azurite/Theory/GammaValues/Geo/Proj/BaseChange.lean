/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Geo/Proj/BaseChange.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.GammaValues.Geo.Proj.Defs

set_option linter.all false -- as in the upstream build

/-! # Base-changing projective and quasi-projective morphisms -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

variable {X Y S X' S' : Scheme.{0}}

section BaseChange

variable {f : X ⟶ S} {f' : X' ⟶ S'} {a : X' ⟶ X} {b : S' ⟶ S}

lemma isPullback_prodLift_of_isPullback (sq : IsPullback a f' f b) (g : X ⟶ Y) :
    IsPullback a (prod.lift f' (a ≫ g)) (prod.lift f g) (prod.map b (𝟙 Y)) := by
  refine IsPullback.of_bot (v₂₁ := prod.fst) (v₂₂ := prod.fst) (h₃₁ := b) ?_ ?_ ?_
  · rw [prod.lift_fst, prod.lift_fst]; exact sq
  · ext <;> simp [sq.w]
  · refine IsPullback.of_right ?_ (prod.map_fst ..) (IsPullback.of_hasBinaryProduct' S Y).flip
    rw [prod.map_snd, Category.comp_id, terminal.comp_from]
    exact (IsPullback.of_hasBinaryProduct' S' Y).flip

lemma IsProjective.of_isPullback (sq : IsPullback a f' f b)
    (h : IsProjective f) : IsProjective f' where
  embedding := by
    obtain ⟨ι, _, g, hg⟩ := h.embedding
    exact ⟨ι, ‹_›, a ≫ g, MorphismProperty.of_isPullback
      (isPullback_prodLift_of_isPullback sq g) hg⟩

lemma IsQuasiProjective.of_isPullback (sq : IsPullback a f' f b)
    (h : IsQuasiProjective f) : IsQuasiProjective f' where
  embedding := by
    obtain ⟨ι, _, g, hg⟩ := h.embedding
    exact ⟨ι, ‹_›, a ≫ g, MorphismProperty.of_isPullback
      (isPullback_prodLift_of_isPullback sq g) hg⟩
  quasiCompact := MorphismProperty.of_isPullback sq h.quasiCompact

instance : MorphismProperty.IsStableUnderBaseChange @IsProjective :=
  ⟨IsProjective.of_isPullback⟩

instance : MorphismProperty.IsStableUnderBaseChange @IsQuasiProjective :=
  ⟨IsQuasiProjective.of_isPullback⟩

instance [IsProjective f] : IsProjective (pullback.snd f b) :=
  IsProjective.of_isPullback (IsPullback.of_hasPullback f b) ‹IsProjective f›

instance [IsProjective f] : IsProjective (pullback.fst b f) :=
  IsProjective.of_isPullback (IsPullback.of_hasPullback b f).flip ‹IsProjective f›

instance [IsQuasiProjective f] : IsQuasiProjective (pullback.snd f b) :=
  IsQuasiProjective.of_isPullback (IsPullback.of_hasPullback f b) ‹IsQuasiProjective f›

instance [IsQuasiProjective f] : IsQuasiProjective (pullback.fst b f) :=
  IsQuasiProjective.of_isPullback (IsPullback.of_hasPullback b f).flip ‹IsQuasiProjective f›

end BaseChange

variable (f : X ⟶ Y) (g : Y ⟶ S)

lemma IsQuasiProjective.of_comp [QuasiSeparated g] [h : IsQuasiProjective (f ≫ g)] :
    IsQuasiProjective f where
  embedding := by
    obtain ⟨ι, _, u, hu⟩ := h.embedding
    have : IsImmersion (prod.lift f u ≫ prod.map g (𝟙 _)) := by
      convert hu using 1
      ext <;> simp
    exact ⟨ι, ‹_›, u, IsImmersion.of_comp _ (prod.map g (𝟙 _))⟩
  quasiCompact :=
    letI := h.quasiCompact
    QuasiCompact.of_comp f g

lemma IsProjective.of_comp [IsSeparated g] [IsProjective (f ≫ g)] :
    IsProjective f := by
  obtain ⟨hq, hp⟩ := (isProjective_iff (f ≫ g)).mp inferInstance
  exact (isProjective_iff f).mpr
    ⟨IsQuasiProjective.of_comp f g, IsProper.of_comp f g⟩

lemma IsQuasiProjective.comp_isImmersion [IsImmersion f] [QuasiCompact f]
    [h : IsQuasiProjective g] : IsQuasiProjective (f ≫ g) where
  embedding := by
    obtain ⟨ι, _, u, hu⟩ := h.embedding
    refine ⟨ι, ‹_›, f ≫ u, ?_⟩
    rw [← prod.comp_lift]
    infer_instance
  quasiCompact :=
    letI := h.quasiCompact
    inferInstance

lemma IsProjective.comp_isClosedImmersion [IsClosedImmersion f]
    [h : IsProjective g] : IsProjective (f ≫ g) where
  embedding := by
    obtain ⟨ι, _, u, hu⟩ := h.embedding
    refine ⟨ι, ‹_›, f ≫ u, ?_⟩
    rw [← prod.comp_lift]
    infer_instance

end AlgebraicGeometry
