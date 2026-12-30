/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Exponential/CM/Classify.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.GammaValues.Exponential.CM.Rectangle
public import Azurite.Theory.GammaValues.Exponential.CM.Obstruction

import Azurite.Theory.GammaValues.Exponential.CharBasic
import Azurite.Theory.GammaValues.Arith.Scale.Quotient

set_option linter.all false -- as in the upstream build

/-!
# Classifying CM monomials

Assembly step: CM relations + giant obstruction ⇒ CM theory
(with CM conjugation).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ZetaValues.Exponential

open Matrix Module MClass CMTorus Groups

lemma CharObstruction.eq_one_of_class {n : Type} [Fintype n] [DecidableEq n]
    {H : Subgroup (GL n ℂ)} {p : H} (hp : CharObstruction H p)
    (χ : H →* ℂˣ) (hr : Regular χ) (hq : RationalOn qbar χ)
    (hz : mclass (χ p) = 0) : χ = 1 := by
  obtain ⟨s⟩ : Nonempty Arith.Scale := inferInstance
  have ha : IsRationalPoint qbar (χ p) :=
    isRationalPoint_units_iff.mpr (fun _ h => h ⟨_, mclass_eq_zero.mp hz⟩)
  have ht := hr.mapsTo_zClosureOver_on hq (hp.definedOver s)
    (Set.mapsTo_singleton.mpr (Set.mem_singleton (χ p)))
  rw [Set.image_singleton, hp.generic s] at ht
  have h (x) : χ x = χ p :=
    zClosureOver_minimal Set.Subset.rfl zClosed_singleton
      (definedOver_singleton_iff.mpr ha) (ht (x := x) x.property)
  exact MonoidHom.ext (fun x => (h x).trans ((h 1).symm.trans (map_one _)))

variable [CMFacts]

lemma GiantObstruction.realizes (hg : GiantObstruction)
    {v : CMValues} (hv : v.Genuine) (G : GiantField) :
    ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (b : Basis n ℚ G.K) (p : torus b),
      v.Realizes G b p ∧ CharObstruction (torus b) p := by
  obtain ⟨D, hd⟩ := CMFacts.exists_data G.giant
  obtain ⟨_, _, _, b, P, ho, he⟩ := hg G D hd
  obtain ⟨p, ha, hp⟩ := v.exists_realizes G b P (fun x => by
    obtain ⟨z, hz⟩ := CMFacts.exists_eigenperiod D x
    rw [hv hd hz]
    exact he _ _ hz)
  exact ⟨_, _, _, _, _, hp, ho p ha⟩

theorem CMTheory.assemblyStep (rel : CMRelations) (giant : GiantObstruction)
    (star : CMConjugation) : CMTheory := by
  obtain ⟨v, hv⟩ := rel
  refine ⟨hv.exists_label (fun G l => ?_), fun h => star _ h, fun s hs => ?_⟩
  · obtain ⟨_, _, _, _, _, hp, ho⟩ := giant.realizes hv G
    exact hp.zero_snd ho.eq_one_of_class
  · rw [← hv.space_eq] at hs
    obtain ⟨G, hG⟩ := v.capture_space (fun x : s => x.val) (fun x => hs _ x.property)
    obtain ⟨_, _, _, b, _, hp, ho⟩ := giant.realizes hv G
    refine ⟨_, _, _, _, _, zClosed_torus b, G.zConnected_torus b, definedOver_torus b,
      ho, fun x hx => ?_⟩
    obtain ⟨_, hl⟩ := hG ⟨x,hx⟩
    exact hp.character hl

end OAI.NumberTheory.ZetaValues.Exponential
