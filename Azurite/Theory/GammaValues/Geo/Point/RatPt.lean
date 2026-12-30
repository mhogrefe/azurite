/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Geo/Point/RatPt.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.GammaValues.Geo.Point.Section

set_option linter.all false -- as in the upstream build

/-! # Rational points on SFT schemes -/

@[expose] public section
noncomputable section

open CategoryTheory
universe u

namespace AlgebraicGeometry.SFT

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B] {X Y : SchFT R}

/-- Send rational points to points on the fibre. -/
def ratMap (X : SchFT R) (p : (Sp R).pt A) (x : X.ratPt) : X.pt p :=
  (x.map p.toRingHom).cast (by simp)

lemma val_ratMap (p : (Sp R).pt A) (x : X.ratPt) :
    (X.ratMap p x).val = x.val.map p.toRingHom := rfl

lemma hom_ratMap (p : (Sp R).pt A) (x : X.ratPt) :
    (X.ratMap p x).val.hom = p.hom ≫ x.val.hom := by
  rw [val_ratMap, Scheme.pt.hom_map, Scheme.pt.toRingHom, Sp.map_pre]

lemma ratMap_sp (ι : R →+* A) (x : X.ratPt) :
    X.ratMap (Sp.pt ι) x = (x.map ι).cast (by simp) :=
  Subtype.ext (by simp [val_ratMap])

@[simp] lemma ratMap_id (x : X.ratPt) : X.ratMap (Sp.pt (.id R)) x = x :=
  Subtype.ext (by simp [val_ratMap])

@[simp] lemma map_ratMap (p : (Sp R).pt A) (σ : A →+* B) (x : X.ratPt) :
    (X.ratMap p x).map σ = X.ratMap (p.map σ) x :=
  Subtype.ext (by simp [val_ratMap])

@[simp] lemma pt_ratMap (p : (Sp R).pt A) (f : X ⟶ Y) (x : X.ratPt) :
    f.pt (X.ratMap p x) = Y.ratMap p (f.pt x) :=
  Subtype.ext (Scheme.pt.pt_map ..)

/-- Alias; prefer `sectionEquiv`. -/
abbrev ratEquiv (X : SchFT R) := X.sectionEquiv

lemma ratEquiv_hom (x : X.ratPt) : (X.ratEquiv x).hom = x.val.hom := rfl

lemma ratEquiv_symm_hom (f : base (Sp R) ⟶ X) :
    (X.ratEquiv.symm f).val.hom = f.hom := rfl

lemma ratEquiv_comp (x : X.ratPt) (f : X ⟶ Y) :
    X.ratEquiv x ≫ f = Y.ratEquiv (f.pt x) := rfl

lemma ratEquiv_pt {p : (Sp R).pt A} (x : X.ratPt) (y : (base (Sp R)).pt p) :
    (X.ratEquiv x).pt y = X.ratMap p x := by
  rw [basePt_unique y]
  exact Subtype.ext (Scheme.pt.ext (hom_ratMap p x).symm)

lemma ratMap_injective {k L : Type u} [Field k] [Field L] (X : SchFT k)
    (p : (Sp k).pt L) : Function.Injective (X.ratMap p) :=
  fun _ _ h => Subtype.ext (Scheme.pt.map_field_injective p.toRingHom (congrArg Subtype.val h))

end AlgebraicGeometry.SFT
