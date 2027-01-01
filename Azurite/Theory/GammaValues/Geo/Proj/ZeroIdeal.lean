/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Geo/Proj/ZeroIdeal.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.GammaValues.Geo.Proj.VectorLine
public import Azurite.Theory.GammaValues.Geo.Proj.Polynomial
public import Azurite.Theory.GammaValues.Geo.Ideal.Basic
import Azurite.Theory.GammaValues.Geo.Ideal.Line
import Azurite.Theory.GammaValues.Geo.Proj.Equations

set_option linter.all false -- as in the upstream build

/-!
# Zero locus in projective space

A family of homogeneous equations induces an ideal sheaf. Use
`(zeroIdeal p h).subscheme` for the corresponding closed subscheme.
-/

public section
noncomputable section

open OAI.NumberTheory.ZetaValues CategoryTheory Limits

namespace AlgebraicGeometry.PSpace

variable {ι R : Type} [CommRing R] {κ : Sort*}

local notation "P" => Sp R ⨯ PSpace ι

variable (p : κ → MvPolynomial ι R) (h : ∀ i, ∃ d, (p i).IsHomogeneous d)

include h in
theorem exists_zeroIdeal :
    ∃ I : (P).IdealSheafData, ∀ x, I.stalk x = Ideal.span (Set.range fun i => poly (p i) x) := by
  choose I hI using fun i =>
    Scheme.IdealSheafData.exists_ideal_line (reg_poly (h i).choose_spec)
  refine ⟨⨆ i, I i, fun x => ?_⟩
  simp only [Scheme.IdealSheafData.stalk_iSup, hI]
  exact Submodule.span_range_eq_iSup.symm

def zeroIdeal (h : ∀ i, ∃ d, (p i).IsHomogeneous d) : (P).IdealSheafData :=
  (exists_zeroIdeal p h).choose

theorem stalk_zeroIdeal (x) :
    (zeroIdeal p h).stalk x = Ideal.span (Set.range fun i => poly (p i) x) :=
  (exists_zeroIdeal p h).choose_spec x

variable {T : Scheme.{0}}

theorem zeroIdeal_le_ker_iff (g : T ⟶ P) :
    zeroIdeal p h ≤ g.ker ↔ ∀ i, g.rawMap (poly (p i)) = 0 := by
  rw [g.le_ker_iff_stalk]
  simp only [stalk_zeroIdeal, Ideal.span_le, Set.range_subset_iff]
  exact ⟨fun a i => funext fun x => a x i, fun a x i => congrFun (a i) x⟩

theorem rawMap_subschemeι_poly (i : κ) :
    (zeroIdeal p h).subschemeι.rawMap (poly (p i)) = 0 :=
  (zeroIdeal_le_ker_iff ..).mp (zeroIdeal p h).ker_subschemeι.ge i

theorem lift_zeroIdeal_iff (g : T ⟶ P) :
    (∃ a, a ≫ (zeroIdeal p h).subschemeι = g) ↔
      ∀ i, g.rawMap (poly (p i)) = 0 := by
  rw [← zeroIdeal_le_ker_iff p h]
  refine ⟨?_, fun a => ⟨_, IsClosedImmersion.lift_fac _ _
    ((zeroIdeal p h).ker_subschemeι.le.trans a)⟩⟩
  rintro ⟨a, rfl⟩
  simpa only [Scheme.IdealSheafData.ker_subschemeι] using a.le_ker_comp (zeroIdeal p h).subschemeι

variable {A : Type} [CommRing A]

theorem Rep.mem_range_zeroIdeal_iff {x : (P).pt A} {v}
    (hx : Rep ((prod.snd : P ⟶ _).pt x) v) :
    x ∈ Set.range (zeroIdeal p h).subschemeι.pt ↔
      ∀ i, MvPolynomial.eval₂Hom ((prod.fst : P ⟶ _).pt x).toRingHom v (p i) = 0 := by
  refine Iff.trans ?_ ((lift_zeroIdeal_iff p h x.hom).trans ?_)
  · exact ⟨fun ⟨y, hy⟩ => ⟨y.hom, congrArg Scheme.pt.hom hy⟩,
      fun ⟨a, ha⟩ => ⟨⟨a⟩, Scheme.pt.ext ha⟩⟩
  · exact forall_congr' fun i => hx.rawMap_poly_eq_zero_iff (h i).choose_spec

theorem stalk_comap_zeroIdeal (g : T ⟶ P) (x : T) :
    ((zeroIdeal p h).comap g).stalk x =
      Ideal.span (Set.range fun i => g.rawMap (poly (p i)) x) := by
  rw [Scheme.IdealSheafData.stalk_comap, stalk_zeroIdeal, Ideal.map_span,
    ← Set.range_comp]
  rfl

theorem zeroIdeal_map (b : R →+* A) (q : κ → MvPolynomial ι A)
    (hq : ∀ i, ∃ d, (q i).IsHomogeneous d)
    (he : ∀ i, MvPolynomial.map b (p i) = q i) :
    zeroIdeal q hq = (zeroIdeal p h).comap (prod.map (Sp.map b) (𝟙 _)) := by
  refine Scheme.IdealSheafData.ext_stalk fun x => ?_
  rw [stalk_zeroIdeal, stalk_comap_zeroIdeal]
  simp only [← he, poly_map]

end AlgebraicGeometry.PSpace
