/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Deep/Et/Hensel.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.Unramified.LocalStructure

set_option linter.all false -- as in the upstream build

/-!
# Lifting over henselian local rings

We work with Mathlib's `HenselianLocalRing`.
Via local presentations by standard étale algebras, we show smooth algebras
lift residue-field-valued points. In particular multivariate Hensel's lemma
(square system with unit Jacobian).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open IsLocalRing

/-- Strictly henselian local ring. -/
class StrictHenselian (R : Type*) [CommRing R] : Prop extends HenselianLocalRing R where
  sepClosed : IsSepClosed (ResidueField R)

attribute [instance] StrictHenselian.sepClosed

lemma isSepClosed_transfer {K L : Type*} [Field K] [Field L] [IsSepClosed L]
    (e : K ≃+* L) : IsSepClosed K := by
  refine IsSepClosed.of_exists_root K fun p _ hp hs => ?_
  obtain ⟨x, hx⟩ := IsSepClosed.exists_eval₂_eq_zero e.toRingHom p hp.degree_pos.ne' hs
  obtain ⟨y, rfl⟩ := (show Function.Surjective e.toRingHom from e.surjective) x
  rw [Polynomial.eval₂_at_apply, map_eq_zero] at hx
  exact ⟨y, hx⟩

instance (priority := 100) (K : Type*) [Field K] [IsSepClosed K] : StrictHenselian K where
  sepClosed := isSepClosed_transfer
    (RingEquiv.ofBijective (residue K) ⟨(residue K).injective, residue_surjective⟩).symm

namespace Hensel

open Polynomial

variable {R : Type*} [CommRing R] [HenselianLocalRing R]
variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]

section

variable [Algebra A R]

private theorem stdEtale_pair_lift (P : StandardEtalePair A)
    (f : P.Ring →ₐ[A] ResidueField R) :
    ∃ g : P.Ring →ₐ[A] R, (IsScalarTower.toAlgHom A R (ResidueField R)).comp g = f := by
  have h := P.hasMap_X.map f
  obtain ⟨a, ha, ha'⟩ := ((HenselianLocalRing.TFAE R).out 1 2 rfl rfl).mp (show HenselianLocalRing R from ‹_›)
    (P.f.map (algebraMap A R)) (P.monic_f.map _) (f P.X)
    (by rw [aeval_map_algebraMap]; exact h.1)
    (by rw [derivative_map, aeval_map_algebraMap]; exact h.isUnit_derivative_f.ne_zero)
  have ha'' : algebraMap R (ResidueField R) a = f P.X := ha'
  have hmap : P.HasMap a := by
    rw [Polynomial.IsRoot, eval_map_algebraMap] at ha
    refine ⟨ha, IsUnit.of_map (residue R) _ ?_⟩
    rw [← ResidueField.algebraMap_eq, ← aeval_algebraMap_apply, ha'']
    exact h.2
  refine ⟨P.lift a hmap, P.hom_ext ?_⟩
  rw [AlgHom.comp_apply, StandardEtalePair.lift_X]
  exact ha''

private theorem stdEtale_lift [Algebra.IsStandardEtale A S]
    (f : S →ₐ[A] ResidueField R) : ∃ g : S →ₐ[A] R, ∀ s, residue R (g s) = f s := by
  obtain ⟨P⟩ : Nonempty (StandardEtalePresentation A S) := inferInstance
  obtain ⟨g, hg⟩ := stdEtale_pair_lift P.P (f.comp P.equivRing.symm.toAlgHom)
  refine ⟨g.comp P.equivRing.toAlgHom, fun s => ?_⟩
  simpa using DFunLike.congr_fun hg (P.equivRing s)

private theorem changeBase {B : Type*} [CommRing B] [Algebra A B] [Algebra B S]
    [IsScalarTower A B S] [Algebra.IsStandardEtale B S]
    (f : S →ₐ[A] ResidueField R) (g : B →ₐ[A] R)
    (hw : ∀ b, residue R (g b) = f (algebraMap B S b)) :
    ∃ g : S →ₐ[A] R, ∀ s, residue R (g s) = f s := by
  let := g.toAlgebra
  have : IsScalarTower A B R := .of_algebraMap_eq fun a => (g.commutes a).symm
  let F : S →ₐ[B] ResidueField R :=
    { toRingHom := f.toRingHom
      commutes' := by
        intro b
        rw [IsScalarTower.algebraMap_apply B R (ResidueField R)]
        exact (hw b).symm }
  obtain ⟨g', hg'⟩ := stdEtale_lift F
  exact ⟨g'.restrictScalars A, fun s => hg' s⟩

private theorem mv_surjective {ι : Type*} (f : MvPolynomial ι A →ₐ[A] ResidueField R) :
    ∃ g : MvPolynomial ι A →ₐ[A] R, ∀ p, residue R (g p) = f p := by
  choose r hr using fun i => residue_surjective (f (MvPolynomial.X i))
  have h : (IsScalarTower.toAlgHom A R (ResidueField R)).comp (MvPolynomial.aeval r) = f := by
    ext i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
    exact hr i
  exact ⟨MvPolynomial.aeval r, DFunLike.congr_fun h⟩

/-- Smooth algebras lift points valued in the residue field of a henselian local ring. -/
theorem smooth_lift [Algebra.Smooth A S] (f : S →ₐ[A] ResidueField R) :
    ∃ g : S →ₐ[A] R, ∀ s, residue R (g s) = f s := by
  have := RingHom.ker_isPrime f.toRingHom
  obtain ⟨x, hx, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := A) (p := RingHom.ker f.toRingHom)
  have hx : IsUnit (f x) := isUnit_iff_ne_zero.mpr hx
  let f' : Localization.Away x →ₐ[A] ResidueField R := IsLocalization.Away.liftAlgHom x hx
  obtain ⟨g, hg⟩ := mv_surjective
    (f'.comp (IsScalarTower.toAlgHom A (MvPolynomial (Fin n) A) _))
  obtain ⟨g', hg'⟩ := changeBase f' g hg
  refine ⟨g'.comp (IsScalarTower.toAlgHom ..), fun s => ?_⟩
  rw [AlgHom.comp_apply, hg']
  simp [f']

end

end Hensel

end OAI.NumberTheory.Transcendence
