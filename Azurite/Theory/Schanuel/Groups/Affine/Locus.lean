/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Groups/Affine/Locus.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Azurite.Theory.Schanuel.Fields.Automorphism
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Ring.Hom.InjSurj

set_option linter.all false -- as in the upstream build

/-!
# Conjugate embeddings

Any two embeddings of a finite type K-algebra into ℂ differ by an automorphism of ℂ over K.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Cardinal

variable {K : Type} [Field K]

/-- OAI.NumberTheory.Transcendence degree is unchanged on passing to fractions. -/
theorem trdeg_fractions (K A L : Type) [Field K] [CommRing A] [IsDomain A] [Field L]
    [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L] :
    Algebra.trdeg K L = Algebra.trdeg K A := by
  have : Algebra.IsAlgebraic A L := IsLocalization.isAlgebraic L (nonZeroDivisors A)
  exact (trdeg_add_eq K A).symm.trans (by rw [trdeg_eq_zero (R := A), add_zero])

variable [Algebra K ℂ]
variable {A : Type} [CommRing A] [Algebra K A]

private theorem conjugate_field {L : Type} [Field L] [Algebra K L]
    (f g : L →ₐ[K] ℂ) (h : Algebra.trdeg K L < ℵ₀) :
    ∃ σ : ℂ ≃ₐ[K] ℂ, ∀ a, σ (f a) = g a := by
  obtain ⟨σ,hσ⟩ := Fields.exists_extend (g.comp f.equivFieldRange.symm.toAlgHom)
    (.inl (f.equivFieldRange.trdeg_eq.symm.trans_lt h))
  refine ⟨σ, fun a => (hσ (f.equivFieldRange a)).trans ?_⟩
  exact congrArg g (f.equivFieldRange.symm_apply_apply a)

/-- Any two embeddings of a finite type K-algebra into ℂ are conjugate. -/
theorem conjugate_embeddings [Algebra.FiniteType K A] {f g : A →ₐ[K] ℂ}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ σ : ℂ ≃ₐ[K] ℂ, ∀ a, σ (f a) = g a := by
  have : IsDomain A := Function.Injective.isDomain f hf
  obtain ⟨σ,hσ⟩ := conjugate_field (L := FractionRing A)
    (IsFractionRing.liftAlgHom hf) (IsFractionRing.liftAlgHom hg)
    ((trdeg_fractions K A _).trans_lt trdeg_lt_aleph0_of_finiteType)
  refine ⟨σ, fun a => ?_⟩
  have h := hσ (algebraMap A (FractionRing A) a)
  rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap,
      IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap] at h
  exact h

end OAI.NumberTheory.Transcendence.Groups
