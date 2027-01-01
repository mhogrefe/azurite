/-
Copyright © 2027 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Geo/QC/BaseChangeExact.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Geo.QC.BaseChange
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.Algebra.FiveLemma
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod

set_option linter.all false -- as in the upstream build

/-!
# Exact sequences and scalar extension

Five lemma, cokernels and friends in terms of `IsBC`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.IsBC

open Function TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S]
variable {M₁ M₂ M₃ M₄ M₅ : Type*} {N₁ N₂ N₃ N₄ N₅ : Type*}
variable [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃] [AddCommGroup M₄] [AddCommGroup M₅]
variable [AddCommGroup N₁] [AddCommGroup N₂] [AddCommGroup N₃] [AddCommGroup N₄] [AddCommGroup N₅]
variable [Module R M₁] [Module R M₂] [Module R M₃] [Module R M₄] [Module R M₅]
variable [Module S N₁] [Module S N₂] [Module S N₃] [Module S N₄] [Module S N₅]

section Algebra
variable [Algebra R S]

private def extend (f : M₁ →ₛₗ[algebraMap R S] N₁) : S ⊗[R] M₁ →ₗ[S] N₁ :=
  (tensor R S M₁).lift f

private theorem iff_extend (f : M₁ →ₛₗ[algebraMap R S] N₁) :
    IsBC (algebraMap R S) f ↔ Bijective (extend f) :=
  (tensor R S M₁).iff_lift_bijective f

private theorem extend_square {i₁ : M₁ →ₛₗ[algebraMap R S] N₁}
    {i₂ : M₂ →ₛₗ[algebraMap R S] N₂}
    {f₁ : M₁ →ₗ[R] M₂} {g₁ : N₁ →ₗ[S] N₂} (comm : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) :
    g₁.comp (extend i₁) = (extend i₂).comp (f₁.baseChange S) := by
  apply (tensor R S M₁).ext
  intro x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mk_apply, LinearMap.baseChange_tmul]
  simpa only [extend, ← mk_apply, lift_apply] using comm x

end Algebra

variable {σ : R →+* S}

section
variable (f₁ : M₁ →ₗ[R] M₂) (f₂ : M₂ →ₗ[R] M₃) (f₃ : M₃ →ₗ[R] M₄) (f₄ : M₄ →ₗ[R] M₅)
variable (g₁ : N₁ →ₗ[S] N₂) (g₂ : N₂ →ₗ[S] N₃) (g₃ : N₃ →ₗ[S] N₄) (g₄ : N₄ →ₗ[S] N₅)
variable (i₁ : M₁ →ₛₗ[σ] N₁) (i₂ : M₂ →ₛₗ[σ] N₂) (i₃ : M₃ →ₛₗ[σ] N₃)
variable (i₄ : M₄ →ₛₗ[σ] N₄) (i₅ : M₅ →ₛₗ[σ] N₅)

theorem of_right_exact
    (sq₁ : ∀ x, g₁ (i₁ x) = i₂ (f₁ x)) (sq₂ : ∀ x, g₂ (i₂ x) = i₃ (f₂ x))
    (u : Exact f₁ f₂) (su : Surjective f₂) (v : Exact g₁ g₂) (sv : Surjective g₂)
    (bc₁ : IsBC σ i₁) (bc₂ : IsBC σ i₂) :
    IsBC σ i₃ := by
  let := σ.toAlgebra
  apply (iff_extend i₃).mpr
  exact LinearMap.bijective_of_surjective_of_bijective_of_right_exact
    (f₁.baseChange S) (f₂.baseChange S) g₁ g₂
    (extend i₁) (extend i₂) (extend i₃)
    (extend_square sq₁) (extend_square sq₂) (lTensor_exact S u su) v
    ((iff_extend i₁).mp bc₁).2 ((iff_extend i₂).mp bc₂)
    (LinearMap.baseChange_surjective S su) sv

end

section Basis
variable {ι : Type*} {i : M₁ → N₁}

/-- Transport a basis across scalar extension. -/
def basis (h : IsBC σ i) (b : Module.Basis ι R M₁) : Module.Basis ι S N₁ :=
  letI := σ.toAlgebra
  (b.baseChange S).map (equiv (show IsBC (algebraMap R S) i from h))

@[simp] theorem basis_apply (h : IsBC σ i) (b : Module.Basis ι R M₁) (j : ι) :
    h.basis b j = i (b j) := by
  let := σ.toAlgebra
  have H : IsBC (algebraMap R S) i := h
  change (b.baseChange S).map H.equiv j = _
  simp

theorem of_basis (b : Module.Basis ι R M₁) (c : Module.Basis ι S N₁)
    (i : M₁ →ₛₗ[σ] N₁) (h : ∀ j, i (b j) = c j) : IsBC σ i := by
  let := σ.toAlgebra
  let e := (b.baseChange S).equiv c (Equiv.refl ι)
  have heq : extend i = e.toLinearMap := by
    apply (b.baseChange S).ext
    intro j
    have he : e.toLinearMap (b.baseChange S j) = c j := Module.Basis.equiv_apply _ _ _ _
    rw [he, Module.Basis.baseChange_apply, ← h]
    exact (tensor R S M₁).lift_apply i _
  apply (iff_extend i).mpr
  rw [heq]
  exact e.bijective

theorem finsupp (σ : R →+* S) (ι : Type*) :
    IsBC σ (Finsupp.mapRange (α := ι) σ (map_zero σ)) := by
  let f : R →ₛₗ[σ] S := (ringHom σ).linearMap
  apply of_basis Finsupp.basisSingleOne Finsupp.basisSingleOne (Finsupp.mapRange.linearMap f)
  intro j
  simp [f]

theorem pi [Finite ι] {M N : ι → Type*}
    [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)]
    [∀ j, AddCommGroup (N j)] [∀ j, Module S (N j)]
    {f : ∀ j, M j → N j} (h : ∀ j, IsBC σ (f j)) :
    IsBC σ (fun (x : ∀ j, M j) j => f j (x j)) := by
  classical
  let := Fintype.ofFinite ι
  let := σ.toAlgebra
  have H : ∀ j, IsBC (algebraMap R S) (f j) := h
  apply of_equiv ((piRight R S S M).trans (LinearEquiv.piCongrRight (fun j => (H j).equiv)))
  intro x
  ext j
  simp [piRight_apply]

end Basis

end OAI.NumberTheory.Transcendence.IsBC
