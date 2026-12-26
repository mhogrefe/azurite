/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Groups/VecSpan.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.LinearAlgebra.SpanMap
import Azurite.Theory.Schanuel.Geo.QC.BaseChangeRank
public import Azurite.Theory.Schanuel.Geo.QC.BaseChangeExact
public import Mathlib.Algebra.Module.Submodule.Invariant
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Azurite.Theory.Schanuel.Groups.RSys.Matrix
public import Azurite.Theory.Schanuel.Groups.Affine.Defs

set_option linter.all false -- as in the upstream build

/-!
# Vector subspaces in coordinates and extension of scalars

`Groups.vecSpan σ S` extends a subspace via a field homomorphism.
We use column vectors to go with the matrix API.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix
open Function (Injective)

variable {n m : Type*}
variable {K L F : Type*} [Field K] [Field L] [Field F]
variable (σ : K →+* L) (τ : L →+* F)

/-- Coefficient map on column vectors. -/
def vecMap : (n → K) →ₛₗ[σ] (n → L) where
  toFun v := σ ∘ v
  map_add' _ _ := funext fun _ => map_add σ _ _
  map_smul' _ _ := funext fun _ => map_mul σ _ _

@[simp]
lemma vecMap_apply (v : n → K) (i) : vecMap σ v i = σ (v i) := rfl

lemma vecMap_mulVec [Fintype n] (A : Matrix m n K) (v : n → K) :
    vecMap σ (A *ᵥ v) = A.map σ *ᵥ vecMap σ v :=
  funext (σ.map_mulVec A v)

lemma isBC_vecMap [Finite n] : IsBC σ (vecMap (n := n) σ) :=
  IsBC.pi fun _ => IsBC.ringHom σ

/-- Extend a coordinate subspace along a field homomorphism. -/
def vecSpan (S : Submodule K (n → K)) : Submodule L (n → L) :=
  S.spanMap (vecMap σ)

/-- Descent (inverse image) of a coordinate subspace. -/
def vecLift (T : Submodule L (n → L)) : Submodule K (n → K) :=
  T.comap (vecMap σ)

lemma mem_vecSpan_of_mem {S : Submodule K (n → K)} {v} (hv : v ∈ S) :
    vecMap σ v ∈ vecSpan σ S :=
  Submodule.mem_spanMap_of_mem _ hv

lemma gc_vecSpan_vecLift :
    GaloisConnection (vecSpan (n := n) σ) (vecLift σ) :=
  Submodule.gc_spanMap_comap _

lemma vecSpan_mono : Monotone (vecSpan (n := n) σ) :=
  (gc_vecSpan_vecLift σ).monotone_l

variable (S : Submodule K (n → K)) (T : Submodule L (n → L))

section

variable [Finite n]

lemma isBC_vecSpan :
    IsBC σ (fun v : S =>
      (⟨vecMap σ v, mem_vecSpan_of_mem _ v.prop⟩ : vecSpan σ S)) :=
  (isBC_vecMap σ).restrict_spanMap S

lemma finrank_vecSpan : Module.finrank L (vecSpan σ S) = Module.finrank K S :=
  (isBC_vecSpan σ S).finrank_eq

end

/-! ## Interaction with matrices -/

variable [Fintype n] (A : Matrix m n K)

lemma vecSpan_comap [Finite m] (U : Submodule K (m → K)) :
    vecSpan σ (U.comap A.mulVecLin) =
      (vecSpan σ U).comap (A.map σ).mulVecLin :=
  (isBC_vecMap σ).spanMap_comap (isBC_vecMap σ)
    (fun x => (vecMap_mulVec σ A x).symm) _

lemma vecSpan_ker [Finite m] :
    vecSpan σ (LinearMap.ker A.mulVecLin) = LinearMap.ker (A.map σ).mulVecLin :=
  (isBC_vecMap σ).spanMap_ker (isBC_vecMap σ) (fun x => (vecMap_mulVec σ A x).symm)

end OAI.NumberTheory.Transcendence.Groups
