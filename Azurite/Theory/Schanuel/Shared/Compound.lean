/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Shared/Compound.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Data.Set.PowersetCard
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement

set_option linter.all false -- as in the upstream build

noncomputable section

/- Begin excerpt. -/

namespace OAI.NumberTheory.Transcendence.CauchyBinet

open Matrix Polynomial

variable {R m n : Type*} [CommRing R]
variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem coeff_det_one_add_X_smul_card (M : Matrix n n R) :
    (Matrix.det (1 + (X : R[X]) • M.map C)).coeff (Fintype.card n) = M.det := by
  rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  have hsets : (Finset.univ : Finset n).powersetCard (Fintype.card n) =
      {Finset.univ} := by
    ext s
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_singleton]
    exact Finset.card_eq_iff_eq_univ s
  rw [hsets, Finset.sum_singleton]
  let e : (Finset.univ : Finset n) ≃ n :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Matrix.det_submatrix_equiv_self e M

theorem det_one_add_X_mul_comm (A : Matrix n m R) (B : Matrix m n R) :
    Matrix.det (1 + (X : R[X]) • (A * B).map C) =
      Matrix.det (1 + (X : R[X]) • (B * A).map C) := by
  simpa only [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul] using
    Matrix.det_one_add_mul_comm ((X : R[X]) • A.map C) (B.map C)

theorem det_mul_eq_sum_principal_minors (A : Matrix n m R) (B : Matrix m n R) :
    Matrix.det (A * B) =
      ∑ s ∈ (Finset.univ : Finset m).powersetCard (Fintype.card n),
        Matrix.det ((B * A).submatrix (Subtype.val : s → m) (Subtype.val : s → m)) := by
  rw [← coeff_det_one_add_X_smul_card (A * B), det_one_add_X_mul_comm A B,
    Matrix.coeff_det_one_add_X_smul_eq_sum_minors]

end OAI.NumberTheory.Transcendence.CauchyBinet

/- End excerpt. -/

@[expose] public section

open Set (powersetCard)

variable {m n p R S : Type*} {k l : ℕ}

namespace OAI.NumberTheory.Transcendence

/-- Fixed enumeration, as an equivalence with the subtype. -/
def enumSubEquiv (I : powersetCard m k) : Fin k ≃ (I.val : Finset m) :=
  Fintype.equivOfCardEq (by simp)

/-- Fixed enumeration. -/
def enumSub (I : powersetCard m k) : Fin k ↪ m :=
  (enumSubEquiv I).toEmbedding.trans (Function.Embedding.subtype _)

end OAI.NumberTheory.Transcendence

namespace Matrix

open OAI.NumberTheory.Transcendence

variable [CommRing R]

theorem cauchyBinet [Fintype m] (A : Matrix (Fin k) m R) (B : Matrix m (Fin k) R) :
    (A * B).det = ∑ I : powersetCard m k,
      (A.submatrix id (enumSub I)).det * (B.submatrix (enumSub I) id).det := by
  classical
  rw [CauchyBinet.det_mul_eq_sum_principal_minors, Fintype.card_fin]
  symm
  refine Finset.sum_bij (fun I _ => I.val) (by simp)
    (fun _ _ _ _ => Subtype.ext) ?_ ?_
  · intro s hs
    exact ⟨⟨s, (Finset.mem_powersetCard.mp hs).2⟩, Finset.mem_univ _, rfl⟩
  · intro I _
    rw [mul_comm, ← det_mul,
      ← det_submatrix_equiv_self (enumSubEquiv I) ((B * A).submatrix _ _)]
    rfl

end Matrix
