/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/Analysis/MatrixNorm/InversePair.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
public import Azurite.Theory.Schanuel.OAI.Analysis.PermutationMatrix

set_option linter.all false -- as in the upstream build

/-!
# Rectangular inverse pairs

Two matrices with opposite index types form an inverse pair when their
products in both orders are the appropriate identities. Such pairs compose
and act by linear equivalences. For square matrices they also give units.
-/

@[expose] public noncomputable section

namespace OAI.Analysis.MatrixNorm

open Matrix
open scoped Kronecker

variable {R S ι κ α β : Type*}

section
variable [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [DecidableEq β]

/-- The rectangular matrices `A`, `B` are mutually inverse. -/
structure InversePair [Semiring R] (A : Matrix ι κ R) (B : Matrix κ ι R) : Prop where
  right : A * B = 1
  left : B * A = 1

namespace InversePair

variable {A : Matrix ι κ R} {B : Matrix κ ι R}

section Semiring
variable [Semiring R]

lemma symm (h : InversePair A B) : InversePair B A where
  right := h.left
  left := h.right

lemma one : InversePair (1 : Matrix ι ι R) 1 where
  right := mul_one _
  left := mul_one _

lemma mul {C : Matrix κ α R} {D : Matrix α κ R}
    (h : InversePair A B) (h' : InversePair C D) :
    InversePair (A * C) (D * B) where
  right := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc C, h'.right, Matrix.one_mul, h.right]
  left := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, h.left, Matrix.one_mul, h'.left]

lemma pmat (e : ι ≃ κ) : InversePair (e.pmat R) (e.symm.pmat R) where
  right := e.pmat_mul_symm
  left := e.pmat_symm_mul

lemma blockDiagonal' {m n : α → Type*}
    [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
    [∀ i, DecidableEq (m i)] [∀ i, DecidableEq (n i)]
    {X : ∀ i, Matrix (m i) (n i) R} {Y : ∀ i, Matrix (n i) (m i) R}
    (h : ∀ i, InversePair (X i) (Y i)) :
    InversePair (Matrix.blockDiagonal' X) (Matrix.blockDiagonal' Y) where
  right := by
    rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext fun i => (h i).right)
  left := by
    rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext fun i => (h i).left)

lemma fromBlocks {C : Matrix α β R} {D : Matrix β α R}
    (h : InversePair A B) (h' : InversePair C D) :
    InversePair (Matrix.fromBlocks A 0 0 C) (Matrix.fromBlocks B 0 0 D) where
  right := by simp [fromBlocks_multiply, h.right, h'.right]
  left := by simp [fromBlocks_multiply, h.left, h'.left]

variable {X Y : Matrix ι ι R}

/-- Package a pair of inverse square matrices as a unit. -/
def toUnits (h : InversePair X Y) : (Matrix ι ι R)ˣ :=
  ⟨X, Y, h.right, h.left⟩

lemma units (u : (Matrix ι ι R)ˣ) : InversePair u.val (u⁻¹).val :=
  ⟨u.val_inv, u.inv_val⟩

lemma isUnit (h : InversePair X Y) : IsUnit X := h.toUnits.isUnit

lemma exists_iff : (∃ Y, InversePair X Y) ↔ IsUnit X := by
  refine ⟨fun ⟨_, h⟩ => h.isUnit, ?_⟩
  rintro ⟨u, rfl⟩
  exact ⟨_, units u⟩

end Semiring

section Ring
variable [Ring R]

lemma neg (h : InversePair A B) : InversePair (-A) (-B) where
  right := by simp [h.right]
  left := by simp [h.left]

lemma upper (X : Matrix ι κ R) :
    InversePair (Matrix.fromBlocks 1 X 0 1) (Matrix.fromBlocks 1 (-X) 0 1) where
  right := by simp [fromBlocks_multiply]
  left := by simp [fromBlocks_multiply]

lemma lower (X : Matrix κ ι R) :
    InversePair (Matrix.fromBlocks 1 0 X 1) (Matrix.fromBlocks 1 0 (-X) 1) where
  right := by simp [fromBlocks_multiply]
  left := by simp [fromBlocks_multiply]

end Ring

section CommSemiring
variable [CommSemiring R]

lemma transpose (h : InversePair A B) : InversePair Aᵀ Bᵀ where
  right := by rw [← transpose_mul, h.left, transpose_one]
  left := by rw [← transpose_mul, h.right, transpose_one]

lemma kronecker {C : Matrix α β R} {D : Matrix β α R}
    (h : InversePair A B) (h' : InversePair C D) : InversePair (A ⊗ₖ C) (B ⊗ₖ D) where
  right := by rw [← mul_kronecker_mul, h.right, h'.right, one_kronecker_one]
  left := by rw [← mul_kronecker_mul, h.left, h'.left, one_kronecker_one]

lemma smul {x y : R} (h : InversePair A B) (hxy : x * y = 1) :
    InversePair (x • A) (y • B) where
  right := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hxy, one_smul, h.right]
  left := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm, hxy, one_smul, h.left]

/-- Column-vector linear equivalence from mutually inverse matrices. -/
def linearEquiv (h : InversePair A B) : (κ → R) ≃ₗ[R] (ι → R) :=
  LinearEquiv.ofLinearMap A.mulVecLin B.mulVecLin
    (by rw [← mulVecLin_mul, h.right, mulVecLin_one])
    (by rw [← mulVecLin_mul, h.left, mulVecLin_one])

end CommSemiring

section CommRing
variable [CommRing R] {X Y : Matrix ι ι R}

lemma inv_eq (h : InversePair X Y) : X⁻¹ = Y :=
  Matrix.inv_eq_right_inv h.right

lemma of_isUnit (h : IsUnit X) : InversePair X X⁻¹ := by
  obtain ⟨B, h⟩ := exists_iff.mpr h
  rw [h.inv_eq]
  exact h

lemma of_det (h : IsUnit X.det) : InversePair X X⁻¹ :=
  of_isUnit ((isUnit_iff_isUnit_det _).mpr h)

end CommRing

end InversePair

end

end OAI.Analysis.MatrixNorm
