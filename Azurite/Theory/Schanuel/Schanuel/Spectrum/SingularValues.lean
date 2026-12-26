/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Spectrum/SingularValues.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Matrix.PosDef

set_option linter.all false -- as in the upstream build

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.Transcendence.Schanuel.Spectrum
open Matrix

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]

/-- Diagonal of positive exponentials. -/
def keys (v : X → ℝ) : Matrix X X ℂ :=
  diagonal fun i => ↑(Real.exp (v i))

/-- An economy SVD with no ordering. -/
structure LogSVD (M : Matrix X Y ℂ) where
  /-- Log singular values. -/
  pitch : X → ℝ
  left : Matrix X X ℂ
  right : Matrix X Y ℂ
  left_mul : left * leftᴴ = 1
  right_mul : right * rightᴴ = 1
  eq_mul : M = left * keys pitch * right

section keys
variable (v w : X → ℝ)

omit [Fintype X] in
theorem keys_apply (i j : X) :
    keys v i j = if i = j then ↑(Real.exp (v i)) else 0 := by
  simp [keys, diagonal_apply]

omit [Fintype X] in
@[simp] theorem keys_zero : keys (0 : X → ℝ) = 1 := by
  ext
  simp [keys_apply, Matrix.one_apply]

omit [Fintype X] in
@[simp] theorem conjTranspose_keys : (keys v)ᴴ = keys v := by
  ext i j
  by_cases e : i = j
  · simp [keys_apply, e, -Complex.ofReal_exp]
  · simp [keys_apply, e, Ne.symm e]

theorem keys_add : keys (v + w) = keys v * keys w := by
  simp [keys, diagonal_mul_diagonal, Real.exp_add]

@[simp] theorem keys_neg_mul : keys (-v) * keys v = 1 := by
  rw [← keys_add, neg_add_cancel, keys_zero]

@[simp] theorem keys_mul_neg : keys v * keys (-v) = 1 := by
  rw [← keys_add, add_neg_cancel, keys_zero]

theorem det_keys :
    (keys v).det = ↑(Real.exp (∑ i, v i)) := by
  simp [keys, Real.exp_sum]
end keys

namespace LogSVD

variable {M : Matrix X Y ℂ}

@[simp]
theorem mul_left (s : LogSVD M) : s.leftᴴ * s.left = 1 :=
  mul_eq_one_comm.mp s.left_mul

theorem gram (s : LogSVD M) :
    M * Mᴴ = s.left * keys (s.pitch + s.pitch) * s.leftᴴ := by
  conv_lhs => rw [s.eq_mul]
  rw [conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc s.right, s.right_mul, Matrix.one_mul,
      conjTranspose_keys, keys_add]
  simp only [Matrix.mul_assoc]

/-- Construct from any Gram diagonalization. -/
def ofGram (w : X → ℝ) (U : Matrix X X ℂ) (hU : U * Uᴴ = 1)
    (h : M * Mᴴ = U * keys (w + w) * Uᴴ) : LogSVD M where
  pitch := w
  left := U
  right := keys (-w) * Uᴴ * M
  left_mul := hU
  right_mul := by
    have hy : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_keys, Matrix.mul_assoc, ← Matrix.mul_assoc M, h, keys_add]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hy, Matrix.one_mul]
    rw [keys_mul_neg, Matrix.mul_one, keys_neg_mul]
  eq_mul := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (keys w),
      ← Matrix.mul_assoc (keys w), keys_mul_neg, Matrix.one_mul, ← Matrix.mul_assoc, hU,
      Matrix.one_mul]

open scoped ComplexOrder in
theorem nonempty (hM : Function.Surjective M.mulVec) : Nonempty (LogSVD M) := by
  have hp : (M * Mᴴ).PosDef := by
    apply PosDef.mul_conjTranspose_self
    obtain ⟨N, hN⟩ := mulVec_surjective_iff_exists_right_inverse.mp hM
    intro v w e
    change v ᵥ* M = w ᵥ* M at e
    simpa [hN] using congrArg (fun x => x ᵥ* N) e
  have hh := hp.isHermitian
  let w : X → ℝ := fun i => Real.log (hh.eigenvalues i) / 2
  let U : Matrix X X ℂ := hh.eigenvectorUnitary
  refine ⟨ofGram w U hh.eigenvectorUnitary.2.2 ?_⟩
  have hd : keys (w + w) =
      diagonal (RCLike.ofReal ∘ hh.eigenvalues) := by
    unfold keys
    congr 1
    funext i
    change ((Real.exp (Real.log (hh.eigenvalues i) / 2 +
      Real.log (hh.eigenvalues i) / 2) : ℝ) : ℂ) = _
    rw [add_halves, Real.exp_log (hp.eigenvalues_pos i)]
    rfl
  rw [hd]
  exact hh.spectral_theorem

def choose (M : Matrix X Y ℂ) (hM : Function.Surjective M.mulVec) : LogSVD M :=
  Classical.choice (nonempty hM)

def twin (s : LogSVD M) : Matrix Y X ℂ :=
  s.rightᴴ * keys (-s.pitch) * s.leftᴴ

theorem mul_twin (s : LogSVD M) : M * s.twin = 1 := by
  conv_lhs => lhs; rw [s.eq_mul]
  unfold twin
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc s.right, s.right_mul, Matrix.one_mul,
    ← Matrix.mul_assoc (keys s.pitch), keys_mul_neg, Matrix.one_mul, s.left_mul]

theorem surjective (s : LogSVD M) : Function.Surjective M.mulVec :=
  mulVec_surjective_iff_exists_right_inverse.mpr ⟨s.twin, s.mul_twin⟩

theorem gram_det (s : LogSVD M) :
    (M * Mᴴ).det = ↑(Real.exp (2 * ∑ i, s.pitch i)) := by
  conv_lhs => rw [s.gram]
  rw [det_mul, det_mul, mul_right_comm, ← det_mul, s.left_mul, det_one, one_mul,
    det_keys, two_mul, ← Finset.sum_add_distrib]
  rfl

theorem gram_det_ne_zero (s : LogSVD M) :
    (M * Mᴴ).det ≠ 0 := by
  rw [s.gram_det]; exact_mod_cast Real.exp_pos _ |>.ne'

theorem log_gram (s : LogSVD M) :
    Real.log ‖(M * Mᴴ).det‖ = 2 * ∑ i, s.pitch i := by
  rw [s.gram_det, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Real.log_exp]

section square
variable {M : Matrix X X ℂ}

theorem mul_right (s : LogSVD M) : s.rightᴴ * s.right = 1 :=
  mul_eq_one_comm.mp s.right_mul

theorem log_det (s : LogSVD M) : Real.log ‖M.det‖ = ∑ i, s.pitch i := by
  have h := s.log_gram
  rw [det_mul, det_conjTranspose, norm_mul, norm_star, ← sq, Real.log_pow] at h
  norm_num at h
  linarith

end square

def iso (M : Matrix X Y ℂ) (h : M * Mᴴ = 1) : LogSVD M where
  pitch := 0
  left := 1
  right := M
  left_mul := by simp
  right_mul := h
  eq_mul := by simp

def tune (s : LogSVD M) (a : ℝ) : LogSVD ((↑(Real.exp a) : ℂ) • M) where
  pitch i := s.pitch i + a
  left := s.left
  right := s.right
  left_mul := s.left_mul
  right_mul := s.right_mul
  eq_mul := by
    rw [show keys _ = (↑(Real.exp a) : ℂ) • keys s.pitch by
      ext i j
      simp [keys_apply, Real.exp_add, mul_comm],
      Matrix.mul_smul, Matrix.smul_mul, ← s.eq_mul]

end LogSVD

end OAI.NumberTheory.Transcendence.Schanuel.Spectrum
