/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Curves/Paths/TWordsNorm.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Curves.Paths.TWordsTopology
public import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Lp.PiLp

set_option linter.all false -- as in the upstream build

/-!
# Sum norm on truncated words

On a finite alphabet, use the ℓ¹ norm so multiplication is contractive.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Series

variable {α R S : Type*} [Finite α] {n : ℕ} {l : List α}

section
variable [NormedAddCommGroup R]

/-- Implementation via PiLp; keep reductions light by not exposing it.
Use the instance below instead. -/
def normedGroupAux : ULift.{0} (NormedAddCommGroup (TWords R α n)) := by
  letI := (PiLp.normedAddCommGroupToPi 1 (fun _ : Word α n => R)).toNormedAddGroup
  exact ⟨NormedAddCommGroup.induced _ _ (coeffEquivₗ ℤ) coeff_injective⟩

instance normedGroup : NormedAddCommGroup (TWords R α n) where
  __ := normedGroupAux.down
  toAddCommGroup := inferInstance
  toUniformSpace := inferInstance
  uniformity_dist := by exact normedGroupAux.down.uniformity_dist
  dist_eq := by exact normedGroupAux.down.dist_eq

theorem norm_eq_sum (f : TWords R α n) :
    ‖f‖ = ∑ w : Word α n, ‖f w‖ := by
  change ‖WithLp.toLp 1 f.coeff‖ = _
  rw [PiLp.norm_eq_of_L1]
  simp

instance [SeminormedRing S] [Module S R] [IsBoundedSMul S R] :
    IsBoundedSMul S (TWords R α n) := by
  refine IsBoundedSMul.of_norm_smul_le fun r f => ?_
  rw [norm_eq_sum, norm_eq_sum, Finset.mul_sum]
  simp only [smul_apply]
  exact Finset.sum_le_sum fun _ _ => norm_smul_le ..

instance [NormedField S] [NormedSpace S R] : NormedSpace S (TWords R α n) where
  norm_smul_le := norm_smul_le

end

section
variable [NormedRing R]

theorem norm_smul_W (r : R) (hl : l.length ≤ n) :
    ‖(r • W l : TWords R α n)‖ = ‖r‖ := by
  classical
  rw [norm_eq_sum, Finset.sum_eq_single (⟨l, hl⟩ : Word α n)]
  · simp [hl]
  · intro w _ hw
    have : l ≠ w.val := fun h => hw (BWord.ext h.symm)
    simp [this]
  · simp

theorem norm_smul_W_le (r : R) (l : List α) :
    ‖(r • W l : TWords R α n)‖ ≤ ‖r‖ := by
  by_cases h : l.length ≤ n
  · rw [norm_smul_W _ h]
  · simp [W_of_length_gt (Nat.lt_of_not_ge h)]

section
omit [Finite α]
private theorem left (r : R) (f : TWords R α n) : const r * f = r • f := by ext; simp

private theorem right (r : R) (l : List α) :
    (W l * const r : TWords R α n) = const r * W l := by
  classical
  ext; simp

private theorem smul_product (r s : R) (l q : List α) :
    ((r • W l) * (s • W q) : TWords R α n) = (r*s) • W (l++q) := by
  simp only [← left]
  rw [mul_assoc, ← mul_assoc (W l), right, mul_assoc (const s), W_mul_W, ← mul_assoc,
      const_mul]
end

instance : NormedRing (TWords R α n) where
  dist_eq := normedGroup.dist_eq
  norm_mul_le f g := by
    conv_lhs => rw [← sum_W f, ← sum_W g, Finset.sum_mul]
    conv_rhs => rw [norm_eq_sum, norm_eq_sum, Finset.sum_mul]
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun w _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine (norm_sum_le ..).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [smul_product]
    exact (norm_smul_W_le _ _).trans (norm_mul_le ..)

instance [NormedField S] [NormedAlgebra S R] : NormedAlgebra S (TWords R α n) where
  norm_smul_le := norm_smul_le

end

end OAI.NumberTheory.Transcendence.Curves.Series
