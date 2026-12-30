/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/MatrixHeight/Coefficients.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.MatrixHeight.Basic
import Azurite.Theory.Schanuel.Curves.Taylor.RationalGrowth
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option linter.all false -- as in the upstream build

/-! # Coefficient heights -/

@[expose] public noncomputable section

open scoped Matrix Matrix.Norms.L2Operator Kronecker
open Polynomial
namespace OAI.NumberTheory.Transcendence.Schanuel.MatrixHeight

open Places

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
variable {μ : Law} {v : Place} {d : ℕ} {b : ℝ} {A : Matrix ι κ ℂ[X]}

/-- Choose a Fourier grid size which allows non-expanding averaging. -/
private lemma grid (v : Place) (i : ℕ) :
    ∃ n : ℕ, i < n ∧ Real.exp (Real.log n * v.a) ≤ v.abv n := by
  cases v with
  | arch σ =>
    refine ⟨i+1, by omega, ?_⟩
    rw [Place.a_arch, mul_one, Real.exp_log (by positivity),
      Place.abv_arch, map_natCast, Complex.norm_natCast]
  | fin w =>
    have h := w.nonarch (((i+1+1 : ℕ) : ℂ)) (-((i+1 : ℕ) : ℂ))
    rw [AbsoluteValue.map_neg, ← sub_eq_add_neg, Nat.cast_succ,
        add_sub_cancel_left, map_one, ← Nat.cast_succ, le_max_iff] at h
    simp only [Place.a_fin, mul_zero, Real.exp_zero, Place.abv_fin]
    rcases h with h|h <;> exact ⟨_, by omega, h⟩

lemma LocalPolyBound.coeff (h : LocalPolyBound v d b A) (k : ℕ) :
    LocalBound v b (A.map (fun p => p.coeff k)) := by
  obtain ⟨n,hn,g⟩ := grid v (max d k)
  have pos : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ n
  have hz1 : v.abv z = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (v.abv.nonneg _) pos.ne',
      ← map_pow, hz.pow_eq_one, map_one]
  let T (j : ℕ) := ((z^k)^j)⁻¹ • A.map (Polynomial.eval (z^j))
  have f : A.map (fun p => p.coeff k) = (n : ℂ)⁻¹ • ∑ j ∈ Finset.range n, T j := by
    ext i j
    simp only [T, Matrix.map_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [eq_inv_mul_iff_mul_eq₀ (show (n : ℂ) ≠ 0 by exact_mod_cast pos.ne')]
    simpa [div_eq_mul_inv, mul_comm] using Curves.DiskEstimates.fourier_coeff (A i j)
      ((h.degree i j).trans_lt (by omega)) hz (show k < n by omega) 1
  rw [f]
  have one (j) : LocalBound v b (T j) := by
    rw [← zero_add b]
    exact (h.eval _ (by simp [hz1])).smul (by simp [hz1])
  have sum := LocalBound.sum (s := Finset.range n) (fun j _ => one j)
  rw [Finset.card_range] at sum
  have vni : v.abv (n : ℂ)⁻¹ ≤ Real.exp (-(Real.log n * v.a)) := by
    rw [map_inv₀, Real.exp_neg]
    gcongr
  simpa using sum.smul vni

lemma LocalBound.eval_of_coeff (hd : ∀ i j, (A i j).natDegree ≤ d)
    (hc : ∀ k ≤ d, LocalBound v b (A.map fun p => p.coeff k)) {z : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hz : v.abv z ≤ Real.exp r) :
    LocalBound v (Real.log (d+1)*v.a + (d*r + b)) (A.map (eval z)) := by
  have e : A.map (eval z) =
      ∑ k ∈ Finset.range (d+1), z^k • A.map fun p => p.coeff k := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    simp [eval_eq_sum_range' (Nat.lt_succ_of_le (hd i j)), mul_comm]
  rw [e, show (d : ℝ)+1 = (Finset.range (d+1)).card by simp]
  refine LocalBound.sum fun k hk => ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hk
  apply (hc k hk).smul
  rw [map_pow]
  calc
    _ ≤ Real.exp r ^ k := by gcongr
    _ ≤ _ := by rw [← Real.exp_natCast_mul]; gcongr

lemma LocalPolyBound.of_coeff (hd : ∀ i j, (A i j).natDegree ≤ d)
    (hc : ∀ k ≤ d, LocalBound v b (A.map fun p => p.coeff k)) :
    LocalPolyBound v d (Real.log (d+1)*v.a + b) A :=
  ⟨hd, fun z hz => by
    simpa using LocalBound.eval_of_coeff hd hc (z := z) le_rfl (by simpa)⟩

end OAI.NumberTheory.Transcendence.Schanuel.MatrixHeight
