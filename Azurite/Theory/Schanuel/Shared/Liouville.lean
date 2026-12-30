/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Shared/Liouville.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

set_option linter.all false -- as in the upstream build

/-!
# Entire functions of polynomial growth are polynomials
-/

public section
noncomputable section

open Bornology Filter Asymptotics Polynomial

namespace Differentiable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable [CompleteSpace E]

/-- **Liouville's theorem**, polynomial-growth version: an entire function
that grows at most polynomially at infinity is a polynomial. -/
theorem exists_sum_of_isBigO_pow {f : ℂ → E} {n : ℕ} (h : Differentiable ℂ f)
    (hb : f =O[cobounded ℂ] (· ^ n)) :
    ∃ c : ℕ → E, ∀ z, f z = ∑ i ∈ Finset.range (n + 1), z ^ i • c i := by
  induction n generalizing f with
  | zero =>
    rw [Metric.cobounded_eq_cocompact] at hb
    have b := h.continuous.isBounded_range_iff_isBigO.mpr (by simpa [Pi.one_def] using hb)
    exact ⟨fun _ => f 0, fun z => by simpa using h.apply_eq_apply_of_bounded b z 0⟩
  | succ n ih =>
    have d : Differentiable ℂ (dslope f 0) :=
      differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2 h.differentiableOn)
    have b : dslope f 0 =O[cobounded ℂ] (· ^ n) := by
      obtain ⟨C, hC⟩ := hb.bound
      refine isBigO_iff.mpr ⟨C + ‖f 0‖, ?_⟩
      filter_upwards [hC, tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)]
        with z hz h1
      rw [← mul_le_mul_iff_right₀ (zero_lt_one.trans_le h1), ← norm_smul]
      rw [show z • dslope f 0 z = f z - f 0 by simpa using sub_smul_dslope f 0 z, mul_left_comm,
        ← norm_mul, ← pow_succ', add_mul]
      exact (norm_sub_le ..).trans (add_le_add hz
        (le_mul_of_one_le_right (norm_nonneg _) ((one_le_pow₀ h1).trans_eq (norm_pow z _).symm)))
    obtain ⟨c, hc⟩ := ih d b
    refine ⟨(Nat.casesOn · (f 0) c), fun z => ?_⟩
    rw [Finset.sum_range_succ']
    simp_rw [pow_succ', mul_smul, ← Finset.smul_sum, pow_zero, one_smul]
    change f z = z • (∑ i ∈ Finset.range (n + 1), z ^ i • c i) + f 0
    rw [← hc]
    exact (eq_add_of_sub_eq (by simpa using (sub_smul_dslope f 0 z).symm))

/-- **Liouville's theorem**, polynomial-growth version. -/
theorem exists_polynomial_of_isBigO {f : ℂ → ℂ} {n : ℕ} (h : Differentiable ℂ f)
    (hb : f =O[cobounded ℂ] (· ^ n)) :
    ∃ p : ℂ[X], p.natDegree ≤ n ∧ ∀ z, f z = p.eval z := by
  obtain ⟨c, hc⟩ := h.exists_sum_of_isBigO_pow hb
  refine ⟨∑ i ∈ Finset.range (n + 1), monomial i (c i), ?_, fun z => ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ (fun i hi =>
      (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  · simp only [hc, smul_eq_mul, eval_finsetSum, eval_monomial, mul_comm]

end Differentiable
