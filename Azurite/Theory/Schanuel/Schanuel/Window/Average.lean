/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/NumberTheory/Transcendence/Schanuel/Window/Average.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Schanuel.Schanuel.Window.DFT
public import Azurite.Theory.Schanuel.OAI.Analysis.Harmonic.CircleMeasure
public import Mathlib.MeasureTheory.Group.Integral

set_option linter.all false -- as in the upstream build

/-!
# Sample averages
-/

@[expose] public noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Window
open MeasureTheory Filter Topology

variable {f : Circle → ℝ}

/-- Error controlled by oscillation at scale 8/n. -/
lemma sample_mean_dist_le (hf : Continuous f) {n : ℕ} (hn : 0 < n) {ε : ℝ}
    (h : ∀ x y : Circle, dist x y ≤ 8/n → dist (f x) (f y) ≤ ε) :
    dist ((∑ i : Fin n, f (sample i))/n) (∫ z, f z ∂circleMeasure) ≤ ε := by
  have hn' : 0 < (n:ℝ) := by positivity
  have : NeZero n := ⟨hn.ne'⟩
  let a := (∑ i : Fin n, f (sample i))/n
  let g z := (∑ i : Fin n, f (sample i * z))/n
  have hi (p : Circle → ℝ) (hp : Continuous p) : Integrable p circleMeasure :=
    hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : (∫ z, (a - g z) ∂circleMeasure) = a - ∫ z, f z ∂circleMeasure := by
    rw [integral_sub (integrable_const _) (hi _ (by unfold g; fun_prop)), integral_const]
    unfold g
    rw [integral_div, integral_finsetSum _ (fun i _ => hi _ (by fun_prop))]
    simp [integral_mul_left_eq_self, hn.ne']
  rw [dist_eq_norm, ← e]
  simpa using (norm_integral_le_of_norm_le_const (μ := circleMeasure) (C := ε)
    (Eventually.of_forall fun z => show ‖a - g z‖ ≤ ε from by
      obtain ⟨j,hj⟩ := sample_net hn z
      have ea : a = (∑ i : Fin n, f (sample i * sample j))/n := by
        simp_rw [← sample_add]
        exact congrArg (· / _) (Equiv.sum_comp (Equiv.addRight j) (fun i => f (sample i))).symm
      dsimp only [g]
      rw [ea, ← sub_div, norm_div, Real.norm_of_nonneg hn'.le,
        div_le_iff₀ hn', ← dist_eq_norm]
      refine (dist_sum_sum_le ..).trans <|
        (Finset.sum_le_sum (g := fun _ => ε) (fun i _ => h _ _ (by simpa [rot_dist]))).trans ?_
      simp [mul_comm]))

lemma sample_mean (hf : Continuous f) :
    Tendsto (fun n : ℕ => (∑ i : Fin n, f (sample i))/n) atTop
      (𝓝 (∫ z, f z ∂circleMeasure)) := by
  refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hf) (ε/2) (by positivity)
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (8:ℝ)).eventually (gt_mem_nhds hδ)]
    with n hn h
  exact (sample_mean_dist_le hf hn (fun _ _ he => (hu (he.trans_lt h)).le)).trans_lt
    (half_lt_self hε)

end OAI.NumberTheory.Transcendence.Schanuel.Window
