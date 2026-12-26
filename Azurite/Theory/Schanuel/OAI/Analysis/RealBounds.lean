/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>), as
trimmed, changed and ported to Lean 4.36 in OpenAIproofs
(<https://github.com/b-mehta/OpenAIproofs>, commit 3a83dd7,
`OAI/Analysis/RealBounds.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI
     Copyright © 2026 the OpenAIproofs contributors

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option linter.all false -- as in the upstream build

/-! # Elementary real bounds shared by several proof families -/

@[expose] public section

namespace OAI.Analysis

open Real Filter Topology

lemma zero_lt_log_two : 0 < log 2 := log_pos one_lt_two

lemma half_le_log_two : 1 / 2 ≤ log 2 := by
  linarith only [one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]

lemma self_le_exp (x : ℝ) : x ≤ exp x := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp x)

theorem exists_mem_Ioo_add_mul_neg {μ : ℝ} (hμ : μ < 0) (D : ℝ) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1, μ + θ * D < 0 := by
  have hc : Continuous (fun t => μ + t * D) := by fun_prop
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), μ + t * D < 0 :=
    hc.continuousWithinAt.eventually (gt_mem_nhds (by simpa))
  exact ((eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).and h1).exists

theorem eventually_lt_natCast_mul {θ : ℝ} (hθ : 0 < θ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C < n * θ :=
  (tendsto_natCast_atTop_atTop.atTop_mul_const hθ).eventually_gt_atTop _

end OAI.Analysis
