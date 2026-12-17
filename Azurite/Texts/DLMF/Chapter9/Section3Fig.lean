/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section9Real
public import Azurite.Texts.DLMF.Chapter9.Section11

@[expose] public section

/-!
# DLMF Figure 9.3.1: the shape of `Ai` on the real line

The plot shows `Ai` positive, decreasing and tending to `0` on `x ≥ 0`, with all its zeros (infinitely
many) on `x < 0`. Each fact was deferred from §9.3 to the sections that prove it: positivity
(`airyAi_pos_of_nonneg`), `Ai′ < 0` on `x ≥ 0` (`airyAiD_neg_of_nonneg`, §9.7), the limit
(`tendsto_airyAi_atTop`, §9.11) and the zeros `a_k` (`airyAi_eq_zero_iff`, `airyZeroA_lt_succ`,
§9.9).
-/

open Filter Topology Set

namespace Azurite.DLMF

/-- **Figure 9.3.1**: on `x ≥ 0`, `Ai` is positive, strictly decreasing and tends to `0`; all real
zeros of `Ai` are negative, and there are infinitely many. -/
theorem dlmf_figure_9_3_1_Ai :
    (∀ x : ℝ, 0 ≤ x → 0 < Airy.Ai x) ∧ StrictAntiOn Airy.Ai (Ici 0) ∧
      Tendsto Airy.Ai atTop (𝓝 0) ∧ (∀ x : ℝ, Airy.Ai x = 0 → x < 0) ∧
      {x : ℝ | Airy.Ai x = 0}.Infinite := by
  refine ⟨fun x hx => airyAi_pos_of_nonneg hx, ?_, tendsto_airyAi_atTop, fun x hx => ?_, ?_⟩
  · refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0) continuous_airyAi_real.continuousOn
      (fun x _ => (Airy.hasDerivAt_Ai x).hasDerivWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    exact airyAiD_neg_of_nonneg (le_of_lt hx)
  · obtain ⟨k, hk, rfl⟩ := (airyAi_eq_zero_iff x).1 hx
    exact (airyZeroA_spec (k := k) hk).1
  · have hanti : StrictAnti fun k : ℕ => airyZeroA (k + 1) :=
      strictAnti_nat_of_succ_lt fun k => airyZeroA_lt_succ (k := k + 1) (by omega)
    exact Set.infinite_of_injective_forall_mem hanti.injective fun k =>
      (airyAi_eq_zero_iff _).2 ⟨k + 1, by omega, rfl⟩

end Azurite.DLMF
