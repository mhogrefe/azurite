/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section19

@[expose] public section

/-!
# DLMF 3.6.13: the growth of `Y_n(1)`

`Y_n(1) ∼ −(2/(πn))^{1/2}(2n/e)ⁿ` (`dlmf_3_6_13`), the case `z = 1`, `ν = n` of 10.19.2. **Erratum**: the minus sign is missing in DLMF
(`dlmf_3_6_13_erratum`; `Y_n(1) < 0`, e.g. `Y_1(1) = −0.78…`).
-/

open Filter Topology Asymptotics Complex
open scoped Real

namespace Azurite.DLMF

/-- The right-hand side of 3.6.13 as printed. -/
noncomputable def besY1Size (n : ℕ) : ℝ := (2 / (π * n)) ^ (1 / 2 : ℝ) * (2 * n / Real.exp 1) ^ n

theorem besY1Size_pos {n : ℕ} (hn : 1 ≤ n) : 0 < besY1Size n := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  have := Real.pi_pos
  rw [besY1Size]; positivity

/-- **DLMF 3.6.13** (corrected sign): `Y_n(1) ∼ −(2/(πn))^{1/2}(2n/e)ⁿ`. -/
theorem dlmf_3_6_13 : (fun n : ℕ => besselY n 1) ~[atTop] fun n => -(besY1Size n : ℂ) := by
  have h := (dlmf_10_19_2 one_ne_zero).1.comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))
  refine (h.congr_left (Eventually.of_forall fun n => ?_)).congr_right ?_
  · simp only [Function.comp_apply, ofReal_natCast]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have he : (Real.exp 1 : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos 1).ne'
    simp only [Function.comp_apply, besselYLargeOrder, besY1Size]
    rw [ofReal_natCast, cpow_neg, cpow_natCast, mul_one, ← inv_pow, inv_div, Real.sqrt_eq_rpow]
    push_cast; ring

/-- **Erratum to DLMF 3.6.13**: the relation as printed, without the minus sign, is false. -/
theorem dlmf_3_6_13_erratum : ¬(fun n : ℕ => besselY n 1) ~[atTop] fun n => (besY1Size n : ℂ) := fun h => by
  have h1 := h.symm.trans dlmf_3_6_13
  have hne : ∀ᶠ n : ℕ in atTop, -(besY1Size n : ℂ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn using neg_ne_zero.2 (ofReal_ne_zero.2 (besY1Size_pos hn).ne')
  have h2 := (isEquivalent_iff_tendsto_one hne).1 h1
  have h3 : Tendsto (fun _ : ℕ => (-1 : ℂ)) atTop (𝓝 1) := h2.congr' (by
    filter_upwards [hne] with n hn
    simp only [Pi.div_apply]; rw [div_eq_iff hn]; ring)
  have := tendsto_nhds_unique h3 tendsto_const_nhds
  norm_num at this

end Azurite.DLMF
