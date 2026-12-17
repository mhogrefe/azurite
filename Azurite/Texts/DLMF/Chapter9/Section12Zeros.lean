/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section12Series
public import Azurite.Texts.DLMF.Chapter9.Section9Real
public import Azurite.Texts.DLMF.Chapter8.Section19Real

@[expose] public section

/-!
# DLMF §9.12(ix): real zeros of the Scorer functions

* Neither `Hi` nor `Hi′` has real zeros: both are positive on `ℝ` by 9.12.20
  (`scorerHi_real_pos`, `scorerHiD_real_pos`).
* `Gi` has no nonnegative real zeros: by 9.12.4, `Gi(x) = Bi(x)∫_x^∞ Ai + Ai(x)∫_0^x Bi > 0` for
  `x ≥ 0` (`scorerGi_real_pos`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- For real `x`, `Hi′(x) = π⁻¹∫_0^∞ t e^{−t³/3 + xt} dt` (real). -/
theorem scorerHiD_ofReal (x : ℝ) :
    scorerHiD x = ((1 / π * ∫ t in Ioi (0 : ℝ), t * Real.exp (-t ^ 3 / 3 + x * t) : ℝ) : ℂ) := by
  rw [scorerHiD_eq_integral, ofReal_mul, ← integral_complex_ofReal]
  push_cast
  rfl

/-- `Hi(x) > 0` for real `x`. -/
theorem scorerHi_real_pos (x : ℝ) :
    0 < 1 / π * ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 3 / 3 + x * t) :=
  mul_pos (by positivity) (setIntegral_Ioi_pos_of_pos (fun _ _ => Real.exp_pos _) (dlmf_9_5_3 x).1)

/-- `Hi′(x) > 0` for real `x`. -/
theorem scorerHiD_real_pos (x : ℝ) :
    0 < 1 / π * ∫ t in Ioi (0 : ℝ), t * Real.exp (-t ^ 3 / 3 + x * t) := by
  refine mul_pos (by positivity) (setIntegral_Ioi_pos_of_pos (fun s hs => by positivity) ?_)
  refine (integrableOn_pow_exp_cube 1 x).congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [pow_one]; ring_nf

/-- **§9.12(ix)**: neither `Hi` nor `Hi′` has real zeros. -/
theorem dlmf_9_12_ix_Hi (x : ℝ) : scorerHi x ≠ 0 ∧ scorerHiD x ≠ 0 := by
  rw [scorerHi_ofReal, scorerHiD_ofReal]
  exact ⟨ofReal_ne_zero.2 (scorerHi_real_pos x).ne', ofReal_ne_zero.2 (scorerHiD_real_pos x).ne'⟩

/-- `Gi(x) > 0` for real `x ≥ 0`, in the real form 9.12.4. -/
theorem scorerGi_real_pos {x : ℝ} (hx : 0 ≤ x) :
    0 < Airy.Bi x * (∫ t in Ioi x, Airy.Ai t) + Airy.Ai x * ∫ t in (0 : ℝ)..x, Airy.Bi t := by
  have hi : IntegrableOn Airy.Ai (Ioi x) := integrableOn_airyAi_Ioi_zero.mono_set (Ioi_subset_Ioi hx)
  have h1 : 0 < ∫ t in Ioi x, Airy.Ai t :=
    setIntegral_Ioi_pos hi (fun t ht => (airyAi_pos_of_nonneg (hx.trans ht.le)).le) le_rfl
      (fun t ht => airyAi_pos_of_nonneg (hx.trans ht.le))
  have h2 : 0 ≤ ∫ t in (0 : ℝ)..x, Airy.Bi t :=
    intervalIntegral.integral_nonneg hx fun t ht => (airyBi_pos_of_nonneg ht.1).le
  have := airyBi_pos_of_nonneg hx
  have := airyAi_pos_of_nonneg hx
  positivity

/-- **§9.12(ix)**: `Gi` has no nonnegative real zeros. -/
theorem dlmf_9_12_ix_Gi {x : ℝ} (hx : 0 ≤ x) : scorerGi x ≠ 0 := by
  rw [dlmf_9_12_4]
  exact ofReal_ne_zero.2 (scorerGi_real_pos hx).ne'

end Azurite.DLMF
