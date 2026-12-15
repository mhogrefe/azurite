/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section14Fresnel

@[expose] public section

/-!
# §7.16: generalized error functions

DLMF §7.16 names two generalizations of the error function and of Dawson's integral:
* `generalizedErf p x = ∫_0^x e^{−t^p} dt`;
* `generalizedDawson p x = ∫_0^x e^{t^p} dt`.

Here `t^p` is the real power (`Real.rpow`). This file proves:
* both are differentiable for `p ≥ 0` (`hasDerivAt_generalizedErf`, `hasDerivAt_generalizedDawson`);
* at `p = 2` they are `(√π/2) erf x` and `e^{x²} F(x)` (`generalizedErf_two`,
  `generalizedDawson_two`, and the complex forms `generalizedErf_two_eq_erf`,
  `generalizedDawson_two_eq_dawson`);
* at `p = 1` they are `1 − e^{−x}` and `e^x − 1`.

The expression through the incomplete gamma function `γ(a, z)` (§8.2(i)) is in
`Chapter8/Section2Cont` (`generalizedErf_eq_incGammaLower`, `generalizedDawson_eq_incGammaLower`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- **§7.16**: `∫_0^x e^{−t^p} dt`. -/
noncomputable def generalizedErf (p x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, Real.exp (-t ^ p)

/-- **§7.16**: `∫_0^x e^{t^p} dt`. -/
noncomputable def generalizedDawson (p x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, Real.exp (t ^ p)

theorem generalizedErf_zero (p : ℝ) : generalizedErf p 0 = 0 := by simp [generalizedErf]

theorem generalizedDawson_zero (p : ℝ) : generalizedDawson p 0 = 0 := by
  simp [generalizedDawson]

theorem hasDerivAt_generalizedErf {p : ℝ} (hp : 0 ≤ p) (x : ℝ) :
    HasDerivAt (generalizedErf p) (Real.exp (-x ^ p)) x := by
  have hc : Continuous fun t : ℝ => Real.exp (-t ^ p) :=
    (Real.continuous_rpow_const hp).neg.rexp
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

theorem hasDerivAt_generalizedDawson {p : ℝ} (hp : 0 ≤ p) (x : ℝ) :
    HasDerivAt (generalizedDawson p) (Real.exp (x ^ p)) x := by
  have hc : Continuous fun t : ℝ => Real.exp (t ^ p) := (Real.continuous_rpow_const hp).rexp
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

/-- At `p = 2`: `∫_0^x e^{−t²} dt = (√π/2) erf x`. -/
theorem generalizedErf_two (x : ℝ) : generalizedErf 2 x = √π / 2 * BZ.erf x := by
  have hπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  rw [BZ.erf_eq_integral, generalizedErf]
  simp_rw [Real.rpow_two]
  field_simp

theorem generalizedErf_two_eq_erf (x : ℝ) :
    (generalizedErf 2 x : ℂ) = ((√π : ℝ) : ℂ) / 2 * erf x := by
  rw [generalizedErf_two, erf_ofReal]; push_cast; ring

/-- At `p = 2`: `∫_0^x e^{t²} dt = e^{x²} F(x)`. -/
theorem generalizedDawson_two (x : ℝ) : generalizedDawson 2 x = Real.exp (x ^ 2) * dawsonR x := by
  rw [dawsonR, generalizedDawson, ← mul_assoc, ← Real.exp_add]
  simp_rw [Real.rpow_two]
  simp

theorem generalizedDawson_two_eq_dawson (x : ℝ) :
    (generalizedDawson 2 x : ℂ) = cexp ((x : ℂ) ^ 2) * dawson x := by
  rw [generalizedDawson_two, dawson_ofReal]; push_cast; ring

/-- At `p = 1`: `∫_0^x e^{−t} dt = 1 − e^{−x}`. -/
theorem generalizedErf_one (x : ℝ) : generalizedErf 1 x = 1 - Real.exp (-x) := by
  rw [generalizedErf]
  simp_rw [Real.rpow_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -Real.exp (-t))
    (fun t _ => by
      have := ((hasDerivAt_neg t).exp).neg
      simp only [mul_neg, mul_one, neg_neg] at this
      exact this)
    ((by fun_prop : Continuous fun t : ℝ => Real.exp (-t)).intervalIntegrable _ _)]
  simp; ring

/-- At `p = 1`: `∫_0^x e^{t} dt = e^x − 1`. -/
theorem generalizedDawson_one (x : ℝ) : generalizedDawson 1 x = Real.exp x - 1 := by
  rw [generalizedDawson]
  simp_rw [Real.rpow_one]
  rw [integral_exp]
  simp

end Azurite.DLMF
