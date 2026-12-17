/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section12
public import Azurite.Texts.DLMF.Chapter9.Section5Real

@[expose] public section

/-!
# DLMF §9.12(vii): integral representations of the Scorer functions

* 9.12.20 (`dlmf_9_12_20`): `Hi(z) = π⁻¹∫_0^∞ exp(−t³/3 + zt) dt = −R_{−1}(z)/π` with the ray integral
  `R_{−1}` of §9.5, which satisfies `R″ = zR − 1`; the initial values agree (`airy_c_eq`), so
  uniqueness (`airy_inhom_eq`) applies. Also `Hi′(z) = π⁻¹∫_0^∞ t exp(−t³/3 + zt) dt`.
* 9.12.19 (`dlmf_9_12_19`): 9.5.3 minus 9.12.20 (with 9.12.11).
* 9.12.21 (`dlmf_9_12_21`): `Gi = Bi − Hi = (R_{e^{πi/3}} + R_{e^{−πi/3}})/(2π)` by 9.5.5, and
  `e^{πi/3}e^{−ze^{πi/3}t} + e^{−πi/3}e^{−ze^{−πi/3}t} = −2e^{−zt/2}cos(√3zt/2 + 2π/3)`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

theorem norm_neg_one_complex : ‖(-1 : ℂ)‖ = 1 := by simp

theorem scorerHi_eq_ray (z : ℂ) :
    scorerHi z = -airyRay (-1) z / π ∧ scorerHiD z = -airyRayD (-1) z / π := by
  have hr := fun z => hasDerivAt_airyRay norm_neg_one_complex z
  have hrd := fun z => hasDerivAt_airyRayD norm_neg_one_complex (by norm_num) z
  have hv : ∀ z, HasDerivAt (fun z => -airyRay (-1) z / π) (-airyRayD (-1) z / π) z :=
    fun z => ((hr z).neg).div_const _
  have hv' : ∀ z, HasDerivAt (fun z => -airyRayD (-1) z / π)
      (z * (-airyRay (-1) z / π) + 1 / π) z :=
    fun z => (((hrd z).neg).div_const _).congr_deriv (by ring)
  obtain ⟨r0, r1⟩ := airyRay_zero (-1)
  obtain ⟨c1, c2⟩ := airy_c_eq
  obtain ⟨-, -, hB, hB'⟩ := airy_zero_values
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hs := sqrt_three_eq_zeta12
  have hs2 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := sqrt_three_sq
  have h0 : scorerHi 0 = -airyRay (-1) 0 / π := by
    rw [scorerHi_zero, r0, dlmf_9_2_5_decimals.1, c1]
    push_cast
    field_simp
    linear_combination ((Real.Gamma (1 / 3) : ℝ) : ℂ) * hs2
  have h0' : scorerHiD 0 = -airyRayD (-1) 0 / π := by
    rw [scorerHiD_zero, r1, dlmf_9_2_6_decimals.1, c2]
    push_cast
    field_simp
    linear_combination ((Real.Gamma (2 / 3) : ℝ) : ℂ) * hs2
  have heq : ∀ z, scorerHi z = -airyRay (-1) z / π := fun z =>
    airy_inhom_eq (κ := 1 / π) hasDerivAt_scorerHi hasDerivAt_scorerHiD hv hv' h0 h0' z
  refine ⟨heq z, ?_⟩
  have hf : scorerHi = fun z => -airyRay (-1) z / π := funext heq
  have := hasDerivAt_scorerHi z
  rw [hf] at this
  exact this.unique (hv z)

/-- **DLMF 9.12.20**: `Hi(z) = π⁻¹ ∫_0^∞ exp(−t³/3 + zt) dt`. -/
theorem dlmf_9_12_20 (z : ℂ) :
    scorerHi z = 1 / π * ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 3 / 3 + z * t) := by
  rw [(scorerHi_eq_ray z).1, airyRay, airyMoment]
  have : ∫ t in Ioi (0 : ℝ), airyMomentF 0 (-1) z t =
      ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 3 / 3 + z * t) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ => by
      simp only [airyMomentF, pow_zero, one_mul]; ring_nf
  rw [this]; ring

/-- `Hi′(z) = π⁻¹ ∫_0^∞ t exp(−t³/3 + zt) dt`. -/
theorem scorerHiD_eq_integral (z : ℂ) :
    scorerHiD z = 1 / π * ∫ t in Ioi (0 : ℝ), (t : ℂ) * cexp (-(t : ℂ) ^ 3 / 3 + z * t) := by
  rw [(scorerHi_eq_ray z).2, airyRayD, airyMoment]
  have : ∫ t in Ioi (0 : ℝ), airyMomentF 1 (-1) z t =
      ∫ t in Ioi (0 : ℝ), (t : ℂ) * cexp (-(t : ℂ) ^ 3 / 3 + z * t) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ => by
      simp only [airyMomentF, pow_one]; ring_nf
  rw [this]; ring

/-- For real `x`, `Hi(x) = π⁻¹∫_0^∞ e^{−t³/3 + xt} dt` (real). -/
theorem scorerHi_ofReal (x : ℝ) :
    scorerHi x = ((1 / π * ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 3 / 3 + x * t) : ℝ) : ℂ) := by
  rw [dlmf_9_12_20, ofReal_mul, ← integral_complex_ofReal]
  push_cast
  rfl

/-- **DLMF 9.12.19**: `Gi(x) = π⁻¹ ∫_0^∞ sin(t³/3 + xt) dt` (improper), `x ∈ ℝ`. -/
theorem dlmf_9_12_19 (x : ℝ) :
    Tendsto (fun R : ℝ => ((1 / π * ∫ t in (0 : ℝ)..R, Real.sin (t ^ 3 / 3 + x * t) : ℝ) : ℂ))
      atTop (𝓝 (scorerGi x)) := by
  have h := (continuous_ofReal.tendsto _).comp ((dlmf_9_5_3 x).2.sub_const
    (1 / π * ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 3 / 3 + x * t)))
  have hG : scorerGi x = ((Airy.Bi x - 1 / π * ∫ t in Ioi (0 : ℝ),
      Real.exp (-t ^ 3 / 3 + x * t) : ℝ) : ℂ) := by
    rw [show scorerGi x = airyBi x - scorerHi x by rw [← dlmf_9_12_11]; ring, scorerHi_ofReal,
      airyBi_ofReal]
    push_cast; ring
  rw [hG]
  refine h.congr fun R => ?_
  simp only [Function.comp_apply]
  push_cast; ring

theorem cexp_pi_third_eq : cexp (π * I / 3) = 1 / 2 + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I := by
  rw [show (π : ℂ) * I / 3 = ((π / 3 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

theorem cexp_neg_pi_third_eq : cexp (-(π * I / 3)) = 1 / 2 - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I := by
  rw [show -((π : ℂ) * I / 3) = ((-(π / 3) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  push_cast; ring

/-- `e^{πi/3}e^{−ze^{πi/3}t} + e^{−πi/3}e^{−ze^{−πi/3}t} = −2e^{−zt/2}cos(√3zt/2 + 2π/3)`
(with the common factor `e^{−t³/3}`). -/
theorem airy_gi_kernel (z : ℂ) (t : ℝ) :
    cexp (π * I / 3) * airyMomentF 0 (cexp (π * I / 3)) z t +
      cexp (-(π * I / 3)) * airyMomentF 0 (cexp (-(π * I / 3))) z t =
      -2 * (cexp (-(t : ℂ) ^ 3 / 3 - z * t / 2) *
        Complex.cos (((Real.sqrt 3 : ℝ) : ℂ) * z * t / 2 + 2 * π / 3)) := by
  simp only [airyMomentF, pow_zero, one_mul, Complex.cos]
  have e1 : cexp (π * I / 3) * cexp (-(t : ℂ) ^ 3 / 3 - z * cexp (π * I / 3) * t) =
      -(cexp (-(t : ℂ) ^ 3 / 3 - z * t / 2) *
        cexp (-((((Real.sqrt 3 : ℝ) : ℂ) * z * t / 2 + 2 * π / 3) * I))) := by
    have hr : ∀ X Y : ℂ, -(cexp X * cexp Y) = cexp (X + Y + π * I) := fun X Y => by
      rw [Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    rw [hr, ← Complex.exp_add]
    congr 1
    rw [cexp_pi_third_eq]
    push_cast; ring
  have e2 : cexp (-(π * I / 3)) * cexp (-(t : ℂ) ^ 3 / 3 - z * cexp (-(π * I / 3)) * t) =
      -(cexp (-(t : ℂ) ^ 3 / 3 - z * t / 2) *
        cexp ((((Real.sqrt 3 : ℝ) : ℂ) * z * t / 2 + 2 * π / 3) * I)) := by
    have hr : ∀ X Y : ℂ, -(cexp X * cexp Y) = cexp (X + Y - π * I) := fun X Y => by
      rw [Complex.exp_sub, Complex.exp_add, Complex.exp_pi_mul_I]; field_simp
    rw [hr, ← Complex.exp_add]
    congr 1
    rw [cexp_neg_pi_third_eq]
    push_cast; ring
  rw [e1, e2]
  ring_nf

/-- **DLMF 9.12.21**: `Gi(z) = −π⁻¹ ∫_0^∞ exp(−t³/3 − zt/2) cos(√3zt/2 + 2π/3) dt`. -/
theorem dlmf_9_12_21 (z : ℂ) :
    scorerGi z = -(1 / π) * ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 3 / 3 - z * t / 2) *
      Complex.cos (((Real.sqrt 3 : ℝ) : ℂ) * z * t / 2 + 2 * π / 3) := by
  have hG : scorerGi z = airyBi z - scorerHi z := by rw [← dlmf_9_12_11]; ring
  have hp : ‖cexp (π * I / 3)‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have hm : ‖cexp (-(π * I / 3))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have i1 := (integrableOn_airyMomentF 0 hp z).const_mul (cexp (π * I / 3))
  have i2 := (integrableOn_airyMomentF 0 hm z).const_mul (cexp (-(π * I / 3)))
  have hsum : ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 3 / 3 - z * t / 2) *
      Complex.cos (((Real.sqrt 3 : ℝ) : ℂ) * z * t / 2 + 2 * π / 3) =
      -(1 / 2) * (airyRay (cexp (π * I / 3)) z + airyRay (cexp (-(π * I / 3))) z) := by
    rw [airyRay, airyRay, airyMoment, airyMoment, ← integral_const_mul, ← integral_const_mul,
      ← integral_add i1 i2, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [airy_gi_kernel]; ring
  rw [hG, dlmf_9_5_5, (scorerHi_eq_ray z).1, hsum]
  have := hpi_ne
  field_simp
  ring

end Azurite.DLMF
