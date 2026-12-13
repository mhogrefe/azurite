/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section4

@[expose] public section

/-!
# DLMF §7.5: interrelations

Formalizations of <https://dlmf.nist.gov/7.5>, equations 7.5.1–7.5.12 (7.5.13, the
Goodwin–Staton integral in terms of `F` and `Ei`, is in `Section5Goodwin.lean`).

* 7.5.1: `dlmf_7_5_1` (`F` in terms of `w` and of `erf(iz)`).
* 7.5.2–7.5.6: `C + iS = (1 + i)/2 − 𝓕`, `C`, `S` from `f`, `g`, and `e^{∓πiz²/2}` relations
  (algebra with `sin² + cos² = 1`).
* 7.5.7–7.5.10: with `ζ = (√π/2)(1 ∓ i)z`: `C ± iS = ((1 ± i)/2) erf ζ`,
  `= ((1 ± i)/2)(1 − e^{±πiz²/2} w(iζ))`, `g ± if = ((1 ± i)/2) e^{ζ²} erfc ζ`; for the lower sign
  through `C − iS = ∫_0^z e^{−πit²/2} dt = (∫_0^{ζ} e^{−t²} dt)/((√π/2)(1 + i))`
  (`originSegInt_cexp_neg_sq`).
* 7.5.11–7.5.12: `|𝓕(x)|² = f(x)² + g(x)²` and the reflected form (both for every real `x`; DLMF
  states them for `x ≥ 0` and `x ≤ 0`), with the real auxiliary functions `fresnelAuxFR`,
  `fresnelAuxGR` (`fresnelAuxF_ofReal`, `fresnelAuxG_ofReal`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Interval

namespace Azurite.DLMF

/-- **DLMF 7.5.1**: `F(z) = (i√π/2)(e^{−z²} − w(z)) = −(i√π/2) e^{−z²} erf(iz)`. -/
theorem dlmf_7_5_1 (z : ℂ) :
    dawson z = I * ((√π : ℝ) : ℂ) / 2 * (cexp (-z ^ 2) - faddeeva z) ∧
      dawson z = -(I * ((√π : ℝ) : ℂ) / 2) * cexp (-z ^ 2) * erf (I * z) := by
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have hneg : erfPrim (I * z) = -erfPrim (-I * z) := by
    rw [← erfPrim_neg]; ring_nf
  constructor
  · rw [dlmf_7_2_3, dlmf_7_2_2, erf_eq, dawson_eq]
    field_simp
    ring
  · rw [erf_eq, hneg, dawson_eq]
    field_simp

/-- **DLMF 7.5.2**: `C(z) + iS(z) = (1 + i)/2 − 𝓕(z)`. -/
theorem dlmf_7_5_2 (z : ℂ) : fresnelC z + I * fresnelS z = (1 + I) / 2 - fresnelF z := by
  rw [fresnelF_eq, fresnelP_eq_C_add_S]; ring

/-- **DLMF 7.5.3**: `C(z) = ½ + f(z) sin(πz²/2) − g(z) cos(πz²/2)`. -/
theorem dlmf_7_5_3 (z : ℂ) :
    fresnelC z = 1 / 2 + fresnelAuxF z * Complex.sin (π / 2 * z ^ 2) -
      fresnelAuxG z * Complex.cos (π / 2 * z ^ 2) := by
  unfold fresnelAuxF fresnelAuxG
  linear_combination (1 / 2 - fresnelC z) * Complex.sin_sq_add_cos_sq (π / 2 * z ^ 2)

/-- **DLMF 7.5.4**: `S(z) = ½ − f(z) cos(πz²/2) − g(z) sin(πz²/2)`. -/
theorem dlmf_7_5_4 (z : ℂ) :
    fresnelS z = 1 / 2 - fresnelAuxF z * Complex.cos (π / 2 * z ^ 2) -
      fresnelAuxG z * Complex.sin (π / 2 * z ^ 2) := by
  unfold fresnelAuxF fresnelAuxG
  linear_combination (1 / 2 - fresnelS z) * Complex.sin_sq_add_cos_sq (π / 2 * z ^ 2)

/-- `e^{±iθ} = cos θ ± i sin θ`, `θ = πz²/2`. -/
theorem cexp_fresnel_pm (z : ℂ) :
    cexp (π / 2 * I * z ^ 2) = Complex.cos (π / 2 * z ^ 2) + I * Complex.sin (π / 2 * z ^ 2) ∧
      cexp (-(π / 2 * I * z ^ 2)) =
        Complex.cos (π / 2 * z ^ 2) - I * Complex.sin (π / 2 * z ^ 2) := by
  constructor
  · rw [show (π : ℂ) / 2 * I * z ^ 2 = (π / 2 * z ^ 2) * I by ring, Complex.exp_mul_I]; ring
  · rw [show -((π : ℂ) / 2 * I * z ^ 2) = (-(π / 2 * z ^ 2)) * I by ring, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]; ring

/-- **DLMF 7.5.5**: `e^{−πiz²/2} 𝓕(z) = g(z) + i f(z)`. -/
theorem dlmf_7_5_5 (z : ℂ) :
    cexp (-(π / 2 * I * z ^ 2)) * fresnelF z = fresnelAuxG z + I * fresnelAuxF z := by
  rw [(cexp_fresnel_pm z).2, fresnelF_eq, fresnelP_eq_C_add_S]
  unfold fresnelAuxF fresnelAuxG
  ring_nf
  rw [I_sq]
  ring

/-- **DLMF 7.5.6**, upper sign: `e^{πiz²/2}(g + if) = (1 + i)/2 − (C + iS)`. -/
theorem dlmf_7_5_6_plus (z : ℂ) :
    cexp (π / 2 * I * z ^ 2) * (fresnelAuxG z + I * fresnelAuxF z) =
      (1 + I) / 2 - (fresnelC z + I * fresnelS z) := by
  rw [← dlmf_7_5_5, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul,
    dlmf_7_5_2]
  ring

/-- **DLMF 7.5.6**, lower sign: `e^{−πiz²/2}(g − if) = (1 − i)/2 − (C − iS)`. -/
theorem dlmf_7_5_6_minus (z : ℂ) :
    cexp (-(π / 2 * I * z ^ 2)) * (fresnelAuxG z - I * fresnelAuxF z) =
      (1 - I) / 2 - (fresnelC z - I * fresnelS z) := by
  rw [(cexp_fresnel_pm z).2]
  unfold fresnelAuxF fresnelAuxG
  linear_combination ((1 / 2 - fresnelC z) - I * (1 / 2 - fresnelS z)) *
      Complex.sin_sq_add_cos_sq (π / 2 * z ^ 2) +
    ((1 / 2 - fresnelS z) * Complex.cos (π / 2 * z ^ 2) * Complex.sin (π / 2 * z ^ 2) -
      (1 / 2 - fresnelC z) * Complex.sin (π / 2 * z ^ 2) ^ 2) * I_sq

/-! ### 7.5.7–7.5.10: in terms of `ζ = (√π/2)(1 ∓ i)z` -/

/-- The segment integral of `e^{−(kw)²}` is `(∫_0^{kz} e^{−t²} dt)/k`. -/
theorem originSegInt_cexp_neg_sq {k : ℂ} (hk : k ≠ 0) (z : ℂ) :
    originSegInt (fun w => cexp (-(k * w) ^ 2)) z = erfPrim (k * z) / k := by
  have hF : ∀ w, HasDerivAt (fun w => erfPrim (k * w) / k) (cexp (-(k * w) ^ 2)) w := by
    intro w
    have h := ((hasDerivAt_erfPrim (k * w)).comp w ((hasDerivAt_id w).const_mul k)).div_const k
    convert h using 1
    · rfl
    · field_simp
  rw [originSegInt_eq_of_hasDerivAt (by fun_prop) hF, mul_zero, erfPrim_zero, zero_div, sub_zero]

/-- `κ′ = (√π/2)(1 + i)` (the `ζ` of the lower sign in 7.5.7), `κ′² = πi/2`. -/
noncomputable def fresnelκ' : ℂ := ((√π / 2 : ℝ) : ℂ) * (1 + I)

theorem fresnelκ'_sq : fresnelκ' ^ 2 = π / 2 * I := by
  have h : ((√π / 2 : ℝ) : ℂ) ^ 2 = π / 4 := by
    rw [← ofReal_pow, div_pow, Real.sq_sqrt Real.pi_pos.le]; push_cast; ring
  rw [fresnelκ', mul_pow, h]
  ring_nf
  rw [I_sq]
  ring

theorem fresnelκ'_ne_zero : fresnelκ' ≠ 0 := by
  rw [fresnelκ']
  refine mul_ne_zero (ofReal_ne_zero.mpr (by positivity)) ?_
  intro h
  have := congrArg im h
  simp at this

/-- `C(z) − iS(z) = (∫_0^{κ′z} e^{−t²} dt)/κ′`. -/
theorem fresnelC_sub_S (z : ℂ) :
    fresnelC z - I * fresnelS z = erfPrim (fresnelκ' * z) / fresnelκ' := by
  rw [← originSegInt_cexp_neg_sq fresnelκ'_ne_zero, fresnelC, fresnelS, originSegInt,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have h : -(fresnelκ' * (z * s)) ^ 2 = -(π / 2 * I * (z * s) ^ 2) := by
    rw [mul_pow, fresnelκ'_sq]
  rw [h, (cexp_fresnel_pm (z * s)).2]
  ring

/-- **DLMF 7.5.8**, upper sign (`ζ = (√π/2)(1 − i)z`): `C + iS = ((1 + i)/2) erf ζ`. -/
theorem dlmf_7_5_8_plus (z : ℂ) :
    fresnelC z + I * fresnelS z = (1 + I) / 2 * erf (fresnelκ * z) := by
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have hκ := fresnelκ_ne_zero
  rw [← fresnelP_eq_C_add_S, fresnelP_eq, erf_eq]
  rw [div_eq_iff hκ]
  simp only [fresnelκ]
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- **DLMF 7.5.8**, lower sign (`ζ = (√π/2)(1 + i)z`): `C − iS = ((1 − i)/2) erf ζ`. -/
theorem dlmf_7_5_8_minus (z : ℂ) :
    fresnelC z - I * fresnelS z = (1 - I) / 2 * erf (fresnelκ' * z) := by
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have hκ := fresnelκ'_ne_zero
  rw [fresnelC_sub_S, erf_eq, div_eq_iff hκ]
  simp only [fresnelκ']
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- `w(iζ) = e^{ζ²} erfc ζ`. -/
theorem faddeeva_I_mul (ζ : ℂ) : faddeeva (I * ζ) = cexp (ζ ^ 2) * erfc ζ := by
  rw [dlmf_7_2_3, show -I * (I * ζ) = ζ by ring_nf; rw [I_sq]; ring]
  congr 2
  ring_nf
  rw [I_sq]
  ring

/-- **DLMF 7.5.9**, upper sign: `C + iS = ((1 + i)/2)(1 − e^{πiz²/2} w(iζ))`. -/
theorem dlmf_7_5_9_plus (z : ℂ) :
    fresnelC z + I * fresnelS z =
      (1 + I) / 2 * (1 - cexp (π / 2 * I * z ^ 2) * faddeeva (I * (fresnelκ * z))) := by
  rw [faddeeva_I_mul, ← mul_assoc, ← Complex.exp_add,
    show π / 2 * I * z ^ 2 + (fresnelκ * z) ^ 2 = 0 by rw [mul_pow, fresnelκ_sq]; ring,
    Complex.exp_zero, one_mul, show 1 - erfc (fresnelκ * z) = erf (fresnelκ * z) by
      rw [dlmf_7_2_2]; ring, dlmf_7_5_8_plus]

/-- **DLMF 7.5.9**, lower sign: `C − iS = ((1 − i)/2)(1 − e^{−πiz²/2} w(iζ))`. -/
theorem dlmf_7_5_9_minus (z : ℂ) :
    fresnelC z - I * fresnelS z =
      (1 - I) / 2 * (1 - cexp (-(π / 2 * I * z ^ 2)) * faddeeva (I * (fresnelκ' * z))) := by
  rw [faddeeva_I_mul, ← mul_assoc, ← Complex.exp_add,
    show -(π / 2 * I * z ^ 2) + (fresnelκ' * z) ^ 2 = 0 by rw [mul_pow, fresnelκ'_sq]; ring,
    Complex.exp_zero, one_mul, show 1 - erfc (fresnelκ' * z) = erf (fresnelκ' * z) by
      rw [dlmf_7_2_2]; ring, dlmf_7_5_8_minus]

/-- **DLMF 7.5.10**, upper sign: `g + if = ((1 + i)/2) e^{ζ²} erfc ζ`. -/
theorem dlmf_7_5_10_plus (z : ℂ) :
    fresnelAuxG z + I * fresnelAuxF z =
      (1 + I) / 2 * cexp ((fresnelκ * z) ^ 2) * erfc (fresnelκ * z) := by
  rw [← dlmf_7_5_5, fresnelF_eq_erfc, mul_pow, fresnelκ_sq]
  ring_nf

/-- **DLMF 7.5.10**, lower sign: `g − if = ((1 − i)/2) e^{ζ²} erfc ζ`. -/
theorem dlmf_7_5_10_minus (z : ℂ) :
    fresnelAuxG z - I * fresnelAuxF z =
      (1 - I) / 2 * cexp ((fresnelκ' * z) ^ 2) * erfc (fresnelκ' * z) := by
  have h6 := dlmf_7_5_6_minus z
  have h8 := dlmf_7_5_8_minus z
  rw [dlmf_7_2_2, mul_pow, fresnelκ'_sq]
  have hinv : cexp (π / 2 * I * z ^ 2) * cexp (-(π / 2 * I * z ^ 2)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  calc fresnelAuxG z - I * fresnelAuxF z
      = cexp (π / 2 * I * z ^ 2) * (cexp (-(π / 2 * I * z ^ 2)) *
          (fresnelAuxG z - I * fresnelAuxF z)) := by rw [← mul_assoc, hinv, one_mul]
    _ = cexp (π / 2 * I * z ^ 2) * ((1 - I) / 2 - (fresnelC z - I * fresnelS z)) := by rw [h6]
    _ = _ := by rw [h8]; ring

/-! ### 7.5.11–7.5.12 -/

/-- The auxiliary function `f` on the real axis. -/
noncomputable def fresnelAuxFR (x : ℝ) : ℝ :=
  (1 / 2 - fresnelSR x) * Real.cos (π / 2 * x ^ 2) -
    (1 / 2 - fresnelCR x) * Real.sin (π / 2 * x ^ 2)

/-- The auxiliary function `g` on the real axis. -/
noncomputable def fresnelAuxGR (x : ℝ) : ℝ :=
  (1 / 2 - fresnelCR x) * Real.cos (π / 2 * x ^ 2) +
    (1 / 2 - fresnelSR x) * Real.sin (π / 2 * x ^ 2)

theorem fresnelAuxF_ofReal (x : ℝ) : fresnelAuxF x = (fresnelAuxFR x : ℂ) := by
  rw [fresnelAuxF, fresnelAuxFR, fresnelC_ofReal', fresnelS_ofReal']
  push_cast
  ring

theorem fresnelAuxG_ofReal (x : ℝ) : fresnelAuxG x = (fresnelAuxGR x : ℂ) := by
  rw [fresnelAuxG, fresnelAuxGR, fresnelC_ofReal', fresnelS_ofReal']
  push_cast
  ring

/-- **DLMF 7.5.11**: `|𝓕(x)|² = f(x)² + g(x)²` (DLMF states it for `x ≥ 0`; it holds for every
real `x`). -/
theorem dlmf_7_5_11 (x : ℝ) : ‖fresnelF x‖ ^ 2 = fresnelAuxFR x ^ 2 + fresnelAuxGR x ^ 2 := by
  rw [dlmf_7_3_F4, fresnelAuxFR, fresnelAuxGR]
  linear_combination (-((1 / 2 - fresnelCR x) ^ 2 + (1 / 2 - fresnelSR x) ^ 2)) *
    Real.sin_sq_add_cos_sq (π / 2 * x ^ 2)

/-- **DLMF 7.5.12**: `|𝓕(x)|² = 2 + f(−x)² + g(−x)² − 2√2 cos(π/4 + πx²/2) f(−x)
− 2√2 cos(π/4 − πx²/2) g(−x)` (DLMF states it for `x ≤ 0`; it holds for every real `x`). -/
theorem dlmf_7_5_12 (x : ℝ) :
    ‖fresnelF x‖ ^ 2 = 2 + fresnelAuxFR (-x) ^ 2 + fresnelAuxGR (-x) ^ 2 -
      2 * √2 * Real.cos (π / 4 + π / 2 * x ^ 2) * fresnelAuxFR (-x) -
      2 * √2 * Real.cos (π / 4 - π / 2 * x ^ 2) * fresnelAuxGR (-x) := by
  rw [dlmf_7_3_F4, fresnelAuxFR, fresnelAuxGR, fresnelCR_neg, fresnelSR_neg, neg_sq,
    Real.cos_add, Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  set c := Real.cos (π / 2 * x ^ 2)
  set s := Real.sin (π / 2 * x ^ 2)
  have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  linear_combination (-((1 / 2 + fresnelCR x) ^ 2 + (1 / 2 + fresnelSR x) ^ 2) +
    2 * ((1 / 2 + fresnelCR x) + (1 / 2 + fresnelSR x))) * hcs +
    ((c - s) * ((1 / 2 + fresnelSR x) * c - (1 / 2 + fresnelCR x) * s) +
      (c + s) * ((1 / 2 + fresnelCR x) * c + (1 / 2 + fresnelSR x) * s)) * h2

end Azurite.DLMF
