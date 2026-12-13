/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section18CF

@[expose] public section

/-!
# §7.19: Voigt functions

`U(x, t)`, `V(x, t)` (7.19.1–7.19.2) and the line-broadening function `H(a, u)` (7.19.4) are
defined by DLMF's integrals over `ℝ`. Statements are for `t > 0`, as in DLMF.

**Method.** The key step is the Laplace form `U + iV = ∫₀^∞ e^{−(1−ix)s − ts²} ds`
(`voigt_laplace`): write `1/(1 − iy) = ∫₀^∞ e^{−(1−iy)s} ds`, swap the integrals (Fubini), and
evaluate the Gaussian integral `∫ e^{−(x−y)²/(4t)} e^{isy} dy = √(4πt) e^{ixs − ts²}`. Then:
* completing the square, `ts² + (1 − ix)s = (√t s + z)² − z²`, gives 7.19.3 directly from the
  definition `erfc z = (2/√π) ∫₀^∞ e^{−(z+s)²} ds`;
* the real and imaginary parts, rescaled by `s = at`, give 7.19.10–7.19.11;
* dominated convergence as `t → 0+` gives 7.19.5;
* differentiating the closed form of 7.19.3, `2t ∂W/∂x = (−x − i)W + i`, gives 7.19.8–7.19.9.

7.19.4, 7.19.6 and 7.19.7 come directly from the definitions (substitution, reflection, and the
heat-kernel normalization `∫ e^{−(x−y)²/(4t)} dy = √(4πt)`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- **DLMF 7.19.1**: `U(x, t) = (1/√(4πt)) ∫ e^{−(x−y)²/(4t)}/(1 + y²) dy`. -/
noncomputable def voigtU (x t : ℝ) : ℝ :=
  1 / √(4 * π * t) * ∫ y : ℝ, Real.exp (-(x - y) ^ 2 / (4 * t)) / (1 + y ^ 2)

/-- **DLMF 7.19.2**: `V(x, t) = (1/√(4πt)) ∫ y e^{−(x−y)²/(4t)}/(1 + y²) dy`. -/
noncomputable def voigtV (x t : ℝ) : ℝ :=
  1 / √(4 * π * t) * ∫ y : ℝ, y * Real.exp (-(x - y) ^ 2 / (4 * t)) / (1 + y ^ 2)

/-- **DLMF 7.19.4**: the line-broadening function
`H(a, u) = (a/π) ∫ e^{−t²}/((u − t)² + a²) dt`. -/
noncomputable def lineH (a u : ℝ) : ℝ :=
  a / π * ∫ t : ℝ, Real.exp (-t ^ 2) / ((u - t) ^ 2 + a ^ 2)

/-! ### The heat kernel -/

theorem integrable_heat (x : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable fun y : ℝ => Real.exp (-(x - y) ^ 2 / (4 * t)) := by
  have h := (integrable_exp_neg_mul_sq (b := 1 / (4 * t)) (by positivity)).comp_sub_left x
  refine h.congr (Eventually.of_forall fun y => ?_)
  simp only
  congr 1; ring

theorem integral_heat (x : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ y : ℝ, Real.exp (-(x - y) ^ 2 / (4 * t)) = √(4 * π * t) := by
  have h := integral_sub_left_eq_self (fun y : ℝ => Real.exp (-(1 / (4 * t)) * y ^ 2)) volume x
  have e : ∀ y : ℝ, Real.exp (-(x - y) ^ 2 / (4 * t)) = Real.exp (-(1 / (4 * t)) * (x - y) ^ 2) :=
    fun y => by congr 1; ring
  simp_rw [e]
  rw [h, integral_gaussian]
  congr 1; field_simp

/-- `∫ e^{−(x−y)²/(4t)} e^{isy} dy = √(4πt) e^{ixs − ts²}`. -/
theorem integral_heat_cexp (x s : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ y : ℝ, cexp (-(x - y) ^ 2 / (4 * t)) * cexp (I * s * y) =
      ((√(4 * π * t) : ℝ) : ℂ) * cexp (I * x * s - t * s ^ 2) := by
  have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have hb : (-(1 / (4 * (t : ℂ)))).re < 0 := by
    rw [show (-(1 / (4 * (t : ℂ)))) = ((-(1 / (4 * t)) : ℝ) : ℂ) by push_cast; ring, ofReal_re]
    have : 0 < 1 / (4 * t) := by positivity
    linarith
  have h := integral_cexp_quadratic hb (x / (2 * t) + I * s) (-x ^ 2 / (4 * t))
  have e : ∀ y : ℝ, cexp (-(x - y) ^ 2 / (4 * t)) * cexp (I * s * y) =
      cexp (-(1 / (4 * (t : ℂ))) * y ^ 2 + (x / (2 * t) + I * s) * y + -x ^ 2 / (4 * t)) := by
    intro y; rw [← Complex.exp_add]; congr 1; field_simp; ring
  simp_rw [e]
  rw [h]
  congr 1
  · rw [show (π : ℂ) / -(-(1 / (4 * (t : ℂ)))) = ((4 * π * t : ℝ) : ℂ) by push_cast; field_simp,
      Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]
    norm_num
  · congr 1
    field_simp
    ring_nf
    rw [I_sq]
    ring

/-! ### The Laplace form `U + iV = ∫₀^∞ e^{−(1−ix)s − ts²} ds` -/

theorem integrable_voigtU_integrand (x : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable fun y : ℝ => Real.exp (-(x - y) ^ 2 / (4 * t)) / (1 + y ^ 2) := by
  refine (integrable_heat x ht).mono'
    ((Continuous.div (by fun_prop) (by fun_prop) fun y => by positivity).aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact div_le_self (by positivity) (by nlinarith [sq_nonneg y])

theorem integrable_voigtV_integrand (x : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable fun y : ℝ => y * Real.exp (-(x - y) ^ 2 / (4 * t)) / (1 + y ^ 2) := by
  refine (integrable_heat x ht).mono'
    ((Continuous.div (by fun_prop) (by fun_prop) fun y => by positivity).aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
    abs_of_pos (by positivity : (0 : ℝ) < 1 + y ^ 2), div_le_iff₀ (by positivity)]
  have := Real.exp_pos (-(x - y) ^ 2 / (4 * t))
  nlinarith [abs_nonneg y, sq_abs y, sq_nonneg (|y| - 1)]

/-- `1/(1 − iy) = ∫₀^∞ e^{−(1−iy)s} ds`. -/
theorem inv_one_sub_I_mul (y : ℝ) :
    ∫ s in Ioi (0 : ℝ), cexp (-(1 - I * y) * s) = 1 / (1 - I * y) := by
  have ha : (-(1 - I * (y : ℂ))).re < 0 := by simp
  rw [integral_exp_mul_complex_Ioi ha 0]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero]
  rw [neg_div, div_neg, neg_neg]

theorem voigt_add_I_eq (x : ℝ) {t : ℝ} (ht : 0 < t) :
    (voigtU x t : ℂ) + I * voigtV x t = 1 / ((√(4 * π * t) : ℝ) : ℂ) *
      ∫ y : ℝ, cexp (-(x - y) ^ 2 / (4 * t)) * (1 / (1 - I * y)) := by
  have hU : Integrable fun y : ℝ =>
      ((Real.exp (-(x - y) ^ 2 / (4 * t)) / (1 + y ^ 2) : ℝ) : ℂ) :=
    (integrable_voigtU_integrand x ht).ofReal
  have hV : Integrable fun y : ℝ =>
      ((y * Real.exp (-(x - y) ^ 2 / (4 * t)) / (1 + y ^ 2) : ℝ) : ℂ) :=
    (integrable_voigtV_integrand x ht).ofReal
  rw [voigtU, voigtV]
  push_cast
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, mul_left_comm I, ← mul_add,
    ← integral_const_mul,
    ← integral_add hU (hV.const_mul I)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h1 : (1 + (y : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by positivity : (1 + y ^ 2 : ℝ) ≠ 0)
  have h2 : (1 - I * y) ≠ 0 := by
    intro h; have := congrArg re h; simp at this
  simp only
  push_cast
  have key : 1 / (1 - I * y) = (1 + I * y) / (1 + (y : ℂ) ^ 2) := by
    rw [div_eq_div_iff h2 h1]; ring_nf; rw [I_sq]; ring
  rw [key]
  ring

/-- **The Laplace form**: `U(x, t) + iV(x, t) = ∫₀^∞ e^{−(1−ix)s − ts²} ds`, `t > 0`. -/
theorem voigt_laplace (x : ℝ) {t : ℝ} (ht : 0 < t) :
    (voigtU x t : ℂ) + I * voigtV x t =
      ∫ s in Ioi (0 : ℝ), cexp (-(1 - I * x) * s - t * s ^ 2) := by
  rw [voigt_add_I_eq x ht]
  set F : ℝ → ℝ → ℂ := fun y s => cexp (-(x - y) ^ 2 / (4 * t)) * cexp (-(1 - I * y) * s)
  have hin : ∀ y : ℝ, cexp (-(x - y) ^ 2 / (4 * t)) * (1 / (1 - I * y)) =
      ∫ s in Ioi (0 : ℝ), F y s := fun y => by
    rw [← inv_one_sub_I_mul, ← integral_const_mul]
  simp_rw [hin]
  have hG : Integrable fun y : ℝ => cexp (-(x - y) ^ 2 / (4 * t)) := by
    have hG0 : Integrable fun y : ℝ => ((Real.exp (-(x - y) ^ 2 / (4 * t)) : ℝ) : ℂ) :=
      (integrable_heat x ht).ofReal
    refine hG0.congr (Eventually.of_forall fun y => ?_)
    simp only; rw [Complex.ofReal_exp]; push_cast; ring_nf
  have hE : Integrable (fun s : ℝ => cexp (-1 * s)) (volume.restrict (Ioi 0)) :=
    integrableOn_exp_mul_complex_Ioi (by simp) 0
  have hF : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi 0))) := by
    refine (hG.mul_prod hE).mono (by fun_prop) (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry, F, norm_mul, Complex.norm_exp]
    apply le_of_eq; congr 2; simp
  rw [integral_integral_swap hF]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  simp only [F]
  have e : ∀ y : ℝ, cexp (-(x - y) ^ 2 / (4 * t)) * cexp (-(1 - I * y) * s) =
      cexp (-s) * (cexp (-(x - y) ^ 2 / (4 * t)) * cexp (I * s * y)) := by
    intro y; simp only [← Complex.exp_add]; congr 1; ring
  simp_rw [e]
  rw [integral_const_mul, integral_heat_cexp x s ht]
  have hs : ((√(4 * π * t) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp
  rw [← Complex.exp_add]; congr 1; ring

/-! ### 7.19.3 -/

theorem sqrt_pi_div_four_mul {t : ℝ} (ht : 0 < t) : √(π / (4 * t)) = √π / (2 * √t) := by
  rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul (by norm_num),
    show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-- **DLMF 7.19.3**: `U(x, t) + iV(x, t) = √(π/(4t)) e^{z²} erfc z`, `z = (1 − ix)/(2√t)`. -/
theorem dlmf_7_19_3 (x : ℝ) {t : ℝ} (ht : 0 < t) :
    (voigtU x t : ℂ) + I * voigtV x t =
      ((√(π / (4 * t)) : ℝ) : ℂ) * cexp (((1 - I * x) / (2 * √t)) ^ 2) *
        erfc ((1 - I * x) / (2 * √t)) := by
  set z : ℂ := (1 - I * x) / (2 * √t) with hz
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  have hst' : ((√t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hst.ne'
  have hsq : ((√t : ℝ) : ℂ) ^ 2 = t := by rw [← ofReal_pow, Real.sq_sqrt ht.le]
  rw [voigt_laplace x ht]
  have e : ∀ s : ℝ, cexp (-(1 - I * x) * s - t * s ^ 2) =
      cexp (z ^ 2) * cexp (-(z + ((√t * s : ℝ) : ℂ)) ^ 2) := by
    intro s
    rw [← Complex.exp_add]
    congr 1
    rw [hz, ← hsq]
    push_cast
    field_simp
    ring
  simp_rw [e]
  rw [integral_const_mul]
  have h := integral_comp_mul_left_Ioi (fun r : ℝ => cexp (-(z + r) ^ 2)) 0 hst
  rw [mul_zero] at h
  rw [h, erfc, sqrt_pi_div_four_mul ht, Complex.real_smul]
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  push_cast
  field_simp

/-! ### 7.19.10–7.19.11 -/

theorem cexp_voigt_split (x t s : ℝ) :
    cexp (-(1 - I * x) * s - t * s ^ 2) =
      ((Real.exp (-s - t * s ^ 2) * Real.cos (x * s) : ℝ) : ℂ) +
        I * ((Real.exp (-s - t * s ^ 2) * Real.sin (x * s) : ℝ) : ℂ) := by
  have : -(1 - I * x) * s - t * s ^ 2 = ((-s - t * s ^ 2 : ℝ) : ℂ) + ((x * s : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_mul_I, ← ofReal_exp, ← ofReal_cos, ← ofReal_sin]
  push_cast; ring

theorem integrableOn_voigt_cos (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s : ℝ => Real.exp (-s - t * s ^ 2) * Real.cos (x * s)) (Ioi 0) := by
  refine (exp_neg_integrableOn_Ioi 0 one_pos).mono' (by fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hs : (0 : ℝ) < s := hs
  calc Real.exp (-s - t * s ^ 2) * |Real.cos (x * s)| ≤ Real.exp (-1 * s) * 1 := by
        gcongr
        · nlinarith [mul_nonneg ht (sq_nonneg s)]
        · exact Real.abs_cos_le_one _
    _ = _ := mul_one _

theorem integrableOn_voigt_sin (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun s : ℝ => Real.exp (-s - t * s ^ 2) * Real.sin (x * s)) (Ioi 0) := by
  refine (exp_neg_integrableOn_Ioi 0 one_pos).mono' (by fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hs : (0 : ℝ) < s := hs
  calc Real.exp (-s - t * s ^ 2) * |Real.sin (x * s)| ≤ Real.exp (-1 * s) * 1 := by
        gcongr
        · nlinarith [mul_nonneg ht (sq_nonneg s)]
        · exact Real.abs_sin_le_one _
    _ = _ := mul_one _

theorem integral_voigt_split (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in Ioi (0 : ℝ), cexp (-(1 - I * x) * s - t * s ^ 2) =
      ((∫ s in Ioi (0 : ℝ), Real.exp (-s - t * s ^ 2) * Real.cos (x * s) : ℝ) : ℂ) +
        I * ((∫ s in Ioi (0 : ℝ), Real.exp (-s - t * s ^ 2) * Real.sin (x * s) : ℝ) : ℂ) := by
  have hc : IntegrableOn (fun s : ℝ =>
      ((Real.exp (-s - t * s ^ 2) * Real.cos (x * s) : ℝ) : ℂ)) (Ioi 0) :=
    (integrableOn_voigt_cos x ht).ofReal
  have hs : IntegrableOn (fun s : ℝ =>
      ((Real.exp (-s - t * s ^ 2) * Real.sin (x * s) : ℝ) : ℂ)) (Ioi 0) :=
    (integrableOn_voigt_sin x ht).ofReal
  simp_rw [cexp_voigt_split]
  rw [integral_add hc (hs.const_mul I), integral_const_mul, integral_complex_ofReal,
    integral_complex_ofReal]

theorem voigtU_eq_integral (x : ℝ) {t : ℝ} (ht : 0 < t) :
    voigtU x t = ∫ s in Ioi (0 : ℝ), Real.exp (-s - t * s ^ 2) * Real.cos (x * s) := by
  have h := voigt_laplace x ht
  rw [integral_voigt_split x ht.le] at h
  have := congrArg re h
  simpa using this

theorem voigtV_eq_integral (x : ℝ) {t : ℝ} (ht : 0 < t) :
    voigtV x t = ∫ s in Ioi (0 : ℝ), Real.exp (-s - t * s ^ 2) * Real.sin (x * s) := by
  have h := voigt_laplace x ht
  rw [integral_voigt_split x ht.le] at h
  have := congrArg im h
  simpa using this

/-- **DLMF 7.19.10**: `U(u/a, 1/(4a²)) = a ∫₀^∞ e^{−at − t²/4} cos(ut) dt`, `a > 0`. -/
theorem dlmf_7_19_10 (u : ℝ) {a : ℝ} (ha : 0 < a) :
    voigtU (u / a) (1 / (4 * a ^ 2)) =
      a * ∫ t in Ioi (0 : ℝ), Real.exp (-a * t - 1 / 4 * t ^ 2) * Real.cos (u * t) := by
  rw [voigtU_eq_integral _ (by positivity)]
  have h := integral_comp_mul_left_Ioi
    (fun s : ℝ => Real.exp (-s - 1 / (4 * a ^ 2) * s ^ 2) * Real.cos (u / a * s)) 0 ha
  rw [mul_zero, smul_eq_mul] at h
  rw [show (∫ s in Ioi (0 : ℝ), Real.exp (-s - 1 / (4 * a ^ 2) * s ^ 2) * Real.cos (u / a * s)) =
      a * ∫ t in Ioi (0 : ℝ), Real.exp (-(a * t) - 1 / (4 * a ^ 2) * (a * t) ^ 2) *
        Real.cos (u / a * (a * t)) by
    rw [h, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  congr 2
  · field_simp
  · field_simp

/-- **DLMF 7.19.11**: `V(u/a, 1/(4a²)) = a ∫₀^∞ e^{−at − t²/4} sin(ut) dt`, `a > 0`. -/
theorem dlmf_7_19_11 (u : ℝ) {a : ℝ} (ha : 0 < a) :
    voigtV (u / a) (1 / (4 * a ^ 2)) =
      a * ∫ t in Ioi (0 : ℝ), Real.exp (-a * t - 1 / 4 * t ^ 2) * Real.sin (u * t) := by
  rw [voigtV_eq_integral _ (by positivity)]
  have h := integral_comp_mul_left_Ioi
    (fun s : ℝ => Real.exp (-s - 1 / (4 * a ^ 2) * s ^ 2) * Real.sin (u / a * s)) 0 ha
  rw [mul_zero, smul_eq_mul] at h
  rw [show (∫ s in Ioi (0 : ℝ), Real.exp (-s - 1 / (4 * a ^ 2) * s ^ 2) * Real.sin (u / a * s)) =
      a * ∫ t in Ioi (0 : ℝ), Real.exp (-(a * t) - 1 / (4 * a ^ 2) * (a * t) ^ 2) *
        Real.sin (u / a * (a * t)) by
    rw [h, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  congr 2
  · field_simp
  · field_simp

/-! ### 7.19.4 -/

/-- **DLMF 7.19.4**: `H(a, u) = (1/(a√π)) U(u/a, 1/(4a²))`, `a > 0`. -/
theorem dlmf_7_19_4 {a : ℝ} (ha : 0 < a) (u : ℝ) :
    lineH a u = 1 / (a * √π) * voigtU (u / a) (1 / (4 * a ^ 2)) := by
  have hpi : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hpi2 : √π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
  have hS : √(4 * π * (1 / (4 * a ^ 2))) = √π / a := by
    rw [show 4 * π * (1 / (4 * a ^ 2)) = (√π / a) ^ 2 by rw [div_pow, hpi2]; field_simp]
    exact Real.sqrt_sq (by positivity)
  set f : ℝ → ℝ := fun τ => Real.exp (-τ ^ 2) / ((u - τ) ^ 2 + a ^ 2) with hf
  have h1 : ∫ y : ℝ, Real.exp (-(u / a - y) ^ 2 / (4 * (1 / (4 * a ^ 2)))) / (1 + y ^ 2) =
      ∫ y : ℝ, (fun s : ℝ => a ^ 2 * f (u - s)) (a * y) := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hf, sub_sub_cancel]
    have : (1 + y ^ 2) ≠ 0 := by positivity
    have : ((a * y) ^ 2 + a ^ 2) ≠ 0 := by positivity
    rw [show -(u / a - y) ^ 2 / (4 * (1 / (4 * a ^ 2))) = -(u - a * y) ^ 2 by field_simp]
    field_simp
    ring
  have h2 := integral_sub_left_eq_self f volume u
  rw [voigtU, hS, h1, Measure.integral_comp_mul_left (fun s => a ^ 2 * f (u - s)) a,
    integral_const_mul, h2, lineH,
    abs_of_pos (inv_pos.2 ha), smul_eq_mul]
  field_simp
  rw [hpi2]
  ring

/-! ### 7.19.5 -/

theorem ofReal_add_I_mul_inj {a b c d : ℝ} (h : (a : ℂ) + I * b = c + I * d) : a = c ∧ b = d := by
  have h1 := congrArg re h
  have h2 := congrArg im h
  simp at h1 h2
  exact ⟨h1, h2⟩

theorem integral_exp_cos_sin (x : ℝ) :
    (∫ s in Ioi (0 : ℝ), Real.exp (-s - 0 * s ^ 2) * Real.cos (x * s)) = 1 / (1 + x ^ 2) ∧
      (∫ s in Ioi (0 : ℝ), Real.exp (-s - 0 * s ^ 2) * Real.sin (x * s)) = x / (1 + x ^ 2) := by
  have h := integral_voigt_split x le_rfl
  have e : ∀ s : ℝ, cexp (-(1 - I * x) * s - ((0 : ℝ) : ℂ) * s ^ 2) =
      cexp (-(1 - I * x) * s) := fun s => by simp
  simp_rw [e, inv_one_sub_I_mul] at h
  have h1 : (1 + (x : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by positivity : (1 + x ^ 2 : ℝ) ≠ 0)
  have h2 : (1 - I * x) ≠ 0 := by intro h0; have := congrArg re h0; simp at this
  have key : 1 / (1 - I * x) = ((1 / (1 + x ^ 2) : ℝ) : ℂ) + I * ((x / (1 + x ^ 2) : ℝ) : ℂ) := by
    push_cast
    rw [div_eq_iff h2]; field_simp; ring_nf; rw [I_sq]; ring
  rw [key] at h
  exact ofReal_add_I_mul_inj h.symm

theorem tendsto_voigt_integral (x : ℝ) (g : ℝ → ℝ) (hg : Continuous g)
    (hg1 : ∀ y, |g y| ≤ 1) :
    Tendsto (fun t => ∫ s in Ioi (0 : ℝ), Real.exp (-s - t * s ^ 2) * g (x * s)) (𝓝[>] 0)
      (𝓝 (∫ s in Ioi (0 : ℝ), Real.exp (-s - 0 * s ^ 2) * g (x * s))) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun s => Real.exp (-1 * s))
    (Eventually.of_forall fun t => by fun_prop) ?_ (exp_neg_integrableOn_Ioi 0 one_pos)
    (Eventually.of_forall fun s => ?_)
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : 0 < s) => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-s - t * s ^ 2) * |g (x * s)| ≤ Real.exp (-1 * s) * 1 := by
          gcongr
          · nlinarith [mul_nonneg ht.le (sq_nonneg s)]
          · exact hg1 _
      _ = _ := mul_one _
  · exact ((by fun_prop : Continuous fun t : ℝ => Real.exp (-s - t * s ^ 2) * g (x * s)).tendsto
      0).mono_left nhdsWithin_le_nhds

/-- **DLMF 7.19.5**: `U(x, t) → 1/(1 + x²)` and `V(x, t) → x/(1 + x²)` as `t → 0+`. -/
theorem dlmf_7_19_5 (x : ℝ) :
    Tendsto (fun t => voigtU x t) (𝓝[>] 0) (𝓝 (1 / (1 + x ^ 2))) ∧
      Tendsto (fun t => voigtV x t) (𝓝[>] 0) (𝓝 (x / (1 + x ^ 2))) := by
  obtain ⟨hc, hs⟩ := integral_exp_cos_sin x
  constructor
  · rw [← hc]
    refine (tendsto_voigt_integral x Real.cos Real.continuous_cos Real.abs_cos_le_one).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (voigtU_eq_integral x ht).symm
  · rw [← hs]
    refine (tendsto_voigt_integral x Real.sin Real.continuous_sin Real.abs_sin_le_one).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (voigtV_eq_integral x ht).symm

/-! ### 7.19.6–7.19.7 -/

/-- **DLMF 7.19.6**: `U(−x, t) = U(x, t)` and `V(−x, t) = −V(x, t)`. -/
theorem dlmf_7_19_6 (x t : ℝ) : voigtU (-x) t = voigtU x t ∧ voigtV (-x) t = -voigtV x t := by
  constructor
  · rw [voigtU, voigtU, ← integral_neg_eq_self]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    congr 2
    · ring
    · ring
  · rw [voigtV, voigtV, ← integral_neg_eq_self, ← mul_neg, ← integral_neg]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [show (-x - -y) ^ 2 = (x - y) ^ 2 by ring, show (-y) ^ 2 = y ^ 2 by ring]
    ring

theorem abs_voigtV_integrand_le (x : ℝ) {t : ℝ} (y : ℝ) :
    |y * Real.exp (-(x - y) ^ 2 / (4 * t)) / (1 + y ^ 2)| ≤
      Real.exp (-(x - y) ^ 2 / (4 * t)) := by
  rw [abs_div, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
    abs_of_pos (by positivity : (0 : ℝ) < 1 + y ^ 2), div_le_iff₀ (by positivity)]
  have := Real.exp_pos (-(x - y) ^ 2 / (4 * t))
  nlinarith [abs_nonneg y, sq_abs y, sq_nonneg (|y| - 1)]

/-- **DLMF 7.19.7**: `0 < U(x, t) ≤ 1` and `−1 ≤ V(x, t) ≤ 1`, `t > 0`. -/
theorem dlmf_7_19_7 (x : ℝ) {t : ℝ} (ht : 0 < t) :
    (0 < voigtU x t ∧ voigtU x t ≤ 1) ∧ (-1 ≤ voigtV x t ∧ voigtV x t ≤ 1) := by
  have hS : 0 < √(4 * π * t) := Real.sqrt_pos.2 (by positivity)
  have hH := integrable_heat x ht
  have hI := integral_heat x ht
  have hU := integrable_voigtU_integrand x ht
  have hV := integrable_voigtV_integrand x ht
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [voigtU]
    refine mul_pos (by positivity) ?_
    rw [integral_pos_iff_support_of_nonneg (fun y => by positivity) hU]
    have : Function.support (fun y : ℝ => Real.exp (-(x - y) ^ 2 / (4 * t)) / (1 + y ^ 2)) =
        univ := by
      ext y; simp only [Function.mem_support, mem_univ, iff_true]; positivity
    rw [this]; simp
  · rw [voigtU, div_mul_eq_mul_div, one_mul, div_le_one hS, ← hI]
    refine integral_mono hU hH fun y => ?_
    exact div_le_self (by positivity) (by nlinarith [sq_nonneg y])
  · rw [voigtV, div_mul_eq_mul_div, one_mul, le_div_iff₀ hS, ← hI, neg_one_mul, ← integral_neg]
    exact integral_mono hH.neg hV fun y => neg_le_of_abs_le (abs_voigtV_integrand_le x y)
  · rw [voigtV, div_mul_eq_mul_div, one_mul, div_le_one hS, ← hI]
    exact integral_mono hV hH fun y => le_of_abs_le (abs_voigtV_integrand_le x y)

/-! ### 7.19.8–7.19.9 -/

/-- The closed form of 7.19.3 as a function of `x`. -/
noncomputable def voigtW (t x : ℝ) : ℂ :=
  ((√π / (2 * √t) : ℝ) : ℂ) * cexp (((1 - I * x) / (2 * √t)) ^ 2) *
    erfc ((1 - I * x) / (2 * √t))

theorem voigtU_eq_re (x : ℝ) {t : ℝ} (ht : 0 < t) : voigtU x t = (voigtW t x).re := by
  have h := dlmf_7_19_3 x ht
  rw [sqrt_pi_div_four_mul ht] at h
  rw [voigtW, ← h]; simp

theorem voigtV_eq_im (x : ℝ) {t : ℝ} (ht : 0 < t) : voigtV x t = (voigtW t x).im := by
  have h := dlmf_7_19_3 x ht
  rw [sqrt_pi_div_four_mul ht] at h
  rw [voigtW, ← h]; simp

/-- `2t ∂W/∂x = (−x − i) W + i`. -/
theorem hasDerivAt_voigtW (x : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ W' : ℂ, HasDerivAt (voigtW t) W' x ∧ 2 * t * W' = (-x - I) * voigtW t x + I := by
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  have hst' : ((√t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hst.ne'
  have hsq : ((√t : ℝ) : ℂ) ^ 2 = t := by rw [← ofReal_pow, Real.sq_sqrt ht.le]
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  set z : ℂ := (1 - I * x) / (2 * √t) with hz
  have hzd : HasDerivAt (fun x : ℝ => (1 - I * (x : ℂ)) / (2 * ((√t : ℝ) : ℂ)))
      (-I / (2 * ((√t : ℝ) : ℂ))) x := by
    have h := ((((hasDerivAt_id (x : ℂ)).const_mul I).const_sub 1).div_const
      (2 * ((√t : ℝ) : ℂ))).comp_ofReal
    simpa using h
  have hG : HasDerivAt (fun w : ℂ => cexp (w ^ 2) * erfc w)
      (cexp (z ^ 2) * (2 * z) * erfc z +
        cexp (z ^ 2) * -(2 / ((√π : ℝ) : ℂ) * cexp (-z ^ 2))) z := by
    have h1 := (hasDerivAt_pow 2 z).cexp
    have h2 := h1.mul (hasDerivAt_erfc_complex z)
    convert h2 using 2; push_cast; ring
  have hc := ((hG.comp x hzd).const_mul ((√π / (2 * √t) : ℝ) : ℂ))
  refine ⟨((√π / (2 * √t) : ℝ) : ℂ) * ((cexp (z ^ 2) * (2 * z) * erfc z +
    cexp (z ^ 2) * -(2 / ((√π : ℝ) : ℂ) * cexp (-z ^ 2))) * (-I / (2 * ((√t : ℝ) : ℂ)))), ?_, ?_⟩
  · refine hc.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp only [voigtW, Function.comp_apply]; ring
  · simp only [voigtW, ← hz]
    have he : cexp (z ^ 2) * cexp (-z ^ 2) = 1 := by rw [← Complex.exp_add]; simp
    have h2z : 2 * ((√t : ℝ) : ℂ) * z = 1 - I * x := by rw [hz]; field_simp
    push_cast
    rw [← hsq]
    field_simp
    linear_combination (2 * ((√t : ℝ) : ℂ) * I) * he +
      (((√π : ℝ) : ℂ) * cexp (z ^ 2) * erfc z * (-I)) * h2z +
      (((√π : ℝ) : ℂ) * cexp (z ^ 2) * erfc z * x) * I_sq

theorem hasDerivAt_re_im {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun x => (f x).re) f'.re x ∧ HasDerivAt (fun x => (f x).im) f'.im x :=
  ⟨by simpa using! Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h,
    by simpa using! Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h⟩

/-- **DLMF 7.19.8**: `V(x, t) = x U(x, t) + 2t ∂U(x, t)/∂x`, `t > 0`. -/
theorem dlmf_7_19_8 (x : ℝ) {t : ℝ} (ht : 0 < t) :
    voigtV x t = x * voigtU x t + 2 * t * deriv (fun x => voigtU x t) x := by
  obtain ⟨W', hd, hW⟩ := hasDerivAt_voigtW x ht
  have hfun : (fun x => voigtU x t) = fun x => (voigtW t x).re :=
    funext fun y => voigtU_eq_re y ht
  rw [hfun, (hasDerivAt_re_im hd).1.deriv, voigtU_eq_re x ht, voigtV_eq_im x ht]
  have := congrArg re hW
  simp at this
  linarith

/-- **DLMF 7.19.9**: `U(x, t) = 1 − x V(x, t) − 2t ∂V(x, t)/∂x`, `t > 0`. -/
theorem dlmf_7_19_9 (x : ℝ) {t : ℝ} (ht : 0 < t) :
    voigtU x t = 1 - x * voigtV x t - 2 * t * deriv (fun x => voigtV x t) x := by
  obtain ⟨W', hd, hW⟩ := hasDerivAt_voigtW x ht
  have hfun : (fun x => voigtV x t) = fun x => (voigtW t x).im :=
    funext fun y => voigtV_eq_im y ht
  rw [hfun, (hasDerivAt_re_im hd).2.deriv, voigtU_eq_re x ht, voigtV_eq_im x ht]
  have := congrArg im hW
  simp at this
  linarith

end Azurite.DLMF
