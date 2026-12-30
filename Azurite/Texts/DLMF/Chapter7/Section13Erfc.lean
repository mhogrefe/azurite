/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section13Phase
public import Azurite.Texts.DLMF.Chapter7.Section13Real

@[expose] public section

/-!
# §7.13: counting the solutions of `erfc v = c`

These are tools for §7.13(i)–(ii). The zeros of `erf` are the solutions of `erfc v = 1`. The zeros
`z` of `erfc` correspond to the solutions `v = −z̄` of `erfc v = 2`. We count them in squares
`[0, X]²` of the variable `u = e^{−iπ/4} v`.
- **Bottom and left edges** (`v` on the rays `ph v = π/4`, `3π/4`): the phase is exact, through
  the Fresnel integrals: `erf(e^{iπ/4} r) = (1 + i)(C(τ) − iS(τ))` and
  `erfc(e^{−iπ/4} r) = (1 − i) e^{iπτ²/2}(g(τ) + if(τ))`, `τ = r√(2/π)`.
- **Right and top edges**: 7.12.1 gives `erfc v = e^{−v²}(1 + η)/(√π v)` with `|η| ≤ C/|v|²`.
-/

open Complex Filter Topology Set
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-- `ω = e^{iπ/4}`. -/
noncomputable def ω8 : ℂ := cexp (((π / 4 : ℝ) : ℂ) * I)

theorem hasPhase_ω8 : HasPhase ω8 (π / 4) := by
  have := hasPhase_exp (((π / 4 : ℝ) : ℂ) * I)
  rwa [show ((((π / 4 : ℝ) : ℂ) * I).im) = π / 4 by simp] at this

theorem norm_ω8 : ‖ω8‖ = 1 := norm_exp_ofReal_mul_I _

theorem ω8_ne_zero : ω8 ≠ 0 := Complex.exp_ne_zero _

theorem ω8_eq : ω8 = ((√2 / 2 : ℝ) : ℂ) * (1 + I) := by
  rw [ω8, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  push_cast
  ring

theorem ω8_sq : ω8 ^ 2 = I := by
  rw [ω8, ← Complex.exp_natCast_mul]
  push_cast
  rw [show (2 : ℂ) * (π / 4 * I) = (π / 2 : ℝ) * I by push_cast; ring, Complex.exp_mul_I,
    ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

theorem conj_ω8 : conj ω8 = ((√2 / 2 : ℝ) : ℂ) * (1 - I) := by
  rw [ω8_eq, map_mul, Complex.conj_ofReal, map_add, map_one, Complex.conj_I]
  ring

theorem ω8_mul_conj : ω8 * conj ω8 = 1 := by
  rw [mul_conj, normSq_eq_norm_sq, norm_ω8]; simp

theorem ω8_mul_I : ω8 * I = -conj ω8 := by
  rw [conj_ω8, ω8_eq]
  linear_combination (((√2 / 2 : ℝ) : ℂ)) * I_sq

/-! ### `erf` and `erfc` on the rays `ph v = ±π/4` -/

/-- The Fresnel variable `τ = r√(2/π)`. -/
noncomputable def fresnelVar (r : ℝ) : ℝ := r * (√2 / √π)

theorem erf_conj_ω8_mul (r : ℝ) :
    erf (conj ω8 * r) = (1 - I) * (fresnelCR (fresnelVar r) + I * fresnelSR (fresnelVar r)) := by
  have h := dlmf_7_5_8_plus (fresnelVar r)
  rw [fresnelC_ofReal', fresnelS_ofReal'] at h
  have hκ : fresnelκ * ((fresnelVar r : ℝ) : ℂ) = conj ω8 * r := by
    rw [fresnelκ, conj_ω8, fresnelVar]
    have h2 : (√2 : ℝ) ≠ 0 := by positivity
    have hs : (√π : ℝ) ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    push_cast
    field_simp
  rw [hκ] at h
  have h1I : (1 + I : ℂ) ≠ 0 := one_add_I_ne_zero
  rw [h, ← mul_assoc, show (1 - I) * ((1 + I) / 2) = (1 : ℂ) by
    field_simp; linear_combination -I_sq, one_mul]

theorem erf_ω8_mul (r : ℝ) :
    erf (ω8 * r) = (1 + I) * (fresnelCR (fresnelVar r) - I * fresnelSR (fresnelVar r)) := by
  have h := congrArg conj (erf_conj_ω8_mul r)
  rw [← erf_conj, map_mul, Complex.conj_conj, Complex.conj_ofReal] at h
  rw [h, map_mul, map_sub, map_add, map_one, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.conj_ofReal]
  ring

/-- On the ray `ph v = −π/4`: `erfc(e^{−iπ/4} r) = (1 − i) e^{iπτ²/2}(g(τ) + i f(τ))`. -/
theorem erfc_conj_ω8_mul (r : ℝ) :
    erfc (conj ω8 * r) = (1 - I) * (cexp (π / 2 * I * ((fresnelVar r : ℝ) : ℂ) ^ 2) *
      (fresnelAuxGR (fresnelVar r) + I * fresnelAuxFR (fresnelVar r))) := by
  have h5 := dlmf_7_5_5 (fresnelVar r)
  rw [fresnelAuxF_ofReal, fresnelAuxG_ofReal] at h5
  have hF : fresnelF (fresnelVar r) = cexp (π / 2 * I * ((fresnelVar r : ℝ) : ℂ) ^ 2) *
      (fresnelAuxGR (fresnelVar r) + I * fresnelAuxFR (fresnelVar r)) := by
    rw [← h5, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  rw [← hF, dlmf_7_2_2, erf_conj_ω8_mul, fresnelF_eq, fresnelP_eq_C_add_S, fresnelC_ofReal',
    fresnelS_ofReal']
  linear_combination (1 / 2 : ℂ) * I_sq

/-! ### The remainder of 7.12.1 after one term -/

/-- `η` with `erfc v = e^{−v²}(1 + η(v))/(√π v)`. -/
noncomputable def erfcEta (v : ℂ) : ℂ := erfc v * (√π * v * cexp (v ^ 2)) - 1

theorem erfc_eq_eta {v : ℂ} (hv : v ≠ 0) :
    erfc v = cexp (-v ^ 2) / (√π * v) * (1 + erfcEta v) := by
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have he : cexp (-v ^ 2) * cexp (v ^ 2) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [erfcEta]
  field_simp
  linear_combination (-(erfc v * ((√π : ℝ) : ℂ) * v)) * he

theorem continuousOn_erfcEta : ContinuousOn erfcEta {v | v ≠ 0} :=
  ((dlmf_7_2_i_erfc_entire.continuous.mul (by fun_prop)).sub continuous_const).continuousOn

/-- `|η(v)| ≤ C/|v|²` in `|ph v| ≤ π/2`. -/
theorem norm_erfcEta_le : ∃ C : ℝ, ∀ v : ℂ, v ≠ 0 → |arg v| ≤ π / 2 →
    ‖erfcEta v‖ ≤ C / ‖v‖ ^ 2 := by
  have hπ := Real.pi_pos
  obtain ⟨C, hC⟩ := dlmf_7_12_1 1 (δ := π / 4) (by positivity) (by linarith)
  refine ⟨C * √π, fun v hv harg => ?_⟩
  have h := (hC v hv (by linarith)).1
  have hs : 0 < √π := Real.sqrt_pos.2 hπ
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have he : ‖cexp (-v ^ 2)‖ * ‖cexp (v ^ 2)‖ = 1 := by
    rw [← norm_mul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, norm_one]
  have e : erfcEta v = (erfc v - erfcAsymp 1 v) * (√π * v * cexp (v ^ 2)) := by
    rw [erfcEta, erfcAsymp]
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, ascPochhammer_zero,
      Polynomial.eval_one, mul_one, one_div]
    have hs' : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
    have he' : cexp (-v ^ 2) * cexp (v ^ 2) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    field_simp
    linear_combination v * he'
  rw [e, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  calc ‖erfc v - erfcAsymp 1 v‖ * (√π * ‖v‖ * ‖cexp (v ^ 2)‖)
      ≤ C * (‖cexp (-v ^ 2)‖ / ‖v‖ ^ (2 * 1 + 1)) * (√π * ‖v‖ * ‖cexp (v ^ 2)‖) := by gcongr
    _ = C * √π / ‖v‖ ^ 2 * (‖cexp (-v ^ 2)‖ * ‖cexp (v ^ 2)‖) := by field_simp
    _ = _ := by rw [he, mul_one]

/-! ### Small analytic lemmas -/

/-- `|ph(1 + w)| ≤ (π/2) r/(1 − r)` and `ℜ(1 + w) > 0` for `|w| ≤ r ≤ 1/2`. -/
theorem re_pos_abs_arg_one_add_le {w : ℂ} {r : ℝ} (hw : ‖w‖ ≤ r) (hr : r ≤ 1 / 2) :
    0 < (1 + w).re ∧ |arg (1 + w)| ≤ π / 2 * (r / (1 - r)) := by
  have hπ := Real.pi_pos
  have hre : 1 - r ≤ (1 + w).re := by
    have := neg_le_of_abs_le ((abs_re_le_norm w).trans hw)
    simp only [add_re, one_re]; linarith
  have hre0 : 0 < (1 + w).re := by linarith
  refine ⟨hre0, ?_⟩
  have hne : (1 : ℂ) + w ≠ 0 := fun h => by rw [h, zero_re] at hre0; exact lt_irrefl _ hre0
  have hlt : |arg (1 + w)| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hre0)
  have hn : 1 - r ≤ ‖1 + w‖ := hre.trans (re_le_norm _)
  have hs : |Real.sin (arg (1 + w))| ≤ r / (1 - r) := by
    rw [sin_arg, abs_div, abs_norm]
    have : |(1 + w).im| ≤ r := by
      simp only [add_im, one_im, zero_add]; exact (abs_im_le_norm w).trans hw
    calc |(1 + w).im| / ‖1 + w‖ ≤ r / ‖1 + w‖ := by gcongr
      _ ≤ r / (1 - r) := by gcongr <;> first | exact (norm_nonneg w).trans hw | linarith
  have hsa : Real.sin |arg (1 + w)| = |Real.sin (arg (1 + w))| := by
    rcases abs_cases (arg (1 + w)) with ⟨e, h0⟩ | ⟨e, h0⟩
    · rw [e, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by
        rw [abs_lt] at hlt; linarith))]
    · rw [e, Real.sin_neg, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h0.le (by
        rw [abs_lt] at hlt; linarith))]
  have hj := Real.mul_le_sin (abs_nonneg (arg (1 + w))) hlt.le
  rw [hsa] at hj
  have := hj.trans hs
  rw [div_mul_eq_mul_div, div_le_iff₀ hπ] at this
  linarith

theorem re_prod_three_pos {a b c : ℂ} (ha : ‖a‖ ≤ 1 / 8) (hb : ‖b‖ ≤ 1 / 8) (hc : ‖c‖ ≤ 1 / 8) :
    0 < ((1 + a) * (1 + b) * (1 + c)).re := by
  have e : (1 + a) * (1 + b) * (1 + c) = 1 + (a + b + c + a * b + a * c + b * c + a * b * c) := by
    ring
  have hn : ‖a + b + c + a * b + a * c + b * c + a * b * c‖ ≤ 1 / 2 := by
    have h1 := norm_add_le (a + b + c + a * b + a * c + b * c) (a * b * c)
    have h2 := norm_add_le (a + b + c + a * b + a * c) (b * c)
    have h3 := norm_add_le (a + b + c + a * b) (a * c)
    have h4 := norm_add_le (a + b + c) (a * b)
    have h5 := norm_add_le (a + b) c
    have h6 := norm_add_le a b
    rw [norm_mul] at h2 h3 h4
    rw [norm_mul, norm_mul] at h1
    have : ‖a‖ * ‖b‖ ≤ 1 / 64 := by nlinarith [norm_nonneg a, norm_nonneg b]
    have : ‖a‖ * ‖c‖ ≤ 1 / 64 := by nlinarith [norm_nonneg a, norm_nonneg c]
    have : ‖b‖ * ‖c‖ ≤ 1 / 64 := by nlinarith [norm_nonneg b, norm_nonneg c]
    have : ‖a‖ * ‖b‖ * ‖c‖ ≤ 1 / 512 := by
      have := mul_le_mul this hc (norm_nonneg _) (by norm_num)
      nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg c]
    linarith
  rw [e, add_re, one_re]
  have := neg_le_of_abs_le ((abs_re_le_norm _).trans hn)
  linarith

theorem norm_exp_I_mul_sub_one_le {x : ℝ} (hx : |x| ≤ 1) : ‖cexp (x * I) - 1‖ ≤ 2 * |x| := by
  have h := Complex.norm_exp_sub_one_le (x := x * I) (by
    rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hx)
  rwa [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at h

theorem log_div_sq_le {X : ℝ} (hX : 1 ≤ X) : (Real.log X / X) ^ 2 ≤ 4 / X := by
  have hX0 : 0 < X := by linarith
  have h1 : Real.log X ≤ 2 * √X := by
    have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hX0)
    rw [Real.log_sqrt hX0.le] at this
    linarith
  have h0 : 0 ≤ Real.log X := Real.log_nonneg hX
  rw [div_pow, div_le_div_iff₀ (by positivity) hX0]
  calc Real.log X ^ 2 * X ≤ (2 * √X) ^ 2 * X := by gcongr
    _ = 4 * X ^ 2 := by rw [mul_pow, Real.sq_sqrt hX0.le]; ring

end Azurite.DLMF
