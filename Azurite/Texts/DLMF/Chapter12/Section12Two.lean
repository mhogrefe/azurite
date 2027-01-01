/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section12
public import Azurite.Texts.DLMF.Chapter12.Section5Contour
public import Azurite.Texts.DLMF.Chapter12.Section5Real
public import Azurite.Texts.DLMF.Chapter10.Section22WSTail

@[expose] public section

/-!
# DLMF 12.12.2

With `c = a + ½`, `−1 < ℜc < 0`: 12.5.1 for `U(a + 1, t)`, differentiated, and `gauss_fubini` with `Q = x² + 2x + 2 = (x + 1 + i)(x + 1 − i)` reduce the integral to
`Γ(c + 1)^{−1}∫₀^∞x^c(1 + x)/Q(x)dx`, a sum of two Stieltjes integrals (`integral_cpow_div_add`, from 5.12.4). The other `a` with `ℜa < −½` follow by analytic continuation;
`e^{−¼t²}U(a, t)` is bounded for `t ≥ 0`, locally uniformly in `a`, by 12.5.4 (`exists_pcfE_unif`).
-/

open Complex Set MeasureTheory Filter Topology
open scoped Real

namespace Azurite.DLMF

/-- `1 + σi = √2e^{σπi/4}` and its powers, `σ = ±1`. -/
theorem one_add_sigma_I {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : (1 + σ * I : ℂ) = cexp (((Real.log 2 / 2 : ℝ) : ℂ) + ((σ * (π / 4) : ℝ) : ℂ) * I) ∧
    (-1 + σ * I : ℂ) = cexp (((Real.log 2 / 2 : ℝ) : ℂ) + ((σ * (3 * π / 4) : ℝ) : ℂ) * I) ∧ (σ * I : ℂ) = cexp (((σ * (π / 2) : ℝ) : ℂ) * I) := by
  have h2 : Real.exp (Real.log 2 / 2) = √2 := by rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos two_pos]; ring_nf
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt two_pos.le
  have e1 : (1 + σ * I : ℂ) = cexp (((Real.log 2 / 2 : ℝ) : ℂ) + ((σ * (π / 4) : ℝ) : ℂ) * I) := by
    rw [Complex.exp_add, ← ofReal_exp, h2, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    have hc : Real.cos (σ * (π / 4)) = √2 / 2 := by rcases hσ with rfl | rfl <;> simp
    have hsn : Real.sin (σ * (π / 4)) = σ * (√2 / 2) := by rcases hσ with rfl | rfl <;> simp
    rw [hc, hsn]
    have hs' : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by exact_mod_cast hs
    push_cast
    linear_combination (-(1 + σ * I) / 2 : ℂ) * hs'
  have e3 : (σ * I : ℂ) = cexp (((σ * (π / 2) : ℝ) : ℂ) * I) := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    rcases hσ with rfl | rfl <;> simp
  refine ⟨e1, ?_, e3⟩
  have hσ2 : (σ : ℂ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> simp
  have h : (-1 + σ * I : ℂ) = (1 + σ * I) * (σ * I) := by linear_combination (-I ^ 2) * hσ2 - I_sq
  rw [h, e1, e3, ← Complex.exp_add]; congr 1; push_cast; ring

/-- `∫₀^∞x^c/(x + 1 + σi)dx = Γ(c + 1)Γ(−c)(1 + σi)^c`, `−1 < ℜc < 0`. -/
theorem integral_cpow_div_add {c : ℂ} (h1 : -1 < c.re) (h2 : c.re < 0) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : IntegrableOn (fun x : ℝ => (x : ℂ) ^ c / (x + (1 + σ * I))) (Ioi 0) ∧
    ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ c / (x + (1 + σ * I)) = Gamma (c + 1) * Gamma (-c) * (2 ^ (c / 2) * cexp (σ * (π / 4) * c * I)) := by
  have hπ := Real.pi_pos
  obtain ⟨e1, e2, e3⟩ := one_add_sigma_I hσ
  have hσ2 : (σ : ℂ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> simp
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hσ0 : (σ : ℂ) ≠ 0 := fun h => by rw [h] at hσ2; norm_num at hσ2
  have ha : 0 < (c + 1).re := by rw [add_re, one_re]; linarith
  have hb : 0 < (-c).re := by rw [neg_re]; linarith
  have him {y θ : ℝ} (hθ : |θ| < π) : log (cexp ((y : ℂ) + (θ : ℂ) * I)) = (y : ℂ) + (θ : ℂ) * I := by
    have h3 : ((y : ℂ) + (θ : ℂ) * I).im = θ := by simp
    exact log_exp (by rw [h3]; exact (abs_lt.1 hθ).1) (by rw [h3]; exact (abs_lt.1 hθ).2.le)
  have l2 : log (-1 + σ * I) = ((Real.log 2 / 2 : ℝ) : ℂ) + ((σ * (3 * π / 4) : ℝ) : ℂ) * I := by
    rw [e2]; exact him (by rw [abs_mul, hσa, one_mul, abs_of_pos (by positivity)]; linarith)
  have l3 : log (σ * I) = ((σ * (π / 2) : ℝ) : ℂ) * I := by
    have := him (y := 0) (θ := σ * (π / 2)) (by rw [abs_mul, hσa, one_mul, abs_of_pos (by positivity)]; linarith)
    rw [ofReal_zero, zero_add] at this; rw [e3]; exact this
  have hz0 : (-1 + σ * I : ℂ) ≠ 0 := by rw [e2]; exact exp_ne_zero _
  have hI0 : (σ * I : ℂ) ≠ 0 := mul_ne_zero hσ0 I_ne_zero
  have harg : |arg (-1 + σ * I : ℂ)| < π := by
    have := congrArg im l2
    rw [log_im] at this
    rw [this]; simp only [add_im, ofReal_im, zero_add, im_ofReal_mul, I_im, mul_one]
    rw [abs_mul, hσa, one_mul, abs_of_pos (by positivity)]; linarith
  have h4 := dlmf_5_12_4 ha hb hz0 harg
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h4
  -- the substitution
  have hsub (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : |1 / (1 - u) ^ 2| • (((u / (1 - u) : ℝ) : ℂ) ^ c / (((u / (1 - u) : ℝ) : ℂ) + (1 + σ * I))) =
      (σ * I) * ((u : ℂ) ^ (c + 1 - 1) * (1 - (u : ℂ)) ^ (-c - 1) / ((u : ℂ) + (-1 + σ * I)) ^ (c + 1 + -c)) := by
    have h0 : 0 < u := hu.1
    have h1 : 0 < 1 - u := by linarith [hu.2]
    have h1c : ((1 - u : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h1.ne'
    have h5 : ((u / (1 - u) : ℝ) : ℂ) ^ c = (u : ℂ) ^ c * ((1 - u : ℝ) : ℂ) ^ (-c) := by
      rw [cpow_pos_eq (div_pos h0 h1), cpow_pos_eq h0, cpow_pos_eq h1, Real.log_div h0.ne' h1.ne', ← Complex.exp_add]; congr 1; push_cast; ring
    have h6 : ((1 - u : ℝ) : ℂ) ^ (-c - 1) = ((1 - u : ℝ) : ℂ) ^ (-c) / ((1 - u : ℝ) : ℂ) := by rw [cpow_sub _ _ h1c, cpow_one]
    have hd1 : (u : ℂ) + (-1 + σ * I) ≠ 0 := fun h => by
      have := congrArg im h
      simp at this; rw [this] at hσa; simp at hσa
    have hd2 : ((u / (1 - u) : ℝ) : ℂ) + (1 + σ * I) = -(σ * I) * ((u : ℂ) + (-1 + σ * I)) / ((1 - u : ℝ) : ℂ) := by
      rw [eq_div_iff h1c]; push_cast at h1c ⊢; field_simp; linear_combination (I ^ 2) * hσ2 + I_sq
    rw [abs_of_pos (by positivity), Complex.real_smul, h5, hd2, show (1 : ℂ) - u = ((1 - u : ℝ) : ℂ) by push_cast; rfl, h6, show c + 1 + -c = 1 by ring, cpow_one, add_sub_cancel_right, ofReal_div, ofReal_pow, ofReal_one]
    generalize ((1 - u : ℝ) : ℂ) ^ (-c) = p
    generalize ((1 - u : ℝ) : ℂ) = q at h1c ⊢
    generalize (u : ℂ) + (-1 + σ * I) = z at hd1 ⊢
    generalize (u : ℂ) ^ c = y
    field_simp
    linear_combination (-(y * p)) * (I ^ 2 * hσ2 + I_sq)
  have hint : IntegrableOn (fun x : ℝ => (x : ℂ) ^ c / (x + (1 + σ * I))) (Ioi 0) := by
    have hB := integrableOn_beta_Ioi ha hb
    refine Integrable.mono (g := fun x : ℝ => (x : ℂ) ^ (c + 1 - 1) / (1 + (x : ℂ)) ^ (c + 1 + -c)) hB (ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioi) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_))
    · refine (ContinuousAt.div (hasDerivAt_cpow_ofReal c hx).continuousAt (by fun_prop) fun h => ?_).continuousWithinAt
      have := congrArg im h
      simp at this; rw [this] at hσa; simp at hσa
    · have hx0 : 0 < x := hx
      rw [show c + 1 + -c = 1 by ring, cpow_one, add_sub_cancel_right, norm_div, norm_div]
      refine div_le_div_of_nonneg_left (norm_nonneg _) (by rw [show (1 : ℂ) + x = ((1 + x : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith) ?_
      have := re_le_norm ((x : ℂ) + (1 + σ * I))
      simp at this
      rw [show (1 : ℂ) + x = ((1 + x : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  refine ⟨hint, ?_⟩
  rw [← div_one_sub_image, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo (fun u hu => hasDerivWithinAt_div_one_sub hu) div_one_sub_injOn, setIntegral_congr_fun measurableSet_Ioo hsub,
    integral_const_mul, h4, dlmfBeta, show c + 1 + -c = 1 by ring, Complex.Gamma_one, div_one, neg_neg, show (1 : ℂ) + (-1 + σ * I) = σ * I by ring,
    cpow_def_of_ne_zero hI0, cpow_def_of_ne_zero hz0, l2, l3, cpow_def_of_ne_zero two_ne_zero, show log (2 : ℂ) = ((Real.log 2 : ℝ) : ℂ) by rw [ofReal_log two_pos.le]; push_cast; rfl]
  nth_rw 1 [e3]
  rw [show ∀ A B C D E : ℂ, A * (B * C * D * E) = B * C * (A * D * E) by intros; ring, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- `E_a(t)`, `t ≥ 0`, is bounded locally uniformly in `a`, `ℜa < ½`. -/
theorem exists_pcfE_unif {a₀ : ℂ} (ha : a₀.re < 1 / 2) : ∃ δ > 0, ∃ K : ℝ, ∀ a : ℂ, ‖a - a₀‖ ≤ δ → ∀ t : ℝ, 0 ≤ t → ‖pcfE a t‖ ≤ K := by
  set δ := (1 / 2 - a₀.re) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set p := -(a₀.re + δ) - 1 / 2 with hp
  set q := -(a₀.re - δ) - 1 / 2 with hq
  have hp1 : -1 < p := by rw [hp, hδ]; linarith
  have hq1 : -1 < q := by rw [hq]; linarith
  have i1 := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) hp1
  have i2 := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) hq1
  set Y := (|a₀.im| + δ) * π with hY
  refine ⟨δ, hδ0, √(2 / π) * (Real.exp Y * ((∫ s in Ioi (0 : ℝ), s ^ p * Real.exp (-(1 / 2) * s ^ 2)) + ∫ s in Ioi (0 : ℝ), s ^ q * Real.exp (-(1 / 2) * s ^ 2))), fun a h t ht => ?_⟩
  have hre := abs_le.1 ((abs_re_le_norm (a - a₀)).trans h)
  have him : |a.im| ≤ |a₀.im| + δ := by
    have h1 := (abs_im_le_norm (a - a₀)).trans h
    rw [sub_im] at h1
    have := abs_sub_abs_le_abs_sub a.im a₀.im
    linarith
  rw [sub_re] at hre
  have har : a.re < 1 / 2 := by rw [hδ] at hre; linarith [hre.2]
  have hπ := Real.pi_pos
  have e : pcfE a t = √(2 / π) * ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (-a - 1 / 2) * cexp (-(1 / 2 * (s : ℂ) ^ 2)) * Complex.cos (t * s + (a / 2 + 1 / 4) * π) := by
    have hE := exp_quarter_mul (t : ℂ)
    rw [pcfE, dlmf_12_5_4 har t]
    generalize cexp (-(1 / 4 * (t : ℂ) ^ 2)) = E' at hE ⊢
    generalize cexp (1 / 4 * (t : ℂ) ^ 2) = E at hE ⊢
    linear_combination (√(2 / π) * ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (-a - 1 / 2) * cexp (-(1 / 2 * (s : ℂ) ^ 2)) * Complex.cos (t * s + (a / 2 + 1 / 4) * π)) * hE
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← integral_add i1 i2, ← integral_const_mul]
  refine mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le ((i1.add i2).const_mul (Real.exp Y)) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_))) (Real.sqrt_nonneg _)
  have hs0 : 0 < s := hs
  have n1 : ‖Complex.cos (t * s + (a / 2 + 1 / 4) * π)‖ ≤ Real.exp Y := by
    refine (norm_cos_le_exp_abs_im _).trans (Real.exp_le_exp.2 ?_)
    have : ((t : ℂ) * s + (a / 2 + 1 / 4) * π).im = a.im / 2 * π := by
      rw [show ((t : ℂ) * s + (a / 2 + 1 / 4) * π) = ((t * s + 1 / 4 * π : ℝ) : ℂ) + ((π / 2 : ℝ) : ℂ) * a by push_cast; ring, add_im, ofReal_im, im_ofReal_mul]; ring
    rw [this, abs_mul, abs_div, abs_of_pos hπ, abs_two, hY]
    exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg a.im]) hπ.le
  have n2 : ‖cexp (-(1 / 2 * (s : ℂ) ^ 2))‖ = Real.exp (-(1 / 2) * s ^ 2) := by
    rw [show (-(1 / 2 * (s : ℂ) ^ 2)) = ((-(1 / 2) * s ^ 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have n3 : ‖(s : ℂ) ^ (-a - 1 / 2)‖ ≤ s ^ p + s ^ q := by
    have hr : (-a - 1 / 2 : ℂ).re = -a.re - 1 / 2 := by rw [show (-a - 1 / 2 : ℂ) = -a - ((1 / 2 : ℝ) : ℂ) by push_cast; ring, sub_re, neg_re, ofReal_re]
    rw [norm_cpow_ofReal_pos hs0, hr]
    rcases le_total s 1 with h1 | h1
    · exact (Real.rpow_le_rpow_of_exponent_ge hs0 h1 (by rw [hp]; linarith [hre.2])).trans (le_add_of_nonneg_right (by positivity))
    · exact (Real.rpow_le_rpow_of_exponent_le h1 (by rw [hq]; linarith [hre.1])).trans (le_add_of_nonneg_left (by positivity))
  rw [norm_mul, norm_mul, n2]
  calc _ ≤ (s ^ p + s ^ q) * Real.exp (-(1 / 2) * s ^ 2) * Real.exp Y := by gcongr
    _ = _ := by ring

theorem pcfE_two_base {a : ℂ} (h1 : -3 / 2 < a.re) (h2 : a.re < -1 / 2) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-a - 3 / 2) * cexp (-(1 / 2 * (t : ℂ) ^ 2)) * pcfE a t = 2 ^ (1 / 4 + 1 / 2 * a) * Gamma (-a - 1 / 2) * Complex.cos ((1 / 4 * a + 1 / 8) * π) := by
  set c := a + 1 / 2 with hc
  have hcre : c.re = a.re + 1 / 2 := by rw [hc, show a + 1 / 2 = a + ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, add_re, ofReal_re]
  have c1 : -1 < c.re := by rw [hcre]; linarith
  have c2 : c.re < 0 := by rw [hcre]; linarith
  have hc1 : 0 < (c + 1).re := by rw [add_re, one_re]; linarith
  have hG := Complex.Gamma_ne_zero_of_re_pos hc1
  -- `E_a = e^{−½t²}(tJ_{c+1} + J_{c+2})/Γ(c + 1)`
  have hE (t : ℝ) : pcfE a t = cexp (-(1 / 2 * (t : ℂ) ^ 2)) / Gamma (c + 1) * (t * pcfJ (c + 1) t + pcfJ (c + 1 + 1) t) := by
    have e1 : pcfE (a + 1) = fun t : ℝ => cexp (-(1 / 2 * (t : ℂ) ^ 2)) / Gamma (c + 1) * pcfJ (c + 1) t := by
      ext t
      have : pcfU (a + 1) t = cexp (-(1 / 4 * (t : ℂ) ^ 2)) / Gamma (c + 1) * pcfJ (c + 1) t := by
        rw [dlmf_12_5_1 (by rw [add_re, one_re]; linarith), pcfJ, hc, show a + 1 / 2 + 1 - 1 = a + 1 - 1 / 2 by ring, show 1 / 2 + (a + 1) = a + 1 / 2 + 1 by ring]
      rw [pcfE, this, show (-(1 / 2 * (t : ℂ) ^ 2)) = -(1 / 4 * (t : ℂ) ^ 2) + -(1 / 4 * (t : ℂ) ^ 2) by ring, Complex.exp_add]; ring
    have d1 := hasDerivAt_pcfE (a + 1) t
    rw [add_sub_cancel_right, e1] at d1
    have d2 : HasDerivAt (fun z : ℂ => cexp (-(1 / 2 * z ^ 2))) (-t * cexp (-(1 / 2 * (t : ℂ) ^ 2))) (t : ℂ) := by
      refine (((hasDerivAt_pow 2 (t : ℂ)).const_mul (1 / 2)).neg.cexp).congr_deriv ?_
      simp only [Pi.neg_apply]; push_cast; ring
    have d3 := ((d2.div_const (Gamma (c + 1))).mul (hasDerivAt_pcfJ hc1 (t : ℂ))).comp_ofReal
    have := d1.unique d3
    linear_combination -this
  have e (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : (t : ℂ) ^ (-a - 3 / 2) * cexp (-(1 / 2 * (t : ℂ) ^ 2)) * pcfE a t =
      1 / Gamma (c + 1) * ((t : ℂ) ^ ((2 : ℂ) - 1) * ∫ x in Ioi (0 : ℝ), ((x : ℂ) ^ c * (1 + x)) * cexp (-(1 / 2 * (t : ℂ) ^ 2 * ((x ^ 2 + 2 * x + 2 : ℝ) : ℂ)))) := by
    have ht0 : 0 < t := ht
    have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht0.ne'
    have hs2 : 0 < (c + 1 + 1).re := by rw [add_re, one_re]; linarith
    have j1 := integrableOn_pcfJ hc1 (t : ℂ)
    have hx1 (d : ℂ) (hd : 0 < d.re) : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (d - 1) * cexp (-((t : ℂ) ^ 2 * (1 / 2 * x ^ 2 + x)))) (Ioi 0) := by
      have h := ((integrableOn_Ioi_comp_mul_left_iff (fun s : ℝ => (s : ℂ) ^ (d - 1) * cexp (-(1 / 2 * (s : ℂ) ^ 2 + t * s))) 0 ht0).2 (by rw [mul_zero]; exact integrableOn_pcfJ hd t)).const_mul ((t : ℂ) ^ (-(d - 1)))
      refine IntegrableOn.congr_fun h (fun x hx => ?_) measurableSet_Ioi
      have h3 : (t : ℂ) ^ (-(d - 1)) * (t : ℂ) ^ (d - 1) = 1 := by rw [← cpow_add _ _ ht', neg_add_cancel, cpow_zero]
      rw [ofReal_mul, Complex.ofReal_mul_cpow ht0.le, ← mul_assoc, ← mul_assoc, h3, one_mul]; ring_nf
    have i1 := hx1 (c + 1) hc1
    have i2 := hx1 (c + 1 + 1) hs2
    have hI : ∫ x in Ioi (0 : ℝ), ((x : ℂ) ^ c * (1 + x)) * cexp (-(1 / 2 * (t : ℂ) ^ 2 * ((x ^ 2 + 2 * x + 2 : ℝ) : ℂ))) =
        cexp (-(t : ℂ) ^ 2) * ((∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (c + 1 - 1) * cexp (-((t : ℂ) ^ 2 * (1 / 2 * x ^ 2 + x)))) + ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (c + 1 + 1 - 1) * cexp (-((t : ℂ) ^ 2 * (1 / 2 * x ^ 2 + x)))) := by
      rw [← integral_add i1 i2, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hx)
      rw [show (-(1 / 2 * (t : ℂ) ^ 2 * ((x ^ 2 + 2 * x + 2 : ℝ) : ℂ))) = -(t : ℂ) ^ 2 + -((t : ℂ) ^ 2 * (1 / 2 * x ^ 2 + x)) by push_cast; ring, Complex.exp_add, add_sub_cancel_right, add_sub_cancel_right, cpow_add c 1 hx0, cpow_one]
      ring
    have p1 : (t : ℂ) ^ (-a - 3 / 2) * (t : ℂ) ^ (c + 1) = 1 := by rw [← cpow_add _ _ ht', hc, show -a - 3 / 2 + (a + 1 / 2 + 1) = 0 by ring, cpow_zero]
    have p2 : (t : ℂ) ^ (c + 1 + 1) = (t : ℂ) ^ (c + 1) * t := by rw [cpow_add _ _ ht', cpow_one]
    have p3 : cexp (-(t : ℂ) ^ 2) = cexp (-(1 / 2 * (t : ℂ) ^ 2)) * cexp (-(1 / 2 * (t : ℂ) ^ 2)) := by rw [← Complex.exp_add]; congr 1; ring
    rw [hE, pcfJ_scale (c + 1) ht0, pcfJ_scale (c + 1 + 1) ht0, hI, p2, p3, show (2 : ℂ) - 1 = 1 by norm_num, cpow_one]
    generalize (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (c + 1 - 1) * cexp (-((t : ℂ) ^ 2 * (1 / 2 * x ^ 2 + x)))) = X
    generalize (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (c + 1 + 1 - 1) * cexp (-((t : ℂ) ^ 2 * (1 / 2 * x ^ 2 + x)))) = Y
    generalize cexp (-(1 / 2 * (t : ℂ) ^ 2)) = Z
    generalize (t : ℂ) ^ (-a - 3 / 2) = P at p1 ⊢
    generalize (t : ℂ) ^ (c + 1) = Q at p1 ⊢
    generalize Gamma (c + 1) = G at hG ⊢
    field_simp
    linear_combination (Z ^ 2 * (X + Y)) * p1
  obtain ⟨k1, k2⟩ := integral_cpow_div_add c1 c2 (σ := 1) (Or.inl rfl)
  obtain ⟨k3, k4⟩ := integral_cpow_div_add c1 c2 (σ := -1) (Or.inr rfl)
  have hpf (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : (x : ℂ) ^ c * (1 + x) * (((x ^ 2 + 2 * x + 2 : ℝ)) : ℂ) ^ (-((2 : ℂ) / 2)) = 1 / 2 * ((x : ℂ) ^ c / (x + (1 + (1 : ℝ) * I)) + (x : ℂ) ^ c / (x + (1 + (-1 : ℝ) * I))) := by
    have hx0 : 0 < x := hx
    have hQ : ((x ^ 2 + 2 * x + 2 : ℝ) : ℂ) = (x + (1 + (1 : ℝ) * I)) * (x + (1 + (-1 : ℝ) * I)) := by push_cast; linear_combination (1 : ℂ) * I_sq
    have hQ0 : ((x ^ 2 + 2 * x + 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
    rw [show (-((2 : ℂ) / 2)) = -1 by norm_num, cpow_neg_one, hQ]
    rw [hQ] at hQ0
    obtain ⟨n1, n2⟩ := mul_ne_zero_iff.1 hQ0
    generalize hA : (x : ℂ) + (1 + (1 : ℝ) * I) = A at n1 ⊢
    generalize hB : (x : ℂ) + (1 + (-1 : ℝ) * I) = B at n2 ⊢
    have hAB : (1 : ℂ) + x = (A + B) / 2 := by rw [← hA, ← hB]; push_cast; ring
    rw [hAB]; field_simp; ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, gauss_fubini (m := 2) (by simp) (g := fun x : ℝ => (x : ℂ) ^ c * (1 + x)) (Q := fun x => x ^ 2 + 2 * x + 2)
    (fun x hx => ((hasDerivAt_cpow_ofReal c hx).continuousAt.mul (by fun_prop)).continuousWithinAt) (by fun_prop) (fun x hx => by have : 0 < x := hx; positivity) ?_, setIntegral_congr_fun measurableSet_Ioi hpf,
    integral_const_mul, integral_add k1 k3, k2, k4, show (2 : ℂ) / 2 = 1 by norm_num, Complex.Gamma_one, cpow_one, Complex.cos]
  · have q1 : -c = -a - 1 / 2 := by rw [hc]; ring
    have q2 : c / 2 = 1 / 4 + 1 / 2 * a := by rw [hc]; ring
    have q3 : (((1 : ℝ) : ℂ) * (π / 4) * c * I) = (1 / 4 * a + 1 / 8) * π * I := by rw [hc]; push_cast; ring
    have q4 : (((-1 : ℝ) : ℂ) * (π / 4) * c * I) = -((1 / 4 * a + 1 / 8) * π) * I := by rw [hc]; push_cast; ring
    rw [q1, q2, q3, q4]; field_simp
  · refine IntegrableOn.congr_fun (f := fun x : ℝ => ‖(x : ℂ) ^ c * (1 + x) * (((x ^ 2 + 2 * x + 2 : ℝ)) : ℂ) ^ (-((2 : ℂ) / 2))‖) ?_ (fun x hx => ?_) measurableSet_Ioi
    · exact Integrable.norm (IntegrableOn.congr_fun (Integrable.const_mul (k1.add k3) (1 / 2)) (fun x hx => (hpf x hx).symm) measurableSet_Ioi)
    · have hx0 : 0 < x := hx
      simp only
      rw [norm_mul, norm_cpow_ofReal_pos (by positivity : 0 < x ^ 2 + 2 * x + 2)]; congr 2; simp

/-- **DLMF 12.12.2**: `∫₀^∞e^{−¾t²}t^{−a−3/2}U(a, t)dt = 2^{¼+½a}Γ(−a − ½)cos((¼a + ⅛)π)`, `ℜa < −½`. -/
theorem dlmf_12_12_2 {a : ℂ} (ha : a.re < -1 / 2) : IntegrableOn (fun t : ℝ => cexp (-(3 / 4 * (t : ℂ) ^ 2)) * (t : ℂ) ^ (-a - 3 / 2) * pcfU a t) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), cexp (-(3 / 4 * (t : ℂ) ^ 2)) * (t : ℂ) ^ (-a - 3 / 2) * pcfU a t = 2 ^ (1 / 4 + 1 / 2 * a) * Gamma (-a - 1 / 2) * Complex.cos ((1 / 4 * a + 1 / 8) * π) := by
  have e (a : ℂ) (t : ℝ) : cexp (-(3 / 4 * (t : ℂ) ^ 2)) * (t : ℂ) ^ (-a - 3 / 2) * pcfU a t = (t : ℂ) ^ (-a - 3 / 2) * cexp (-(1 / 2 * (t : ℂ) ^ 2)) * pcfE a t := by
    rw [pcfE, show (-(3 / 4 * (t : ℂ) ^ 2)) = -(1 / 2 * (t : ℂ) ^ 2) + -(1 / 4 * (t : ℂ) ^ 2) by ring, Complex.exp_add]; ring
  simp only [e]
  have hm (a : ℂ) : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (-a - 3 / 2) * cexp (-(1 / 2 * (t : ℂ) ^ 2)) * pcfE a t) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
    exact (((hasDerivAt_cpow_ofReal (-a - 3 / 2) ht).continuousAt.mul (by fun_prop)).mul (continuous_pcfE a).continuousAt).continuousWithinAt
  have hdom (a₀ : ℂ) (ha₀ : a₀ ∈ {a : ℂ | a.re < -1 / 2}) : ∃ δ > 0, ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧ ∀ a, ‖a - a₀‖ ≤ δ → ∀ t ∈ Ioi (0 : ℝ), ‖(t : ℂ) ^ (-a - 3 / 2) * cexp (-(1 / 2 * (t : ℂ) ^ 2)) * pcfE a t‖ ≤ g t := by
    have ha₀' : a₀.re < -1 / 2 := ha₀
    obtain ⟨δ₁, hδ₁, K, hK⟩ := exists_pcfE_unif (a₀ := a₀) (by linarith)
    set δ := min δ₁ ((-1 / 2 - a₀.re) / 2) with hδ
    have hδ0 : 0 < δ := lt_min hδ₁ (by linarith)
    have hδ2 : δ ≤ (-1 / 2 - a₀.re) / 2 := min_le_right _ _
    set p := -(a₀.re + δ) - 3 / 2 with hp
    set q := -(a₀.re - δ) - 3 / 2 with hq
    have i1 := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (by rw [hp]; linarith : -1 < p)
    have i2 := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (by rw [hq]; linarith : -1 < q)
    refine ⟨δ, hδ0, fun t => |K| * (t ^ p * Real.exp (-(1 / 2) * t ^ 2) + t ^ q * Real.exp (-(1 / 2) * t ^ 2)), (i1.add i2).const_mul |K|, fun a h t ht => ?_⟩
    have ht0 : 0 < t := ht
    have hre := abs_le.1 ((abs_re_le_norm (a - a₀)).trans h)
    rw [sub_re] at hre
    have n2 : ‖cexp (-(1 / 2 * (t : ℂ) ^ 2))‖ = Real.exp (-(1 / 2) * t ^ 2) := by
      rw [show (-(1 / 2 * (t : ℂ) ^ 2)) = ((-(1 / 2) * t ^ 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have n3 : ‖(t : ℂ) ^ (-a - 3 / 2)‖ ≤ t ^ p + t ^ q := by
      have hr : (-a - 3 / 2 : ℂ).re = -a.re - 3 / 2 := by rw [show (-a - 3 / 2 : ℂ) = -a - ((3 / 2 : ℝ) : ℂ) by push_cast; ring, sub_re, neg_re, ofReal_re]
      rw [norm_cpow_ofReal_pos ht0, hr]
      rcases le_total t 1 with h1 | h1
      · exact (Real.rpow_le_rpow_of_exponent_ge ht0 h1 (by rw [hp]; linarith [hre.2])).trans (le_add_of_nonneg_right (by positivity))
      · exact (Real.rpow_le_rpow_of_exponent_le h1 (by rw [hq]; linarith [hre.1])).trans (le_add_of_nonneg_left (by positivity))
    have n4 := (hK a (h.trans (min_le_left _ _)) t ht0.le).trans (le_abs_self K)
    rw [norm_mul, norm_mul, n2]
    calc _ ≤ (t ^ p + t ^ q) * Real.exp (-(1 / 2) * t ^ 2) * |K| := by gcongr
      _ = _ := by ring
  have hU : IsOpen {a : ℂ | a.re < -1 / 2} := isOpen_lt continuous_re continuous_const
  constructor
  · obtain ⟨δ, hδ, g, hg, h⟩ := hdom a ha
    exact Integrable.mono' hg (hm a) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => h a (by simpa using hδ.le) t ht))
  have d1 := differentiableOn_param_integral measurableSet_Ioi hU hm (fun t ht => by
    have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt ht)
    have h1 : Differentiable ℂ fun a : ℂ => (t : ℂ) ^ (-a - 3 / 2) := fun a => DifferentiableAt.const_cpow (by fun_prop) (Or.inl ht')
    have h2 : Differentiable ℂ fun a : ℂ => pcfE a t := (differentiable_pcfU_param (t : ℂ)).const_mul _
    exact (h1.mul_const _).mul h2) hdom
  have d2 : DifferentiableOn ℂ (fun a : ℂ => 2 ^ (1 / 4 + 1 / 2 * a) * Gamma (-a - 1 / 2) * Complex.cos ((1 / 4 * a + 1 / 8) * π)) {a : ℂ | a.re < -1 / 2} := fun a ha => by
    have ha' : a.re < -1 / 2 := ha
    have g1 : DifferentiableAt ℂ (fun a : ℂ => Gamma (-a - 1 / 2)) a := by
      refine DifferentiableAt.comp (g := Gamma) a (differentiableAt_Gamma _ fun m h => ?_) (by fun_prop)
      have h3 := congrArg re h
      rw [show (-a - 1 / 2 : ℂ) = -a - ((1 / 2 : ℝ) : ℂ) by push_cast; ring, sub_re, neg_re, ofReal_re, neg_re, natCast_re] at h3
      have : (0 : ℝ) ≤ m := m.cast_nonneg
      linarith
    have g2 : DifferentiableAt ℂ (fun a : ℂ => (2 : ℂ) ^ (1 / 4 + 1 / 2 * a)) a := DifferentiableAt.const_cpow (by fun_prop) (Or.inl two_ne_zero)
    have g3 : DifferentiableAt ℂ (fun a : ℂ => Complex.cos ((1 / 4 * a + 1 / 8) * π)) a := by fun_prop
    exact ((g2.mul g1).mul g3).differentiableWithinAt
  refine (d1.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (d2.analyticOnNhd hU) (convex_halfSpace_re_lt _).isPreconnected (show (-1 : ℂ) ∈ {a : ℂ | a.re < -1 / 2} by show (-1 : ℂ).re < _; norm_num) ?_ ha
  filter_upwards [((isOpen_lt continuous_const continuous_re).inter hU).mem_nhds (show (-1 : ℂ) ∈ {a : ℂ | (-3 / 2 : ℝ) < a.re} ∩ {a : ℂ | a.re < -1 / 2} by constructor <;> show _ < _ <;> norm_num)] with a ha
  exact pcfE_two_base ha.1 ha.2

end Azurite.DLMF
