/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter5.Section9Hankel
public import Azurite.Texts.DLMF.Chapter12.Section5Real

@[expose] public section

/-!
# DLMF §12.5(ii): the contour integrals 12.5.5–12.5.7

* **12.5.6** (`dlmf_12_5_6`, every `a`, every `c > 0`). For `ℜa > −½` write `t^{−a−½} = Γ(a + ½)⁻¹∫₀^∞u^{a−½}e^{−tu}du` and integrate over the line `ℜt = c` first, a Gaussian
  integral; this gives 12.5.1. Both sides are entire in `a`.
* **12.5.7** (`dlmf_12_5_7`): the lines `ℑt = ±c` are `t = ±iw`, `ℜw = c`; so the integrals are those of 12.5.6 for `U(−a, ∓iz)`, and 12.2.20 gives `V`.
* **12.5.5** (`dlmf_12_5_5`): the loop of Figure 5.9.1, in along the lower side of `(−∞, −δ]`, around `|t| = δ`, out along the upper side (`pcfLoop`). For `ℜa > −½`,
  with `s = a + ½`, the circle contributes `(e^{iπs} − e^{−iπs})∫₀^δ`, the two rays `(e^{iπs} − e^{−iπs})∫_δ^∞`, of the integrand of 12.5.1 (`pcfArc_eq`). Both sides, divided
  by `Γ(½ − a)`, are entire in `a` (`pcfLoop_eq`, every `a`).
-/

open Complex Set MeasureTheory Filter Topology
open scoped Real

namespace Azurite.DLMF

/-! ### Bounds -/

theorem rpow_le_rpow_of_both_le {w L R m : ℝ} (hw : 0 < w) (h1 : 1 ≤ L) (h2 : w ≤ L) (h3 : w⁻¹ ≤ L) (hm : |m| ≤ R) : w ^ m ≤ L ^ R := by
  have hL : 0 < L := by linarith
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h1 hm)
  rcases le_total 0 m with h | h
  · rw [abs_of_nonneg h]; exact Real.rpow_le_rpow hw.le h2 h
  · rw [abs_of_nonpos h, ← inv_inv (w ^ m), ← Real.rpow_neg hw.le, ← Real.inv_rpow hw.le]
    exact Real.rpow_le_rpow (by positivity) h3 (by linarith)

/-- `|w^μ| ≤ e^{πR}L^R` for `|ℜμ|, |ℑμ| ≤ R`, `1, |w|, |w|⁻¹ ≤ L`. -/
theorem norm_cpow_le_of_both {w μ : ℂ} (hw : w ≠ 0) {L R : ℝ} (h1 : 1 ≤ L) (h2 : ‖w‖ ≤ L) (h3 : ‖w‖⁻¹ ≤ L) (hμ : ‖μ‖ ≤ R) : ‖w ^ μ‖ ≤ Real.exp (π * R) * L ^ R := by
  rw [norm_cpow_of_ne_zero hw, div_eq_mul_inv, ← Real.exp_neg, mul_comm]
  have hR : 0 ≤ R := (norm_nonneg _).trans hμ
  refine mul_le_mul (Real.exp_le_exp.2 ((neg_le_abs _).trans ?_)) (rpow_le_rpow_of_both_le (norm_pos_iff.2 hw) h1 h2 h3 ((abs_re_le_norm μ).trans hμ)) (by positivity)
    (Real.exp_pos _).le
  rw [abs_mul]
  exact mul_le_mul (abs_arg_le_pi _) ((abs_im_le_norm μ).trans hμ) (abs_nonneg _) Real.pi_pos.le

/-- `(1 + |y|)^R e^{−½y² + k|y|}` is integrable. -/
theorem integrable_one_add_abs_rpow_gauss {R : ℝ} (hR : 0 ≤ R) (k K : ℝ) : Integrable fun y : ℝ => K * ((1 + |y|) ^ R * Real.exp (-(y ^ 2 / 2) + k * |y|)) := by
  have h : Integrable fun y : ℝ => (2 * R + 1) ^ R * Real.exp ((k + 1 / 2) ^ 2) * Real.exp (-(1 / 4) * y ^ 2) := (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
  refine Integrable.const_mul (h.mono' (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall fun y => ?_)) K
  · exact (Continuous.rpow_const (by fun_prop) fun _ => Or.inr hR).mul (by fun_prop)
  · rw [Real.norm_of_nonneg (by positivity)]
    calc _ ≤ (2 * R + 1) ^ R * Real.exp (|y| / 2) * Real.exp (-(y ^ 2 / 2) + k * |y|) :=
          mul_le_mul_of_nonneg_right (one_add_rpow_le_exp_half hR (abs_nonneg y)) (Real.exp_pos _).le
      _ = (2 * R + 1) ^ R * Real.exp (|y| / 2 + (-(y ^ 2 / 2) + k * |y|)) := by rw [mul_assoc, ← Real.exp_add]
      _ ≤ (2 * R + 1) ^ R * Real.exp ((k + 1 / 2) ^ 2 + -(1 / 4) * y ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          nlinarith [sq_nonneg (|y| / 2 - (k + 1 / 2)), sq_abs y]
      _ = _ := by rw [Real.exp_add]; ring

/-- Two entire functions which agree for `ℜa > −½` are equal. -/
theorem eq_of_re_gt_neg_half {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (h : ∀ a : ℂ, -1 / 2 < a.re → f a = g a) (a : ℂ) : f a = g a := by
  have hU : {a : ℂ | -1 / 2 < a.re} ∈ 𝓝 (0 : ℂ) := (isOpen_lt continuous_const continuous_re).mem_nhds (by
    show -1 / 2 < (0 : ℂ).re
    rw [zero_re]; norm_num)
  have h1 : AnalyticOnNhd ℂ f univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have h2 : AnalyticOnNhd ℂ g univ := hg.differentiableOn.analyticOnNhd isOpen_univ
  exact congrFun (h1.eq_of_eventuallyEq h2 (z₀ := 0) (by filter_upwards [hU] with b hb using h b hb)) a

/-! ### 12.5.6 -/

/-- `∫_ℝ(c + iy)^{−a−½}e^{−z(c+iy)+½(c+iy)²}dy`. -/
noncomputable def pcfLine (a z : ℂ) (c : ℝ) : ℂ := ∫ y : ℝ, ((c : ℂ) + y * I) ^ (-a - 1 / 2) * cexp (-z * (c + y * I) + 1 / 2 * (c + y * I) ^ 2)

theorem line_quadratic (z : ℂ) (c y : ℝ) : cexp (-z * (c + y * I) + 1 / 2 * (c + y * I) ^ 2) = cexp (-(1 / 2) * (y : ℂ) ^ 2 + I * (c - z) * y + (1 / 2 * (c : ℂ) ^ 2 - z * c)) := by
  congr 1; linear_combination (1 / 2 * (y : ℂ) ^ 2) * I_sq

theorem norm_line_exp_le (z : ℂ) (c y : ℝ) : ‖cexp (-z * (c + y * I) + 1 / 2 * (c + y * I) ^ 2)‖ ≤ Real.exp (‖z‖ * |c| + c ^ 2 / 2) * Real.exp (-(y ^ 2 / 2) + ‖z‖ * |y|) := by
  rw [norm_exp, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have e : (-z * (c + y * I) + 1 / 2 * (c + y * I) ^ 2).re = -(z.re * c) + z.im * y + (c ^ 2 - y ^ 2) / 2 := by
    rw [show 1 / 2 * ((c : ℂ) + y * I) ^ 2 = ((1 / 2 : ℝ) : ℂ) * ((c : ℂ) + y * I) ^ 2 by push_cast; rfl, add_re, re_ofReal_mul]
    simp only [mul_re, neg_re, neg_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im, sq, mul_im]; ring
  have h1 : -(z.re * c) ≤ ‖z‖ * |c| := (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_re_le_norm z) (abs_nonneg _))
  have h2 : z.im * y ≤ ‖z‖ * |y| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_im_le_norm z) (abs_nonneg _))
  rw [e]; linarith

theorem pcf_line_mem {c : ℝ} (hc : 0 < c) (y : ℝ) : (c : ℂ) + y * I ∈ slitPlane ∧ 0 < ((c : ℂ) + y * I).re := by
  have h : ((c : ℂ) + y * I).re = c := by simp
  exact ⟨mem_slitPlane_iff.2 (Or.inl (by rwa [h])), by rwa [h]⟩

theorem continuous_line_integrand (a z : ℂ) {c : ℝ} (hc : 0 < c) :
    Continuous fun y : ℝ => ((c : ℂ) + y * I) ^ (-a - 1 / 2) * cexp (-z * (c + y * I) + 1 / 2 * (c + y * I) ^ 2) :=
  (Continuous.cpow (by fun_prop) continuous_const fun y => (pcf_line_mem hc y).1).mul (by fun_prop)

/-- 12.5.6 for `ℜa > −½`. -/
theorem pcfLine_eq_of_re {a : ℂ} (ha : -1 / 2 < a.re) (z : ℂ) {c : ℝ} (hc : 0 < c) : pcfLine a z c = √(2 * π) * cexp (-(1 / 4 * z ^ 2)) * pcfU a z := by
  have hs : 0 < (a + 1 / 2).re := by rw [add_re]; norm_num; linarith
  have hG : Gamma (1 / 2 + a) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by rwa [add_comm])
  set E : ℝ → ℂ := fun y => cexp (-z * (c + y * I) + 1 / 2 * (c + y * I) ^ 2) with hE
  have hEi : Integrable E := by
    have := integrable_one_add_abs_rpow_gauss le_rfl ‖z‖ (Real.exp (‖z‖ * |c| + c ^ 2 / 2))
    refine this.mono' (Continuous.aestronglyMeasurable (by simp only [hE]; fun_prop)) (Eventually.of_forall fun y => ?_)
    rw [Real.rpow_zero, one_mul]; exact norm_line_exp_le z c y
  set F : ℝ → ℝ → ℂ := fun u y => (u : ℂ) ^ (a + 1 / 2 - 1) * cexp (-(((c : ℂ) + y * I) * u)) * E y with hF
  have hmeas : AEStronglyMeasurable (Function.uncurry F) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine Measurable.aestronglyMeasurable ?_
    simp only [hF, hE, Function.uncurry_def]
    fun_prop
  have hu : Integrable (fun u : ℝ => u ^ ((a + 1 / 2).re - 1) * Real.exp (-c * u ^ (1 : ℝ))) (volume.restrict (Ioi 0)) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) one_pos hc
  have hint : Integrable (Function.uncurry F) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    refine (hu.mul_prod hEi.norm).mono' hmeas ?_
    have h0 : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), 0 < u := ae_restrict_mem measurableSet_Ioi
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h0] with p hp
    simp only [hF, Function.uncurry]
    rw [norm_mul, norm_mul, norm_cpow_ofReal_pos hp, norm_exp, sub_re, one_re, Real.rpow_one]
    have e : (-(((c : ℂ) + p.2 * I) * p.1)).re = -c * p.1 := by simp
    rw [e]
  have hL : ∫ u in Ioi (0 : ℝ), ∫ y : ℝ, F u y = √(2 * π) * cexp (-(1 / 2 * z ^ 2)) * pcfJ (a + 1 / 2) z := by
    rw [pcfJ, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    have e1 : ∀ y : ℝ, F u y = (u : ℂ) ^ (a + 1 / 2 - 1) * cexp (-(1 / 2) * (y : ℂ) ^ 2 + I * (c - (z + u)) * y + (1 / 2 * (c : ℂ) ^ 2 - (z + u) * c)) := fun y => by
      simp only [hF, hE]
      rw [mul_assoc, ← Complex.exp_add]; congr 2; linear_combination (1 / 2 * (y : ℂ) ^ 2) * I_sq
    have e2 : ((π : ℂ) / -(-(1 / 2))) ^ (1 / 2 : ℂ) = ((√(2 * π) : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]; push_cast; congr 1; ring
    rw [show (fun y => F u y) = fun y => _ from funext e1, integral_const_mul, integral_cexp_quadratic (by norm_num) _ _, e2,
      show (1 / 2 * (c : ℂ) ^ 2 - (z + u) * c) - (I * (c - (z + u))) ^ 2 / (4 * -(1 / 2)) = -(1 / 2 * z ^ 2) + -(1 / 2 * (u : ℂ) ^ 2 + z * u) by
        linear_combination (1 / 2 * ((c : ℂ) - (z + u)) ^ 2) * I_sq, Complex.exp_add]
    ring
  have hR : ∫ y : ℝ, ∫ u in Ioi (0 : ℝ), F u y = Gamma (1 / 2 + a) * pcfLine a z c := by
    rw [pcfLine, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    obtain ⟨h1, h2⟩ := pcf_line_mem hc y
    have h3 : ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (a + 1 / 2 - 1) * cexp (-(((c : ℂ) + y * I) * u)) = Gamma (1 / 2 + a) * ((c : ℂ) + y * I) ^ (-a - 1 / 2) := by
      have h := dlmf_5_9_1 hs (μ := 1) one_pos h2
      simp only [ofReal_one, div_one, one_mul, Real.rpow_one] at h
      rw [show -a - 1 / 2 = -(a + 1 / 2) by ring, cpow_neg, ← one_div, add_comm (1 / 2 : ℂ) a, h]
      exact integral_congr_ae (Eventually.of_forall fun u => mul_comm _ _)
    simp only [hF]
    rw [integral_mul_const, h3]
    ring
  have hswap := integral_integral_swap hint
  rw [hL, hR] at hswap
  rw [dlmf_12_5_1 ha z, show (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1 / 2) * cexp (-(1 / 2 * (t : ℂ) ^ 2 + z * t))) = pcfJ (a + 1 / 2) z by rw [pcfJ, show a + 1 / 2 - 1 = a - 1 / 2 by ring]]
  have e3 : cexp (-(1 / 2 * z ^ 2)) = cexp (-(1 / 4 * z ^ 2)) * cexp (-(1 / 4 * z ^ 2)) := by rw [← Complex.exp_add]; congr 1; ring
  rw [e3] at hswap
  generalize Gamma (1 / 2 + a) = g at hG hswap ⊢
  generalize cexp (-(1 / 4 * z ^ 2)) = E' at hswap ⊢
  generalize pcfJ (a + 1 / 2) z = J at hswap ⊢
  field_simp; linear_combination -hswap

/-- The integral of 12.5.6 is entire in `a`. -/
theorem differentiable_pcfLine (z : ℂ) {c : ℝ} (hc : 0 < c) : Differentiable ℂ fun a => pcfLine a z c := by
  have h := differentiableOn_param_integral (S := univ) MeasurableSet.univ (U := univ)
    (F := fun a (y : ℝ) => ((c : ℂ) + y * I) ^ (-a - 1 / 2) * cexp (-z * (c + y * I) + 1 / 2 * (c + y * I) ^ 2)) isOpen_univ
    (fun a => (continuous_line_integrand a z hc).aestronglyMeasurable)
    (fun y _ => (fun a => ((by fun_prop : DifferentiableAt ℂ (fun a : ℂ => -a - 1 / 2) a).const_cpow (Or.inl (slitPlane_ne_zero (pcf_line_mem hc y).1))).mul_const _))
    (fun a₀ _ => by
      set R := ‖a₀‖ + 1 + 1 / 2 with hR
      have hR0 : 0 ≤ R := by positivity
      refine ⟨1, one_pos, _, (integrable_one_add_abs_rpow_gauss hR0 ‖z‖
        (Real.exp (π * R) * ((1 + c) * (1 + 1 / c)) ^ R * Real.exp (‖z‖ * |c| + c ^ 2 / 2))).integrableOn, fun a ha y _ => ?_⟩
      have hw := (pcf_line_mem hc y)
      have hw0 : (c : ℂ) + y * I ≠ 0 := slitPlane_ne_zero hw.1
      have hlow : c ≤ ‖(c : ℂ) + y * I‖ := by
        have := re_le_norm ((c : ℂ) + y * I); simpa using this
      have hup : ‖(c : ℂ) + y * I‖ ≤ c + |y| := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_of_nonneg hc.le, Real.norm_eq_abs]
      have hy := abs_nonneg y
      have hc1 : 0 < 1 / c := by positivity
      set L := (1 + c) * (1 + 1 / c) * (1 + |y|) with hL
      have hL1 : c + |y| + 1 ≤ L := by
        have : (1 + c) * (1 + 1 / c) = 2 + c + 1 / c := by field_simp; ring
        rw [hL, this]; nlinarith [mul_nonneg hc.le hy, mul_nonneg hc1.le hy]
      have hL2 : 1 / c ≤ L := by
        have : (1 + c) * (1 + 1 / c) = 2 + c + 1 / c := by field_simp; ring
        rw [hL, this]; nlinarith [mul_nonneg hc.le hy, mul_nonneg hc1.le hy]
      have hμ : ‖-a - 1 / 2‖ ≤ R := by
        have h1 := norm_sub_le (-a) (1 / 2)
        have h2 := norm_sub_norm_le a a₀
        have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        rw [norm_neg, h3] at h1; simp only [hR]; linarith
      have hb := norm_cpow_le_of_both hw0 (by linarith : 1 ≤ L) (by linarith) (((inv_anti₀ hc hlow).trans (by rw [one_div] at hL2; exact hL2))) hμ
      rw [norm_mul]
      calc _ ≤ Real.exp (π * R) * L ^ R * (Real.exp (‖z‖ * |c| + c ^ 2 / 2) * Real.exp (-(y ^ 2 / 2) + ‖z‖ * |y|)) :=
            mul_le_mul hb (norm_line_exp_le z c y) (norm_nonneg _) (by positivity)
        _ = _ := by rw [hL, Real.mul_rpow (by positivity) (by positivity)]; ring)
  simpa only [pcfLine, Measure.restrict_univ, differentiableOn_univ] using h

theorem differentiable_pcfU_param (z : ℂ) : Differentiable ℂ fun a => pcfU a z := (dlmf_12_2_i_entire 0 0 z).2.1

theorem pcfLine_eq (a z : ℂ) {c : ℝ} (hc : 0 < c) : pcfLine a z c = √(2 * π) * cexp (-(1 / 4 * z ^ 2)) * pcfU a z :=
  eq_of_re_gt_neg_half (differentiable_pcfLine z hc) ((differentiable_pcfU_param z).const_mul _) (fun _ ha => pcfLine_eq_of_re ha z hc) a

/-- **DLMF 12.5.6**: `U(a, z) = (e^{¼z²}/(i√(2π)))∫_{c−i∞}^{c+i∞}e^{−zt+½t²}t^{−a−½}dt`, `c > 0`, every `a`; `t = c + iy`, `dt = i dy`. -/
theorem dlmf_12_5_6 (a z : ℂ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ => cexp (-z * (c + y * I) + 1 / 2 * (c + y * I) ^ 2) * ((c : ℂ) + y * I) ^ (-a - 1 / 2)) ∧
    pcfU a z = cexp (1 / 4 * z ^ 2) / (I * √(2 * π)) * (I * ∫ y : ℝ, cexp (-z * (c + y * I) + 1 / 2 * (c + y * I) ^ 2) * ((c : ℂ) + y * I) ^ (-a - 1 / 2)) := by
  have hs : ((√(2 * π) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have h := pcfLine_eq a z hc
  have hE := exp_quarter_mul z
  have e : (∫ y : ℝ, cexp (-z * (c + y * I) + 1 / 2 * (c + y * I) ^ 2) * ((c : ℂ) + y * I) ^ (-a - 1 / 2)) = pcfLine a z c :=
    integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
  refine ⟨?_, ?_⟩
  · -- integrability
    set R := ‖-a - 1 / 2‖
    refine (integrable_one_add_abs_rpow_gauss (norm_nonneg (-a - 1 / 2)) ‖z‖
      (Real.exp (π * R) * ((1 + c) * (1 + 1 / c)) ^ R * Real.exp (‖z‖ * |c| + c ^ 2 / 2))).mono'
      ((continuous_line_integrand a z hc).congr fun y => mul_comm _ _).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    have hw := (pcf_line_mem hc y)
    have hw0 : (c : ℂ) + y * I ≠ 0 := slitPlane_ne_zero hw.1
    have hlow : c ≤ ‖(c : ℂ) + y * I‖ := by
      have := re_le_norm ((c : ℂ) + y * I); simpa using this
    have hup : ‖(c : ℂ) + y * I‖ ≤ c + |y| := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_of_nonneg hc.le, Real.norm_eq_abs]
    have hy := abs_nonneg y
    have hc1 : 0 < 1 / c := by positivity
    have e3 : (1 + c) * (1 + 1 / c) = 2 + c + 1 / c := by field_simp; ring
    set L := (1 + c) * (1 + 1 / c) * (1 + |y|) with hL
    have hL1 : c + |y| + 1 ≤ L := by rw [hL, e3]; nlinarith [mul_nonneg hc.le hy, mul_nonneg hc1.le hy]
    have hL2 : c⁻¹ ≤ L := by rw [← one_div, hL, e3]; nlinarith [mul_nonneg hc.le hy, mul_nonneg hc1.le hy]
    have hb := norm_cpow_le_of_both hw0 (by linarith : 1 ≤ L) (by linarith) ((inv_anti₀ hc hlow).trans hL2) (le_refl R)
    rw [norm_mul, mul_comm]
    calc _ ≤ Real.exp (π * R) * L ^ R * (Real.exp (‖z‖ * |c| + c ^ 2 / 2) * Real.exp (-(y ^ 2 / 2) + ‖z‖ * |y|)) :=
          mul_le_mul hb (norm_line_exp_le z c y) (norm_nonneg _) (by positivity)
      _ = _ := by rw [hL, Real.mul_rpow (by positivity) (by positivity)]; ring
  · rw [e, h]
    have hI := I_ne_zero
    generalize cexp (-(1 / 4 * z ^ 2)) = E' at hE ⊢
    generalize cexp (1 / 4 * z ^ 2) = E at hE ⊢
    field_simp; linear_combination -pcfU a z * hE

/-! ### 12.5.7 -/

theorem I_mul_cpow {w : ℂ} (hw : 0 < w.re) (μ : ℂ) : (I * w) ^ μ = cexp (π / 2 * I * μ) * w ^ μ ∧ (-I * w) ^ μ = cexp (-(π / 2 * I * μ)) * w ^ μ := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  have ha := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hw))
  have hπ := Real.pi_pos
  have h1 : (I * w) ^ μ = I ^ μ * w ^ μ := mul_cpow ⟨by rw [arg_I]; linarith [ha.1], by rw [arg_I]; linarith [ha.2]⟩ μ
  have h2 : (-I * w) ^ μ = (-I) ^ μ * w ^ μ := mul_cpow ⟨by rw [arg_neg_I]; linarith [ha.1], by rw [arg_neg_I]; linarith [ha.2]⟩ μ
  rw [h1, h2, cpow_def_of_ne_zero I_ne_zero, cpow_def_of_ne_zero (neg_ne_zero.2 I_ne_zero), log_I, log_neg_I]
  exact ⟨rfl, by congr 2; ring⟩

/-- **DLMF 12.5.7**: `V(a, z) = (e^{−¼z²}/(2π))(∫_{−ic−∞}^{−ic+∞} + ∫_{ic−∞}^{ic+∞})e^{zt−½t²}t^{a−½}dt`, `c > 0`, every `a`. -/
theorem dlmf_12_5_7 (a z : ℂ) {c : ℝ} (hc : 0 < c) : pcfV a z = cexp (-(1 / 4 * z ^ 2)) / (2 * π) *
    ((∫ x : ℝ, cexp (z * (x - c * I) - 1 / 2 * (x - c * I) ^ 2) * ((x : ℂ) - c * I) ^ (a - 1 / 2)) +
      ∫ x : ℝ, cexp (z * (x + c * I) - 1 / 2 * (x + c * I) ^ 2) * ((x : ℂ) + c * I) ^ (a - 1 / 2)) := by
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have e1 : (∫ x : ℝ, cexp (z * (x - c * I) - 1 / 2 * (x - c * I) ^ 2) * ((x : ℂ) - c * I) ^ (a - 1 / 2)) =
      cexp (-(π / 2 * I * (a - 1 / 2))) * pcfLine (-a) (I * z) c := by
    rw [pcfLine, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h := (I_mul_cpow (pcf_line_mem hc x).2 (a - 1 / 2)).2
    have ex : (x : ℂ) - c * I = -I * (c + x * I) := by linear_combination (x : ℂ) * I_sq
    simp only
    rw [ex, h, show - -a - 1 / 2 = a - 1 / 2 by ring, show z * (-I * (c + x * I)) - 1 / 2 * (-I * (c + x * I)) ^ 2 = -(I * z) * (c + x * I) + 1 / 2 * (c + x * I) ^ 2 by
      linear_combination (-(1 / 2) * ((c : ℂ) + x * I) ^ 2) * I_sq]
    ring
  have e2 : (∫ x : ℝ, cexp (z * (x + c * I) - 1 / 2 * (x + c * I) ^ 2) * ((x : ℂ) + c * I) ^ (a - 1 / 2)) =
      cexp (π / 2 * I * (a - 1 / 2)) * pcfLine (-a) (-1 * I * z) c := by
    rw [pcfLine, ← integral_const_mul, ← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h := (I_mul_cpow (pcf_line_mem hc x).2 (a - 1 / 2)).1
    have ex : ((-x : ℝ) : ℂ) + c * I = I * (c + x * I) := by push_cast; linear_combination -(x : ℂ) * I_sq
    simp only
    rw [ex, h, show - -a - 1 / 2 = a - 1 / 2 by ring, show z * (I * (c + x * I)) - 1 / 2 * (I * (c + x * I)) ^ 2 = -(-1 * I * z) * (c + x * I) + 1 / 2 * (c + x * I) ^ 2 by
      linear_combination (-(1 / 2) * ((c : ℂ) + x * I) ^ 2) * I_sq]
    ring
  have q1 : cexp (-(1 / 4 * (I * z) ^ 2)) = cexp (1 / 4 * z ^ 2) := by congr 1; linear_combination (-(1 / 4) * z ^ 2) * I_sq
  have q2 : cexp (-(1 / 4 * (-1 * I * z) ^ 2)) = cexp (1 / 4 * z ^ 2) := by congr 1; linear_combination (-(1 / 4) * z ^ 2) * I_sq
  rw [e1, e2, pcfLine_eq _ _ hc, pcfLine_eq _ _ hc, q1, q2]
  have v1 := dlmf_12_2_20 a z (σ := 1) (Or.inl rfl)
  have v2 := dlmf_12_2_20 a z (σ := -1) (Or.inr rfl)
  rw [one_mul, show -1 * (π * (a / 2 - 1 / 4) * I) = -(π / 2 * I * (a - 1 / 2)) by ring] at v1
  rw [neg_neg, one_mul, show π * (a / 2 - 1 / 4) * I = π / 2 * I * (a - 1 / 2) by ring] at v2
  have hE := exp_quarter_mul z
  have hs : ((√(2 * π) : ℝ) : ℂ) = π * √(2 / π) := by
    rw [← ofReal_mul]; congr 1
    rw [show 2 * π = π ^ 2 * (2 / π) by field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq Real.pi_pos.le]
  rw [hs]
  generalize cexp (-(π / 2 * I * (a - 1 / 2))) = A at *
  generalize cexp (π / 2 * I * (a - 1 / 2)) = B at *
  generalize pcfU (-a) (I * z) = X at *
  generalize pcfU (-a) (-1 * I * z) = Y at *
  generalize cexp (-(1 / 4 * z ^ 2)) = E' at *
  generalize cexp (1 / 4 * z ^ 2) = E at *
  generalize ((√(2 / π) : ℝ) : ℂ) = r at *
  have v3 : 2 * pcfV a z = r * A * X + r * B * Y := by linear_combination v1 + v2
  field_simp
  linear_combination v3 - (r * A * X + r * B * Y) * hE

/-! ### 12.5.5 -/

/-- `e^{zt−½t²}t^{a−½}` at `t = re^{iθ}`, with `t^{a−½} = r^{a−½}e^{i(a−½)θ}`. -/
noncomputable def pcfLoopF (a z : ℂ) (r θ : ℝ) : ℂ :=
  cexp (z * (r * cexp (θ * I)) - 1 / 2 * (r * cexp (θ * I)) ^ 2) * ((r : ℂ) ^ (a - 1 / 2) * cexp ((a - 1 / 2) * θ * I))

/-- `∫_{−∞}^{(0+)}e^{zt−½t²}t^{a−½}dt` along the loop of Figure 5.9.1: in from `−∞` along `ph t = −π`, `|t| > δ`, around `|t| = δ`, out along `ph t = π`. -/
noncomputable def pcfLoop (a z : ℂ) (δ : ℝ) : ℂ :=
  (∫ r in Ioi δ, pcfLoopF a z r π * cexp (π * I)) - (∫ r in Ioi δ, pcfLoopF a z r (-π) * cexp ((-π : ℝ) * I)) +
    ∫ θ in (-π)..π, pcfLoopF a z δ θ * (I * δ * cexp (θ * I))

/-- `∫_{−π}^{π}g(ρe^{iθ})ie^{isθ}dθ`, `g(t) = e^{zt−½t²}`. -/
noncomputable def pcfArcH (s z : ℂ) (ρ : ℝ) : ℂ := ∫ θ in (-π)..π, cexp (z * (ρ * cexp (θ * I)) - 1 / 2 * (ρ * cexp (θ * I)) ^ 2) * (I * cexp (s * θ * I))

theorem hasDerivAt_arc_param {φ φ' : ℝ → ℝ → ℂ} (hφ : Continuous fun p : ℝ × ℝ => φ p.1 p.2) (hφ' : Continuous fun p : ℝ × ℝ => φ' p.1 p.2)
    (hd : ∀ x y, HasDerivAt (fun x => φ x y) (φ' x y) x) (a b x : ℝ) : HasDerivAt (fun x => ∫ y in a..b, φ x y) (∫ y in a..b, φ' x y) x := by
  have hsec {φ : ℝ → ℝ → ℂ} (hφ : Continuous fun p : ℝ × ℝ => φ p.1 p.2) (x : ℝ) : Continuous fun y => φ x y := hφ.comp (by fun_prop : Continuous fun y : ℝ => (x, y))
  obtain ⟨K, hK⟩ := ((isCompact_closedBall x 1).prod (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn hφ'.continuousOn
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := φ) (F' := φ') (bound := fun _ => K) (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun x => (hsec hφ x).aestronglyMeasurable) ((hsec hφ x).intervalIntegrable _ _) (hsec hφ' x).aestronglyMeasurable
    (Eventually.of_forall fun y hy x' hx' => hK (x', y) ⟨Metric.ball_subset_closedBall hx', uIoc_subset_uIcc hy⟩) intervalIntegrable_const
    (Eventually.of_forall fun y _ x' _ => hd x' y)).2

/-- `sH + ρH′ = (e^{iπs} − e^{−iπs})g(−ρ)`. -/
theorem pcfArcH_deriv (s z : ℂ) (ρ : ℝ) : ∃ H', HasDerivAt (pcfArcH s z) H' ρ ∧
    s * pcfArcH s z ρ + ρ * H' = (cexp (π * s * I) - cexp (-(π * s * I))) * cexp (-(1 / 2 * (ρ : ℂ) ^ 2 + z * ρ)) := by
  set φ : ℝ → ℝ → ℂ := fun ρ θ => cexp (z * (ρ * cexp (θ * I)) - 1 / 2 * (ρ * cexp (θ * I)) ^ 2) * (I * cexp (s * θ * I)) with hφ
  set φ' : ℝ → ℝ → ℂ := fun ρ θ => cexp (z * (ρ * cexp (θ * I)) - 1 / 2 * (ρ * cexp (θ * I)) ^ 2) * ((z - ρ * cexp (θ * I)) * cexp (θ * I)) * (I * cexp (s * θ * I)) with hφ'
  have c1 : Continuous fun p : ℝ × ℝ => φ p.1 p.2 := by simp only [hφ]; fun_prop
  have c2 : Continuous fun p : ℝ × ℝ => φ' p.1 p.2 := by simp only [hφ']; fun_prop
  have hd : ∀ x y, HasDerivAt (fun x => φ x y) (φ' x y) x := fun x y => by
    have h1 : HasDerivAt (fun w : ℂ => z * (w * cexp (y * I)) - 1 / 2 * (w * cexp (y * I)) ^ 2) ((z - x * cexp (y * I)) * cexp (y * I)) (x : ℂ) := by
      have h2 : HasDerivAt (fun w : ℂ => w * cexp (y * I)) (cexp (y * I)) (x : ℂ) := by simpa using (hasDerivAt_id (x : ℂ)).mul_const (cexp (y * I))
      refine ((h2.const_mul z).sub ((h2.pow 2).const_mul (1 / 2))).congr_deriv ?_
      push_cast; ring
    exact (h1.cexp.comp_ofReal.mul_const (I * cexp (s * y * I)))
  refine ⟨_, hasDerivAt_arc_param c1 c2 hd (-π) π ρ, ?_⟩
  -- the integrand is a derivative in `θ`
  have hθ : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => cexp (z * (ρ * cexp (θ * I)) - 1 / 2 * (ρ * cexp (θ * I)) ^ 2) * cexp (s * θ * I)) (s * φ ρ θ + ρ * φ' ρ θ) θ := fun θ => by
    have h1 : HasDerivAt (fun w : ℂ => cexp (w * I)) (cexp (θ * I) * I) (θ : ℂ) := by simpa using ((hasDerivAt_id (θ : ℂ)).mul_const I).cexp
    have h2 := (h1.const_mul (ρ : ℂ))
    have h3 := ((h2.const_mul z).sub ((h2.pow 2).const_mul (1 / 2))).cexp
    have h4 : HasDerivAt (fun w : ℂ => cexp (s * w * I)) (cexp (s * θ * I) * (s * I)) (θ : ℂ) := by
      have h5 : HasDerivAt (fun w : ℂ => s * w * I) (s * I) (θ : ℂ) := by simpa using ((hasDerivAt_id (θ : ℂ)).const_mul s).mul_const I
      exact h5.cexp
    refine (h3.mul h4).comp_ofReal.congr_deriv ?_
    simp only [hφ, hφ', Pi.sub_apply, Pi.pow_apply]; push_cast; ring
  have s1 : Continuous fun θ => φ ρ θ := c1.comp (by fun_prop : Continuous fun y : ℝ => (ρ, y))
  have s2 : Continuous fun θ => φ' ρ θ := c2.comp (by fun_prop : Continuous fun y : ℝ => (ρ, y))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -π) (b := π) (fun θ _ => hθ θ) ((s1.const_mul s).add (s2.const_mul (ρ : ℂ)) |>.intervalIntegrable _ _)
  rw [intervalIntegral.integral_add ((s1.const_mul s).intervalIntegrable _ _) ((s2.const_mul (ρ : ℂ)).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  have m1 : cexp ((π : ℂ) * I) = -1 := Complex.exp_pi_mul_I
  have m2 : cexp (((-π : ℝ) : ℂ) * I) = -1 := by push_cast; rw [neg_mul, Complex.exp_neg, m1]; norm_num
  rw [m1, m2] at h
  rw [pcfArcH]
  refine h.trans ?_
  rw [show z * (ρ * -1) - 1 / 2 * ((ρ : ℂ) * -1) ^ 2 = -(1 / 2 * (ρ : ℂ) ^ 2 + z * ρ) by ring, show s * π * I = π * s * I by ring,
    show s * ((-π : ℝ) : ℂ) * I = -(π * s * I) by push_cast; ring]
  ring

/-- The circle `|t| = δ` contributes `(e^{iπs} − e^{−iπs})∫₀^δr^{s−1}e^{−½r²−zr}dr`, `ℜs > 0`. -/
theorem pcfArc_eq {s : ℂ} (hs : 0 < s.re) (z : ℂ) {δ : ℝ} (hδ : 0 < δ) : (δ : ℂ) ^ s * pcfArcH s z δ =
    (cexp (π * s * I) - cexp (-(π * s * I))) * ∫ r in (0 : ℝ)..δ, (r : ℂ) ^ (s - 1) * cexp (-(1 / 2 * (r : ℂ) ^ 2 + z * r)) := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hHc : Continuous (pcfArcH s z) := continuous_iff_continuousAt.2 fun ρ => by
    obtain ⟨H', h, -⟩ := pcfArcH_deriv s z ρ; exact h.continuousAt
  have hcont : ContinuousOn (fun ρ : ℝ => (ρ : ℂ) ^ s * pcfArcH s z ρ) (Icc 0 δ) := fun ρ _ =>
    ((continuousAt_ofReal_cpow_const ρ s (Or.inl hs)).mul hHc.continuousAt).continuousWithinAt
  have hd : ∀ ρ ∈ Ioo (0 : ℝ) δ, HasDerivAt (fun ρ : ℝ => (ρ : ℂ) ^ s * pcfArcH s z ρ)
      ((cexp (π * s * I) - cexp (-(π * s * I))) * ((ρ : ℂ) ^ (s - 1) * cexp (-(1 / 2 * (ρ : ℂ) ^ 2 + z * ρ)))) ρ := fun ρ hρ => by
    obtain ⟨H', h, e⟩ := pcfArcH_deriv s z ρ
    have hρ0 : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.1.ne'
    have hp : (ρ : ℂ) ^ s = (ρ : ℂ) ^ (s - 1) * ρ := by
      have := cpow_add (s - 1) 1 hρ0
      rwa [sub_add_cancel, cpow_one] at this
    refine ((hasDerivAt_cpow_ofReal s hρ.1).mul h).congr_deriv ?_
    rw [hp]; linear_combination (ρ : ℂ) ^ (s - 1) * e
  have hi : IntervalIntegrable (fun r : ℝ => (r : ℂ) ^ (s - 1) * cexp (-(1 / 2 * (r : ℂ) ^ 2 + z * r))) volume 0 δ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le]; exact (integrableOn_pcfJ hs z).mono_set Ioc_subset_Ioi_self
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδ.le hcont hd (hi.const_mul _)
  rw [intervalIntegral.integral_const_mul, ofReal_zero, zero_cpow hs0, zero_mul, sub_zero] at h
  exact h.symm

/-- The loop as rays and circle in terms of `s = a + ½`, every `a`. -/
theorem pcfLoop_split (a z : ℂ) {δ : ℝ} (hδ : 0 < δ) : pcfLoop a z δ = (cexp (π * (a + 1 / 2) * I) - cexp (-(π * (a + 1 / 2) * I))) *
    (∫ r in Ioi δ, (r : ℂ) ^ (a - 1 / 2) * cexp (-(1 / 2 * (r : ℂ) ^ 2 + z * r))) + (δ : ℂ) ^ (a + 1 / 2) * pcfArcH (a + 1 / 2) z δ := by
  have hδ0 : (δ : ℂ) ≠ 0 := ofReal_ne_zero.2 hδ.ne'
  have m1 : cexp ((π : ℂ) * I) = -1 := Complex.exp_pi_mul_I
  have m2 : cexp (((-π : ℝ) : ℂ) * I) = -1 := by push_cast; rw [neg_mul, Complex.exp_neg, m1]; norm_num
  have e1 : cexp (π * (a + 1 / 2) * I) = -cexp ((a - 1 / 2) * π * I) := by
    rw [show (π : ℂ) * (a + 1 / 2) * I = (a - 1 / 2) * π * I + π * I by ring, Complex.exp_add, m1]; ring
  have e2 : cexp (-(π * (a + 1 / 2) * I)) = -cexp ((a - 1 / 2) * ((-π : ℝ) : ℂ) * I) := by
    rw [show -((π : ℂ) * (a + 1 / 2) * I) = (a - 1 / 2) * ((-π : ℝ) : ℂ) * I + ((-π : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_add, m2]; ring
  have r1 : ∀ r : ℝ, pcfLoopF a z r π * cexp (π * I) = cexp (π * (a + 1 / 2) * I) * ((r : ℂ) ^ (a - 1 / 2) * cexp (-(1 / 2 * (r : ℂ) ^ 2 + z * r))) := fun r => by
    rw [pcfLoopF, m1, e1, show z * (r * -1) - 1 / 2 * ((r : ℂ) * -1) ^ 2 = -(1 / 2 * (r : ℂ) ^ 2 + z * r) by ring]; ring
  have r2 : ∀ r : ℝ, pcfLoopF a z r (-π) * cexp ((-π : ℝ) * I) = cexp (-(π * (a + 1 / 2) * I)) * ((r : ℂ) ^ (a - 1 / 2) * cexp (-(1 / 2 * (r : ℂ) ^ 2 + z * r))) := fun r => by
    rw [pcfLoopF, m2, e2, show z * (r * -1) - 1 / 2 * ((r : ℂ) * -1) ^ 2 = -(1 / 2 * (r : ℂ) ^ 2 + z * r) by ring]; ring
  have r3 : (∫ θ in (-π)..π, pcfLoopF a z δ θ * (I * δ * cexp (θ * I))) = (δ : ℂ) ^ (a + 1 / 2) * pcfArcH (a + 1 / 2) z δ := by
    rw [pcfArcH, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [pcfLoopF]
    rw [show a + 1 / 2 = (a - 1 / 2) + 1 by ring, cpow_add _ _ hδ0, cpow_one, show (a - 1 / 2 + 1) * θ * I = (a - 1 / 2) * θ * I + θ * I by ring, Complex.exp_add]; ring
  rw [pcfLoop, r3]
  simp only [r1, r2]
  rw [integral_const_mul, integral_const_mul]; ring

theorem pcfLoop_eq_of_re {a : ℂ} (ha : -1 / 2 < a.re) (z : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    pcfLoop a z δ = 2 * π * I * (Gamma (1 / 2 - a))⁻¹ * (cexp (1 / 4 * z ^ 2) * pcfU a z) := by
  have hs : 0 < (a + 1 / 2).re := by rw [add_re]; norm_num; linarith
  have hG : Gamma (1 / 2 + a) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by rwa [add_comm])
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hi := integrableOn_pcfJ hs z
  rw [show a + 1 / 2 - 1 = a - 1 / 2 by ring] at hi
  have hsplit : pcfJ (a + 1 / 2) z = (∫ r in (0 : ℝ)..δ, (r : ℂ) ^ (a - 1 / 2) * cexp (-(1 / 2 * (r : ℂ) ^ 2 + z * r))) +
      ∫ r in Ioi δ, (r : ℂ) ^ (a - 1 / 2) * cexp (-(1 / 2 * (r : ℂ) ^ 2 + z * r)) := by
    rw [pcfJ, show a + 1 / 2 - 1 = a - 1 / 2 by ring, intervalIntegral.integral_of_le hδ.le, ← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hδ.le)), Ioc_union_Ioi_eq_Ioi hδ.le]
  have hsplit' : (∫ r in Ioi δ, (r : ℂ) ^ (a - 1 / 2) * cexp (-(1 / 2 * (r : ℂ) ^ 2 + z * r))) +
      (∫ r in (0 : ℝ)..δ, (r : ℂ) ^ (a - 1 / 2) * cexp (-(1 / 2 * (r : ℂ) ^ 2 + z * r))) = pcfJ (a + 1 / 2) z := by rw [hsplit]; exact add_comm _ _
  have harc := pcfArc_eq hs z hδ
  rw [show a + 1 / 2 - 1 = a - 1 / 2 by ring] at harc
  have h1 := dlmf_12_5_1 ha z
  rw [show (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (a - 1 / 2) * cexp (-(1 / 2 * (t : ℂ) ^ 2 + z * t))) = pcfJ (a + 1 / 2) z by rw [pcfJ, show a + 1 / 2 - 1 = a - 1 / 2 by ring]] at h1
  have hsin : cexp (π * (a + 1 / 2) * I) - cexp (-(π * (a + 1 / 2) * I)) = 2 * I * Complex.sin (π * (a + 1 / 2)) := by
    rw [Complex.sin, show -(π * (a + 1 / 2)) * I = -(π * (a + 1 / 2) * I) by ring]
    linear_combination (cexp (π * (a + 1 / 2) * I) - cexp (-(π * (a + 1 / 2) * I))) * I_sq
  have hrefl : Complex.sin (π * (a + 1 / 2)) = π * (Gamma (1 / 2 + a))⁻¹ * (Gamma (1 / 2 - a))⁻¹ := by
    have h := congrArg (·⁻¹) (Complex.Gamma_mul_Gamma_one_sub (1 / 2 + a))
    simp only [mul_inv, inv_div] at h
    rw [show 1 - (1 / 2 + a) = 1 / 2 - a by ring, add_comm (1 / 2 : ℂ) a] at h
    rw [mul_assoc, add_comm (1 / 2 : ℂ) a, h]; field_simp
  have hE := exp_quarter_mul z
  rw [pcfLoop_split a z hδ, harc, ← mul_add, hsplit', hsin, hrefl, h1]
  generalize pcfJ (a + 1 / 2) z = J
  generalize (Gamma (1 / 2 - a))⁻¹ = g'
  generalize Gamma (1 / 2 + a) = g at hG ⊢
  generalize cexp (-(1 / 4 * z ^ 2)) = E' at hE ⊢
  generalize cexp (1 / 4 * z ^ 2) = E at hE ⊢
  field_simp; linear_combination (-g' * J) * hE

/-- The loop integral is entire in `a`. -/
theorem differentiable_pcfLoop (z : ℂ) {δ : ℝ} (hδ : 0 < δ) : Differentiable ℂ fun a => pcfLoop a z δ := by
  have hδ0 : (δ : ℂ) ≠ 0 := ofReal_ne_zero.2 hδ.ne'
  have h1 : Differentiable ℂ fun a : ℂ => ∫ r in Ioi δ, (r : ℂ) ^ (a - 1 / 2) * cexp (-(1 / 2 * (r : ℂ) ^ 2 + z * r)) := by
    refine differentiableOn_univ.1 (differentiableOn_param_integral measurableSet_Ioi (U := univ)
      (F := fun a (r : ℝ) => (r : ℂ) ^ (a - 1 / 2) * cexp (-(1 / 2 * (r : ℂ) ^ 2 + z * r))) isOpen_univ (fun a => ?_) (fun r hr => ?_) fun a₀ _ => ?_)
    · refine ContinuousOn.aestronglyMeasurable (fun r hr => ?_) measurableSet_Ioi
      exact ((hasDerivAt_cpow_ofReal (a - 1 / 2) (hδ.trans hr)).continuousAt.mul (by fun_prop)).continuousWithinAt
    · exact fun a => ((by fun_prop : DifferentiableAt ℂ (fun a : ℂ => a - 1 / 2) a).const_cpow (Or.inl (ofReal_ne_zero.2 (hδ.trans hr).ne'))).mul_const _
    · set R := ‖a₀‖ + 1 + 1 / 2 with hR
      have hR0 : 0 ≤ R := by positivity
      refine ⟨1, one_pos, _, (integrable_one_add_abs_rpow_gauss hR0 ‖z‖ (Real.exp (π * R) * (1 + 1 / δ) ^ R)).integrableOn, fun a ha r hr => ?_⟩
      have hr0 : 0 < r := hδ.trans hr
      have hrδ : δ < r := hr
      have hδ1 : 0 < 1 / δ := by positivity
      have hμ : ‖a - 1 / 2‖ ≤ R := by
        have h1 := norm_sub_le a (1 / 2)
        have h2 := norm_sub_norm_le a a₀
        have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        rw [h3] at h1; simp only [hR]; linarith
      have hn : ‖(r : ℂ)‖ = r := by rw [norm_real, Real.norm_of_nonneg hr0.le]
      have hinv : r⁻¹ ≤ 1 / δ := by rw [one_div]; exact inv_anti₀ hδ hrδ.le
      have hb := norm_cpow_le_of_both (ofReal_ne_zero.2 hr0.ne') (L := (1 + 1 / δ) * (1 + |r|)) (by rw [abs_of_pos hr0]; nlinarith [mul_pos hδ1 hr0])
        (by rw [hn, abs_of_pos hr0]; nlinarith [mul_pos hδ1 hr0]) (by rw [hn, abs_of_pos hr0]; nlinarith [mul_pos hδ1 hr0]) hμ
      have hexp : ‖cexp (-(1 / 2 * (r : ℂ) ^ 2 + z * r))‖ ≤ Real.exp (-(r ^ 2 / 2) + ‖z‖ * |r|) := by
        rw [norm_exp]
        refine Real.exp_le_exp.2 ?_
        have e : (-(1 / 2 * (r : ℂ) ^ 2 + z * r)).re = -(r ^ 2 / 2) - z.re * r := by
          rw [neg_re, add_re, re_mul_ofReal, show (1 / 2 * (r : ℂ) ^ 2) = ((1 / 2 * r ^ 2 : ℝ) : ℂ) by push_cast; ring, ofReal_re]; ring
        have h1 : -(z.re * r) ≤ ‖z‖ * |r| := (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_re_le_norm z) (abs_nonneg _))
        rw [e]; linarith
      rw [norm_mul]
      calc _ ≤ Real.exp (π * R) * ((1 + 1 / δ) * (1 + |r|)) ^ R * Real.exp (-(r ^ 2 / 2) + ‖z‖ * |r|) := mul_le_mul hb hexp (norm_nonneg _) (by positivity)
        _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]; ring
  have h2 : Differentiable ℂ fun a : ℂ => pcfArcH (a + 1 / 2) z δ := by
    have h := differentiable_integral_mul_cexp (A := fun θ : ℝ => cexp (z * (δ * cexp (θ * I)) - 1 / 2 * (δ * cexp (θ * I)) ^ 2) * (I * cexp (1 / 2 * θ * I)))
      (L := fun θ : ℝ => -(θ * I)) (by fun_prop) (by fun_prop) (-π) π
    refine (show (fun a : ℂ => pcfArcH (a + 1 / 2) z δ) = _ from funext fun a => ?_) ▸ h
    rw [pcfArcH]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [show (a + 1 / 2) * θ * I = 1 / 2 * θ * I + -(a * -(θ * I)) by ring, Complex.exp_add]; ring
  have h3 : Differentiable ℂ fun a : ℂ => (δ : ℂ) ^ (a + 1 / 2) := fun a => (by fun_prop : DifferentiableAt ℂ (fun a : ℂ => a + 1 / 2) a).const_cpow (Or.inl hδ0)
  simp_rw [fun a => pcfLoop_split a z hδ]
  exact ((by fun_prop : Differentiable ℂ fun a : ℂ => cexp (π * (a + 1 / 2) * I) - cexp (-(π * (a + 1 / 2) * I))).mul h1).add (h3.mul h2)

/-- 12.5.5 for every `a`: the loop integral is `2πie^{¼z²}U(a, z)/Γ(½ − a)`. -/
theorem pcfLoop_eq (a z : ℂ) {δ : ℝ} (hδ : 0 < δ) : pcfLoop a z δ = 2 * π * I * (Gamma (1 / 2 - a))⁻¹ * (cexp (1 / 4 * z ^ 2) * pcfU a z) := by
  refine eq_of_re_gt_neg_half (differentiable_pcfLoop z hδ) ?_ (fun _ ha => pcfLoop_eq_of_re ha z hδ) a
  have hG : Differentiable ℂ fun a : ℂ => (Gamma (1 / 2 - a))⁻¹ := differentiable_one_div_Gamma.comp (by fun_prop : Differentiable ℂ fun a : ℂ => 1 / 2 - a)
  exact (hG.const_mul _).mul ((differentiable_pcfU_param z).const_mul _)

/-- **DLMF 12.5.5**: `U(a, z) = (Γ(½ − a)/(2πi))e^{−¼z²}∫_{−∞}^{(0+)}e^{zt−½t²}t^{a−½}dt`, `a ≠ ½, 3/2, …`, every `δ > 0`. -/
theorem dlmf_12_5_5 {a : ℂ} (ha : ∀ n : ℕ, 1 / 2 - a ≠ -n) (z : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    pcfU a z = Gamma (1 / 2 - a) / (2 * π * I) * cexp (-(1 / 4 * z ^ 2)) * pcfLoop a z δ := by
  have hG := Complex.Gamma_ne_zero ha
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hI := I_ne_zero
  have hE := exp_quarter_mul z
  rw [pcfLoop_eq a z hδ]
  generalize Gamma (1 / 2 - a) = g at hG ⊢
  generalize cexp (-(1 / 4 * z ^ 2)) = E' at hE ⊢
  generalize cexp (1 / 4 * z ^ 2) = E at hE ⊢
  field_simp; linear_combination -pcfU a z * hE

end Azurite.DLMF
