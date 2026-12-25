/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section9Contour
public import Azurite.Texts.DLMF.Chapter10.Section32Poisson

@[expose] public section

/-!
# DLMF 10.9.21: Hankel's loops from `1 ± i∞`

The loop `∫_{1+i∞}^{(1+)} e^{izt}(t² − 1)^{ν−½} dt` as a keyhole of radius `δ ∈ (0, 1)` (`hankelLoop21`), in
the coordinate `t = 1 + e^w`: `ℑw` runs from `−3π/2` (coming down from `1 + i∞`) to `½π` (going back), so that
`(t² − 1)^{ν−½}` is principal where the loop crosses `(1, ∞)` (`ℑw = 0`). It does not depend on `δ`
(`hankelLoop21_const`, Cauchy's theorem in `w`); for `ℜν > −½`, `δ → 0` gives `2cos νπ` times the integral
along `1 + i[0, ∞)`, which is `H^{(1)}_ν` by §10.17 (`hankelH1_eq_poissonC`). Both sides are entire in `ν`.
The loop from `1 − i∞` is the mirror image.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-- `e^{izt}(t² − 1)^{ν−½} dt/dφ` at `t = 1 + e^w`, `w = ln δ + iφ`. -/
noncomputable def loopG (ν z w : ℂ) : ℂ :=
  cexp (I * z * (1 + cexp w)) * cexp ((ν - 1 / 2) * w) * (2 + cexp w) ^ (ν - 1 / 2) * (I * cexp w)

/-- The two vertical sides at `t = 1 + is`: outgoing (`arg(t − 1) = ½π`) minus incoming (`−3π/2`),
`dt = i ds`. -/
noncomputable def loopRay (ν z : ℂ) (s : ℝ) : ℂ :=
  cexp (I * z * (1 + s * I)) * (cexp ((ν - 1 / 2) * (Real.log s + π / 2 * I)) -
    cexp ((ν - 1 / 2) * (Real.log s - 3 * π / 2 * I))) * (2 + s * I) ^ (ν - 1 / 2) * I

/-- **Hankel's loop** `∫_{1+i∞}^{(1+)} e^{izt}(t² − 1)^{ν−½} dt`, as a keyhole of radius `δ` around `t = 1`. -/
noncomputable def hankelLoop21 (ν z : ℂ) (δ : ℝ) : ℂ :=
  (∫ φ in (-(3 * π / 2))..(π / 2), loopG ν z (Real.log δ + φ * I)) + ∫ s in Ioi δ, loopRay ν z s

/-! ### The sides -/

theorem loopRay_eq (ν z : ℂ) {s : ℝ} (hs : 0 < s) :
    loopRay ν z s = 2 * Complex.cos (ν * π) * poissonC ν z (1 + s * I) := by
  have h1 : (1 - (1 + s * I) : ℂ) ^ (ν - 1 / 2) = cexp ((ν - 1 / 2) * (Real.log s - π / 2 * I)) := by
    rw [show (1 : ℂ) - (1 + s * I) = (s : ℂ) * (-I) by ring,
      cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hs.ne') (neg_ne_zero.2 I_ne_zero)),
      log_ofReal_mul hs (neg_ne_zero.2 I_ne_zero), log_neg_I]
    congr 1; ring
  have h2 : cexp ((ν - 1 / 2) * (Real.log s + π / 2 * I)) =
      cexp ((ν - 1 / 2) * (Real.log s - π / 2 * I)) * cexp ((ν * π - π / 2) * I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h3 : cexp ((ν - 1 / 2) * (Real.log s - 3 * π / 2 * I)) =
      cexp ((ν - 1 / 2) * (Real.log s - π / 2 * I)) * cexp (-((ν * π - π / 2) * I)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h4 := exp_neg_sub_exp (ν * π - π / 2)
  rw [sin_sub_pi_div_two] at h4
  rw [loopRay, poissonC, h1, h2, h3, show (1 : ℂ) + (1 + s * I) = 2 + s * I by ring]
  linear_combination (-(cexp (I * z * (1 + s * I)) * cexp ((ν - 1 / 2) * (Real.log s - π / 2 * I)) *
    (2 + s * I) ^ (ν - 1 / 2) * I)) * h4 - (2 * Complex.cos (ν * π) * cexp (I * z * (1 + s * I)) *
    cexp ((ν - 1 / 2) * (Real.log s - π / 2 * I)) * (2 + s * I) ^ (ν - 1 / 2)) * I_sq

theorem hankelLoop21_eq (ν z : ℂ) {δ : ℝ} (hδ : 0 < δ) : hankelLoop21 ν z δ =
    (∫ φ in (-(3 * π / 2))..(π / 2), loopG ν z (Real.log δ + φ * I)) +
      2 * Complex.cos (ν * π) * ∫ s in Ioi δ, poissonC ν z (1 + s * I) := by
  rw [hankelLoop21, ← integral_const_mul]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun s hs => loopRay_eq ν z (hδ.trans hs)

/-- Bound for the integrand on `t = 1 + is`, `s ≥ δ`, locally uniform in `ν`. -/
theorem norm_poissonC_right_le {ν z : ℂ} {M N δ s : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hs : δ < s)
    (hM : |ν.re - 1 / 2| ≤ M) (hN : |ν.im| ≤ N) : ‖poissonC ν z (1 + s * I)‖ ≤
      δ⁻¹ ^ M * 2 ^ M * Real.exp (π * N) * Real.exp (π * N) * Real.exp (-z.im) *
        (s ^ (0 : ℝ) * (1 + s) ^ (2 * M) * Real.exp (-(z.re * s))) := by
  have hs0 : 0 < s := hδ.trans hs
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hM
  have hre : (ν - 1 / 2).re = ν.re - 1 / 2 := by simp
  have him : (ν - 1 / 2).im = ν.im := by simp
  have hE : Real.exp (π * |ν.im|) ≤ Real.exp (π * N) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hN Real.pi_pos.le)
  have hδi : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).2 hδ1.le
  have b1 : ‖(1 - (1 + s * I) : ℂ) ^ (ν - 1 / 2)‖ ≤ (δ⁻¹ ^ M * (1 + s) ^ M) * Real.exp (π * N) := by
    refine (norm_cpow_le_exp _ _).trans ?_
    rw [hre, him, show (1 : ℂ) - (1 + s * I) = -(s * I) by ring, norm_neg, norm_mul, norm_I, mul_one,
      norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    refine mul_le_mul ?_ hE (Real.exp_pos _).le (by positivity)
    have h1s : (1 : ℝ) ≤ 1 + s := by linarith
    rcases le_total 1 s with h | h
    · calc s ^ (ν.re - 1 / 2) ≤ s ^ M := Real.rpow_le_rpow_of_exponent_le h ((le_abs_self _).trans hM)
        _ ≤ (1 + s) ^ M := Real.rpow_le_rpow hs0.le (by linarith) hM0
        _ ≤ δ⁻¹ ^ M * (1 + s) ^ M :=
          le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hδi hM0)
    · calc s ^ (ν.re - 1 / 2) ≤ s ^ (-M) :=
          Real.rpow_le_rpow_of_exponent_ge hs0 h (by linarith [neg_abs_le (ν.re - 1 / 2)])
        _ = s⁻¹ ^ M := by rw [Real.rpow_neg hs0.le, Real.inv_rpow hs0.le]
        _ ≤ δ⁻¹ ^ M := Real.rpow_le_rpow (by positivity) (inv_anti₀ hδ hs.le) hM0
        _ ≤ δ⁻¹ ^ M * (1 + s) ^ M :=
          le_mul_of_one_le_right (by positivity) (Real.one_le_rpow h1s hM0)
  have b2 : ‖(1 + (1 + s * I) : ℂ) ^ (ν - 1 / 2)‖ ≤ (2 ^ M * (1 + s) ^ M) * Real.exp (π * N) := by
    refine (norm_cpow_le_exp _ _).trans ?_
    rw [hre, him]
    refine mul_le_mul ?_ hE (Real.exp_pos _).le (by positivity)
    have e : (1 + (1 + s * I) : ℂ) = 2 + s * I := by ring
    have h1 : 1 ≤ ‖(1 + (1 + s * I) : ℂ)‖ := by
      refine le_trans ?_ ((le_abs_self _).trans (abs_re_le_norm _))
      rw [e]; simp
    have h2 : ‖(1 + (1 + s * I) : ℂ)‖ ≤ 2 * (1 + s) := by
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hs0, RCLike.norm_ofNat]
      linarith
    calc _ ≤ ‖(1 + (1 + s * I) : ℂ)‖ ^ M :=
          Real.rpow_le_rpow_of_exponent_le h1 ((le_abs_self _).trans hM)
      _ ≤ (2 * (1 + s)) ^ M := Real.rpow_le_rpow (norm_nonneg _) h2 hM0
      _ = _ := Real.mul_rpow (by norm_num) (by linarith)
  have b3 : ‖cexp (I * z * (1 + s * I))‖ = Real.exp (-z.im) * Real.exp (-(z.re * s)) := by
    rw [norm_exp, ← Real.exp_add]; congr 1
    simp only [mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, mul_im, add_re, one_re, ofReal_re,
      ofReal_im, mul_zero, sub_zero, add_im, one_im, zero_add, mul_one, add_zero]; ring
  have hp : (1 + s) ^ (2 * M) = (1 + s) ^ M * (1 + s) ^ M := by
    rw [← Real.rpow_add (by linarith)]; ring_nf
  rw [poissonC, norm_mul, norm_mul, b3, Real.rpow_zero, hp]
  calc _ ≤ ((δ⁻¹ ^ M * (1 + s) ^ M) * Real.exp (π * N)) * ((2 ^ M * (1 + s) ^ M) * Real.exp (π * N)) *
        (Real.exp (-z.im) * Real.exp (-(z.re * s))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul b1 b2 (norm_nonneg _) (by positivity)) (by positivity)
    _ = _ := by ring

theorem measurable_poissonC_right (ν z : ℂ) : Measurable fun s : ℝ => poissonC ν z (1 + s * I) := by
  unfold poissonC; fun_prop

theorem integrableOn_poissonC_right_Ioi (ν : ℂ) {z : ℂ} (hz : 0 < z.re) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    IntegrableOn (fun s : ℝ => poissonC ν z (1 + s * I)) (Ioi δ) := by
  refine ((((integrableOn_rpow_one_add_exp (p := 0) (M := 2 * |ν.re - 1 / 2|) (by norm_num) (by positivity)
    hz).mono_set (Ioi_subset_Ioi hδ.le)).const_mul (δ⁻¹ ^ |ν.re - 1 / 2| * 2 ^ |ν.re - 1 / 2| *
      Real.exp (π * |ν.im|) * Real.exp (π * |ν.im|) * Real.exp (-z.im))).mono'
    (measurable_poissonC_right ν z).aestronglyMeasurable ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact norm_poissonC_right_le hδ hδ1 hs le_rfl le_rfl

/-! ### Independence of `δ` -/

theorem differentiableOn_loopG (ν z : ℂ) : DifferentiableOn ℂ (loopG ν z) {w | w.re < 0} := by
  intro w hw
  have hs := two_add_cexp_mem_slitPlane (show w.re < 0 from hw)
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold loopG
  refine ((by fun_prop : DifferentiableAt ℂ (fun w => cexp (I * z * (1 + cexp w)) *
    cexp ((ν - 1 / 2) * w)) w).mul (((differentiableAt_const _).add
      (differentiableAt_exp)).cpow (differentiableAt_const _) hs)).mul (by fun_prop)

theorem loopRay_eq_loopG (ν z : ℂ) {s : ℝ} (hs : 0 < s) : s⁻¹ • (loopG ν z (Real.log s + (π / 2 : ℝ) * I) -
    loopG ν z (Real.log s + (-(3 * π / 2) : ℝ) * I)) = I * loopRay ν z s := by
  have hsc : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have e1 : cexp ((Real.log s : ℂ) + (π / 2 : ℝ) * I) = s * I := by
    rw [Complex.exp_add, ← ofReal_exp, Real.exp_log hs]; push_cast
    rw [Complex.exp_pi_div_two_mul_I]
  have e2 : cexp ((Real.log s : ℂ) + (-(3 * π / 2) : ℝ) * I) = s * I := by
    rw [Complex.exp_add, ← ofReal_exp, Real.exp_log hs,
      show ((-(3 * π / 2) : ℝ) : ℂ) * I = π / 2 * I - 2 * π * I by push_cast; ring, Complex.exp_sub,
      Complex.exp_pi_div_two_mul_I, Complex.exp_two_pi_mul_I, div_one]
  have e3 : (ν - 1 / 2) * ((Real.log s : ℂ) + (-(3 * π / 2) : ℝ) * I) =
      (ν - 1 / 2) * (Real.log s - 3 * π / 2 * I) := by push_cast; ring
  have e4 : (ν - 1 / 2) * ((Real.log s : ℂ) + (π / 2 : ℝ) * I) =
      (ν - 1 / 2) * (Real.log s + π / 2 * I) := by push_cast; ring
  rw [loopG, loopG, e1, e2, e3, e4, loopRay, real_smul]
  push_cast
  field_simp

theorem hankelLoop21_const (ν : ℂ) {z : ℂ} (hz : 0 < z.re) {δ δ' : ℝ} (hδ : 0 < δ) (h : δ ≤ δ')
    (hδ' : δ' < 1) : hankelLoop21 ν z δ = hankelLoop21 ν z δ' := by
  have hδ'0 : 0 < δ' := hδ.trans_le h
  have hπ := Real.pi_pos
  have hl : Real.log δ ≤ Real.log δ' := Real.log_le_log hδ h
  have hl' : Real.log δ' < 0 := Real.log_neg hδ'0 hδ'
  have hC := integral_boundary_rect_eq_zero_of_differentiableOn (loopG ν z)
    ((Real.log δ : ℂ) + ((-(3 * π / 2) : ℝ) : ℂ) * I) ((Real.log δ' : ℂ) + ((π / 2 : ℝ) : ℂ) * I)
    ((differentiableOn_loopG ν z).mono fun w hw => by
      have := (mem_reProdIm.1 hw).1
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero] at this
      rw [uIcc_of_le hl] at this
      show w.re < 0
      linarith [this.2])
  simp only [ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, add_re, add_im, mul_zero,
    mul_one, add_zero, zero_add, sub_zero, smul_eq_mul] at hC
  have hcl : ∀ c : ℝ, ContinuousOn (fun x : ℝ => loopG ν z (x + c * I)) (Iio 0) := fun c =>
    (differentiableOn_loopG ν z).continuousOn.comp (by fun_prop) fun x (hx : x < 0) => by
      show (x + c * I : ℂ).re < 0
      simpa using hx
  have himg : ∀ x ∈ uIcc (Real.log δ) (Real.log δ'), x < 0 := fun x hx => by
    rw [uIcc_of_le hl] at hx; linarith [hx.2]
  have hii : ∀ c : ℝ, IntervalIntegrable (fun x : ℝ => loopG ν z (x + c * I)) volume (Real.log δ)
      (Real.log δ') := fun c => ((hcl c).mono fun x hx => himg x hx).intervalIntegrable
  -- the sides in the coordinate `s = e^x`
  have hpos : ∀ s ∈ uIcc δ δ', 0 < s := fun s hs => by
    rw [uIcc_of_le h] at hs; linarith [hs.1]
  have hlogim : Real.log '' uIcc δ δ' ⊆ Iio 0 := by
    rintro _ ⟨s, hs, rfl⟩
    rw [uIcc_of_le h] at hs
    exact Real.log_neg (by linarith [hs.1]) (by linarith [hs.2])
  have hsub := intervalIntegral.integral_deriv_smul_comp'' (a := δ) (b := δ') (f := Real.log)
    (f' := fun s => s⁻¹) (g := fun x : ℝ => loopG ν z (x + (π / 2 : ℝ) * I) -
      loopG ν z (x + (-(3 * π / 2) : ℝ) * I))
    (Real.continuousOn_log.mono fun s hs => (hpos s hs).ne')
    (fun s hs => (Real.hasDerivAt_log (hpos s (Ioo_subset_Icc_self hs)).ne').hasDerivWithinAt)
    (continuousOn_id.inv₀ fun s hs => (hpos s hs).ne')
    (((hcl (π / 2)).sub (hcl (-(3 * π / 2)))).mono hlogim)
  have hside : ∫ s in δ..δ', loopRay ν z s = -I * ((∫ x in Real.log δ..Real.log δ',
      loopG ν z (x + (π / 2 : ℝ) * I)) - ∫ x in Real.log δ..Real.log δ',
        loopG ν z (x + (-(3 * π / 2) : ℝ) * I)) := by
    rw [← intervalIntegral.integral_sub (hii _) (hii _), ← hsub, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    simp only [Function.comp]
    rw [loopRay_eq_loopG ν z (hpos s hs)]
    linear_combination (loopRay ν z s) * I_sq
  have hrayi : IntegrableOn (loopRay ν z) (Ioi δ) :=
    IntegrableOn.congr_fun ((integrableOn_poissonC_right_Ioi ν hz hδ (h.trans_lt hδ')).const_mul
      (2 * Complex.cos (ν * π))) (fun s hs => (loopRay_eq ν z (hδ.trans hs)).symm) measurableSet_Ioi
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi hrayi h
  rw [hankelLoop21, hankelLoop21]
  linear_combination hsplit + hside + I * hC - ((∫ φ in (-(3 * π / 2))..(π / 2),
    loopG ν z (Real.log δ' + φ * I)) - ∫ φ in (-(3 * π / 2))..(π / 2), loopG ν z (Real.log δ + φ * I)) * I_sq

/-! ### `δ → 0` -/

theorem norm_loopG_le (ν z : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {φ : ℝ} (hφ : |φ| ≤ 2 * π) :
    ‖loopG ν z (Real.log δ + φ * I)‖ ≤ Real.exp (2 * ‖z‖) * Real.exp (3 * π * |ν.im|) *
      3 ^ |ν.re - 1 / 2| * δ ^ (ν.re + 1 / 2) := by
  set w : ℂ := Real.log δ + φ * I
  have hew : ‖cexp w‖ = δ := by
    rw [Complex.norm_exp]; simp [w, Real.exp_log hδ]
  have h1 : ‖cexp (I * z * (1 + cexp w))‖ ≤ Real.exp (2 * ‖z‖) := by
    rw [norm_exp]
    refine Real.exp_le_exp.2 ((re_le_norm _).trans ?_)
    rw [norm_mul, norm_mul, norm_I, one_mul]
    have : ‖1 + cexp w‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one, hew]; linarith)
    nlinarith [norm_nonneg z]
  have h2 : ‖cexp ((ν - 1 / 2) * w)‖ ≤ δ ^ (ν.re - 1 / 2) * Real.exp (2 * π * |ν.im|) := by
    rw [Complex.norm_exp, Real.rpow_def_of_pos hδ, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have e : ((ν - 1 / 2) * w).re = (ν.re - 1 / 2) * Real.log δ - ν.im * φ := by
      simp [w, mul_re]
    have h3 : -(ν.im * φ) ≤ 2 * π * |ν.im| := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hφ (abs_nonneg _)
    rw [e]; linarith
  have hn1 : 1 ≤ ‖2 + cexp w‖ := by
    have := norm_sub_norm_le (2 : ℂ) (-cexp w)
    rw [sub_neg_eq_add, norm_neg, hew, RCLike.norm_ofNat] at this
    linarith
  have hn3 : ‖2 + cexp w‖ ≤ 3 := (norm_add_le _ _).trans (by rw [hew, RCLike.norm_ofNat]; linarith)
  have h3 : ‖(2 + cexp w) ^ (ν - 1 / 2)‖ ≤ 3 ^ |ν.re - 1 / 2| * Real.exp (π * |ν.im|) := by
    refine (norm_cpow_le_exp _ _).trans ?_
    have e1 : (ν - 1 / 2).re = ν.re - 1 / 2 := by simp
    have e2 : (ν - 1 / 2).im = ν.im := by simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right (rpow_le_three_rpow_abs hn1 hn3) (Real.exp_pos _).le
  have h4 : ‖I * cexp w‖ = δ := by rw [norm_mul, norm_I, one_mul, hew]
  rw [loopG, norm_mul, norm_mul, norm_mul, h4]
  calc _ ≤ Real.exp (2 * ‖z‖) * (δ ^ (ν.re - 1 / 2) * Real.exp (2 * π * |ν.im|)) *
          (3 ^ |ν.re - 1 / 2| * Real.exp (π * |ν.im|)) * δ := by gcongr
    _ = _ := by
        rw [show ν.re + 1 / 2 = (ν.re - 1 / 2) + 1 by ring, Real.rpow_add_one hδ.ne',
          show 3 * π * |ν.im| = 2 * π * |ν.im| + π * |ν.im| by ring, Real.exp_add]
        ring

/-- For `ℜν > −½` the loop is `2cos νπ ∫₀^∞` along `1 + i[0, ∞)`. -/
theorem hankelLoop21_of_re {ν : ℂ} (hν : -1 / 2 < ν.re) {z : ℂ} (hz : 0 < z.re) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) : hankelLoop21 ν z δ =
      2 * Complex.cos (ν * π) * ∫ s in Ioi (0 : ℝ), poissonC ν z (1 + s * I) := by
  have hπ := Real.pi_pos
  set K := Real.exp (2 * ‖z‖) * Real.exp (3 * π * |ν.im|) * 3 ^ |ν.re - 1 / 2|
  have hC : Tendsto (fun δ : ℝ => ∫ φ in (-(3 * π / 2))..(π / 2), loopG ν z (Real.log δ + φ * I))
      (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun δ => K * δ ^ (ν.re + 1 / 2) * |π / 2 - -(3 * π / 2)|) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with δ h0 h1
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun φ hφ => ?_
      rw [uIoc_of_le (by linarith)] at hφ
      exact norm_loopG_le ν z h0.out h1.out (abs_le.2 ⟨by linarith [hφ.1], by linarith [hφ.2]⟩)
    · have hr : Tendsto (fun δ : ℝ => δ ^ (ν.re + 1 / 2)) (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 (ν.re + 1 / 2) (Or.inr (by linarith))).tendsto
        rw [Real.zero_rpow (by linarith)] at this
        exact this.mono_left nhdsWithin_le_nhds
      have := (hr.const_mul K).mul_const |π / 2 - -(3 * π / 2)|
      simpa [mul_assoc] using this
  have hR : Tendsto (fun δ : ℝ => ∫ s in Ioi δ, poissonC ν z (1 + s * I)) (𝓝[>] 0)
      (𝓝 (∫ s in Ioi (0 : ℝ), poissonC ν z (1 + s * I))) := by
    have h1 := (aecover_Ioi_of_Ioi (μ := volume) (l := 𝓝[>] (0 : ℝ)) (a := id)
      (tendsto_id.mono_left nhdsWithin_le_nhds)).integral_tendsto_of_countably_generated
        (integrableOn_poissonC_right hν hz)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [Measure.restrict_restrict measurableSet_Ioi, id, Ioi_inter_Ioi, max_eq_left (le_of_lt hδ)]
  have h := hC.add (hR.const_mul (2 * Complex.cos (ν * π)))
  rw [zero_add] at h
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with δ' h0 h1
  rw [← hankelLoop21_const ν hz h0.out h1.out.le hδ1, hankelLoop21_eq ν z h0.out]

/-! ### The loop is entire in `ν` -/

theorem loopG_eq_exp (ν z : ℂ) {w : ℂ} (hw : w.re < 0) :
    loopG ν z w = (cexp (I * z * (1 + cexp w)) * cexp (-(1 / 2) * (w + log (2 + cexp w))) *
      (I * cexp w)) * cexp (ν * (w + log (2 + cexp w))) := by
  have h0 : (2 : ℂ) + cexp w ≠ 0 := slitPlane_ne_zero (two_add_cexp_mem_slitPlane hw)
  rw [loopG, cpow_def_of_ne_zero h0]
  have e : cexp ((ν - 1 / 2) * w) * cexp (log (2 + cexp w) * (ν - 1 / 2)) =
      cexp (-(1 / 2) * (w + log (2 + cexp w))) * cexp (ν * (w + log (2 + cexp w))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  linear_combination (cexp (I * z * (1 + cexp w)) * (I * cexp w)) * e

theorem differentiable_loopCircle (z : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    Differentiable ℂ fun ν => ∫ φ in (-(3 * π / 2))..(π / 2), loopG ν z (Real.log δ + φ * I) := by
  have hlog : Real.log δ < 0 := Real.log_neg hδ hδ1
  have hre : ∀ φ : ℝ, ((Real.log δ : ℂ) + φ * I).re < 0 := fun φ => by simpa using hlog
  have hw : Continuous fun φ : ℝ => ((Real.log δ : ℂ) + φ * I) := by fun_prop
  have hL : ContinuousOn (fun φ : ℝ => ((Real.log δ : ℂ) + φ * I) +
      log (2 + cexp ((Real.log δ : ℂ) + φ * I))) (uIcc (-(3 * π / 2)) (π / 2)) :=
    hw.continuousOn.add (ContinuousOn.clog (by fun_prop) fun φ _ =>
      two_add_cexp_mem_slitPlane (hre φ))
  have h := differentiable_intervalIntegral_mul_cexp
    (A := fun φ : ℝ => cexp (I * z * (1 + cexp ((Real.log δ : ℂ) + φ * I))) *
      cexp (-(1 / 2) * (((Real.log δ : ℂ) + φ * I) + log (2 + cexp ((Real.log δ : ℂ) + φ * I)))) *
      (I * cexp ((Real.log δ : ℂ) + φ * I)))
    (B := fun φ : ℝ => ((Real.log δ : ℂ) + φ * I) + log (2 + cexp ((Real.log δ : ℂ) + φ * I)))
    (((by fun_prop : Continuous fun φ : ℝ =>
      cexp (I * z * (1 + cexp ((Real.log δ : ℂ) + φ * I)))).continuousOn.mul
      (continuousOn_const.mul hL).cexp).mul
      (by fun_prop : Continuous fun φ : ℝ => I * cexp ((Real.log δ : ℂ) + φ * I)).continuousOn) hL
  convert h using 2 with ν
  exact intervalIntegral.integral_congr fun φ _ => loopG_eq_exp ν z (hre φ)

theorem differentiable_loopRays {z : ℂ} (hz : 0 < z.re) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    Differentiable ℂ fun ν => ∫ s in Ioi δ, poissonC ν z (1 + s * I) := by
  rw [← differentiableOn_univ]
  refine differentiableOn_param_integral (F := fun ν (s : ℝ) => poissonC ν z (1 + s * I))
    measurableSet_Ioi isOpen_univ
    (fun ν => (measurable_poissonC_right ν z).aestronglyMeasurable) (fun s hs => ?_) fun ν₀ _ => ?_
  · have hs0 : (0 : ℝ) < s := hδ.trans hs
    have h1 : (1 : ℂ) - (1 + s * I) ≠ 0 := by
      rw [show (1 : ℂ) - (1 + s * I) = -(s * I) by ring]
      exact neg_ne_zero.2 (mul_ne_zero (ofReal_ne_zero.2 hs0.ne') I_ne_zero)
    have h2 : (1 : ℂ) + (1 + s * I) ≠ 0 := fun h => by
      have := congrArg Complex.re h; norm_num at this
    unfold poissonC
    exact (((differentiable_id.sub_const _).const_cpow (Or.inl h1)).mul
      ((differentiable_id.sub_const _).const_cpow (Or.inl h2))).mul_const _
  · refine ⟨1, one_pos, _, ((integrableOn_rpow_one_add_exp (p := 0)
      (M := 2 * (|ν₀.re - 1 / 2| + 1)) (by norm_num) (by positivity) hz).mono_set
      (Ioi_subset_Ioi hδ.le)).const_mul _, fun ν hν s hs =>
        norm_poissonC_right_le hδ hδ1 hs (M := |ν₀.re - 1 / 2| + 1) (N := |ν₀.im| + 1) ?_ ?_⟩
    · have h1 := (abs_re_le_norm _).trans hν
      rw [sub_re] at h1
      have h2 := abs_add_le (ν₀.re - 1 / 2) (ν.re - ν₀.re)
      rw [show ν₀.re - 1 / 2 + (ν.re - ν₀.re) = ν.re - 1 / 2 by ring] at h2
      linarith
    · have h1 := (abs_im_le_norm _).trans hν
      rw [sub_im] at h1
      have h2 := abs_add_le ν₀.im (ν.im - ν₀.im)
      rw [add_sub_cancel] at h2
      linarith

theorem differentiable_hankelLoop21 {z : ℂ} (hz : 0 < z.re) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    Differentiable ℂ fun ν => hankelLoop21 ν z δ := by
  have e : (fun ν => hankelLoop21 ν z δ) = fun ν =>
      (∫ φ in (-(3 * π / 2))..(π / 2), loopG ν z (Real.log δ + φ * I)) +
        2 * Complex.cos (ν * π) * ∫ s in Ioi δ, poissonC ν z (1 + s * I) :=
    funext fun ν => hankelLoop21_eq ν z hδ
  rw [e]
  exact (differentiable_loopCircle z hδ hδ1).add
    ((by fun_prop : Differentiable ℂ fun ν : ℂ => 2 * Complex.cos (ν * π)).mul
      (differentiable_loopRays hz hδ hδ1))

/-! ### 10.9.21 -/

/-- **DLMF 10.9.21**, first formula: for `ν ≠ ½, 3/2, …`, `|ph z| < ½π`,
`H^{(1)}_ν(z) = Γ(½−ν)(½z)^ν/(π^{3/2}i) ∫_{1+i∞}^{(1+)} e^{izt}(t² − 1)^{ν−½} dt` (the loop is the keyhole
`hankelLoop21` of any radius `δ ∈ (0, 1)`). -/
theorem dlmf_10_9_21_H1 {ν : ℂ} (hν : ∀ n : ℕ, ν ≠ n + 1 / 2) {z : ℂ} (hz : 0 < z.re) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    hankelH1 ν z = Gamma (1 / 2 - ν) * (1 / 2 * z) ^ ν / (((π * √π : ℝ) : ℂ) * I) *
      hankelLoop21 ν z δ := by
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; exact lt_irrefl _ hz
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hz2 : 1 / 2 * z ≠ 0 := half_mul_ne_zero hz0
  set F : ℂ → ℂ := fun μ => ((π * √π : ℝ) : ℂ) * I * (Gamma (1 / 2 - μ))⁻¹ * hankelH1 μ z -
    (1 / 2 * z) ^ μ * hankelLoop21 μ z δ
  have hF : Differentiable ℂ F := by
    have hG : Differentiable ℂ fun μ : ℂ => (Gamma (1 / 2 - μ))⁻¹ := by
      intro μ
      have := (Complex.differentiable_one_div_Gamma (1 / 2 - μ)).comp μ
        ((differentiableAt_const (1 / 2 : ℂ)).sub differentiableAt_id)
      exact this
    exact ((differentiable_const _).mul hG |>.mul (dlmf_10_2_5_entire_nu hz0)).sub
      ((differentiable_id.const_cpow (Or.inl hz2)).mul (differentiable_hankelLoop21 hz hδ hδ1))
  have hF0 : ∀ μ : ℂ, -1 / 2 < μ.re → F μ = 0 := by
    intro μ hμ
    simp only [F]
    rw [hankelLoop21_of_re hμ hz hδ hδ1, hankelH1_eq_poissonC hμ hz]
    have hr := pi_mul_inv_Gamma_half μ
    have hsq : ((π * √π : ℝ) : ℂ) = π * ((√π : ℝ) : ℂ) := by push_cast; ring
    rw [hsq, ← hr]
    generalize ∫ s in Ioi (0 : ℝ), poissonC μ z (1 + s * I) = P
    generalize Gamma (μ + 1 / 2) = G₁
    generalize Gamma (1 / 2 - μ) = G₂
    generalize (1 / 2 * z) ^ μ = q
    have h1 : π * ((√π : ℝ) : ℂ) * I * G₂⁻¹ * (-2 * I * q / (((√π : ℝ) : ℂ) * G₁) * P) =
        -(I ^ 2) * (q * (2 * (π * G₂⁻¹ * G₁⁻¹) * P)) := by
      rw [div_eq_mul_inv, mul_inv]; field_simp
    rw [h1, I_sq]; ring
  have hFz : F = 0 := by
    have := (hF.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ (1 : ℂ)) (by
        filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
          (show (-1 / 2 : ℝ) < (1 : ℂ).re by norm_num)] with μ hμ
        exact hF0 μ hμ)
    funext μ; exact this (mem_univ μ)
  have hFν := congrFun hFz ν
  simp only [F, Pi.zero_apply] at hFν
  have hG0 : Gamma (1 / 2 - ν) ≠ 0 := Complex.Gamma_ne_zero fun m h => hν m (by linear_combination -h)
  have hpos : ((π * √π : ℝ) : ℂ) * I ≠ 0 :=
    mul_ne_zero (by push_cast; exact mul_ne_zero hπ hsπ) I_ne_zero
  rw [sub_eq_zero] at hFν
  have hGG : Gamma (1 / 2 - ν) * (Gamma (1 / 2 - ν))⁻¹ = 1 := mul_inv_cancel₀ hG0
  rw [div_mul_eq_mul_div, eq_div_iff hpos]
  linear_combination Gamma (1 / 2 - ν) * hFν - (((π * √π : ℝ) : ℂ) * I * hankelH1 ν z) * hGG

/-- `e^{−izt}(t² − 1)^{ν−½} dt/dφ` at `t = 1 + e^w`. -/
noncomputable def loopG' (ν z w : ℂ) : ℂ :=
  cexp (-(I * z * (1 + cexp w))) * cexp ((ν - 1 / 2) * w) * (2 + cexp w) ^ (ν - 1 / 2) * (I * cexp w)

/-- The vertical sides at `t = 1 − is`: outgoing (`arg(t − 1) = 3π/2`) minus incoming (`−½π`),
`dt = −i ds`. -/
noncomputable def loopRay' (ν z : ℂ) (s : ℝ) : ℂ :=
  cexp (-(I * z * (1 - s * I))) * (cexp ((ν - 1 / 2) * (Real.log s + 3 * π / 2 * I)) -
    cexp ((ν - 1 / 2) * (Real.log s - π / 2 * I))) * (2 - s * I) ^ (ν - 1 / 2) * (-I)

/-- **Hankel's loop** `∫_{1−i∞}^{(1+)} e^{−izt}(t² − 1)^{ν−½} dt`, as a keyhole of radius `δ` around `t = 1`;
`(t² − 1)^{ν−½}` is principal where the loop crosses `(1, ∞)`. -/
noncomputable def hankelLoop21' (ν z : ℂ) (δ : ℝ) : ℂ :=
  (∫ φ in (-(π / 2))..(3 * π / 2), loopG' ν z (Real.log δ + φ * I)) + ∫ s in Ioi δ, loopRay' ν z s

theorem conj_cpow_slit {w : ℂ} (hw : w ∈ slitPlane) (s : ℂ) : conj (w ^ s) = conj w ^ conj s :=
  by rw [← conj_conj (conj w ^ conj s), ← cpow_conj _ _ (mem_slitPlane_iff_arg.1 hw).1, conj_conj]

theorem conj_half : conj (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]

theorem hankelLoop21_conj (ν z : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    conj (hankelLoop21 (conj ν) (conj z) δ) = -hankelLoop21' ν z δ := by
  have hlog : Real.log δ < 0 := Real.log_neg hδ hδ1
  have hG : ∀ φ : ℝ, conj (loopG (conj ν) (conj z) (Real.log δ + φ * I)) =
      -loopG' ν z (Real.log δ + ((-φ : ℝ) : ℂ) * I) := fun φ => by
    have hs := two_add_cexp_mem_slitPlane (w := (Real.log δ : ℂ) + φ * I) (by simpa using hlog)
    have e : conj ((Real.log δ : ℂ) + φ * I) = Real.log δ + ((-φ : ℝ) : ℂ) * I := by
      simp only [map_add, map_mul, conj_ofReal, conj_I]; push_cast; ring
    simp only [loopG, loopG', map_mul, ← Complex.exp_conj, conj_cpow_slit hs, map_add, map_sub, map_one,
      map_ofNat, conj_conj, conj_I, conj_half]
    simp only [← map_add, ← e]
    simp only [map_add, map_mul, conj_ofReal, conj_I, neg_mul, mul_neg]
  have hR : ∀ s ∈ Ioi δ, conj (loopRay (conj ν) (conj z) s) = -loopRay' ν z s := fun s hs => by
    have hsl : (2 + s * I : ℂ) ∈ slitPlane := by rw [mem_slitPlane_iff]; left; simp
    simp only [loopRay, loopRay', map_mul, ← Complex.exp_conj, conj_cpow_slit hsl, map_add, map_sub,
      map_one, map_ofNat, conj_conj, conj_I, conj_half, conj_ofReal, map_div₀]
    ring_nf
  rw [hankelLoop21, hankelLoop21', map_add, ← intervalIntegral_conj, ← integral_conj,
    setIntegral_congr_fun measurableSet_Ioi hR, integral_neg]
  simp only [hG]
  have h := intervalIntegral.integral_comp_neg (a := -(3 * π / 2)) (b := π / 2)
    (fun φ : ℝ => -loopG' ν z (Real.log δ + φ * I))
  rw [neg_neg] at h
  rw [h, intervalIntegral.integral_neg]; ring

/-- **DLMF 10.9.21**, second formula: for `ν ≠ ½, 3/2, …`, `|ph z| < ½π`,
`H^{(2)}_ν(z) = Γ(½−ν)(½z)^ν/(π^{3/2}i) ∫_{1−i∞}^{(1+)} e^{−izt}(t² − 1)^{ν−½} dt`. -/
theorem dlmf_10_9_21_H2 {ν : ℂ} (hν : ∀ n : ℕ, ν ≠ n + 1 / 2) {z : ℂ} (hz : 0 < z.re) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    hankelH2 ν z = Gamma (1 / 2 - ν) * (1 / 2 * z) ^ ν / (((π * √π : ℝ) : ℂ) * I) *
      hankelLoop21' ν z δ := by
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; exact lt_irrefl _ hz
  have hsl : z ∈ slitPlane := by rw [mem_slitPlane_iff]; left; exact hz
  have hsl2 : 1 / 2 * z ∈ slitPlane := by
    rw [mem_slitPlane_iff]; left
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]; positivity
  have h := dlmf_10_9_21_H1 (ν := conj ν) (fun n h => hν n (by
    have := congrArg conj h
    rwa [conj_conj, map_add, conj_half, map_natCast] at this)) (z := conj z) (by simpa using hz) hδ hδ1
  rw [hankelH1_conj_general ν (mem_slitPlane_iff_arg.1 hsl).1 hz0] at h
  have h2 := congrArg conj h
  rw [conj_conj, map_mul, hankelLoop21_conj ν z hδ hδ1, map_div₀, map_mul, map_mul, conj_I, conj_ofReal,
    ← Gamma_conj, map_sub, conj_conj, conj_half, show (1 / 2 : ℂ) * conj z = conj (1 / 2 * z) by
      rw [map_mul, conj_half], ← conj_cpow_slit hsl2, conj_conj] at h2
  rw [h2, mul_neg, mul_neg, div_neg]; ring

end Azurite.DLMF
