/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section17

@[expose] public section

/-!
# DLMF §10.17: the Laplace representation of the Hankel functions

Poisson's integral 10.9.4 written as `∫_{−1}^{1} (1 − t)^{ν−½}(1 + t)^{ν−½} e^{izt} dt` is moved by
Cauchy's theorem onto the vertical half-lines `ℜt = ±1` (`ℜν > ½`, `ℜz > 0`), which gives
`2J_ν = c₊ z^ν e^{iz} 𝓛₊ + c₋ z^ν e^{−iz} 𝓛₋` (`two_besselJ_eq_lap`).
-/

open Complex Filter Topology Set MeasureTheory Metric
open scoped Real Nat Interval

namespace Azurite.DLMF

/-- `(1 − t)^{ν−½} (1 + t)^{ν−½} e^{izt}`. -/
noncomputable def poissonC (ν z t : ℂ) : ℂ :=
  (1 - t) ^ (ν - 1 / 2) * (1 + t) ^ (ν - 1 / 2) * cexp (I * z * t)

theorem continuousAt_poissonC {ν : ℂ} (hν : 1 / 2 < ν.re) (z : ℂ) {t : ℂ} (h1 : t.re ≤ 1)
    (h2 : -1 ≤ t.re) : ContinuousAt (poissonC ν z) t := by
  have ha : 0 < (ν - 1 / 2).re := by
    simp only [sub_re, one_div, inv_re, re_ofNat, normSq_ofNat]; norm_num; linarith
  unfold poissonC
  refine ContinuousAt.mul (ContinuousAt.mul ?_ ?_) (by fun_prop)
  · exact (continuousAt_cpow_const_of_re_pos (Or.inl (by simp; linarith)) ha).comp
      (continuousAt_const.sub continuousAt_id)
  · exact (continuousAt_cpow_const_of_re_pos (Or.inl (by simp; linarith)) ha).comp
      (continuousAt_const.add continuousAt_id)

theorem differentiableAt_poissonC (ν z : ℂ) {t : ℂ} (ht : t.im ≠ 0) :
    DifferentiableAt ℂ (poissonC ν z) t := by
  unfold poissonC
  have h1 : (1 - t) ∈ slitPlane := by rw [mem_slitPlane_iff]; right; simpa using ht
  have h2 : (1 + t) ∈ slitPlane := by rw [mem_slitPlane_iff]; right; simpa using ht
  exact (((differentiableAt_const _).sub differentiableAt_id).cpow_const h1).mul
    (((differentiableAt_const _).add differentiableAt_id).cpow_const h2) |>.mul (by fun_prop)

/-- On `[−1, 1]` the integral is twice Poisson's cosine integral. -/
theorem integral_poissonC_eq {ν : ℂ} (hν : 1 / 2 < ν.re) (z : ℂ) :
    ∫ t in (-1 : ℝ)..1, poissonC ν z t =
      2 * ∫ t in (0 : ℝ)..1, ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * Complex.cos (z * t) := by
  have hc : ContinuousOn (fun t : ℝ => poissonC ν z t) (Icc (-1) 1) := fun t ht =>
    ((continuousAt_poissonC hν z (by simpa using ht.2) (by simpa using ht.1)).comp
      continuous_ofReal.continuousAt).continuousWithinAt
  have hi : ∀ a b : ℝ, -1 ≤ a → b ≤ 1 → a ≤ b →
      IntervalIntegrable (fun t : ℝ => poissonC ν z t) volume a b := fun a b ha hb hab =>
    (hc.mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1) 0 le_rfl (by norm_num) (by norm_num))
    (hi 0 1 (by norm_num) le_rfl (by norm_num))]
  rw [show ∫ t in (-1 : ℝ)..0, poissonC ν z t = ∫ t in (0 : ℝ)..1, poissonC ν z (-t) by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := 1) (fun t : ℝ => poissonC ν z t)
    simp only [ofReal_neg, neg_zero] at this
    exact this.symm]
  have hneg : IntervalIntegrable (fun t : ℝ => poissonC ν z (-t)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable (fun t ht => ?_)
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    exact ((continuousAt_poissonC hν z (by simp; linarith [ht.1]) (by simp; linarith [ht.2])).comp
      (continuous_ofReal.neg.continuousAt)).continuousWithinAt
  rw [← intervalIntegral.integral_add hneg (hi 0 1 (by norm_num) le_rfl (by norm_num)),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  have h1 : (0 : ℝ) ≤ 1 - t := by linarith [ht.2]
  have h2 : (0 : ℝ) ≤ 1 + t := by linarith [ht.1]
  simp only [poissonC, sub_neg_eq_add]
  have e1 : ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) =
      ((1 - t : ℝ) : ℂ) ^ (ν - 1 / 2) * ((1 + t : ℝ) : ℂ) ^ (ν - 1 / 2) := by
    rw [← mul_cpow_ofReal_nonneg h1 h2]; congr 2; push_cast; ring
  rw [e1, Complex.cos]
  push_cast
  ring_nf


theorem arg_ofReal_pos {y : ℝ} (hy : 0 < y) : arg (y : ℂ) = 0 := arg_ofReal_of_nonneg hy.le

theorem one_add_mul_I_cpow_split (ν : ℂ) (σ : ℝ) (y : ℝ) :
    (2 * (1 + σ * I * y / 2 : ℂ)) ^ (ν - 1 / 2) = 2 ^ (ν - 1 / 2) * (1 + σ * I * y / 2) ^ (ν - 1 / 2) :=
  mul_cpow (by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, arg_ofReal_of_nonneg (by norm_num), zero_add]
    exact ⟨neg_pi_lt_arg _, arg_le_pi _⟩) _

/-- On `ℜt = 1`: `poissonC(1 + iy) = e^{−πi(ν−½)/2} 2^{ν−½} e^{iz} · s^{ν−½}(1 + is/2)^{ν−½}e^{−zy}`. -/
theorem poissonC_right (ν z : ℂ) {y : ℝ} (hy : 0 < y) :
    poissonC ν z (1 + y * I) = cexp (-(π / 2) * I * (ν - 1 / 2)) * 2 ^ (ν - 1 / 2) * cexp (I * z) *
      ((y : ℂ) ^ 0 * hankF 1 ν y * cexp (-z * y)) := by
  unfold poissonC hankF
  rw [show (1 : ℂ) - (1 + y * I) = (y : ℂ) * (-I) by ring,
    show (1 : ℂ) + (1 + y * I) = 2 * (1 + ((1 : ℝ) : ℂ) * I * y / 2) by push_cast; ring,
    mul_cpow (by rw [arg_ofReal_pos hy, arg_neg_I]; constructor <;> linarith [Real.pi_pos]),
    one_add_mul_I_cpow_split, cpow_def_of_ne_zero (neg_ne_zero.2 I_ne_zero), log_neg_I,
    show I * z * (1 + y * I) = I * z + -z * y by linear_combination (z * y) * I_sq,
    Complex.exp_add]
  ring

/-- On `ℜt = −1`. -/
theorem poissonC_left (ν z : ℂ) {y : ℝ} (hy : 0 < y) :
    poissonC ν z (-1 + y * I) = cexp ((π / 2) * I * (ν - 1 / 2)) * 2 ^ (ν - 1 / 2) * cexp (-I * z) *
      ((y : ℂ) ^ 0 * hankF (-1) ν y * cexp (-z * y)) := by
  unfold poissonC hankF
  rw [show (1 : ℂ) - (-1 + y * I) = 2 * (1 + ((-1 : ℝ) : ℂ) * I * y / 2) by push_cast; ring,
    show (1 : ℂ) + (-1 + y * I) = (y : ℂ) * I by ring, one_add_mul_I_cpow_split,
    mul_cpow (by rw [arg_ofReal_pos hy, arg_I]; constructor <;> linarith [Real.pi_pos]),
    cpow_def_of_ne_zero I_ne_zero, log_I,
    show I * z * (-1 + y * I) = -I * z + -z * y by linear_combination (z * y) * I_sq,
    Complex.exp_add]
  ring


theorem integrableOn_poissonC_right {ν : ℂ} (hν : -1 / 2 < ν.re) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun y : ℝ => poissonC ν z (1 + y * I)) (Ioi 0) :=
  IntegrableOn.congr_fun ((integrableOn_hankLapK (σ := 1) (by norm_num) hν 0 hz).const_mul
    (cexp (-(π / 2) * I * (ν - 1 / 2)) * 2 ^ (ν - 1 / 2) * cexp (I * z)))
    (fun _ hy => (poissonC_right ν z hy).symm) measurableSet_Ioi

theorem integrableOn_poissonC_left {ν : ℂ} (hν : -1 / 2 < ν.re) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun y : ℝ => poissonC ν z (-1 + y * I)) (Ioi 0) :=
  IntegrableOn.congr_fun ((integrableOn_hankLapK (σ := -1) (by norm_num) hν 0 hz).const_mul
    (cexp ((π / 2) * I * (ν - 1 / 2)) * 2 ^ (ν - 1 / 2) * cexp (-I * z)))
    (fun _ hy => (poissonC_left ν z hy).symm) measurableSet_Ioi

/-- The top side of the rectangle tends to `0`. -/
theorem tendsto_poissonC_top {ν : ℂ} (hν : 1 / 2 < ν.re) {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun T : ℝ => ∫ x in (-1 : ℝ)..1, poissonC ν z (x + T * I)) atTop (𝓝 0) := by
  set a := ν - 1 / 2
  have ha : 0 < a.re := by
    simp only [a, sub_re, one_div, inv_re, re_ofNat, normSq_ofNat]; norm_num; linarith
  set E := Real.exp (π * |a.im|)
  set K := 2 * (E * E * 2 ^ (2 * a.re) * Real.exp |z.im|)
  have ht := (tendsto_rpow_one_add_exp 0 (by positivity : (0 : ℝ) ≤ 2 * a.re) hz).const_mul K
  rw [mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hb : ∀ x ∈ Ι (-1 : ℝ) 1, ‖poissonC ν z (x + T * I)‖ ≤
      E * E * 2 ^ (2 * a.re) * Real.exp |z.im| * ((1 + T) ^ (2 * a.re) * Real.exp (-(z.re * T))) := by
    intro x hx
    rw [uIoc_of_le (by norm_num)] at hx
    have hx1 : |x| ≤ 1 := abs_le.2 ⟨hx.1.le, hx.2⟩
    have hn : ∀ w : ℂ, ‖w‖ ≤ 2 * (1 + T) → ‖w ^ a‖ ≤ 2 ^ a.re * (1 + T) ^ a.re * E := by
      intro w hw
      refine (norm_cpow_le_exp w a).trans ?_
      gcongr
      calc ‖w‖ ^ a.re ≤ (2 * (1 + T)) ^ a.re := Real.rpow_le_rpow (norm_nonneg _) hw ha.le
        _ = 2 ^ a.re * (1 + T) ^ a.re := Real.mul_rpow (by norm_num) (by linarith)
    have h1 : ‖(1 : ℂ) - (x + T * I)‖ ≤ 2 * (1 + T) := by
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      simp only [sub_re, one_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero, sub_im, one_im, add_im, zero_add, zero_sub, abs_neg, mul_im]
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ T)]
      have : |1 - x| ≤ 2 := abs_le.2 ⟨by linarith [abs_le.1 hx1], by linarith [abs_le.1 hx1]⟩
      linarith
    have h2 : ‖(1 : ℂ) + (x + T * I)‖ ≤ 2 * (1 + T) := by
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      simp only [add_re, one_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero, add_im, one_im, zero_add, mul_im]
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ T)]
      have : |1 + x| ≤ 2 := abs_le.2 ⟨by linarith [abs_le.1 hx1], by linarith [abs_le.1 hx1]⟩
      linarith
    have h3 : ‖cexp (I * z * (x + T * I))‖ ≤ Real.exp |z.im| * Real.exp (-(z.re * T)) := by
      rw [Complex.norm_exp, ← Real.exp_add]
      apply Real.exp_le_exp.2
      simp only [mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, mul_im, add_re, ofReal_re,
        ofReal_im, mul_zero, sub_zero, add_im, zero_add]
      have : -(z.im * x) ≤ |z.im| := by
        have := abs_mul z.im x
        have h4 : |z.im * x| ≤ |z.im| := by
          rw [this]; exact mul_le_of_le_one_right (abs_nonneg _) hx1
        linarith [neg_abs_le (z.im * x)]
      nlinarith
    unfold poissonC
    rw [norm_mul, norm_mul]
    have e1 := hn _ h1
    have e2 := hn _ h2
    have hT1 : (0 : ℝ) < 1 + T := by linarith
    have hpow : (1 + T) ^ a.re * (1 + T) ^ a.re = (1 + T) ^ (2 * a.re) := by
      rw [← Real.rpow_add hT1]; ring_nf
    have h2p : (2 : ℝ) ^ a.re * 2 ^ a.re = 2 ^ (2 * a.re) := by
      rw [← Real.rpow_add (by norm_num)]; ring_nf
    calc ‖(1 - (x + T * I)) ^ a‖ * ‖(1 + (x + T * I)) ^ a‖ * ‖cexp (I * z * (x + T * I))‖
        ≤ (2 ^ a.re * (1 + T) ^ a.re * E) * (2 ^ a.re * (1 + T) ^ a.re * E) *
          (Real.exp |z.im| * Real.exp (-(z.re * T))) := by gcongr
      _ = E * E * (2 ^ a.re * 2 ^ a.re) * Real.exp |z.im| *
          (((1 + T) ^ a.re * (1 + T) ^ a.re) * Real.exp (-(z.re * T))) := by ring
      _ = _ := by rw [hpow, h2p]
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.rpow_zero, one_mul]
  calc _ ≤ _ := this
    _ = K * ((1 + T) ^ (2 * a.re) * Real.exp (-(z.re * T))) := by
      norm_num [K]; ring

/-- **The contour shift**: for `ℜν > ½`, `ℜz > 0`,
`∫_{−1}^{1} = i∫₀^∞ poissonC(−1 + iy) dy − i∫₀^∞ poissonC(1 + iy) dy`. -/
theorem integral_poissonC_contour {ν : ℂ} (hν : 1 / 2 < ν.re) {z : ℂ} (hz : 0 < z.re) :
    ∫ t in (-1 : ℝ)..1, poissonC ν z t =
      I * (∫ y in Ioi (0 : ℝ), poissonC ν z (-1 + y * I)) -
        I * ∫ y in Ioi (0 : ℝ), poissonC ν z (1 + y * I) := by
  have hν' : -1 / 2 < ν.re := by linarith
  have hrect : ∀ T : ℝ, 0 < T → (∫ x in (-1 : ℝ)..1, poissonC ν z x) -
      (∫ x in (-1 : ℝ)..1, poissonC ν z (x + T * I)) +
      I * (∫ y in (0 : ℝ)..T, poissonC ν z (1 + y * I)) -
      I * (∫ y in (0 : ℝ)..T, poissonC ν z (-1 + y * I)) = 0 := by
    intro T hT
    have h := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      (poissonC ν z) (-1 : ℂ) (1 + T * I) (fun t ht => by
        rw [mem_reProdIm] at ht
        simp only [neg_re, one_re, add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
          mul_one, sub_self, add_zero] at ht
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
        exact (continuousAt_poissonC hν z ht.1.2 ht.1.1).continuousWithinAt)
      (fun t ht => by
        rw [mem_reProdIm] at ht
        simp only [neg_im, one_im, neg_zero, add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im,
          I_re, mul_zero, add_zero, zero_add] at ht
        rw [min_eq_left hT.le, max_eq_right hT.le] at ht
        exact (differentiableAt_poissonC ν z ht.2.1.ne').differentiableWithinAt)
    simp only [neg_re, one_re, add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, neg_im, one_im, neg_zero, add_im, zero_add, ofReal_zero, zero_mul,
      smul_eq_mul, ofReal_neg, ofReal_one, mul_im] at h
    exact h
  have hR : Tendsto (fun T : ℝ => ∫ y in (0 : ℝ)..T, poissonC ν z (1 + y * I)) atTop
      (𝓝 (∫ y in Ioi (0 : ℝ), poissonC ν z (1 + y * I))) :=
    intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_poissonC_right hν' hz) tendsto_id
  have hL : Tendsto (fun T : ℝ => ∫ y in (0 : ℝ)..T, poissonC ν z (-1 + y * I)) atTop
      (𝓝 (∫ y in Ioi (0 : ℝ), poissonC ν z (-1 + y * I))) :=
    intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_poissonC_left hν' hz) tendsto_id
  have hlim := ((((tendsto_const_nhds (x := ∫ x in (-1 : ℝ)..1, poissonC ν z x)).sub
    (tendsto_poissonC_top hν hz)).add (hR.const_mul I)).sub (hL.const_mul I))
  have h0 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr'
    ((eventually_gt_atTop 0).mono fun T hT => (hrect T hT).symm))
  have e : ∀ A B C : ℂ, A - 0 + I * B - I * C = 0 → A = I * C - I * B := fun A B C h => by
    linear_combination h
  exact e _ _ _ h0


/-- `c₊(ν) = √(2/π) e^{−i(νπ/2 + π/4)}/Γ(ν + ½)`. -/
noncomputable def hankCp (ν : ℂ) : ℂ :=
  ((√(2 / π) : ℝ) : ℂ) * cexp (-(I * (ν * π / 2 + π / 4))) / Gamma (ν + 1 / 2)

/-- `c₋(ν) = √(2/π) e^{i(νπ/2 + π/4)}/Γ(ν + ½)`. -/
noncomputable def hankCm (ν : ℂ) : ℂ :=
  ((√(2 / π) : ℝ) : ℂ) * cexp (I * (ν * π / 2 + π / 4)) / Gamma (ν + 1 / 2)

theorem integral_poissonC_right_eq (ν z : ℂ) :
    ∫ y in Ioi (0 : ℝ), poissonC ν z (1 + y * I) =
      cexp (-(π / 2) * I * (ν - 1 / 2)) * 2 ^ (ν - 1 / 2) * cexp (I * z) * hankLapK 1 ν 0 z := by
  rw [hankLapK, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun y hy => poissonC_right ν z hy

theorem integral_poissonC_left_eq (ν z : ℂ) :
    ∫ y in Ioi (0 : ℝ), poissonC ν z (-1 + y * I) =
      cexp ((π / 2) * I * (ν - 1 / 2)) * 2 ^ (ν - 1 / 2) * cexp (-I * z) * hankLapK (-1) ν 0 z := by
  rw [hankLapK, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun y hy => poissonC_left ν z hy

theorem cexp_pi_div_two_mul_I : cexp (π / 2 * I) = I := by
  rw [Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]; ring

theorem two_cpow_sub_half (ν : ℂ) : (2 : ℂ) ^ (ν - 1 / 2) = 2 ^ ν * (((√2 : ℝ) : ℂ))⁻¹ := by
  have h : (2 : ℂ) ^ (1 / 2 : ℂ) = ((√2 : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow (by norm_num)]; norm_num
  rw [cpow_sub _ _ two_ne_zero, div_eq_mul_inv, h]

/-- **`2J_ν = c₊ z^ν e^{iz}𝓛₊ + c₋ z^ν e^{−iz}𝓛₋`** for `ℜν > ½`, `ℜz > 0`. -/
theorem two_besselJ_eq_lap {ν : ℂ} (hν : 1 / 2 < ν.re) {z : ℂ} (hz : 0 < z.re) :
    2 * besselJ ν z = hankCp ν * hankW 1 ν z + hankCm ν * hankW (-1) ν z := by
  have hν' : -1 / 2 < ν.re := by linarith
  have hJ : besselJ ν z = (1 / 2 * z) ^ ν / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) *
      ∫ t in (-1 : ℝ)..1, poissonC ν z t := by
    rw [dlmf_10_9_4_t hν', integral_poissonC_eq hν]; ring
  rw [hJ, integral_poissonC_contour hν hz,
    integral_poissonC_right_eq, integral_poissonC_left_eq, half_mul_cpow, two_cpow_sub_half]
  unfold hankCp hankCm hankW
  have hπ := Real.pi_pos
  have hG : Gamma (ν + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    simp only [add_re, one_div, inv_re, re_ofNat, normSq_ofNat]; norm_num; linarith)
  have hX : (2 : ℂ) ^ ν ≠ 0 := by
    rw [cpow_def_of_ne_zero two_ne_zero]; exact Complex.exp_ne_zero _
  have hs2 : (((√2 : ℝ) : ℂ)) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
  have hs2' : ((√2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hπ).ne'
  have hsq : ((√(2 / π) : ℝ) : ℂ) = ((√2 : ℝ) : ℂ) / ((√π : ℝ) : ℂ) := by
    rw [Real.sqrt_div' _ hπ.le]; push_cast; ring
  have eR : cexp (-(π / 2) * I * (ν - 1 / 2)) * (-I) = cexp (-(I * (ν * π / 2 + π / 4))) := by
    rw [show -I = cexp (-(π / 2 * I)) by rw [Complex.exp_neg, cexp_pi_div_two_mul_I, inv_I],
      ← Complex.exp_add]; ring_nf
  have eL : cexp ((π / 2) * I * (ν - 1 / 2)) * I = cexp (I * (ν * π / 2 + π / 4)) := by
    rw [show I * (ν * π / 2 + π / 4) = (π / 2) * I * (ν - 1 / 2) + π / 2 * I by ring,
      Complex.exp_add, cexp_pi_div_two_mul_I]
  push_cast
  rw [hsq, ← eR, ← eL]
  set A := cexp (-(π / 2) * I * (ν - 1 / 2))
  set B := cexp ((π / 2) * I * (ν - 1 / 2))
  set G := Gamma (ν + 1 / 2)
  field_simp
  linear_combination (z ^ ν * A * cexp (I * z) * hankLapK 1 ν 0 z -
    z ^ ν * B * cexp (-(I * z)) * hankLapK (-1) ν 0 z) * hs2


/-! ### Bounds for the Laplace integrals -/

/-- `|𝓛_σ(z)| ≤ M` on `ℜz ≥ 1`. -/
theorem exists_norm_hankLap_le {σ : ℝ} (hσ : |σ| ≤ 1) {ν : ℂ} (hν : -1 / 2 < ν.re) :
    ∃ M, ∀ z : ℂ, 1 ≤ z.re → ‖hankLapK σ ν 0 z‖ ≤ M := by
  have hp : -1 < (ν - 1 / 2).re + (0 : ℕ) := by
    simp only [sub_re, one_div, inv_re, re_ofNat, normSq_ofNat, CharP.cast_eq_zero, add_zero]
    norm_num; linarith
  set K := Real.exp (π / 2 * |(ν - 1 / 2).im|)
  set g := fun s : ℝ => K * (s ^ ((ν - 1 / 2).re + (0 : ℕ)) * (1 + s) ^ |(ν - 1 / 2).re| *
    Real.exp (-(1 * s)))
  refine ⟨∫ s in Ioi (0 : ℝ), g s, fun z hz => ?_⟩
  refine norm_integral_le_of_norm_le
    ((integrableOn_rpow_one_add_exp hp (abs_nonneg _) one_pos).const_mul K)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_)
  have hs' : 0 < s := hs
  refine (norm_hankLap_integrand_le hσ ν 0 z hs').trans ?_
  simp only [g]
  gcongr

/-- `|(1 + σis/2)^a − 1| ≤ (|a|/2) e^{π|ℑ(a−1)|/2} s (1 + s)^{|ℜ(a−1)|}`. -/
theorem norm_one_add_sigma_cpow_sub_one_le {σ : ℝ} (hσ : |σ| ≤ 1) (a : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    ‖(1 + σ * I * s / 2 : ℂ) ^ a - 1‖ ≤
      ‖a‖ / 2 * Real.exp (π / 2 * |(a - 1).im|) * (1 + s) ^ |(a - 1).re| * s := by
  set C := ‖a‖ / 2 * Real.exp (π / 2 * |(a - 1).im|) * (1 + s) ^ |(a - 1).re|
  have hd : ∀ x ∈ Icc (0 : ℝ) s, HasDerivWithinAt (fun x : ℝ => (1 + σ * I * x / 2 : ℂ) ^ a)
      (a * (1 + σ * I * x / 2 : ℂ) ^ (a - 1) * (σ * I / 2)) (Icc 0 s) x := fun x _ => by
    have dh : HasDerivAt (fun s : ℝ => (1 + σ * I * s / 2 : ℂ)) (σ * I / 2) x := by
      have := ((hasDerivAt_id (x : ℂ)).const_mul (σ * I / 2 : ℂ)).const_add 1 |>.comp_ofReal
      refine this.congr_deriv (by simp) |>.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      simp; ring
    have := (hasDerivAt_id (1 + σ * I * x / 2 : ℂ)).cpow_const (c := a)
      (one_add_sigma_mem_slitPlane σ x)
    have h2 := this.comp x dh
    simp only [id, mul_one] at h2
    exact h2.hasDerivWithinAt
  have hb : ∀ x ∈ Ico (0 : ℝ) s, ‖a * (1 + σ * I * x / 2 : ℂ) ^ (a - 1) * (σ * I / 2)‖ ≤ C := by
    intro x hx
    have h1 := norm_one_add_sigma_cpow_le hσ (a - 1) hx.1
    rw [norm_mul, norm_mul]
    have h2 : ‖(σ * I / 2 : ℂ)‖ ≤ 1 / 2 := by
      simp; linarith
    have h3 : (1 + x) ^ |(a - 1).re| ≤ (1 + s) ^ |(a - 1).re| :=
      Real.rpow_le_rpow (by linarith [hx.1]) (by linarith [hx.2]) (abs_nonneg _)
    calc ‖a‖ * ‖(1 + σ * I * x / 2 : ℂ) ^ (a - 1)‖ * ‖(σ * I / 2 : ℂ)‖
        ≤ ‖a‖ * (Real.exp (π / 2 * |(a - 1).im|) * (1 + s) ^ |(a - 1).re|) * (1 / 2) := by
          gcongr; exact h1.trans (by gcongr)
      _ = C := by simp only [C]; ring
  have := norm_image_sub_le_of_norm_deriv_le_segment' hd hb s ⟨hs, le_rfl⟩
  simpa using this


/-- `∫₀^∞ s^p (1 + s)^M e^{−xs} ds ≤ 2^M (Γ(p+1) + Γ(p+M+1)) x^{−(p+1)}` for `x ≥ 1`. -/
theorem integral_rpow_one_add_exp_le {p M x : ℝ} (hp : -1 < p) (hM : 0 ≤ M) (hx : 1 ≤ x) :
    ∫ s in Ioi (0 : ℝ), s ^ p * (1 + s) ^ M * Real.exp (-(x * s)) ≤
      2 ^ M * (Real.Gamma (p + 1) + Real.Gamma (p + M + 1)) * x ^ (-(p + 1)) := by
  have hx0 : 0 < x := by linarith
  have i1 := integrableOn_rpow_mul_exp_neg' (β := p + 1) (by linarith) hx0
  have i2 := integrableOn_rpow_mul_exp_neg' (β := p + M + 1) (by linarith) hx0
  simp only [add_sub_cancel_right] at i1 i2
  have e1 := integral_rpow_mul_exp_neg_eq (β := p + 1) (by linarith) hx0
  have e2 := integral_rpow_mul_exp_neg_eq (β := p + M + 1) (by linarith) hx0
  simp only [add_sub_cancel_right] at e1 e2
  calc ∫ s in Ioi (0 : ℝ), s ^ p * (1 + s) ^ M * Real.exp (-(x * s))
      ≤ ∫ s in Ioi (0 : ℝ), 2 ^ M * (s ^ p * Real.exp (-(x * s)) + s ^ (p + M) * Real.exp (-(x * s))) := by
        refine setIntegral_mono_on (integrableOn_rpow_one_add_exp hp hM hx0)
          ((i1.add i2).const_mul _) measurableSet_Ioi fun s hs => ?_
        have hs' : 0 < s := hs
        have hb := one_add_rpow_le_hank hM hs'.le
        rw [Real.rpow_add hs']
        have he := Real.exp_pos (-(x * s))
        have hq := Real.rpow_nonneg hs'.le p
        calc s ^ p * (1 + s) ^ M * Real.exp (-(x * s))
            ≤ s ^ p * (2 ^ M * (1 + s ^ M)) * Real.exp (-(x * s)) := by gcongr
          _ = _ := by ring
    _ = 2 ^ M * (Real.Gamma (p + 1) * x ^ (-(p + 1)) + Real.Gamma (p + M + 1) * x ^ (-(p + M + 1))) := by
        rw [integral_const_mul, integral_add i1 i2, e1, e2]
    _ ≤ 2 ^ M * (Real.Gamma (p + 1) + Real.Gamma (p + M + 1)) * x ^ (-(p + 1)) := by
        have h1 : x ^ (-(p + M + 1)) ≤ x ^ (-(p + 1)) :=
          Real.rpow_le_rpow_of_exponent_le hx (by linarith)
        have hg2 := (Real.Gamma_pos_of_pos (by linarith : 0 < p + M + 1)).le
        have h2p := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) M
        nlinarith [mul_le_mul_of_nonneg_left h1 hg2]

/-- **Leading term**: `|z^{ν+½} 𝓛_σ(z) − Γ(ν+½)| ≤ C/ℜz` for `ℜz ≥ 1`, `|z| ≤ 2ℜz`. -/
theorem exists_norm_cpow_mul_hankLap_sub_le {σ : ℝ} (hσ : |σ| ≤ 1) {ν : ℂ} (hν : -1 / 2 < ν.re) :
    ∃ C, ∀ z : ℂ, 1 ≤ z.re → ‖z‖ ≤ 2 * z.re →
      ‖z ^ (ν + 1 / 2) * hankLapK σ ν 0 z - Gamma (ν + 1 / 2)‖ ≤ C / z.re := by
  set a := ν - 1 / 2
  set b := ν + 1 / 2
  have hb : 0 < b.re := by
    simp only [b, add_re, one_div, inv_re, re_ofNat, normSq_ofNat]; norm_num; linarith
  have hab : b - 1 = a := by simp only [a, b]; ring
  have hpa : -1 < a.re + 1 := by
    simp only [a, sub_re, one_div, inv_re, re_ofNat, normSq_ofNat]; norm_num; linarith
  set M1 := |(a - 1).re|
  set K1 := ‖a‖ / 2 * Real.exp (π / 2 * |(a - 1).im|)
  set E := Real.exp (π * |b.im|)
  refine ⟨2 ^ b.re * E * (K1 * (2 ^ M1 * (Real.Gamma (a.re + 1 + 1) +
    Real.Gamma (a.re + 1 + M1 + 1)))), fun z hz hzn => ?_⟩
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz; linarith
  set x := z.re
  have hx0 : 0 < x := by linarith
  have hG := integral_cpow_mul_cexp_neg_complex hb hx0
  rw [one_div_cpow_of_re_pos hx0] at hG
  have iL := integrableOn_hankLapK hσ hν 0 hx0
  have iG := integrableOn_cpow_mul_cexp_neg (z := z) hb hx0
  -- `𝓛 − Γ(b) z^{−b} = ∫ s^a ((1 + σis/2)^a − 1) e^{−zs}`
  have hD : hankLapK σ ν 0 z - z ^ (-b) * Gamma b = ∫ s in Ioi (0 : ℝ),
      (s : ℂ) ^ a * ((1 + σ * I * s / 2 : ℂ) ^ a - 1) * cexp (-z * s) := by
    rw [← hG, hankLapK, ← integral_sub iL iG]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    simp only [hankF, hab, pow_zero, one_mul, neg_mul]
    ring
  have hDle : ‖hankLapK σ ν 0 z - z ^ (-b) * Gamma b‖ ≤
      K1 * (2 ^ M1 * (Real.Gamma (a.re + 1 + 1) + Real.Gamma (a.re + 1 + M1 + 1)) *
        x ^ (-(a.re + 1 + 1))) := by
    rw [hD]
    have hint := (integrableOn_rpow_one_add_exp hpa (abs_nonneg (a - 1).re) hx0).const_mul K1
    refine (norm_integral_le_of_norm_le hint (ae_restrict_of_forall_mem measurableSet_Ioi
      fun s hs => ?_)).trans ?_
    · have hs' : 0 < s := hs
      have h1 := norm_one_add_sigma_cpow_sub_one_le hσ a hs'.le
      rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hs']
      have h2 : ‖cexp (-z * s)‖ = Real.exp (-(x * s)) := by rw [Complex.norm_exp]; simp [x]
      rw [h2, Real.rpow_add hs', Real.rpow_one]
      calc s ^ a.re * ‖(1 + σ * I * s / 2 : ℂ) ^ a - 1‖ * Real.exp (-(x * s))
          ≤ s ^ a.re * (K1 * (1 + s) ^ M1 * s) * Real.exp (-(x * s)) := by gcongr
        _ = K1 * (s ^ a.re * s * (1 + s) ^ M1 * Real.exp (-(x * s))) := by ring
    · rw [integral_const_mul]
      gcongr
      exact integral_rpow_one_add_exp_le hpa (abs_nonneg _) hz
  have hzb : z ^ b * z ^ (-b) = 1 := by
    rw [cpow_neg, mul_inv_cancel₀ ((cpow_ne_zero_iff_of_exponent_ne_zero (fun h => by
      rw [h, zero_re] at hb; exact lt_irrefl 0 hb)).2 hz0)]
  have hrw : z ^ b * hankLapK σ ν 0 z - Gamma b =
      z ^ b * (hankLapK σ ν 0 z - z ^ (-b) * Gamma b) := by
    linear_combination (Gamma b) * hzb
  rw [hrw, norm_mul]
  have hzpow : ‖z ^ b‖ ≤ 2 ^ b.re * x ^ b.re * E := by
    refine (norm_cpow_le_exp z b).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    calc ‖z‖ ^ b.re ≤ (2 * x) ^ b.re := Real.rpow_le_rpow (norm_nonneg _) hzn hb.le
      _ = 2 ^ b.re * x ^ b.re := Real.mul_rpow (by norm_num) hx0.le
  have hexp : a.re + 1 + 1 = b.re + 1 := by
    simp only [a, b, sub_re, add_re, one_div, inv_re, re_ofNat, normSq_ofNat]; ring
  rw [show -(a.re + 1 + 1) = -(b.re + 1) by rw [hexp] ] at hDle
  have hxx : x ^ b.re * x ^ (-(b.re + 1)) = 1 / x := by
    rw [← Real.rpow_add hx0, show b.re + -(b.re + 1) = -1 by ring, Real.rpow_neg_one, one_div]
  calc ‖z ^ b‖ * ‖hankLapK σ ν 0 z - z ^ (-b) * Gamma b‖
      ≤ (2 ^ b.re * x ^ b.re * E) * (K1 * (2 ^ M1 * (Real.Gamma (a.re + 1 + 1) +
          Real.Gamma (a.re + 1 + M1 + 1)) * x ^ (-(b.re + 1)))) := by gcongr
    _ = 2 ^ b.re * E * (K1 * (2 ^ M1 * (Real.Gamma (a.re + 1 + 1) +
          Real.Gamma (a.re + 1 + M1 + 1)))) * (x ^ b.re * x ^ (-(b.re + 1))) := by ring
    _ = _ := by rw [hxx]; ring


/-! ### Decay of `H^{(1)}` in the upper and of `H^{(2)}` in the lower half-plane -/

theorem exists_norm_hankelH1_le (ν : ℂ) :
    ∃ C, ∀ z : ℂ, 1 ≤ z.im → ‖hankelH1 ν z‖ ≤ C * Real.exp (-z.im) := by
  have hi := integrable_exp_abs_sub_sinh_abs |ν.re| one_pos
  refine ⟨‖cexp (-(ν * π * I / 2)) / (π * I)‖ * Real.exp 1 *
    ∫ t : ℝ, Real.exp (|ν.re| * |t| - 1 * Real.sinh |t|), fun z hz => ?_⟩
  rw [dlmf_10_9_10 ν (by linarith), norm_mul]
  have hb : ∀ t : ℝ, ‖cexp (I * z * Real.cosh t - ν * t)‖ ≤
      Real.exp 1 * Real.exp (-z.im) * Real.exp (|ν.re| * |t| - 1 * Real.sinh |t|) := by
    intro t
    rw [norm_cexp_hankel, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have h1 : Real.sinh |t| ≤ Real.cosh t := by
      rw [← Real.cosh_abs]; exact (Real.sinh_lt_cosh _).le
    have h2 : -(ν.re * t) ≤ |ν.re| * |t| := by rw [← abs_mul]; exact neg_le_abs _
    have hc := Real.one_le_cosh t
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ z.im - 1) (by linarith : (0 : ℝ) ≤ Real.cosh t - 1)]
  have := norm_integral_le_of_norm_le (hi.const_mul (Real.exp 1 * Real.exp (-z.im)))
    (Eventually.of_forall hb)
  rw [integral_const_mul] at this
  calc ‖cexp (-(ν * π * I / 2)) / (π * I)‖ * ‖∫ t : ℝ, cexp (I * z * Real.cosh t - ν * t)‖
      ≤ ‖cexp (-(ν * π * I / 2)) / (π * I)‖ * (Real.exp 1 * Real.exp (-z.im) *
          ∫ t : ℝ, Real.exp (|ν.re| * |t| - 1 * Real.sinh |t|)) := by gcongr
    _ = _ := by ring

theorem exists_norm_hankelH2_le (ν : ℂ) :
    ∃ C, ∀ z : ℂ, z.im ≤ -1 → ‖hankelH2 ν z‖ ≤ C * Real.exp z.im := by
  have hi := integrable_exp_abs_sub_sinh_abs |ν.re| one_pos
  refine ⟨‖cexp (ν * π * I / 2) / (π * I)‖ * Real.exp 1 *
    ∫ t : ℝ, Real.exp (|ν.re| * |t| - 1 * Real.sinh |t|), fun z hz => ?_⟩
  rw [dlmf_10_9_11 ν (by linarith), norm_mul, norm_neg]
  have hb : ∀ t : ℝ, ‖cexp (-(I * z * Real.cosh t) - ν * t)‖ ≤
      Real.exp 1 * Real.exp z.im * Real.exp (|ν.re| * |t| - 1 * Real.sinh |t|) := by
    intro t
    rw [Complex.norm_exp, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    simp only [sub_re, neg_re, mul_re, I_re, I_im, ofReal_re, ofReal_im]
    have h1 : Real.sinh |t| ≤ Real.cosh t := by
      rw [← Real.cosh_abs]; exact (Real.sinh_lt_cosh _).le
    have h2 : -(ν.re * t) ≤ |ν.re| * |t| := by rw [← abs_mul]; exact neg_le_abs _
    have hc := Real.one_le_cosh t
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -1 - z.im) (by linarith : (0 : ℝ) ≤ Real.cosh t - 1)]
  have := norm_integral_le_of_norm_le (hi.const_mul (Real.exp 1 * Real.exp z.im))
    (Eventually.of_forall hb)
  rw [integral_const_mul] at this
  calc ‖cexp (ν * π * I / 2) / (π * I)‖ * ‖∫ t : ℝ, cexp (-(I * z * Real.cosh t) - ν * t)‖
      ≤ ‖cexp (ν * π * I / 2) / (π * I)‖ * (Real.exp 1 * Real.exp z.im *
          ∫ t : ℝ, Real.exp (|ν.re| * |t| - 1 * Real.sinh |t|)) := by gcongr
    _ = _ := by ring

/-! ### Every solution of Bessel's equation on a convex domain is `αH⁽¹⁾ + βH⁽²⁾` -/

theorem hankel_ode_hasDerivAt (ν : ℂ) {H : ℂ → ℂ}
    (hH : IsODESolution slitPlane (fun z => 1 / z) (fun z => 1 - ν ^ 2 / z ^ 2) H) {z : ℂ}
    (hz : z ∈ slitPlane) :
    HasDerivAt H (deriv H z) z ∧
      HasDerivAt (deriv H) (-(1 / z * deriv H z + (1 - ν ^ 2 / z ^ 2) * H z)) z :=
  hH.hasDerivAt isOpen_slitPlane hz

/-- `z(wH′ − w′H)` is constant for two solutions of Bessel's equation. -/
theorem bessel_wronskian_const (ν : ℂ) {U : Set ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hUs : U ⊆ slitPlane) {w w1 w2 H : ℂ → ℂ}
    (hw : ∀ z ∈ U, HasDerivAt w (w1 z) z) (hw1 : ∀ z ∈ U, HasDerivAt w1 (w2 z) z)
    (hode : ∀ z ∈ U, z ^ 2 * w2 z + z * w1 z + (z ^ 2 - ν ^ 2) * w z = 0)
    (hH : IsODESolution slitPlane (fun z => 1 / z) (fun z => 1 - ν ^ 2 / z ^ 2) H)
    {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U) :
    x * (w x * deriv H x - w1 x * H x) = y * (w y * deriv H y - w1 y * H y) := by
  have hd : ∀ z ∈ U, HasDerivAt (fun z => z * (w z * deriv H z - w1 z * H z)) 0 z := by
    intro z hz
    obtain ⟨h1, h2⟩ := hankel_ode_hasDerivAt ν hH (hUs hz)
    have hz0 : z ≠ 0 := slitPlane_ne_zero (hUs hz)
    refine ((hasDerivAt_id z).mul (((hw z hz).mul h2).sub ((hw1 z hz).mul h1))).congr_deriv ?_
    have := hode z hz
    simp only [id, one_mul, Pi.sub_apply, Pi.mul_apply]
    field_simp
    linear_combination (-(H z)) * this
  exact hUo.is_const_of_deriv_eq_zero hUc (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).deriv) hx hy

theorem bessel_eq_hankel_comb (ν : ℂ) {U : Set ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    (hUs : U ⊆ slitPlane) {w w1 w2 : ℂ → ℂ}
    (hw : ∀ z ∈ U, HasDerivAt w (w1 z) z) (hw1 : ∀ z ∈ U, HasDerivAt w1 (w2 z) z)
    (hode : ∀ z ∈ U, z ^ 2 * w2 z + z * w1 z + (z ^ 2 - ν ^ 2) * w z = 0) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    ∃ α β : ℂ, ∀ z ∈ U, w z = α * hankelH1 ν z + β * hankelH2 ν z := by
  set c1 := z₀ * (w z₀ * deriv (hankelH1 ν) z₀ - w1 z₀ * hankelH1 ν z₀)
  set c2 := z₀ * (w z₀ * deriv (hankelH2 ν) z₀ - w1 z₀ * hankelH2 ν z₀)
  have hW : (-4 * I / π : ℂ) ≠ 0 := by
    have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp; simp [I_ne_zero]
  refine ⟨c2 / (-4 * I / π), -c1 / (-4 * I / π), fun z hz => ?_⟩
  have e1 := bessel_wronskian_const ν hUo hUc hUs hw hw1 hode (isODESolution_hankelH1 ν) hz hz₀
  have e2 := bessel_wronskian_const ν hUo hUc hUs hw hw1 hode (isODESolution_hankelH2 ν) hz hz₀
  have e3 := (dlmf_10_5_5 ν (hUs hz)).2
  rw [wronskian] at e3
  have hz0 : z ≠ 0 := slitPlane_ne_zero (hUs hz)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
  field_simp at e3
  simp only [c1, c2]
  linear_combination (-(π * hankelH1 ν z)) * e2 + (π * hankelH2 ν z) * e1 + w z * e3


/-! ### Growth of `z^ν e^{iσz}𝓛_σ` -/

theorem norm_cpow_le_of_norm (z ν : ℂ) : ‖z ^ ν‖ ≤ ‖z‖ ^ ν.re * Real.exp (π * |ν.im|) :=
  norm_cpow_le_exp z ν

theorem exists_norm_hankW_le {σ : ℝ} (hσ : |σ| ≤ 1) {ν : ℂ} (hν : -1 / 2 < ν.re) :
    ∃ K, ∀ z : ℂ, 1 ≤ z.re → ‖hankW σ ν z‖ ≤ K * ‖z‖ ^ ν.re * ‖cexp (I * σ * z)‖ := by
  obtain ⟨M, hM⟩ := exists_norm_hankLap_le hσ hν
  refine ⟨Real.exp (π * |ν.im|) * M, fun z hz => ?_⟩
  unfold hankW
  rw [norm_mul, norm_mul]
  have h1 := norm_cpow_le_exp z ν
  have h2 := hM z hz
  have hM0 : 0 ≤ M := (norm_nonneg _).trans h2
  calc ‖z ^ ν‖ * ‖cexp (I * σ * z)‖ * ‖hankLapK σ ν 0 z‖
      ≤ (‖z‖ ^ ν.re * Real.exp (π * |ν.im|)) * ‖cexp (I * σ * z)‖ * M := by gcongr
    _ = _ := by ring

theorem exists_norm_hankW_ge {σ : ℝ} (hσ : |σ| ≤ 1) {ν : ℂ} (hν : -1 / 2 < ν.re) :
    ∃ T c, 0 < c ∧ ∀ z : ℂ, T ≤ z.re → ‖z‖ ≤ 2 * z.re →
      c * ‖z‖ ^ (-1 / 2 : ℝ) * ‖cexp (I * σ * z)‖ ≤ ‖hankW σ ν z‖ := by
  obtain ⟨C, hC⟩ := exists_norm_cpow_mul_hankLap_sub_le hσ hν
  have hG : Gamma (ν + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    simp only [add_re, one_div, inv_re, re_ofNat, normSq_ofNat]; norm_num; linarith)
  set g := ‖Gamma (ν + 1 / 2)‖
  have hg : 0 < g := norm_pos_iff.2 hG
  refine ⟨max 1 (2 * |C| / g), g / 2, by positivity, fun z hz hzn => ?_⟩
  have hz1 : 1 ≤ z.re := (le_max_left _ _).trans hz
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz1; linarith
  have hx0 : 0 < z.re := by linarith
  have hlead := hC z hz1 hzn
  have hCx : C / z.re ≤ g / 2 := by
    have : 2 * |C| / g ≤ z.re := (le_max_right _ _).trans hz
    rw [div_le_iff₀ hx0]
    rw [div_le_iff₀ hg] at this
    nlinarith [le_abs_self C]
  have hL : g / 2 ≤ ‖z ^ (ν + 1 / 2) * hankLapK σ ν 0 z‖ := by
    have := norm_sub_norm_le (Gamma (ν + 1 / 2)) (Gamma (ν + 1 / 2) - z ^ (ν + 1 / 2) * hankLapK σ ν 0 z)
    rw [norm_sub_rev] at hlead
    simp only [sub_sub_cancel] at this
    linarith
  have hsplit : z ^ ν = z ^ (ν + 1 / 2) * z ^ (-1 / 2 : ℂ) := by
    rw [← cpow_add _ _ hz0]; ring_nf
  have hn : ‖z ^ (-1 / 2 : ℂ)‖ = ‖z‖ ^ (-1 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real]
  unfold hankW
  rw [hsplit]
  calc g / 2 * ‖z‖ ^ (-1 / 2 : ℝ) * ‖cexp (I * σ * z)‖
      ≤ ‖z ^ (ν + 1 / 2) * hankLapK σ ν 0 z‖ * ‖z ^ (-1 / 2 : ℂ)‖ * ‖cexp (I * σ * z)‖ := by
        rw [hn]; gcongr
    _ = _ := by rw [norm_mul, norm_mul, norm_mul, norm_mul]; ring

/-- Exponential growth beats exponential decay: `K₁ eᵗ t^{−½} ≤ (K₂ tᵖ + K₃) e^{−t}` cannot hold
for all large `t`. -/
theorem not_eventually_exp_le {K1 K2 K3 p : ℝ} (hK1 : 0 < K1)
    (h : ∀ᶠ t : ℝ in atTop, K1 * Real.exp t * t ^ (-1 / 2 : ℝ) ≤ (K2 * t ^ p + K3) * Real.exp (-t)) :
    False := by
  have t1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p + 1 / 2) 2 two_pos
  have t2 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) 2 two_pos
  have t3 := (t1.const_mul K2).add (t2.const_mul K3)
  rw [mul_zero, mul_zero, add_zero] at t3
  have hev := (t3.eventually (gt_mem_nhds hK1))
  obtain ⟨t, ht, ht', ht1⟩ := (h.and (hev.and (eventually_gt_atTop 0))).exists
  have he : Real.exp t * Real.exp t = Real.exp (2 * t) := by rw [← Real.exp_add]; ring_nf
  have hh : t ^ (1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add ht1]; norm_num
  have hp : t ^ (p + 1 / 2) = t ^ p * t ^ (1 / 2 : ℝ) := Real.rpow_add ht1 _ _
  have hq : 0 < t ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht1 _
  have hE : 0 < Real.exp t := Real.exp_pos t
  have hEn : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  have hm : Real.exp (-(2 * t)) * Real.exp (2 * t) = 1 := by rw [← Real.exp_add]; simp
  -- multiply `h` by `t^{1/2} e^{t}`
  have key : K1 * Real.exp (2 * t) ≤ (K2 * t ^ (p + 1 / 2) + K3 * t ^ (1 / 2 : ℝ)) := by
    have := mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℝ) ≤ t ^ (1 / 2 : ℝ) * Real.exp t)
    have l : K1 * Real.exp t * t ^ (-1 / 2 : ℝ) * (t ^ (1 / 2 : ℝ) * Real.exp t) =
        K1 * Real.exp (2 * t) := by
      linear_combination (K1 * Real.exp t ^ 2) * hh + K1 * he
    have r : (K2 * t ^ p + K3) * Real.exp (-t) * (t ^ (1 / 2 : ℝ) * Real.exp t) =
        K2 * t ^ (p + 1 / 2) + K3 * t ^ (1 / 2 : ℝ) := by
      rw [hp]; linear_combination ((K2 * t ^ p + K3) * t ^ (1 / 2 : ℝ)) * hEn
    rw [l, r] at this; exact this
  have : (K2 * t ^ (p + 1 / 2) + K3 * t ^ (1 / 2 : ℝ)) * Real.exp (-(2 * t)) < K1 := by
    have := ht'; simp only [neg_mul] at this ⊢; linarith
  have h2 := mul_le_mul_of_nonneg_right key (Real.exp_pos (-(2 * t))).le
  nlinarith


/-! ### Identification for `ℜν > ½` -/

theorem norm_cexp_I_sigma (σ : ℝ) (z : ℂ) : ‖cexp (I * σ * z)‖ = Real.exp (-(σ * z.im)) := by
  rw [Complex.norm_exp]; congr 1; simp [mul_re]

theorem norm_one_add_I : ‖(1 + I : ℂ)‖ = √2 := by
  rw [Complex.norm_def, normSq_apply]; norm_num

theorem norm_one_sub_I : ‖(1 - I : ℂ)‖ = √2 := by
  rw [Complex.norm_def, normSq_apply]; norm_num

theorem hankelH1_add_hankelH2 (ν z : ℂ) : hankelH1 ν z + hankelH2 ν z = 2 * besselJ ν z := by
  simp only [hankelH1, hankelH2]; ring

/-- Points `t(1 ± i)`. -/
theorem ray_facts {t : ℝ} (ht : 0 < t) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ((t : ℂ) * (1 + s * I)).re = t ∧ ((t : ℂ) * (1 + s * I)).im = s * t ∧
      ‖(t : ℂ) * (1 + s * I)‖ = √2 * t := by
  refine ⟨by simp, by simp; ring, ?_⟩
  rw [norm_mul, norm_real, Real.norm_of_nonneg ht.le]
  rcases hs with rfl | rfl
  · rw [show (1 : ℂ) + ((1 : ℝ) : ℂ) * I = 1 + I by push_cast; ring, norm_one_add_I]; ring
  · rw [show (1 : ℂ) + ((-1 : ℝ) : ℂ) * I = 1 - I by push_cast; ring, norm_one_sub_I]; ring

theorem sqrt_two_mul_rpow {t : ℝ} (ht : 0 ≤ t) (q : ℝ) : (√2 * t) ^ q = √2 ^ q * t ^ q :=
  Real.mul_rpow (by positivity) ht

theorem Gamma_half_ne_zero {ν : ℂ} (hν : -1 / 2 < ν.re) : Gamma (ν + 1 / 2) ≠ 0 :=
  Complex.Gamma_ne_zero_of_re_pos (by
    simp only [add_re, one_div, inv_re, re_ofNat, normSq_ofNat]; norm_num; linarith)

theorem hankCp_ne_zero {ν : ℂ} (hν : -1 / 2 < ν.re) : hankCp ν ≠ 0 :=
  div_ne_zero (mul_ne_zero (ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne')
    (Complex.exp_ne_zero _)) (Gamma_half_ne_zero hν)

theorem hankCm_ne_zero {ν : ℂ} (hν : -1 / 2 < ν.re) : hankCm ν ≠ 0 :=
  div_ne_zero (mul_ne_zero (ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne')
    (Complex.exp_ne_zero _)) (Gamma_half_ne_zero hν)

/-- On the ray `t(1 + si)` (`s = ±1`) the dominant and recessive solutions separate:
if `|u| ≤ K₁|v|` on the ray where `v` grows like `eᵗ t^{−½}` and `u` decays like `tᵖe^{−t}`,
then the coefficient vanishes. -/
theorem coeff_zero_of_ray {u v : ℂ → ℂ} {κ : ℂ} {s : ℝ}
    {T c K L p : ℝ} (hc : 0 < c)
    (hv : ∀ t : ℝ, T ≤ t → c * (√2 * t) ^ (-1 / 2 : ℝ) * Real.exp t ≤ ‖v (t * (1 + s * I))‖)
    (hu : ∀ t : ℝ, T ≤ t → ‖u (t * (1 + s * I))‖ ≤ (K * (√2 * t) ^ p + L) * Real.exp (-t))
    (heq : ∀ t : ℝ, T ≤ t → κ * v (t * (1 + s * I)) = u (t * (1 + s * I))) : κ = 0 := by
  by_contra hκ
  have hκ0 : 0 < ‖κ‖ := norm_pos_iff.2 hκ
  refine not_eventually_exp_le (K1 := ‖κ‖ * c * √2 ^ (-1 / 2 : ℝ)) (K2 := K * √2 ^ p) (K3 := L)
    (p := p) (by positivity) ?_
  filter_upwards [eventually_ge_atTop (max T 1)] with t ht
  have hT : T ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 ≤ t := by linarith [le_max_right T 1]
  have h1 := hv t hT
  have h2 := hu t hT
  have h3 := congrArg norm (heq t hT)
  rw [norm_mul] at h3
  rw [sqrt_two_mul_rpow ht0] at h1 h2
  calc ‖κ‖ * c * √2 ^ (-1 / 2 : ℝ) * Real.exp t * t ^ (-1 / 2 : ℝ)
      = ‖κ‖ * (c * (√2 ^ (-1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ)) * Real.exp t) := by ring
    _ ≤ ‖κ‖ * ‖v (t * (1 + s * I))‖ := by gcongr
    _ = ‖u (t * (1 + s * I))‖ := h3
    _ ≤ _ := h2
    _ = _ := by ring


/-- **The Laplace representation, `ℜν > ½`**: on `ℜz > 0`,
`H⁽¹⁾_ν(z) = c₊ z^ν e^{iz} 𝓛₊(z)` and `H⁽²⁾_ν(z) = c₋ z^ν e^{−iz} 𝓛₋(z)`. -/
theorem hankel_eq_lap_of_gt_half {ν : ℂ} (hν : 1 / 2 < ν.re) {z : ℂ} (hz : 0 < z.re) :
    hankelH1 ν z = hankCp ν * hankW 1 ν z ∧ hankelH2 ν z = hankCm ν * hankW (-1) ν z := by
  have hν' : -1 / 2 < ν.re := by linarith
  set U := {z : ℂ | 0 < z.re}
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt (r := 0)).isPreconnected
  have hUs : U ⊆ slitPlane := fun z hz => mem_slitPlane_of_hank_re hz
  have h1 : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hσ1 : |(1 : ℝ)| ≤ 1 := by norm_num
  have hσm : |(-1 : ℝ)| ≤ 1 := by norm_num
  obtain ⟨α, β, hab⟩ := bessel_eq_hankel_comb ν hUo hUc hUs
    (w := fun z => hankCp ν * hankW 1 ν z) (w1 := fun z => hankCp ν * hankW1 1 ν z)
    (w2 := fun z => hankCp ν * hankW2 1 ν z)
    (fun z hz => (hasDerivAt_hankW hσ1 hν' hz).const_mul _)
    (fun z hz => (hasDerivAt_hankW1 hσ1 hν' hz).const_mul _)
    (fun z hz => by
      have := hankW_bessel h1 hν' (z := z) hz
      linear_combination hankCp ν * this) (z₀ := 1) (by simp [U])
  have hsum : ∀ w ∈ U, hankCp ν * hankW 1 ν w + hankCm ν * hankW (-1) ν w =
      hankelH1 ν w + hankelH2 ν w := fun w hw => by
    rw [hankelH1_add_hankelH2, two_besselJ_eq_lap hν hw]
  obtain ⟨Kp, hKp⟩ := exists_norm_hankW_le hσ1 hν'
  obtain ⟨Km, hKm⟩ := exists_norm_hankW_le hσm hν'
  obtain ⟨Tp, cp, hcp, hlp⟩ := exists_norm_hankW_ge hσ1 hν'
  obtain ⟨Tm, cm, hcm, hlm⟩ := exists_norm_hankW_ge hσm hν'
  obtain ⟨C1, hC1⟩ := exists_norm_hankelH1_le ν
  obtain ⟨C2, hC2⟩ := exists_norm_hankelH2_le ν
  have hray : ∀ (s : ℝ), (s = 1 ∨ s = -1) → ∀ t : ℝ, 1 ≤ t →
      ((t : ℂ) * (1 + s * I)) ∈ U ∧ 1 ≤ ((t : ℂ) * (1 + s * I)).re ∧
      ((t : ℂ) * (1 + s * I)).im = s * t ∧ ‖(t : ℂ) * (1 + s * I)‖ = √2 * t ∧
      ‖(t : ℂ) * (1 + s * I)‖ ≤ 2 * ((t : ℂ) * (1 + s * I)).re := by
    intro s hs t ht
    obtain ⟨hre, him, hn⟩ := ray_facts (by linarith) s hs
    refine ⟨by show 0 < _; rw [hre]; linarith, by rw [hre]; exact ht, him, hn, ?_⟩
    rw [hn, hre]
    have : √2 ≤ 2 := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] ]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith
  -- `β = 0` on the ray `t(1 + i)`
  have hβ : β = 0 := by
    refine coeff_zero_of_ray (s := 1) (T := max (max Tm 1) 1) (c := ‖hankCm ν‖ * cm)
      (K := ‖1 - β‖ * ‖hankCp ν‖ * Kp) (L := ‖β - α‖ * C1) (p := ν.re)
      (u := fun w => (1 - β) * (hankCp ν * hankW 1 ν w) + (β - α) * hankelH1 ν w)
      (v := fun w => hankCm ν * hankW (-1) ν w)
      (mul_pos (norm_pos_iff.2 (hankCm_ne_zero hν')) hcm) (fun t ht => ?_) (fun t ht => ?_)
      (fun t ht => ?_)
    · have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
      obtain ⟨hU, hre1, him, hn, hn2⟩ := hray 1 (Or.inl rfl) t ht1
      have hTm : Tm ≤ ((t : ℂ) * (1 + ((1 : ℝ) : ℂ) * I)).re := by
        obtain ⟨hre, -, -⟩ := ray_facts (t := t) (by linarith) 1 (Or.inl rfl)
        rw [hre]; exact (le_max_left _ _).trans ((le_max_left _ _).trans ht)
      have := hlm _ hTm hn2
      rw [norm_cexp_I_sigma, him, hn] at this
      rw [norm_mul]
      calc ‖hankCm ν‖ * cm * (√2 * t) ^ (-1 / 2 : ℝ) * Real.exp t
          = ‖hankCm ν‖ * (cm * (√2 * t) ^ (-1 / 2 : ℝ) * Real.exp (-(-1 * (1 * t)))) := by ring_nf
        _ ≤ _ := by gcongr
    · have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
      obtain ⟨hU, hre1, him, hn, hn2⟩ := hray 1 (Or.inl rfl) t ht1
      have hA := hKp _ hre1
      rw [norm_cexp_I_sigma, him, hn] at hA
      have hH := hC1 _ (by rw [him]; linarith)
      rw [him] at hH
      calc ‖(1 - β) * (hankCp ν * hankW 1 ν (t * (1 + ((1 : ℝ) : ℂ) * I))) +
            (β - α) * hankelH1 ν (t * (1 + ((1 : ℝ) : ℂ) * I))‖
          ≤ ‖1 - β‖ * (‖hankCp ν‖ * ‖hankW 1 ν (t * (1 + ((1 : ℝ) : ℂ) * I))‖) +
            ‖β - α‖ * ‖hankelH1 ν (t * (1 + ((1 : ℝ) : ℂ) * I))‖ := by
            refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul, norm_mul]
        _ ≤ ‖1 - β‖ * (‖hankCp ν‖ * (Kp * (√2 * t) ^ ν.re * Real.exp (-(1 * (1 * t))))) +
            ‖β - α‖ * (C1 * Real.exp (-(1 * t))) := by gcongr
        _ = _ := by ring_nf
    · obtain ⟨hU, -⟩ := hray 1 (Or.inl rfl) t ((le_max_right _ _).trans ht)
      have e1 := hab _ hU
      have e2 := hsum _ hU
      linear_combination β * e2 - e1
  -- `α = 1` on the ray `t(1 − i)`
  have hα : 1 - α = 0 := by
    refine coeff_zero_of_ray (s := -1) (T := max (max Tp 1) 1) (c := ‖hankCp ν‖ * cp)
      (K := ‖α‖ * ‖hankCm ν‖ * Km) (L := ‖α‖ * C2) (p := ν.re)
      (u := fun w => α * (hankCm ν * hankW (-1) ν w - hankelH2 ν w))
      (v := fun w => hankCp ν * hankW 1 ν w)
      (mul_pos (norm_pos_iff.2 (hankCp_ne_zero hν')) hcp) (fun t ht => ?_) (fun t ht => ?_)
      (fun t ht => ?_)
    · have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
      obtain ⟨hU, hre1, him, hn, hn2⟩ := hray (-1) (Or.inr rfl) t ht1
      have hTp : Tp ≤ ((t : ℂ) * (1 + ((-1 : ℝ) : ℂ) * I)).re := by
        obtain ⟨hre, -, -⟩ := ray_facts (t := t) (by linarith) (-1) (Or.inr rfl)
        rw [hre]; exact (le_max_left _ _).trans ((le_max_left _ _).trans ht)
      have := hlp _ hTp hn2
      rw [norm_cexp_I_sigma, him, hn] at this
      rw [norm_mul]
      calc ‖hankCp ν‖ * cp * (√2 * t) ^ (-1 / 2 : ℝ) * Real.exp t
          = ‖hankCp ν‖ * (cp * (√2 * t) ^ (-1 / 2 : ℝ) * Real.exp (-(1 * (-1 * t)))) := by ring_nf
        _ ≤ _ := by gcongr
    · have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
      obtain ⟨hU, hre1, him, hn, hn2⟩ := hray (-1) (Or.inr rfl) t ht1
      have hB := hKm _ hre1
      rw [norm_cexp_I_sigma, him, hn] at hB
      have hH := hC2 _ (by rw [him]; linarith)
      rw [him] at hH
      calc ‖α * (hankCm ν * hankW (-1) ν (t * (1 + ((-1 : ℝ) : ℂ) * I)) -
            hankelH2 ν (t * (1 + ((-1 : ℝ) : ℂ) * I)))‖
          ≤ ‖α‖ * (‖hankCm ν‖ * ‖hankW (-1) ν (t * (1 + ((-1 : ℝ) : ℂ) * I))‖ +
            ‖hankelH2 ν (t * (1 + ((-1 : ℝ) : ℂ) * I))‖) := by
            rw [norm_mul]; gcongr; refine (norm_sub_le _ _).trans ?_; rw [norm_mul]
        _ ≤ ‖α‖ * (‖hankCm ν‖ * (Km * (√2 * t) ^ ν.re * Real.exp (-(-1 * (-1 * t)))) +
            C2 * Real.exp (-1 * t)) := by gcongr
        _ = _ := by ring_nf
    · obtain ⟨hU, -⟩ := hray (-1) (Or.inr rfl) t ((le_max_right _ _).trans ht)
      have e1 := hab _ hU
      have e2 := hsum _ hU
      rw [hβ] at e1
      linear_combination e1 - α * e2
  have hα1 : α = 1 := by linear_combination -hα
  have hA := hab z hz
  rw [hβ, hα1] at hA
  have hS := hsum z hz
  refine ⟨by linear_combination -hA, by linear_combination hA - hS⟩


/-! ### Holomorphy in `ν` and continuation to `ℜν > −½` -/

theorem rpow_le_add_of_between {s lo hi q : ℝ} (hs : 0 < s) (h1 : lo ≤ q) (h2 : q ≤ hi) :
    s ^ q ≤ s ^ lo + s ^ hi := by
  rcases le_total s 1 with h | h
  · have := Real.rpow_le_rpow_of_exponent_ge hs h h1
    linarith [Real.rpow_nonneg hs.le hi]
  · have := Real.rpow_le_rpow_of_exponent_le h h2
    linarith [Real.rpow_nonneg hs.le lo]

theorem hasDerivAt_hankF_nu (σ : ℝ) (ν : ℂ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun ν => hankF σ ν s)
      (hankF σ ν s * (Complex.log s + Complex.log (1 + σ * I * s / 2))) ν := by
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have hh0 : (1 + σ * I * s / 2 : ℂ) ≠ 0 := slitPlane_ne_zero (one_add_sigma_mem_slitPlane σ s)
  have d1 := ((hasDerivAt_id ν).sub_const (1 / 2 : ℂ)).const_cpow (c := (s : ℂ)) (Or.inl hs0)
  have d2 := ((hasDerivAt_id ν).sub_const (1 / 2 : ℂ)).const_cpow
    (c := (1 + σ * I * s / 2 : ℂ)) (Or.inl hh0)
  refine (d1.mul d2).congr_deriv ?_
  unfold hankF; simp only [id]; ring

theorem norm_log_one_add_sigma_le (σ : ℝ) {s : ℝ} (hσ : |σ| ≤ 1) (hs : 0 ≤ s) :
    ‖Complex.log (1 + σ * I * s / 2)‖ ≤ s + π := by
  refine (norm_log_le _).trans ?_
  have h1 := one_le_norm_one_add_sigma σ s
  have h2 := norm_one_add_sigma_le hσ hs
  have hl : |Real.log ‖(1 + σ * I * s / 2 : ℂ)‖| ≤ s := by
    rw [abs_of_nonneg (Real.log_nonneg h1)]
    calc Real.log ‖(1 + σ * I * s / 2 : ℂ)‖ ≤ Real.log (1 + s) :=
          Real.log_le_log (by linarith) h2
      _ ≤ s := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + s)]
  linarith

/-- `ν ↦ 𝓛_σ(ν, z)` is holomorphic on `ℜν > −½`. -/
theorem differentiableAt_hankLap_nu {σ : ℝ} (hσ : |σ| ≤ 1) {ν₀ : ℂ} (hν₀ : -1 / 2 < ν₀.re)
    {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ (fun ν => hankLapK σ ν 0 z) ν₀ := by
  set ε := (ν₀.re + 1 / 2) / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  set δ := ε / 2
  have hδ : 0 < δ := by positivity
  set lo := ν₀.re - 1 / 2 - ε
  set hi := ν₀.re - 1 / 2 + ε
  set M := |ν₀.re - 1 / 2| + ε
  set E := Real.exp (π / 2 * (|ν₀.im| + ε))
  have hlo : -1 < lo - δ := by simp only [lo, δ]; rw [hεdef]; linarith
  have hM : 0 ≤ M := by positivity
  set P : ℝ → ℝ := fun s => s ^ (lo - δ) + s ^ (hi + 1 + δ)
  have hPi : IntegrableOn (fun s : ℝ => P s * (1 + s) ^ M * Real.exp (-(z.re * s))) (Ioi 0) := by
    have i1 := integrableOn_rpow_one_add_exp hlo hM hz
    have i2 := integrableOn_rpow_one_add_exp (p := hi + 1 + δ) (by simp only [hi, lo] at hlo ⊢; linarith) hM hz
    refine (i1.add i2).congr_fun (fun s _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply, P]; ring
  set Kb := E * (2 / δ + 3 + π)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun (ν : ℂ) (s : ℝ) => (s : ℂ) ^ 0 * hankF σ ν s * cexp (-z * s))
    (F' := fun (ν : ℂ) (s : ℝ) => (s : ℂ) ^ 0 *
      (hankF σ ν s * (Complex.log s + Complex.log (1 + σ * I * s / 2))) * cexp (-z * s))
    (x₀ := ν₀) (bound := fun s => Kb * (P s * (1 + s) ^ M * Real.exp (-(z.re * s))))
    (ball_mem_nhds ν₀ hε)
    (Eventually.of_forall fun ν => ContinuousOn.aestronglyMeasurable (fun s hs =>
      (((by fun_prop : Continuous fun s : ℝ => (s : ℂ) ^ 0).continuousAt.mul
        (continuousAt_hankF σ ν hs)).mul (by fun_prop : Continuous fun s : ℝ =>
          cexp (-z * s)).continuousAt).continuousWithinAt) measurableSet_Ioi)
    (integrableOn_hankLapK hσ hν₀ 0 hz)
    (ContinuousOn.aestronglyMeasurable (fun s hs => by
      have hs' : 0 < s := hs
      have hl1 : ContinuousAt (fun s : ℝ => Complex.log (s : ℂ)) s :=
        (continuousAt_clog (ofReal_mem_slitPlane hs')).comp continuous_ofReal.continuousAt
      have hl2 : ContinuousAt (fun s : ℝ => Complex.log (1 + σ * I * s / 2)) s :=
        (continuousAt_clog (one_add_sigma_mem_slitPlane σ s)).comp
          (f := fun s : ℝ => (1 + σ * I * s / 2 : ℂ)) (by fun_prop)
      exact (((by fun_prop : Continuous fun s : ℝ => (s : ℂ) ^ 0).continuousAt.mul
        ((continuousAt_hankF σ ν₀ hs').mul (hl1.add hl2))).mul (by fun_prop : Continuous fun s : ℝ =>
          cexp (-z * s)).continuousAt).continuousWithinAt) measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs (ν : ℂ) (hν : ν ∈ ball ν₀ ε) => by
      have hs' : 0 < s := hs
      have hνν : ‖ν - ν₀‖ < ε := mem_ball_iff_norm.1 hν
      have hre : |ν.re - ν₀.re| ≤ ε := by
        have := (Complex.abs_re_le_norm (ν - ν₀)).trans hνν.le; rwa [sub_re] at this
      have him : |ν.im| ≤ |ν₀.im| + ε := by
        have := (Complex.abs_im_le_norm (ν - ν₀)).trans hνν.le
        rw [sub_im] at this
        have := abs_sub_abs_le_abs_sub ν.im ν₀.im; linarith
      have hF := norm_hankF_le hσ ν hs'
      have hE : Real.exp (π / 2 * |(ν - 1 / 2).im|) ≤ E := by
        apply Real.exp_le_exp.2
        simp only [sub_im, one_div, inv_im, im_ofNat, normSq_ofNat, neg_zero, zero_div, sub_zero]
        nlinarith [Real.pi_pos]
      have hre' : (ν - 1 / 2).re = ν.re - 1 / 2 := by simp
      have hM' : (1 + s) ^ |(ν - 1 / 2).re| ≤ (1 + s) ^ M := by
        apply Real.rpow_le_rpow_of_exponent_le (by linarith)
        rw [hre']
        have := abs_sub_abs_le_abs_sub (ν.re - 1 / 2) (ν₀.re - 1 / 2)
        simp only [M]
        have : |ν.re - 1 / 2 - (ν₀.re - 1 / 2)| = |ν.re - ν₀.re| := by ring_nf
        linarith [abs_le.1 hre]
      have hlog : ‖Complex.log (s : ℂ) + Complex.log (1 + σ * I * s / 2)‖ ≤
          (s ^ δ + s ^ (-δ)) / δ + s + π := by
        refine (norm_add_le _ _).trans ?_
        rw [← ofReal_log hs'.le, norm_real, Real.norm_eq_abs]
        have := abs_log_le_rpow_add_rpow_neg hs' hδ
        have := norm_log_one_add_sigma_le σ hσ hs'.le
        linarith
      have hq : ∀ q, (ν - 1 / 2).re - δ ≤ q → q ≤ (ν - 1 / 2).re + 1 + δ → s ^ q ≤ P s := by
        intro q h1 h2
        refine rpow_le_add_of_between hs' ?_ ?_
        · rw [hre'] at h1; simp only [lo]; linarith [abs_le.1 hre]
        · rw [hre'] at h2; simp only [hi]; linarith [abs_le.1 hre]
      have hP0 : 0 ≤ P s := by simp only [P]; positivity
      have hexp : ‖cexp (-z * s)‖ = Real.exp (-(z.re * s)) := by rw [Complex.norm_exp]; simp
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hs'.le, pow_zero,
        one_mul, hexp]
      set r := (ν - 1 / 2).re
      have hsr : s ^ r * ((s ^ δ + s ^ (-δ)) / δ + s + π) ≤ (2 / δ + 3 + π) * P s := by
        have e1 : s ^ r * s ^ δ ≤ P s := by
          rw [← Real.rpow_add hs']; exact hq _ (by linarith) (by linarith)
        have e2 : s ^ r * s ^ (-δ) ≤ P s := by
          rw [← Real.rpow_add hs']; exact hq _ (by linarith) (by linarith)
        have e3 : s ^ r * s ≤ P s := by
          have : s ^ r * s = s ^ (r + 1) := by rw [Real.rpow_add hs', Real.rpow_one]
          rw [this]; exact hq _ (by linarith) (by linarith)
        have e4 : s ^ r ≤ P s := hq _ (by linarith) (by linarith)
        have : s ^ r * ((s ^ δ + s ^ (-δ)) / δ + s + π) =
            (s ^ r * s ^ δ + s ^ r * s ^ (-δ)) / δ + s ^ r * s + π * s ^ r := by ring
        rw [this]
        have hd : (s ^ r * s ^ δ + s ^ r * s ^ (-δ)) / δ ≤ (2 / δ) * P s := by
          rw [div_le_iff₀ hδ]; field_simp; linarith
        nlinarith [Real.pi_pos]
      calc ‖hankF σ ν s‖ * ‖Complex.log s + Complex.log (1 + σ * I * s / 2)‖ * Real.exp (-(z.re * s))
          ≤ (E * (s ^ r * (1 + s) ^ M)) * ((s ^ δ + s ^ (-δ)) / δ + s + π) *
              Real.exp (-(z.re * s)) := by
            gcongr
            exact hF.trans (by gcongr)
        _ = E * (s ^ r * ((s ^ δ + s ^ (-δ)) / δ + s + π)) * (1 + s) ^ M *
              Real.exp (-(z.re * s)) := by ring
        _ ≤ E * ((2 / δ + 3 + π) * P s) * (1 + s) ^ M * Real.exp (-(z.re * s)) := by gcongr
        _ = _ := by simp only [Kb]; ring)
    (hPi.const_mul Kb)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ν _ => by
      have hs' : 0 < s := hs
      exact ((hasDerivAt_hankF_nu σ ν hs').const_mul ((s : ℂ) ^ 0)).mul_const (cexp (-z * s)))
  exact key.2.differentiableAt


theorem differentiableAt_hankCp {ν : ℂ} (hν : -1 / 2 < ν.re) : DifferentiableAt ℂ hankCp ν := by
  unfold hankCp
  have hG : DifferentiableAt ℂ (fun ν : ℂ => Gamma (ν + 1 / 2)) ν :=
    (Complex.differentiableAt_Gamma _ (fun m h => by
      have := congrArg re h; simp at this; norm_num at this
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])).comp ν (differentiableAt_id.add_const _)
  exact ((differentiableAt_const _).mul (by fun_prop)).div hG (Gamma_half_ne_zero hν)

theorem differentiableAt_hankCm {ν : ℂ} (hν : -1 / 2 < ν.re) : DifferentiableAt ℂ hankCm ν := by
  unfold hankCm
  have hG : DifferentiableAt ℂ (fun ν : ℂ => Gamma (ν + 1 / 2)) ν :=
    (Complex.differentiableAt_Gamma _ (fun m h => by
      have := congrArg re h; simp at this; norm_num at this
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])).comp ν (differentiableAt_id.add_const _)
  exact ((differentiableAt_const _).mul (by fun_prop)).div hG (Gamma_half_ne_zero hν)

theorem differentiableAt_hankW_nu {σ : ℝ} (hσ : |σ| ≤ 1) {ν : ℂ} (hν : -1 / 2 < ν.re) {z : ℂ}
    (hz : 0 < z.re) : DifferentiableAt ℂ (fun ν => hankW σ ν z) ν := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero (mem_slitPlane_of_hank_re hz)
  unfold hankW
  exact ((differentiableAt_id.const_cpow (Or.inl hz0)).mul (differentiableAt_const _)).mul
    (differentiableAt_hankLap_nu hσ hν hz)

theorem differentiable_hankelH1_nu {z : ℂ} (hz : z ≠ 0) : Differentiable ℂ (fun ν => hankelH1 ν z) :=
  fun ν => ((hasDerivAt_besselJ_order hz ν).add ((hasDerivAt_besselY_order hz ν).const_mul I)
    ).differentiableAt

theorem differentiable_hankelH2_nu {z : ℂ} (hz : z ≠ 0) : Differentiable ℂ (fun ν => hankelH2 ν z) :=
  fun ν => ((hasDerivAt_besselJ_order hz ν).sub ((hasDerivAt_besselY_order hz ν).const_mul I)
    ).differentiableAt

/-- **Laplace representation of the Hankel functions** (`ℜν > −½`, `ℜz > 0`):
`H⁽¹⁾_ν(z) = √(2/π) e^{−i(νπ/2+π/4)}/Γ(ν+½) · z^ν e^{iz} ∫₀^∞ s^{ν−½}(1 + is/2)^{ν−½} e^{−zs} ds`
and the conjugate formula for `H⁽²⁾_ν`. -/
theorem hankel_eq_lap {ν : ℂ} (hν : -1 / 2 < ν.re) {z : ℂ} (hz : 0 < z.re) :
    hankelH1 ν z = hankCp ν * hankW 1 ν z ∧ hankelH2 ν z = hankCm ν * hankW (-1) ν z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero (mem_slitPlane_of_hank_re hz)
  set U := {ν : ℂ | -1 / 2 < ν.re}
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt (r := -1 / 2)).isPreconnected
  have h1U : (1 : ℂ) ∈ U := by show -1 / 2 < (1 : ℂ).re; norm_num
  have hnear : {ν : ℂ | 1 / 2 < ν.re} ∈ 𝓝 (1 : ℂ) :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by show 1 / 2 < (1 : ℂ).re; norm_num)
  constructor
  · have hf : AnalyticOnNhd ℂ (fun ν => hankelH1 ν z) U :=
      ((differentiable_hankelH1_nu hz0).differentiableOn).analyticOnNhd hUo
    have hd : DifferentiableOn ℂ (fun ν => hankCp ν * hankW 1 ν z) U := fun ν hν =>
      ((differentiableAt_hankCp hν).mul
        (differentiableAt_hankW_nu (σ := 1) (by norm_num) hν hz)).differentiableWithinAt
    have hg : AnalyticOnNhd ℂ (fun ν => hankCp ν * hankW 1 ν z) U := hd.analyticOnNhd hUo
    exact hf.eqOn_of_preconnected_of_eventuallyEq hg hUc h1U
      (Filter.eventually_of_mem hnear fun ν hν => (hankel_eq_lap_of_gt_half hν hz).1) hν
  · have hf : AnalyticOnNhd ℂ (fun ν => hankelH2 ν z) U :=
      ((differentiable_hankelH2_nu hz0).differentiableOn).analyticOnNhd hUo
    have hd : DifferentiableOn ℂ (fun ν => hankCm ν * hankW (-1) ν z) U := fun ν hν =>
      ((differentiableAt_hankCm hν).mul
        (differentiableAt_hankW_nu (σ := -1) (by norm_num) hν hz)).differentiableWithinAt
    have hg : AnalyticOnNhd ℂ (fun ν => hankCm ν * hankW (-1) ν z) U := hd.analyticOnNhd hUo
    exact hf.eqOn_of_preconnected_of_eventuallyEq hg hUc h1U
      (Filter.eventually_of_mem hnear fun ν hν => (hankel_eq_lap_of_gt_half hν hz).2) hν

end Azurite.DLMF
