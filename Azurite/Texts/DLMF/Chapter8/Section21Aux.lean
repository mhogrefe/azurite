/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section21
public import Azurite.Texts.DLMF.Chapter5.Section9

@[expose] public section

/-!
# DLMF §8.21(vii), (viii): the auxiliary functions `f(a, z)`, `g(a, z)`

* **8.21.18**–**8.21.21** (`genAuxF`, `genAuxG`, `dlmf_8_21_20`, `dlmf_8_21_21`).
* `g(a, z) − σ i f(a, z) = e^{σiz} genTrig σ a z` (`genAux_eq_genTrig`).
* **8.21.22**, **8.21.23** (`dlmf_8_21_22`, `dlmf_8_21_23`): `ℜa < 1`, `|ph z| < π`, as limits of
  `∫_0^R`.
* **8.21.24**, **8.21.25** (`dlmf_8_21_24`, `dlmf_8_21_25`): `ℜz > 0`, every `a`, from
  `z^a ∫_0^∞ (1 − σit)^{a−1} e^{−zt} dt = σ i e^{σiz} genTrig σ a z` (`rot_integral`: the
  derivative of `t ↦ genTrig σ a (z(1 − σit))`).
* **8.21.26**, **8.21.27** (`dlmf_8_21_26`, `dlmf_8_21_27`): `|ph z| ≤ π − δ`, `|z| ≥ 1`, error
  at most a constant times the first neglected term.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat Interval

namespace Azurite.DLMF

/-- **DLMF 8.21.18**: `f(a, z) = si(a, z) cos z − ci(a, z) sin z`. -/
noncomputable def genAuxF (a z : ℂ) : ℂ := gensi a z * Complex.cos z - genci a z * Complex.sin z

/-- **DLMF 8.21.19**: `g(a, z) = si(a, z) sin z + ci(a, z) cos z`. -/
noncomputable def genAuxG (a z : ℂ) : ℂ := gensi a z * Complex.sin z + genci a z * Complex.cos z

/-- **DLMF 8.21.18**. -/
theorem dlmf_8_21_18 (a z : ℂ) :
    genAuxF a z = gensi a z * Complex.cos z - genci a z * Complex.sin z := rfl

/-- **DLMF 8.21.19**. -/
theorem dlmf_8_21_19 (a z : ℂ) :
    genAuxG a z = gensi a z * Complex.sin z + genci a z * Complex.cos z := rfl

/-- **DLMF 8.21.20**: `si(a, z) = f(a, z) cos z + g(a, z) sin z`. -/
theorem dlmf_8_21_20 (a z : ℂ) :
    gensi a z = genAuxF a z * Complex.cos z + genAuxG a z * Complex.sin z := by
  rw [genAuxF, genAuxG]
  linear_combination (-gensi a z) * Complex.sin_sq_add_cos_sq z

/-- **DLMF 8.21.21**: `ci(a, z) = −f(a, z) sin z + g(a, z) cos z`. -/
theorem dlmf_8_21_21 (a z : ℂ) :
    genci a z = -genAuxF a z * Complex.sin z + genAuxG a z * Complex.cos z := by
  rw [genAuxF, genAuxG]
  linear_combination (-genci a z) * Complex.sin_sq_add_cos_sq z

/-- `g(a, z) + i f(a, z) = e^{−iz} (ci + i si)`, `g(a, z) − i f(a, z) = e^{iz} (ci − i si)`. -/
theorem genAux_eq_genTrig (a z : ℂ) :
    cexp (-1 * I * z) * genTrig (-1) a z = genAuxG a z + I * genAuxF a z ∧
      cexp (1 * I * z) * genTrig 1 a z = genAuxG a z - I * genAuxF a z := by
  obtain ⟨h1, h2⟩ := genTrig_add_sub a z
  have e1 : cexp (-1 * I * z) = Complex.cos z - Complex.sin z * I := by
    rw [show (-1 : ℂ) * I * z = (-z) * I by ring, Complex.exp_mul_I, Complex.cos_neg,
      Complex.sin_neg]
    ring
  have e2 : cexp (1 * I * z) = Complex.cos z + Complex.sin z * I := by
    rw [show (1 : ℂ) * I * z = z * I by ring, Complex.exp_mul_I]
  rw [← h1, ← h2, e1, e2, genAuxF, genAuxG]
  constructor
  · linear_combination (-(Complex.sin z * gensi a z)) * I_sq
  · linear_combination (-(Complex.sin z * gensi a z)) * I_sq

/-! ### 8.21.22, 8.21.23 -/

theorem cpow_sub_one_eq_inv (u a : ℂ) : u ^ (a - 1) = (u ^ (1 - a))⁻¹ := by
  rw [← cpow_neg, neg_sub]

/-- **DLMF 8.21.22**: `f(a, z) = ∫_0^∞ sin t/(t + z)^{1−a} dt`, `ℜa < 1`, `|ph z| < π` (the limit
of `∫_0^R`). -/
theorem dlmf_8_21_22 {a : ℂ} (ha : a.re < 1) {z : ℂ} (hz : z ∈ slitPlane) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, Complex.sin t / ((t : ℂ) + z) ^ (1 - a)) atTop
      (𝓝 (genAuxF a z)) := by
  set Fn : ℂ → ℂ := fun u => gensi a u * Complex.cos z - genci a u * Complex.sin z with hFn
  have hd : ∀ u ∈ slitPlane, HasDerivAt Fn (-(u ^ (a - 1) * Complex.sin (u - z))) u := by
    intro u hu
    have h := ((hasDerivAt_gensi a hu).mul_const (Complex.cos z)).sub
      ((hasDerivAt_genci a hu).mul_const (Complex.sin z))
    refine h.congr_deriv ?_
    rw [Complex.sin_sub]; ring
  have hc : ContinuousOn (fun u : ℂ => -(u ^ (a - 1) * Complex.sin (u - z))) slitPlane :=
    ((continuousOn_cpow_const_slitPlane (a - 1)).mul
      (Complex.continuous_sin.comp (continuous_id.sub continuous_const)).continuousOn).neg
  have h0 : Tendsto (fun R : ℝ => Fn (z + R)) atTop (𝓝 0) := by
    simpa [hFn] using ((tendsto_gensi_ray ha z).mul_const (Complex.cos z)).sub
      ((tendsto_genci_ray ha z).mul_const (Complex.sin z))
  have h := (tendsto_const_nhds (x := genAuxF a z)).sub h0
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  have key := ray_integral_eq_sub hz hd hc hR
  rw [intervalIntegral.integral_neg] at key
  have e : ∫ t in (0 : ℝ)..R, Complex.sin t / ((t : ℂ) + z) ^ (1 - a) =
      ∫ s in (0 : ℝ)..R, (z + s) ^ (a - 1) * Complex.sin (z + s - z) := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [add_sub_cancel_left]
    rw [cpow_sub_one_eq_inv, add_comm z, div_eq_mul_inv, mul_comm]
  rw [e]
  have : Fn z = genAuxF a z := rfl
  linear_combination key - this

/-- **DLMF 8.21.23**: `g(a, z) = ∫_0^∞ cos t/(t + z)^{1−a} dt`, `ℜa < 1`, `|ph z| < π` (the limit
of `∫_0^R`). -/
theorem dlmf_8_21_23 {a : ℂ} (ha : a.re < 1) {z : ℂ} (hz : z ∈ slitPlane) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, Complex.cos t / ((t : ℂ) + z) ^ (1 - a)) atTop
      (𝓝 (genAuxG a z)) := by
  set Fn : ℂ → ℂ := fun u => gensi a u * Complex.sin z + genci a u * Complex.cos z with hFn
  have hd : ∀ u ∈ slitPlane, HasDerivAt Fn (-(u ^ (a - 1) * Complex.cos (u - z))) u := by
    intro u hu
    have h := ((hasDerivAt_gensi a hu).mul_const (Complex.sin z)).add
      ((hasDerivAt_genci a hu).mul_const (Complex.cos z))
    refine h.congr_deriv ?_
    rw [Complex.cos_sub]; ring
  have hc : ContinuousOn (fun u : ℂ => -(u ^ (a - 1) * Complex.cos (u - z))) slitPlane :=
    ((continuousOn_cpow_const_slitPlane (a - 1)).mul
      (Complex.continuous_cos.comp (continuous_id.sub continuous_const)).continuousOn).neg
  have h0 : Tendsto (fun R : ℝ => Fn (z + R)) atTop (𝓝 0) := by
    simpa [hFn] using ((tendsto_gensi_ray ha z).mul_const (Complex.sin z)).add
      ((tendsto_genci_ray ha z).mul_const (Complex.cos z))
  have h := (tendsto_const_nhds (x := genAuxG a z)).sub h0
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  have key := ray_integral_eq_sub hz hd hc hR
  rw [intervalIntegral.integral_neg] at key
  have e : ∫ t in (0 : ℝ)..R, Complex.cos t / ((t : ℂ) + z) ^ (1 - a) =
      ∫ s in (0 : ℝ)..R, (z + s) ^ (a - 1) * Complex.cos (z + s - z) := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [add_sub_cancel_left]
    rw [cpow_sub_one_eq_inv, add_comm z, div_eq_mul_inv, mul_comm]
  rw [e]
  have : Fn z = genAuxG a z := rfl
  linear_combination key - this

/-! ### 8.21.24, 8.21.25 -/

theorem rot_re {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) (t : ℝ) : (1 - σ * I * t).re = 1 := by
  rcases hσ with rfl | rfl <;> simp

theorem rot_ne_zero {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) (t : ℝ) : 1 - σ * I * t ≠ 0 := fun h => by
  have := rot_re hσ t
  rw [h] at this
  simp at this

theorem one_le_norm_rot {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) (t : ℝ) : 1 ≤ ‖1 - σ * I * t‖ := by
  have := Complex.re_le_norm (1 - σ * I * t)
  rwa [rot_re hσ] at this

theorem norm_rot_le {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) {t : ℝ} (ht : 0 ≤ t) :
    ‖1 - σ * I * t‖ ≤ 1 + t := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_mul, norm_mul_I hσ, one_mul, Complex.norm_real, Real.norm_of_nonneg ht]

theorem le_norm_rot {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) (t : ℝ) : t ≤ ‖1 - σ * I * t‖ := by
  have h := Complex.abs_im_le_norm (1 - σ * I * t)
  rcases hσ with rfl | rfl
  · have e : (1 - 1 * I * (t : ℂ)).im = -t := by simp
    rw [e, abs_neg] at h
    exact (le_abs_self t).trans h
  · have e : (1 - -1 * I * (t : ℂ)).im = t := by simp
    rw [e] at h
    exact (le_abs_self t).trans h

theorem abs_arg_rot_lt {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) (t : ℝ) : |arg (1 - σ * I * t)| < π / 2 :=
  Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by rw [rot_re hσ]; exact one_pos))

theorem arg_add_arg_rot_mem {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) {z : ℂ} (hz : 0 < z.re) (t : ℝ) :
    arg z + arg (1 - σ * I * t) ∈ Ioc (-π) π := by
  have h1 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hz))
  have h2 := abs_lt.1 (abs_arg_rot_lt hσ t)
  constructor <;> linarith

theorem arg_rot {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) {z : ℂ} (hz : 0 < z.re) (t : ℝ) :
    arg (z * (1 - σ * I * t)) = arg z + arg (1 - σ * I * t) :=
  Complex.arg_mul (fun h => by simp [h] at hz) (rot_ne_zero hσ t) (arg_add_arg_rot_mem hσ hz t)

theorem mem_slitPlane_rot {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) {z : ℂ} (hz : 0 < z.re) (t : ℝ) :
    z * (1 - σ * I * t) ∈ slitPlane := by
  rw [mem_slitPlane_iff_arg, arg_rot hσ hz]
  have h := arg_add_arg_rot_mem hσ hz t
  have h1 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hz))
  have h2 := abs_lt.1 (abs_arg_rot_lt hσ t)
  exact ⟨by linarith, mul_ne_zero (fun h => by simp [h] at hz) (rot_ne_zero hσ t)⟩

/-- `|ph(z(1 − σit)) + σπ/2| ≤ π` for `ℜz > 0`, `t ≥ 0`. -/
theorem abs_im_log_rot_le {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) {z : ℂ} (hz : 0 < z.re) {t : ℝ}
    (ht : 0 ≤ t) : |(log (z * (1 - σ * I * t)) + σ * (π / 2 * I)).im| ≤ π := by
  have h1 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hz))
  have h2 := abs_lt.1 (abs_arg_rot_lt hσ t)
  have harg := arg_rot hσ hz t
  rcases hσ with rfl | rfl
  · have h3 : arg (1 - 1 * I * t) ≤ 0 := by
      rcases ht.eq_or_lt with rfl | ht
      · simp
      · exact (Complex.arg_neg_iff.2 (by simpa using ht)).le
    rw [(im_log_add_half_pi _).1, harg, abs_le]
    constructor <;> linarith
  · have h3 : 0 ≤ arg (1 - -1 * I * t) := Complex.arg_nonneg_iff.2 (by simpa using ht)
    rw [(im_log_add_half_pi _).2, harg, abs_le]
    constructor <;> linarith

theorem one_add_rpow_le {m : ℝ} (hm : 0 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ m ≤ 2 ^ m * (1 + t ^ m) := by
  have h2 : (0 : ℝ) ≤ 2 ^ m := Real.rpow_nonneg (by norm_num) _
  have htm : 0 ≤ t ^ m := Real.rpow_nonneg ht _
  rcases le_total t 1 with h | h
  · calc (1 + t) ^ m ≤ 2 ^ m := Real.rpow_le_rpow (by linarith) (by linarith) hm
      _ ≤ 2 ^ m * (1 + t ^ m) := le_mul_of_one_le_right h2 (by linarith)
  · calc (1 + t) ^ m ≤ (2 * t) ^ m := Real.rpow_le_rpow (by linarith) (by linarith) hm
      _ = 2 ^ m * t ^ m := Real.mul_rpow (by norm_num) ht
      _ ≤ 2 ^ m * (1 + t ^ m) := mul_le_mul_of_nonneg_left (by linarith) h2

/-- `‖w‖^{ℜa−1} ≤ 2^m (1 + t^m)` for `1 ≤ ‖w‖ ≤ 1 + t`, `m = max (ℜa − 1) 0`. -/
theorem rpow_sub_one_le {x t r : ℝ} (hx : 1 ≤ x) (hxt : x ≤ 1 + t) (ht : 0 ≤ t) :
    x ^ r ≤ 2 ^ max r 0 * (1 + t ^ max r 0) :=
  calc x ^ r ≤ x ^ max r 0 := Real.rpow_le_rpow_of_exponent_le hx (le_max_left _ _)
    _ ≤ (1 + t) ^ max r 0 := Real.rpow_le_rpow (by linarith) hxt (le_max_right _ _)
    _ ≤ _ := one_add_rpow_le (le_max_right _ _) ht

theorem continuous_rot_cpow {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) (b : ℂ) :
    Continuous fun t : ℝ => (1 - σ * I * (t : ℂ)) ^ b :=
  continuous_iff_continuousAt.2 fun t =>
    (continuousAt_cpow_const (mem_slitPlane_iff.2 (Or.inl (by rw [rot_re hσ]; exact one_pos)))).comp
      (f := fun t : ℝ => 1 - σ * I * (t : ℂ)) (by fun_prop : Continuous _).continuousAt

theorem integrableOn_rot (a : ℂ) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => (1 - σ * I * (t : ℂ)) ^ (a - 1) * cexp (-(z * t))) (Ioi 0) := by
  set m := max (a.re - 1) 0 with hm
  have hm0 : 0 ≤ m := le_max_right _ _
  have I0 := integrableOn_rpow_mul_exp_neg_mul (s := 0) (by norm_num) hz
  have Im := integrableOn_rpow_mul_exp_neg_mul (s := m) (by linarith) hz
  refine ((I0.add Im).const_mul (Real.exp (π * |a.im|) * 2 ^ m)).mono' ?_ ?_
  · exact ((continuous_rot_cpow hσ (a - 1)).mul (by fun_prop)).aestronglyMeasurable
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
    have ht0 : (0 : ℝ) ≤ t := (show (0 : ℝ) < t from ht).le
    have h1 := norm_cpow_le_rpow (rot_ne_zero hσ t) (a - 1)
    simp only [sub_re, one_re, sub_im, one_im, sub_zero] at h1
    have h2 := rpow_sub_one_le (r := a.re - 1) (one_le_norm_rot hσ t) (norm_rot_le hσ ht0) ht0
    have he : ‖cexp (-(z * t))‖ = Real.exp (-(z.re * t)) := by
      rw [Complex.norm_exp]; simp
    rw [norm_mul, he]
    simp only [Pi.add_apply, Real.rpow_zero, one_mul]
    have hE : 0 < Real.exp (-(z.re * t)) := Real.exp_pos _
    have hP : 0 ≤ Real.exp (π * |a.im|) := (Real.exp_pos _).le
    calc ‖(1 - σ * I * (t : ℂ)) ^ (a - 1)‖ * Real.exp (-(z.re * t))
        ≤ (2 ^ m * (1 + t ^ m) * Real.exp (π * |a.im|)) * Real.exp (-(z.re * t)) :=
          mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_right h2 hP)) hE.le
      _ = _ := by ring

/-- `z^a ∫_0^∞ (1 − σit)^{a−1} e^{−zt} dt = σ i e^{σiz} genTrig σ a z`, `ℜz > 0`. -/
theorem rot_integral (a : ℂ) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) {z : ℂ} (hz : 0 < z.re) :
    z ^ a * ∫ t in Ioi (0 : ℝ), (1 - σ * I * (t : ℂ)) ^ (a - 1) * cexp (-(z * t)) =
      σ * I * (cexp (σ * I * z) * genTrig σ a z) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hsI := mul_I_mul_self hσ
  have hEE : cexp (σ * I * z) * cexp (-(σ * I * z)) = 1 := by rw [← Complex.exp_add]; simp
  set c : ℂ := σ * I * z ^ a * cexp (-(σ * I * z)) with hc
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => genTrig σ a (z * (1 - σ * I * (t : ℂ))))
      (c * ((1 - σ * I * (t : ℂ)) ^ (a - 1) * cexp (-(z * t)))) t := by
    intro t
    have hd : HasDerivAt (fun s : ℂ => z * (1 - σ * I * s)) (z * (-(σ * I * 1))) (t : ℂ) :=
      (((hasDerivAt_id (t : ℂ)).const_mul (σ * I)).const_sub 1).const_mul z
    have h := ((hasDerivAt_genTrig a hσ (mem_slitPlane_rot hσ hz t)).comp (t : ℂ) hd).comp_ofReal
    refine h.congr_deriv ?_
    have e1 : cexp (-(σ * I * (z * (1 - σ * I * (t : ℂ))))) =
        cexp (-(σ * I * z)) * cexp (-(z * t)) := by
      rw [← Complex.exp_add]
      congr 1
      linear_combination (z * (t : ℂ)) * hsI
    have e2 : (z * (1 - σ * I * (t : ℂ))) ^ (a - 1) =
        z ^ (a - 1) * (1 - σ * I * (t : ℂ)) ^ (a - 1) :=
      Complex.mul_cpow (arg_add_arg_rot_mem hσ hz t) _
    have e3 : z ^ a = z ^ (a - 1) * z := by
      rw [cpow_sub _ _ hz0, cpow_one, div_mul_cancel₀ _ hz0]
    rw [e1, e2, hc, e3]
    ring
  have hint := (integrableOn_rot a hσ hz).const_mul c
  have hlim : Tendsto (fun t : ℝ => genTrig σ a (z * (1 - σ * I * (t : ℂ)))) atTop (𝓝 0) := by
    obtain ⟨C, hC0, hC⟩ := norm_genTrig_le a
    set m := max (a.re - 1) 0 with hm
    have hm0 : 0 ≤ m := le_max_right _ _
    set K : ℝ := C * (‖z‖ ^ m * 2 ^ m) * ‖cexp (-(σ * I * z))‖ with hK
    have hB : Tendsto (fun t : ℝ => K * (t ^ (0 : ℝ) * Real.exp (-z.re * t) +
        t ^ m * Real.exp (-z.re * t))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 z.re hz).add
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero m z.re hz)).const_mul K
    refine squeeze_zero_norm' ?_ hB
    filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (1 / ‖z‖)] with t ht0 ht1
    have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have hw1 := one_le_norm_rot hσ t
    have hu : ‖z * (1 - σ * I * (t : ℂ))‖ = ‖z‖ * ‖1 - σ * I * (t : ℂ)‖ := norm_mul _ _
    have hu1 : 1 ≤ ‖z * (1 - σ * I * (t : ℂ))‖ := by
      rw [hu]
      have h1 : 1 ≤ ‖z‖ * t := by
        rw [div_le_iff₀ hzn] at ht1; linarith
      exact h1.trans (mul_le_mul_of_nonneg_left (le_norm_rot hσ t) hzn.le)
    refine (hC σ hσ _ hu1 (abs_im_log_rot_le hσ hz ht0)).trans ?_
    have e1 : cexp (-(σ * I * (z * (1 - σ * I * (t : ℂ))))) =
        cexp (-(σ * I * z)) * cexp (-(z * t)) := by
      rw [← Complex.exp_add]
      congr 1
      linear_combination (z * (t : ℂ)) * hsI
    have he : ‖cexp (-(z * t))‖ = Real.exp (-z.re * t) := by
      rw [Complex.norm_exp]; simp
    have hpow : ‖z * (1 - σ * I * (t : ℂ))‖ ^ (a.re - 1) ≤
        ‖z‖ ^ m * (2 ^ m * (1 + t ^ m)) := by
      calc ‖z * (1 - σ * I * (t : ℂ))‖ ^ (a.re - 1)
          ≤ ‖z * (1 - σ * I * (t : ℂ))‖ ^ m :=
            Real.rpow_le_rpow_of_exponent_le hu1 (le_max_left _ _)
        _ = ‖z‖ ^ m * ‖1 - σ * I * (t : ℂ)‖ ^ m := by
            rw [hu, Real.mul_rpow hzn.le (norm_nonneg _)]
        _ ≤ ‖z‖ ^ m * (2 ^ m * (1 + t ^ m)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hzn.le _)
            exact (Real.rpow_le_rpow (norm_nonneg _) (norm_rot_le hσ ht0) hm0).trans
              (one_add_rpow_le hm0 ht0)
    have hnE : ‖cexp (-(σ * I * (z * (1 - σ * I * (t : ℂ)))))‖ =
        ‖cexp (-(σ * I * z))‖ * Real.exp (-z.re * t) := by rw [e1, norm_mul, he]
    rw [hnE, Real.rpow_zero, one_mul]
    have hE : 0 ≤ Real.exp (-z.re * t) := (Real.exp_pos _).le
    have hN : 0 ≤ ‖cexp (-(σ * I * z))‖ := norm_nonneg _
    calc C * ‖z * (1 - σ * I * (t : ℂ))‖ ^ (a.re - 1) *
          (‖cexp (-(σ * I * z))‖ * Real.exp (-z.re * t))
        ≤ C * (‖z‖ ^ m * (2 ^ m * (1 + t ^ m))) *
          (‖cexp (-(σ * I * z))‖ * Real.exp (-z.re * t)) := by
          gcongr
      _ = K * (Real.exp (-z.re * t) + t ^ m * Real.exp (-z.re * t)) := by rw [hK]; ring
  have key := integral_Ioi_of_hasDerivAt_of_tendsto
    (hderiv 0).continuousAt.continuousWithinAt (fun t _ => hderiv t) hint hlim
  rw [integral_const_mul] at key
  simp only [ofReal_zero, mul_zero, sub_zero, mul_one, zero_sub] at key
  rw [hc] at key
  linear_combination (-(σ * I * cexp (σ * I * z))) * key +
    (z ^ a * ∫ t in Ioi (0 : ℝ), (1 - σ * I * (t : ℂ)) ^ (a - 1) * cexp (-(z * t))) * hsI +
    (z ^ a * (∫ t in Ioi (0 : ℝ), (1 - σ * I * (t : ℂ)) ^ (a - 1) * cexp (-(z * t))) *
      (σ * I * (σ * I))) * hEE

theorem rot_integral_pair (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    z ^ a * ∫ t in Ioi (0 : ℝ), (1 + I * (t : ℂ)) ^ (a - 1) * cexp (-(z * t)) =
        genAuxF a z - I * genAuxG a z ∧
      z ^ a * ∫ t in Ioi (0 : ℝ), (1 - I * (t : ℂ)) ^ (a - 1) * cexp (-(z * t)) =
        genAuxF a z + I * genAuxG a z := by
  have r1 := rot_integral a (Or.inr rfl) hz
  have r2 := rot_integral a (Or.inl rfl) hz
  obtain ⟨g1, g2⟩ := genAux_eq_genTrig a z
  rw [g1] at r1
  rw [g2] at r2
  have e1 : ∀ t : ℝ, (1 : ℂ) - -1 * I * t = 1 + I * t := fun t => by ring
  have e2 : ∀ t : ℝ, (1 : ℂ) - 1 * I * t = 1 - I * t := fun t => by ring
  simp only [e1] at r1
  simp only [e2] at r2
  constructor
  · rw [r1]; linear_combination (-genAuxF a z) * I_sq
  · rw [r2]; linear_combination (-genAuxF a z) * I_sq

/-- **DLMF 8.21.24**: `f(a, z) = (z^a/2) ∫_0^∞ ((1 + it)^{a−1} + (1 − it)^{a−1}) e^{−zt} dt`,
`|ph z| < π/2`. -/
theorem dlmf_8_21_24 (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    genAuxF a z = z ^ a / 2 * ∫ t in Ioi (0 : ℝ),
      ((1 + I * (t : ℂ)) ^ (a - 1) + (1 - I * (t : ℂ)) ^ (a - 1)) * cexp (-(z * t)) := by
  obtain ⟨r1, r2⟩ := rot_integral_pair a hz
  have i1 := integrableOn_rot a (Or.inr rfl) hz
  have i2 := integrableOn_rot a (Or.inl rfl) hz
  have e1 : ∀ t : ℝ, (1 : ℂ) - -1 * I * t = 1 + I * t := fun t => by ring
  have e2 : ∀ t : ℝ, (1 : ℂ) - 1 * I * t = 1 - I * t := fun t => by ring
  simp only [e1] at i1
  simp only [e2] at i2
  simp only [add_mul]
  rw [integral_add i1 i2]
  linear_combination (-(1 / 2 : ℂ)) * r1 - (1 / 2 : ℂ) * r2

/-- **DLMF 8.21.25**: `g(a, z) = (z^a/(2i)) ∫_0^∞ ((1 − it)^{a−1} − (1 + it)^{a−1}) e^{−zt} dt`,
`|ph z| < π/2`. -/
theorem dlmf_8_21_25 (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    genAuxG a z = z ^ a / (2 * I) * ∫ t in Ioi (0 : ℝ),
      ((1 - I * (t : ℂ)) ^ (a - 1) - (1 + I * (t : ℂ)) ^ (a - 1)) * cexp (-(z * t)) := by
  obtain ⟨r1, r2⟩ := rot_integral_pair a hz
  have i1 := integrableOn_rot a (Or.inr rfl) hz
  have i2 := integrableOn_rot a (Or.inl rfl) hz
  have e1 : ∀ t : ℝ, (1 : ℂ) - -1 * I * t = 1 + I * t := fun t => by ring
  have e2 : ∀ t : ℝ, (1 : ℂ) - 1 * I * t = 1 - I * t := fun t => by ring
  simp only [e1] at i1
  simp only [e2] at i2
  simp only [sub_mul]
  rw [integral_sub i2 i1, div_mul_eq_mul_div, eq_div_iff (by simp : (2 : ℂ) * I ≠ 0)]
  linear_combination r1 - r2

/-! ### 8.21.26, 8.21.27 -/

theorem neg_I_pow_two_mul (k : ℕ) : (-I) ^ (2 * k) = (-1) ^ k := by
  rw [pow_mul, neg_sq, I_sq]

theorem sum_range_two_mul_add (c : ℕ → ℂ) (m : ℕ) :
    ∑ s ∈ Finset.range (2 * m), ((-I) ^ s + I ^ s) * c s =
      ∑ k ∈ Finset.range m, 2 * (-1) ^ k * c (2 * k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, pow_succ (-I) (2 * m), pow_succ I (2 * m), neg_I_pow_two_mul,
      I_pow_two_mul]
    ring

theorem sum_range_two_mul_sub (c : ℕ → ℂ) (m : ℕ) :
    ∑ s ∈ Finset.range (2 * m), ((-I) ^ s - I ^ s) * c s =
      ∑ k ∈ Finset.range m, -(2 * I) * (-1) ^ k * c (2 * k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, pow_succ (-I) (2 * m), pow_succ I (2 * m), neg_I_pow_two_mul,
      I_pow_two_mul]
    ring

theorem abs_im_log_add_le {δ : ℝ} {z : ℂ} (hz : |arg z| ≤ π - δ) {σ : ℂ}
    (hσ : σ = 1 ∨ σ = -1) : |(log z + σ * (π / 2 * I)).im| ≤ 3 * π / 2 - δ := by
  have h := abs_le.1 hz
  rcases hσ with rfl | rfl
  · rw [(im_log_add_half_pi z).1, abs_le]; constructor <;> linarith [Real.pi_pos]
  · rw [(im_log_add_half_pi z).2, abs_le]; constructor <;> linarith [Real.pi_pos]

theorem norm_cpow_div_pow_succ {z : ℂ} (hz : z ≠ 0) (a : ℂ) (n : ℕ) :
    ‖z ^ a‖ / ‖z‖ ^ (n + 1) = ‖z ^ (a - 1)‖ / ‖z‖ ^ n := by
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  rw [show z ^ a = z ^ (a - 1) * z by rw [cpow_sub _ _ hz, cpow_one, div_mul_cancel₀ _ hz],
    norm_mul, pow_succ]
  field_simp

theorem cpow_mul_I_div {z : ℂ} (hz : z ≠ 0) (a : ℂ) : z ^ a * (I / z) = z ^ (a - 1) * I := by
  rw [cpow_sub _ _ hz, cpow_one]
  field_simp

/-- **DLMF 8.21.26**: `f(a, z) ∼ z^{a−1} ∑_{k≥0} (−1)ᵏ (1 − a)_{2k}/z^{2k}` as `z → ∞` in
`|ph z| ≤ π − δ`: after `m` terms the error is at most `C |z^{a−1}|/|z|^{2m}` for `|z| ≥ 1`. -/
theorem dlmf_8_21_26 (a : ℂ) (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π) :
    ∃ C : ℝ, ∀ z : ℂ, 1 ≤ ‖z‖ → |arg z| ≤ π - δ →
      ‖genAuxF a z - z ^ (a - 1) * ∑ k ∈ Finset.range m,
          (-1) ^ k * (ascPochhammer ℂ (2 * k)).eval (1 - a) / z ^ (2 * k)‖ ≤
        C * ‖z ^ (a - 1)‖ / ‖z‖ ^ (2 * m) := by
  obtain ⟨C, hC0, hC⟩ := genTrig_expansion a (2 * m) hδ hδ'
  refine ⟨C, fun z hz1 harg => ?_⟩
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz1; linarith
  have h1 := hC (-1) (Or.inr rfl) z hz1 (abs_im_log_add_le harg (Or.inr rfl))
  have h2 := hC 1 (Or.inl rfl) z hz1 (abs_im_log_add_le harg (Or.inl rfl))
  obtain ⟨g1, g2⟩ := genAux_eq_genTrig a z
  rw [g1] at h1
  rw [g2] at h2
  set c : ℕ → ℂ := fun s => (ascPochhammer ℂ s).eval (1 - a) / z ^ s with hc
  set S1 := ∑ s ∈ Finset.range (2 * m), (-1 * I) ^ s * (ascPochhammer ℂ s).eval (1 - a) / z ^ s
    with hS1
  set S2 := ∑ s ∈ Finset.range (2 * m), (1 * I) ^ s * (ascPochhammer ℂ s).eval (1 - a) / z ^ s
    with hS2
  set S := ∑ k ∈ Finset.range m,
    (-1) ^ k * (ascPochhammer ℂ (2 * k)).eval (1 - a) / z ^ (2 * k) with hS
  have s1 : S1 + S2 = 2 * S := by
    rw [hS1, hS2, hS, ← Finset.sum_add_distrib, Finset.mul_sum]
    have e : ∀ s : ℕ, (-1 * I) ^ s * (ascPochhammer ℂ s).eval (1 - a) / z ^ s +
        (1 * I) ^ s * (ascPochhammer ℂ s).eval (1 - a) / z ^ s = ((-I) ^ s + I ^ s) * c s :=
      fun s => by simp only [hc]; rw [neg_one_mul, one_mul]; ring
    simp only [e]
    rw [sum_range_two_mul_add c m]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hc]; ring
  have hq := cpow_mul_I_div hz0 a
  have key : genAuxF a z - z ^ (a - 1) * S =
      ((genAuxG a z + I * genAuxF a z - z ^ a * (-(-1 * I) / z) * S1) -
        (genAuxG a z - I * genAuxF a z - z ^ a * (-(1 * I) / z) * S2)) / (2 * I) := by
    rw [eq_div_iff (by simp : (2 : ℂ) * I ≠ 0)]
    linear_combination (S1 + S2) * hq + (z ^ (a - 1) * I) * s1
  have hn : ‖(2 : ℂ) * I‖ = 2 := by simp
  have e := norm_cpow_div_pow_succ hz0 a (2 * m)
  have e' : C * ‖z ^ a‖ / ‖z‖ ^ (2 * m + 1) = C * ‖z ^ (a - 1)‖ / ‖z‖ ^ (2 * m) := by
    rw [mul_div_assoc, e, mul_div_assoc]
  rw [e'] at h1 h2
  rw [key, norm_div, hn, div_le_iff₀ (by norm_num)]
  refine (norm_sub_le _ _).trans ?_
  linarith

/-- **DLMF 8.21.27**: `g(a, z) ∼ z^{a−1} ∑_{k≥0} (−1)ᵏ (1 − a)_{2k+1}/z^{2k+1}` as `z → ∞` in
`|ph z| ≤ π − δ`: after `m` terms the error is at most `C |z^{a−1}|/|z|^{2m+1}` for `|z| ≥ 1`. -/
theorem dlmf_8_21_27 (a : ℂ) (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π) :
    ∃ C : ℝ, ∀ z : ℂ, 1 ≤ ‖z‖ → |arg z| ≤ π - δ →
      ‖genAuxG a z - z ^ (a - 1) * ∑ k ∈ Finset.range m,
          (-1) ^ k * (ascPochhammer ℂ (2 * k + 1)).eval (1 - a) / z ^ (2 * k + 1)‖ ≤
        C * ‖z ^ (a - 1)‖ / ‖z‖ ^ (2 * m + 1) := by
  obtain ⟨C, hC0, hC⟩ := genTrig_expansion a (2 * m + 1) hδ hδ'
  refine ⟨C, fun z hz1 harg => ?_⟩
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz1; linarith
  have h1 := hC (-1) (Or.inr rfl) z hz1 (abs_im_log_add_le harg (Or.inr rfl))
  have h2 := hC 1 (Or.inl rfl) z hz1 (abs_im_log_add_le harg (Or.inl rfl))
  obtain ⟨g1, g2⟩ := genAux_eq_genTrig a z
  rw [g1] at h1
  rw [g2] at h2
  set c : ℕ → ℂ := fun s => (ascPochhammer ℂ s).eval (1 - a) / z ^ s with hc
  set S1 := ∑ s ∈ Finset.range (2 * m + 1),
    (-1 * I) ^ s * (ascPochhammer ℂ s).eval (1 - a) / z ^ s with hS1
  set S2 := ∑ s ∈ Finset.range (2 * m + 1),
    (1 * I) ^ s * (ascPochhammer ℂ s).eval (1 - a) / z ^ s with hS2
  set S := ∑ k ∈ Finset.range m,
    (-1) ^ k * (ascPochhammer ℂ (2 * k + 1)).eval (1 - a) / z ^ (2 * k + 1) with hS
  have s1 : S1 - S2 = -(2 * I) * S := by
    rw [hS1, hS2, hS, ← Finset.sum_sub_distrib, Finset.mul_sum]
    have e : ∀ s : ℕ, (-1 * I) ^ s * (ascPochhammer ℂ s).eval (1 - a) / z ^ s -
        (1 * I) ^ s * (ascPochhammer ℂ s).eval (1 - a) / z ^ s = ((-I) ^ s - I ^ s) * c s :=
      fun s => by simp only [hc]; rw [neg_one_mul, one_mul]; ring
    simp only [e]
    rw [Finset.sum_range_succ, sum_range_two_mul_sub c m, neg_I_pow_two_mul, I_pow_two_mul,
      sub_self, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hc]; ring
  have hq := cpow_mul_I_div hz0 a
  have key : genAuxG a z - z ^ (a - 1) * S =
      ((genAuxG a z + I * genAuxF a z - z ^ a * (-(-1 * I) / z) * S1) +
        (genAuxG a z - I * genAuxF a z - z ^ a * (-(1 * I) / z) * S2)) / 2 := by
    linear_combination ((S1 - S2) / 2) * hq + (z ^ (a - 1) * I / 2) * s1 -
      (z ^ (a - 1) * S) * I_sq
  have e := norm_cpow_div_pow_succ hz0 a (2 * m + 1)
  have e' : C * ‖z ^ a‖ / ‖z‖ ^ (2 * m + 1 + 1) = C * ‖z ^ (a - 1)‖ / ‖z‖ ^ (2 * m + 1) := by
    rw [mul_div_assoc, e, mul_div_assoc]
  rw [e'] at h1 h2
  rw [key, norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
  refine (norm_add_le _ _).trans ?_
  linarith

end Azurite.DLMF
