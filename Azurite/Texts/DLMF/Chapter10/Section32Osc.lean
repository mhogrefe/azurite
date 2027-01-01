/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section32

@[expose] public section

/-!
# DLMF §10.32(i): 10.32.6, 10.32.7

`2K_ν(x) = ∫_ℝ e^{−x cosh t − νt} dt` is moved by Cauchy's theorem to the line `ℑt = −½π`
(`mehlerK_rect`), where `e^{−x cosh}` becomes `e^{ix sinh t}`; the vertical sides vanish when `|ℜν| < 1`
(`norm_mehlerK_side_le`, Jordan's inequality). The even and odd parts are 10.32.7; 10.32.6 is `ν = 0`,
and `u = sinh t`. The integrals converge conditionally: they are limits of `∫₀^R`.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real

namespace Azurite.DLMF

theorem sommerF_I_mul (x : ℝ) (ν : ℂ) (t : ℝ) :
    sommerF (I * x) ν t = cexp (I * (x * Real.sinh t) - ν * t) := by
  rw [sommerF, ← ofReal_sinh]; congr 1; ring

theorem sommerF_I_mul_add (x : ℝ) (ν : ℂ) (t : ℝ) :
    sommerF (I * x) ν (t + (π / 2 : ℝ) * I) =
      cexp (-(ν * π * I / 2)) * cexp (-((x : ℂ) * Real.cosh t) - ν * t) := by
  rw [sommerF_add_pi_div_two]; congr 2; linear_combination (x * Real.cosh t : ℂ) * I_sq

theorem mehlerK_rect (x : ℝ) (ν : ℂ) (R : ℝ) :
    ∫ t in (-R)..R, sommerF (I * x) ν t =
      (∫ t in (-R)..R, sommerF (I * x) ν (t + (π / 2 : ℝ) * I)) -
        I * (∫ y in (0 : ℝ)..(π / 2), sommerF (I * x) ν ((R : ℝ) + y * I)) +
        I * ∫ y in (0 : ℝ)..(π / 2), sommerF (I * x) ν ((-R : ℝ) + y * I) := by
  have h := integral_boundary_rect_eq_zero_of_differentiableOn (sommerF (I * x) ν)
    ((-R : ℝ) : ℂ) ((R : ℂ) + ((π / 2 : ℝ) : ℂ) * I) (differentiable_sommerF _ _).differentiableOn
  simp only [ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, add_re, add_im, mul_zero,
    zero_mul, sub_zero, mul_one, add_zero, zero_add, ofReal_zero, smul_eq_mul] at h
  linear_combination h

theorem integral_exp_neg_mul_le {A : ℝ} (hA : 0 < A) (b : ℝ) :
    ∫ y in (0 : ℝ)..b, Real.exp (-(A * y)) ≤ 1 / A := by
  have hd : ∀ y ∈ uIcc (0 : ℝ) b, HasDerivAt (fun y => -(1 / A) * Real.exp (-(A * y)))
      (Real.exp (-(A * y))) y := fun y _ => by
    have := (((hasDerivAt_id y).const_mul A).neg.exp).const_mul (-(1 / A))
    refine this.congr_deriv ?_
    simp only [id, Pi.neg_apply]; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have := mul_pos (one_div_pos.2 hA) (Real.exp_pos (-(A * b)))
  simp only [mul_zero, neg_zero, Real.exp_zero]
  linarith

theorem norm_mehlerK_side_le {x : ℝ} (hx : 0 < x) (ν : ℂ) (s : ℝ) :
    ‖∫ y in (0 : ℝ)..(π / 2), sommerF (I * x) ν ((s : ℝ) + y * I)‖ ≤
      Real.exp (|ν.im| * π) * (π / x) * Real.exp (-((1 - |ν.re|) * |s|)) := by
  have hπ := Real.pi_pos
  set A := 2 / π * (x * Real.cosh s) with hA
  have hA0 : 0 < A := by have := Real.cosh_pos s; positivity
  have h1 : ‖∫ y in (0 : ℝ)..(π / 2), sommerF (I * x) ν ((s : ℝ) + y * I)‖ ≤
      ∫ y in (0 : ℝ)..(π / 2), Real.exp (|ν.re| * |s| + |ν.im| * π) * Real.exp (-(A * y)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by positivity) (Eventually.of_forall
      fun y hy => ?_) (by apply Continuous.intervalIntegrable; fun_prop)
    rw [norm_sommerF, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have e1 : (I * (x : ℂ)).re = 0 := by simp
    have e2 : (I * (x : ℂ)).im = x := by simp
    rw [e1, e2]
    have h1 : -(ν.re * s) ≤ |ν.re| * |s| := by rw [← abs_mul]; exact neg_le_abs _
    have h2 : ν.im * y ≤ |ν.im| * π := by
      have hyπ : y ≤ π := by linarith [hy.2]
      calc ν.im * y ≤ |ν.im| * y := mul_le_mul_of_nonneg_right (le_abs_self _) hy.1.le
        _ ≤ |ν.im| * π := mul_le_mul_of_nonneg_left hyπ (abs_nonneg _)
    have h3 : A * y ≤ x * Real.cosh s * Real.sin y := by
      have := mul_le_mul_of_nonneg_left (Real.mul_le_sin hy.1.le hy.2)
        (mul_pos hx (Real.cosh_pos s)).le
      calc A * y = x * Real.cosh s * (2 / π * y) := by rw [hA]; ring
        _ ≤ _ := this
    linarith
  refine h1.trans ?_
  rw [intervalIntegral.integral_const_mul]
  have h2 := integral_exp_neg_mul_le hA0 (π / 2)
  have h3 : 1 / A ≤ π / x * Real.exp (-|s|) := by
    have hc : Real.exp |s| / 2 ≤ Real.cosh s := by
      rw [← Real.cosh_abs, Real.cosh_eq]; linarith [Real.exp_pos (-|s|)]
    have hE := Real.exp_pos |s|
    rw [hA, Real.exp_neg, div_le_iff₀ hA0]
    have : π / x * (Real.exp |s|)⁻¹ * (2 / π * (x * Real.cosh s)) = Real.cosh s * 2 / Real.exp |s| := by
      field_simp
    rw [this, le_div_iff₀ hE]; linarith
  calc _ ≤ Real.exp (|ν.re| * |s| + |ν.im| * π) * (π / x * Real.exp (-|s|)) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (Real.exp_pos _).le
    _ = _ := by
        rw [Real.exp_add, show -((1 - |ν.re|) * |s|) = |ν.re| * |s| + -|s| by ring, Real.exp_add]; ring

/-- `∫_{−R}^R e^{ix sinh t − νt} dt → 2e^{−½νπi}K_ν(x)`, `|ℜν| < 1`. -/
theorem tendsto_integral_exp_sinh {x : ℝ} (hx : 0 < x) {ν : ℂ} (hν : |ν.re| < 1) :
    Tendsto (fun R : ℝ => ∫ t in (-R)..R, cexp (I * (x * Real.sinh t) - ν * t)) atTop
      (𝓝 (2 * cexp (-(ν * π * I / 2)) * besselK ν x)) := by
  have hx' : 0 < (x : ℂ).re := by simpa using hx
  have hside : ∀ σ : ℝ, |σ| = 1 → Tendsto (fun R : ℝ => ∫ y in (0 : ℝ)..(π / 2),
      sommerF (I * x) ν ((σ * R : ℝ) + y * I)) atTop (𝓝 0) := fun σ hσ => by
    have h1 : Tendsto (fun R : ℝ => (1 - |ν.re|) * R) atTop atTop :=
      tendsto_id.const_mul_atTop (by linarith)
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul
      (Real.exp (|ν.im| * π) * (π / x))
    rw [mul_zero] at h2
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_ge_atTop 0] with R hR
    have := norm_mehlerK_side_le hx ν (σ * R)
    rwa [abs_mul, hσ, one_mul, abs_of_nonneg hR] at this
  have hs1 := hside 1 (by norm_num)
  have hs2 := hside (-1) (by norm_num)
  simp only [one_mul, neg_one_mul] at hs1 hs2
  have hm : Tendsto (fun R : ℝ => ∫ t in (-R)..R, sommerF (I * x) ν (t + (π / 2 : ℝ) * I)) atTop
      (𝓝 (cexp (-(ν * π * I / 2)) * ∫ t : ℝ, cexp (-((x : ℂ) * Real.cosh t) - ν * t))) := by
    simp_rw [sommerF_I_mul_add, intervalIntegral.integral_const_mul]
    exact (intervalIntegral_tendsto_integral (integrable_besselK_integrand ν hx')
      tendsto_neg_atTop_atBot tendsto_id).const_mul _
  have h := (hm.sub (hs1.const_mul I)).add (hs2.const_mul I)
  rw [mul_zero, sub_zero, add_zero] at h
  have hK := besselK_eq_integral ν hx'
  rw [show 2 * cexp (-(ν * π * I / 2)) * besselK ν x =
    cexp (-(ν * π * I / 2)) * ∫ t : ℝ, cexp (-((x : ℂ) * Real.cosh t) - ν * t) by rw [hK]; ring]
  refine h.congr fun R => ?_
  rw [← mehlerK_rect]
  exact intervalIntegral.integral_congr fun t _ => sommerF_I_mul x ν t

theorem intervalIntegral_symm_eq {f : ℝ → ℂ} (hf : Continuous f) (R : ℝ) :
    ∫ t in (-R)..R, f t = ∫ t in (0 : ℝ)..R, (f t + f (-t)) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _), intervalIntegral.integral_add (g := fun t => f (-t)) (hf.intervalIntegrable _ _)
    ((hf.comp continuous_neg).intervalIntegrable _ _)]
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R) f
  rw [neg_zero] at h
  rw [h]; ring

/-- 10.32.7 without the divisions: `∫₀^R cos(x sinh t) cosh(νt) dt → cos(½νπ)K_ν(x)` and
`∫₀^R sin(x sinh t) sinh(νt) dt → sin(½νπ)K_ν(x)`. -/
theorem tendsto_integral_cos_sinh {x : ℝ} (hx : 0 < x) {ν : ℂ} (hν : |ν.re| < 1) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, Complex.cos (x * Real.sinh t) * Complex.cosh (ν * t))
      atTop (𝓝 (Complex.cos (ν * π / 2) * besselK ν x)) ∧
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, Complex.sin (x * Real.sinh t) * Complex.sinh (ν * t))
      atTop (𝓝 (Complex.sin (ν * π / 2) * besselK ν x)) := by
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have h1 := tendsto_integral_exp_sinh hx hν
  have h2 := tendsto_integral_exp_sinh hx (ν := -ν) (by simpa using hν)
  rw [dlmf_10_27_3 ν hxc] at h2
  have hc : ∀ μ : ℂ, Continuous fun t : ℝ => cexp (I * (x * Real.sinh t) - μ * t) := fun μ => by
    fun_prop
  simp only [intervalIntegral_symm_eq (hc _)] at h1 h2
  have hi : ∀ μ : ℂ, ∀ R : ℝ, IntervalIntegrable (fun t : ℝ => cexp (I * (x * Real.sinh t) - μ * t) +
      cexp (I * (x * Real.sinh (-t)) - μ * ((-t : ℝ) : ℂ))) volume 0 R := fun μ R => by
    apply Continuous.intervalIntegrable; fun_prop
  have e1 : cexp (-(ν * π * I / 2)) = Complex.cos (ν * π / 2) - Complex.sin (ν * π / 2) * I := by
    rw [show -(ν * π * I / 2) = -(ν * π / 2) * I by ring, exp_mul_I, Complex.cos_neg,
      Complex.sin_neg]; ring
  have e2 : cexp (-(-ν * π * I / 2)) = Complex.cos (ν * π / 2) + Complex.sin (ν * π / 2) * I := by
    rw [show -(-ν * π * I / 2) = (ν * π / 2) * I by ring, exp_mul_I]
  rw [e1] at h1
  rw [e2] at h2
  have hexp : ∀ (a b : ℂ), cexp (a - b) = cexp a * cexp (-b) := fun a b => by
    rw [sub_eq_add_neg, Complex.exp_add]
  constructor
  · have h := (h1.add h2).const_mul (1 / 4)
    refine (h.congr fun R => ?_).trans (le_of_eq (congrArg 𝓝 (by ring)))
    rw [← intervalIntegral.integral_add (hi _ R) (hi _ R), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Real.sinh_neg, ofReal_neg, hexp, Complex.cos, Complex.cosh, mul_neg, neg_mul, neg_neg]
    rw [mul_comm I (x * (Real.sinh t : ℂ))]
    ring
  · have h := (h1.sub h2).const_mul (I / 4)
    refine (h.congr fun R => ?_).trans (le_of_eq (congrArg 𝓝 ?_))
    · rw [← intervalIntegral.integral_sub (hi _ R) (hi _ R), ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [Real.sinh_neg, ofReal_neg, hexp, Complex.sin, Complex.sinh, mul_neg, neg_mul, neg_neg]
      rw [mul_comm I (x * (Real.sinh t : ℂ))]
      ring
    · linear_combination (-(Complex.sin (ν * π / 2) * besselK ν x)) * I_sq

theorem cos_half_mul_pi_ne_zero {ν : ℂ} (hν : |ν.re| < 1) : Complex.cos (ν * π / 2) ≠ 0 := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [Ne, Complex.cos_eq_zero_iff]
  rintro ⟨k, hk⟩
  have h : ν = ((2 * k + 1 : ℤ) : ℂ) := by
    push_cast; field_simp at hk; linear_combination hk
  rw [h, intCast_re, ← Int.cast_abs] at hν
  have h1 : |2 * k + 1| < 1 := by exact_mod_cast hν
  rw [abs_lt] at h1; omega

theorem sin_half_mul_pi_ne_zero {ν : ℂ} (hν : |ν.re| < 1) (h0 : ν ≠ 0) :
    Complex.sin (ν * π / 2) ≠ 0 := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [Ne, Complex.sin_eq_zero_iff]
  rintro ⟨k, hk⟩
  have h : ν = ((2 * k : ℤ) : ℂ) := by
    push_cast; field_simp at hk; linear_combination hk
  have h2 := hν
  rw [h, intCast_re, ← Int.cast_abs] at h2
  have h1 : |2 * k| < 1 := by exact_mod_cast h2
  rw [abs_lt] at h1
  exact h0 (by rw [h, show 2 * k = 0 by omega]; simp)

/-- **DLMF 10.32.7**, first form: for `|ℜν| < 1`, `x > 0`,
`K_ν(x) = sec(½νπ)∫₀^∞ cos(x sinh t) cosh(νt) dt` (limit of `∫₀^R`). -/
theorem dlmf_10_32_7_cos {x : ℝ} (hx : 0 < x) {ν : ℂ} (hν : |ν.re| < 1) :
    Tendsto (fun R : ℝ => 1 / Complex.cos (ν * π / 2) *
      ∫ t in (0 : ℝ)..R, Complex.cos (x * Real.sinh t) * Complex.cosh (ν * t)) atTop
      (𝓝 (besselK ν x)) := by
  have h0 := cos_half_mul_pi_ne_zero hν
  refine ((tendsto_integral_cos_sinh hx hν).1.const_mul (1 / Complex.cos (ν * π / 2))).trans
    (le_of_eq (congrArg 𝓝 ?_))
  field_simp

/-- **DLMF 10.32.7**, second form: for `|ℜν| < 1`, `ν ≠ 0`, `x > 0`,
`K_ν(x) = csc(½νπ)∫₀^∞ sin(x sinh t) sinh(νt) dt` (limit of `∫₀^R`). -/
theorem dlmf_10_32_7_sin {x : ℝ} (hx : 0 < x) {ν : ℂ} (hν : |ν.re| < 1) (hν0 : ν ≠ 0) :
    Tendsto (fun R : ℝ => 1 / Complex.sin (ν * π / 2) *
      ∫ t in (0 : ℝ)..R, Complex.sin (x * Real.sinh t) * Complex.sinh (ν * t)) atTop
      (𝓝 (besselK ν x)) := by
  have h0 := sin_half_mul_pi_ne_zero hν hν0
  refine ((tendsto_integral_cos_sinh hx hν).2.const_mul (1 / Complex.sin (ν * π / 2))).trans
    (le_of_eq (congrArg 𝓝 ?_))
  field_simp

theorem tendsto_arsinh_atTop' : Tendsto Real.arsinh atTop atTop :=
  Real.sinhOrderIso.symm.tendsto_atTop

/-- **DLMF 10.32.6**: for `x > 0`,
`K₀(x) = ∫₀^∞ cos(x sinh t) dt = ∫₀^∞ cos(xt)/(t² + 1)^{1/2} dt` (limits of `∫₀^R`). -/
theorem dlmf_10_32_6 {x : ℝ} (hx : 0 < x) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, Complex.cos (x * Real.sinh t)) atTop (𝓝 (besselK 0 x)) ∧
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, Complex.cos (x * t) / ((√(t ^ 2 + 1) : ℝ) : ℂ)) atTop
      (𝓝 (besselK 0 x)) := by
  have h1 : Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, Complex.cos (x * Real.sinh t)) atTop
      (𝓝 (besselK 0 x)) := by simpa using dlmf_10_32_7_cos hx (ν := 0) (by simp)
  refine ⟨h1, (h1.comp tendsto_arsinh_atTop').congr fun R => ?_⟩
  have hpos : ∀ t : ℝ, 0 < √(t ^ 2 + 1) := fun t => Real.sqrt_pos.2 (by positivity)
  have hg : Continuous fun t : ℝ => Complex.cos (x * t) / ((√(t ^ 2 + 1) : ℝ) : ℂ) :=
    (by fun_prop : Continuous fun t : ℝ => Complex.cos (x * t)).div
      (continuous_ofReal.comp (by fun_prop)) fun t => ofReal_ne_zero.2 (hpos t).ne'
  have h := intervalIntegral.integral_deriv_smul_comp'' (a := 0) (b := Real.arsinh R)
    (f := Real.sinh) (f' := Real.cosh) (g := fun t : ℝ => Complex.cos (x * t) / ((√(t ^ 2 + 1) : ℝ) : ℂ))
    Real.continuous_sinh.continuousOn (fun t _ => (Real.hasDerivAt_sinh t).hasDerivWithinAt)
    Real.continuous_cosh.continuousOn hg.continuousOn
  rw [Real.sinh_zero, Real.sinh_arsinh] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hc : √(Real.sinh t ^ 2 + 1) = Real.cosh t := by
    rw [← Real.cosh_sq, Real.sqrt_sq (Real.cosh_pos t).le]
  have hc0 : ((Real.cosh t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.cosh_pos t).ne'
  simp only [Function.comp]
  rw [hc, real_smul]; field_simp

end Azurite.DLMF
