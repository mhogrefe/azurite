/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section13Products
public import Azurite.Texts.DLMF.Chapter4.Section37Log

@[expose] public section

/-!
# DLMF §10.14: Inequalities; monotonicity

* 10.14.3 from Bessel's integral 10.9.2 and `|cos w| ≤ e^{|ℑw|}`.
* 10.14.4 from Poisson's integral 10.9.4 (`ν > −½`; `ν = −½` as the limit `ν → −½⁺`).
* 10.14.8 (Kapteyn): Bessel's integral `2πJ_n(Z) = ∫_{−π}^{π} e^{iZ sin θ − inθ} dθ` is shifted to
  `ℑθ = β` (Cauchy's theorem on a rectangle, vertical sides cancel by periodicity), i.e. to the
  circle `|t| = |t₀|`, `t₀ = (1 + w)/z`, `w = (1 − z²)^{1/2}`; there
  `ℜ(½z(t − t⁻¹)) = ℜw · cos φ ≤ ℜw`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- **DLMF 10.14.3**: `|J_n(z)| ≤ e^{|ℑz|}`, `n ∈ ℤ`. -/
theorem dlmf_10_14_3 (n : ℤ) (z : ℂ) : ‖besselJ n z‖ ≤ Real.exp |z.im| := by
  rw [(dlmf_10_9_2 n z).1, norm_mul]
  have hb : ‖∫ θ in (0 : ℝ)..π, cos (z * Real.sin θ - n * θ)‖ ≤ Real.exp |z.im| * |π - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ =>
      (norm_cos_le_exp_abs_im _).trans (Real.exp_le_exp.2 ?_)
    simp only [sub_im, mul_im, ofReal_re, ofReal_im, mul_zero, add_zero, intCast_re, intCast_im,
      zero_mul, sub_zero, zero_add]
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one θ)
  have hπ := Real.pi_pos
  rw [sub_zero, abs_of_pos hπ] at hb
  calc ‖(1 / π : ℂ)‖ * ‖∫ θ in (0 : ℝ)..π, cos (z * Real.sin θ - n * θ)‖
      ≤ 1 / π * (Real.exp |z.im| * π) := by
        rw [show (1 / π : ℂ) = ((1 / π : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        gcongr
    _ = Real.exp |z.im| := by field_simp

/-- `∫₀¹ (1 − t²)^{ν−½} dt = √π Γ(ν + ½) / (2Γ(ν + 1))` (`ν > −½`). -/
theorem integral_one_sub_sq_rpow {ν : ℝ} (hν : -1 / 2 < ν) :
    ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) =
      √π * Real.Gamma (ν + 1 / 2) / (2 * Real.Gamma (ν + 1)) := by
  have h := integral_pow_mul_one_sub_sq_cpow 0 ((ν - 1 / 2 : ℝ) : ℂ)
  simp only [mul_zero, pow_zero, one_mul, CharP.cast_eq_zero, zero_add] at h
  have e : ∫ t in (0 : ℝ)..1, ((1 - t ^ 2 : ℝ) : ℂ) ^ ((ν - 1 / 2 : ℝ) : ℂ) =
      ((∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    rw [← ofReal_cpow this]
  rw [e, show ((ν - 1 / 2 : ℝ) : ℂ) + 1 = ((ν + 1 / 2 : ℝ) : ℂ) by push_cast; ring] at h
  have hB := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := 1 / 2) (t := ((ν + 1 / 2 : ℝ) : ℂ))
    (by norm_num) (by simp; linarith)
  rw [show (1 / 2 : ℂ) + ((ν + 1 / 2 : ℝ) : ℂ) = ((ν + 1 : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_one_half_eq, Complex.Gamma_ofReal, Complex.Gamma_ofReal] at hB
  have hG1 : Real.Gamma (ν + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG1' : ((Real.Gamma (ν + 1) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hG1
  apply Complex.ofReal_injective
  have hB' : betaIntegral (1 / 2) ((ν + 1 / 2 : ℝ) : ℂ) =
      (π : ℂ) ^ (1 / 2 : ℂ) * (Real.Gamma (ν + 1 / 2) : ℂ) / (Real.Gamma (ν + 1) : ℂ) :=
    eq_div_of_mul_eq hG1' (by rw [mul_comm]; exact hB.symm)
  rw [h, hB']
  have hs : ((π : ℂ) ^ (1 / 2 : ℂ)) = ((√π : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]; push_cast; rfl
  rw [hs]
  push_cast
  field_simp


/-- 10.14.4 for `ν > −½` (Poisson's integral). -/
theorem dlmf_10_14_4_of_gt {ν : ℝ} (hν : -1 / 2 < ν) (z : ℂ) :
    ‖besselJ ν z‖ ≤ ‖1 / 2 * z‖ ^ ν * Real.exp |z.im| / Real.Gamma (ν + 1) := by
  rw [dlmf_10_9_4_t (by simpa using hν) z]
  have hG : 0 < Real.Gamma (ν + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG1 : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hsp : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hint : ‖∫ t in (0 : ℝ)..1, ((1 - t ^ 2 : ℝ) : ℂ) ^ ((ν : ℂ) - 1 / 2) * cos (z * t)‖ ≤
      ∫ t in (0 : ℝ)..1, (1 - t ^ 2) ^ (ν - 1 / 2) * Real.exp |z.im| := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun t ht => ?_)
      ((intervalIntegrable_one_sub_sq_rpow (by linarith)).mul_const _)
    rw [norm_mul, show (ν : ℂ) - 1 / 2 = ((ν - 1 / 2 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real,
      Complex.norm_real, Real.norm_of_nonneg (by nlinarith [ht.1, ht.2])]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)
    refine (norm_cos_le_exp_abs_im _).trans (Real.exp_le_exp.2 ?_)
    simp only [mul_im, ofReal_re, ofReal_im, mul_zero, zero_add]
    rw [abs_mul, abs_of_pos ht.1]
    exact mul_le_of_le_one_right (abs_nonneg _) ht.2
  rw [intervalIntegral.integral_mul_const, integral_one_sub_sq_rpow hν] at hint
  rw [norm_mul]
  have hc : ‖2 * (1 / 2 * z) ^ (ν : ℂ) / (((√π : ℝ) : ℂ) * Gamma ((ν : ℂ) + 1 / 2))‖ =
      2 * ‖1 / 2 * z‖ ^ ν / (√π * Real.Gamma (ν + 1 / 2)) := by
    rw [show (ν : ℂ) + 1 / 2 = ((ν + 1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
      norm_div, norm_mul, norm_mul, norm_cpow_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hsp.le, Real.norm_of_nonneg hG.le, Complex.norm_two]
  rw [hc]
  calc 2 * ‖1 / 2 * z‖ ^ ν / (√π * Real.Gamma (ν + 1 / 2)) *
        ‖∫ t in (0 : ℝ)..1, ((1 - t ^ 2 : ℝ) : ℂ) ^ ((ν : ℂ) - 1 / 2) * cos (z * t)‖
      ≤ 2 * ‖1 / 2 * z‖ ^ ν / (√π * Real.Gamma (ν + 1 / 2)) *
        (√π * Real.Gamma (ν + 1 / 2) / (2 * Real.Gamma (ν + 1)) * Real.exp |z.im|) := by
        gcongr
    _ = ‖1 / 2 * z‖ ^ ν * Real.exp |z.im| / Real.Gamma (ν + 1) := by
        generalize Real.Gamma (ν + 1 / 2) = G at hG ⊢
        field_simp

/-- **DLMF 10.14.4**: `|J_ν(z)| ≤ |½z|^ν e^{|ℑz|}/Γ(ν + 1)`, `ν ≥ −½`. -/
theorem dlmf_10_14_4 {ν : ℝ} (hν : -1 / 2 ≤ ν) (z : ℂ) :
    ‖besselJ ν z‖ ≤ ‖1 / 2 * z‖ ^ ν * Real.exp |z.im| / Real.Gamma (ν + 1) := by
  rcases hν.lt_or_eq with h | rfl
  · exact dlmf_10_14_4_of_gt h z
  have hG : 0 < Real.Gamma (-1 / 2 + 1) := Real.Gamma_pos_of_pos (by norm_num)
  by_cases hz : z = 0
  · subst hz
    rw [besselJ_eq_mul_besselE, mul_zero, zero_cpow (by norm_num), zero_mul, norm_zero]
    positivity
  have hz2 : ‖1 / 2 * z‖ ≠ 0 := by simpa using hz
  have hL : Tendsto (fun μ : ℝ => ‖besselJ μ z‖) (𝓝[>] (-1 / 2)) (𝓝 ‖besselJ ((-1 / 2 : ℝ) : ℂ) z‖) :=
    ((((dlmf_10_2_2_entire_nu hz).continuous.comp continuous_ofReal).norm).tendsto _).mono_left
      nhdsWithin_le_nhds
  have hR : Tendsto (fun μ : ℝ => ‖1 / 2 * z‖ ^ μ * Real.exp |z.im| / Real.Gamma (μ + 1))
      (𝓝[>] (-1 / 2)) (𝓝 (‖1 / 2 * z‖ ^ (-1 / 2 : ℝ) * Real.exp |z.im| / Real.Gamma (-1 / 2 + 1))) := by
    refine (ContinuousAt.tendsto ?_).mono_left nhdsWithin_le_nhds
    refine ((Real.continuousAt_const_rpow hz2).mul continuousAt_const).div ?_ hG.ne'
    refine (Real.differentiableAt_Gamma fun m => ?_).continuousAt.comp (continuousAt_id.add continuousAt_const)
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    intro h; norm_num at h; linarith
  exact le_of_tendsto_of_tendsto hL hR (eventually_nhdsWithin_of_forall fun μ hμ =>
    dlmf_10_14_4_of_gt hμ z)


/-! ### Kapteyn's inequality -/

/-- The entire, `2π`-periodic integrand of Bessel's integral. -/
noncomputable def besselIntegrand (n : ℕ) (Z ζ : ℂ) : ℂ :=
  cexp (I * Z * Complex.sin ζ) * cexp (-((n : ℂ) * ζ * I))

theorem differentiable_besselIntegrand (n : ℕ) (Z : ℂ) : Differentiable ℂ (besselIntegrand n Z) := by
  unfold besselIntegrand; fun_prop

theorem besselIntegrand_add_two_pi (n : ℕ) (Z ζ : ℂ) :
    besselIntegrand n Z (ζ + 2 * π) = besselIntegrand n Z ζ := by
  unfold besselIntegrand
  rw [Complex.sin_add_two_pi, show -((n : ℂ) * (ζ + 2 * π) * I) =
    -((n : ℂ) * ζ * I) + ((-(n : ℤ) : ℤ) : ℂ) * (2 * π * I) by push_cast; ring, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Bessel's integral shifted to `ℑθ = β`. -/
theorem integral_besselIntegrand_shift (n : ℕ) (Z : ℂ) (β : ℝ) :
    2 * π * besselJ n Z = ∫ x in (-π)..π, besselIntegrand n Z (x + β * I) := by
  rw [← integral_exp_sin_mul_exp]
  have h := integral_boundary_rect_eq_zero_of_differentiableOn (besselIntegrand n Z) (-π)
    (π + β * I) ((differentiable_besselIntegrand n Z).differentiableOn)
  have hv : ∀ y : ℝ, besselIntegrand n Z (((π : ℂ) + β * I).re + y * I) =
      besselIntegrand n Z ((-(π : ℂ)).re + y * I) := fun y => by
    rw [show (((π : ℂ) + β * I).re : ℂ) + y * I = ((-(π : ℂ)).re + y * I) + 2 * π by simp; ring,
      besselIntegrand_add_two_pi]
  simp only [hv, add_sub_cancel_right] at h
  have r1 : (-(π : ℂ)).re = -π := by simp
  have r2 : ((π : ℂ) + β * I).re = π := by simp
  have i1 : (-(π : ℂ)).im = 0 := by simp
  have i2 : ((π : ℂ) + β * I).im = β := by simp
  rw [r1, r2, i1, i2, sub_eq_zero] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [besselIntegrand, ← ofReal_sin, ofReal_zero, zero_mul, add_zero]

/-- On the circle `t = t₀e^{iφ}`, `t₀ = (1 + w)/z`, `w² = 1 − z²`:
`½z(t − t⁻¹) = w cos φ + i sin φ`. -/
theorem kapteyn_circle {z w : ℂ} (hz : z ≠ 0) (hw : w ^ 2 = 1 - z ^ 2) (φ : ℝ) :
    z * ((1 + w) / z * cexp (φ * I) - ((1 + w) / z * cexp (φ * I))⁻¹) / 2 =
      w * Real.cos φ + I * Real.sin φ := by
  have he : cexp (φ * I) = Real.cos φ + Real.sin φ * I := by
    rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  have hinv : ((1 + w) / z * cexp (φ * I))⁻¹ = (1 - w) / z * (Real.cos φ - Real.sin φ * I) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [he]
    have hcs : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by
      rw [← ofReal_pow, ← ofReal_pow, ← ofReal_add, Real.cos_sq_add_sin_sq, ofReal_one]
    field_simp
    linear_combination (1 - w ^ 2) * hcs - hw - (1 - w ^ 2) * (Real.sin φ : ℂ) ^ 2 * I_sq
  rw [hinv, he]
  field_simp
  ring

theorem re_kapteyn_le {z w : ℂ} (hz : z ≠ 0) (hw : w ^ 2 = 1 - z ^ 2) (hre : 0 ≤ w.re) (φ : ℝ) :
    (z * ((1 + w) / z * cexp (φ * I) - ((1 + w) / z * cexp (φ * I))⁻¹) / 2).re ≤ w.re := by
  rw [kapteyn_circle hz hw]
  simp only [add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, I_re, zero_mul, I_im,
    ]
  have := Real.cos_le_one φ
  nlinarith [Real.sin φ]


theorem sq_cpow_half (u : ℂ) : (u ^ (1 / 2 : ℂ)) ^ 2 = u := by
  rw [show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num]; exact cpow_nat_inv_pow _ two_ne_zero

theorem one_add_cpow_half_ne_zero (u : ℂ) : 1 + u ^ (1 / 2 : ℂ) ≠ 0 := by
  intro h
  have := congrArg re h
  simp only [add_re, one_re, zero_re] at this
  linarith [zero_le_re_cpow_half u]

/-- **DLMF 10.14.8** (Kapteyn's inequality): `|J_n(nz)| ≤ |zⁿ exp(n(1 − z²)^{1/2})| / |1 + (1 − z²)^{1/2}|ⁿ`,
`n = 0, 1, 2, …`, principal square root. -/
theorem dlmf_10_14_8 (n : ℕ) (z : ℂ) :
    ‖besselJ n (n * z)‖ ≤
      ‖z ^ n * cexp (n * (1 - z ^ 2) ^ (1 / 2 : ℂ))‖ / ‖1 + (1 - z ^ 2) ^ (1 / 2 : ℂ)‖ ^ n := by
  set w := (1 - z ^ 2) ^ (1 / 2 : ℂ) with hwdef
  have hre : 0 ≤ w.re := zero_le_re_cpow_half _
  have hw : w ^ 2 = 1 - z ^ 2 := sq_cpow_half _
  have hw1 : 1 + w ≠ 0 := one_add_cpow_half_ne_zero _
  have hw1n : 0 < ‖1 + w‖ := norm_pos_iff.2 hw1
  have hR : ‖z ^ n * cexp (n * w)‖ / ‖1 + w‖ ^ n = Real.exp (n * w.re) * (‖z‖ / ‖1 + w‖) ^ n := by
    rw [norm_mul, norm_pow, Complex.norm_exp, div_pow]
    simp only [mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
    ring
  rw [hR]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [besselJ_eq_complexBesselJ, Complex.besselJ_zero]
  by_cases hz : z = 0
  · subst hz
    rw [mul_zero, besselJ_eq_complexBesselJ, Complex.besselJ_zero]
    simp only [Nat.cast_eq_zero, hn.ne', ↓reduceIte, norm_zero]
    positivity
  set t0 := (1 + w) / z
  have ht0 : 0 < ‖t0‖ := norm_pos_iff.2 (div_ne_zero hw1 hz)
  set β := -Real.log ‖t0‖
  have hint := integral_besselIntegrand_shift n (n * z) β
  have hb : ∀ x : ℝ, ‖besselIntegrand n (n * z) (x + β * I)‖ ≤
      Real.exp (n * w.re) * (‖z‖ / ‖1 + w‖) ^ n := by
    intro x
    set ζ : ℂ := x + β * I
    have hsin : I * (n * z) * Complex.sin ζ = n * (z * (cexp (ζ * I) - (cexp (ζ * I))⁻¹) / 2) := by
      rw [Complex.sin, show -ζ * I = -(ζ * I) by ring, Complex.exp_neg]
      generalize cexp (ζ * I) = T
      ring_nf; rw [I_sq]; ring
    have ht : cexp (ζ * I) = t0 * cexp (((x - arg t0 : ℝ) : ℂ) * I) := by
      have h1 : ζ * I = -β + x * I := by simp only [ζ]; ring_nf; rw [I_sq]; ring
      rw [h1, Complex.exp_add, show (-(β : ℂ)) = ((Real.log ‖t0‖ : ℝ) : ℂ) by simp [β],
        ← ofReal_exp, Real.exp_log ht0]
      calc ((‖t0‖ : ℝ) : ℂ) * cexp (x * I)
          = ‖t0‖ * cexp (arg t0 * I) * cexp (((x - arg t0 : ℝ) : ℂ) * I) := by
            rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
        _ = t0 * cexp (((x - arg t0 : ℝ) : ℂ) * I) := by rw [norm_mul_exp_arg_mul_I]
    have hre1 : (I * (n * z) * Complex.sin ζ).re ≤ n * w.re := by
      rw [hsin, ht]
      simp only [mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
      exact mul_le_mul_of_nonneg_left (re_kapteyn_le hz hw hre _) (Nat.cast_nonneg n)
    have hre2 : (-((n : ℂ) * ζ * I)).re = n * β := by
      simp only [ζ, neg_re, mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im, natCast_re,
        natCast_im, add_im, mul_im]
      ring
    have hβ : Real.exp (n * β) = (‖z‖ / ‖1 + w‖) ^ n := by
      rw [show (n : ℝ) * β = -(n * Real.log ‖t0‖) by simp [β], Real.exp_neg,
        ← Real.log_pow, Real.exp_log (by positivity), norm_div, div_pow, div_pow, inv_div]
    rw [besselIntegrand, norm_mul, Complex.norm_exp, Complex.norm_exp, hre2, hβ]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hre1) (by positivity)
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π)
    (fun x _ => hb x)
  rw [← hint, norm_mul, show |π - -π| = 2 * π by rw [abs_of_pos (by linarith [Real.pi_pos])]; ring]
    at hle
  have h2π : ‖(2 * π : ℂ)‖ = 2 * π := by
    rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [h2π] at hle
  have hπ := Real.pi_pos
  nlinarith


/-- The region `|z e^{(1−z²)^{1/2}} / (1 + (1−z²)^{1/2})| ≤ 1` on which Kapteyn's bound is `≤ 1`.
DLMF defines `𝐊` (§10.20(ii)) as the eye-shaped domain bounded by the curves 10.20.17; the
identification of `𝐊` with this region is deferred to §10.20. -/
def kapteynRegion : Set ℂ :=
  {z | ‖z * cexp ((1 - z ^ 2) ^ (1 / 2 : ℂ)) / (1 + (1 - z ^ 2) ^ (1 / 2 : ℂ))‖ ≤ 1}

/-- **DLMF 10.14.9** (on `kapteynRegion`; see its docstring for `𝐊`): `|J_n(nz)| ≤ 1`. -/
theorem dlmf_10_14_9 (n : ℕ) {z : ℂ} (hz : z ∈ kapteynRegion) : ‖besselJ n (n * z)‖ ≤ 1 := by
  refine (dlmf_10_14_8 n z).trans ?_
  have e : ‖z ^ n * cexp (n * (1 - z ^ 2) ^ (1 / 2 : ℂ))‖ / ‖1 + (1 - z ^ 2) ^ (1 / 2 : ℂ)‖ ^ n =
      ‖z * cexp ((1 - z ^ 2) ^ (1 / 2 : ℂ)) / (1 + (1 - z ^ 2) ^ (1 / 2 : ℂ))‖ ^ n := by
    rw [Complex.exp_natCast_mul, ← mul_pow, norm_pow, norm_div, div_pow]
  rw [e]
  exact pow_le_one₀ (norm_nonneg _) hz

/-! ### 10.14.1: `|J_ν(x)| ≤ 1` -/

/-- A crude uniform bound from Schläfli's integral 10.9.6: `|J_μ(x)| ≤ 2`, `μ ≥ 0`, `x > 0`. -/
theorem norm_besselJ_le_two {μ : ℝ} (hμ : 0 ≤ μ) {x : ℝ} (hx : 0 < x) : ‖besselJ μ x‖ ≤ 2 := by
  rw [dlmf_10_9_6_real _ hx]
  have hπ := Real.pi_pos
  have h1 : ‖1 / π * ∫ θ in (0 : ℝ)..π, cos (x * Real.sin θ - μ * θ)‖ ≤ 1 := by
    rw [norm_mul]
    have hb : ‖∫ θ in (0 : ℝ)..π, cos (x * Real.sin θ - μ * θ)‖ ≤ 1 * |π - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ =>
        (norm_cos_le_exp_abs_im _).trans (by simp)
    rw [sub_zero, abs_of_pos hπ, one_mul] at hb
    rw [show (1 / π : ℂ) = ((1 / π : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    calc 1 / π * ‖∫ θ in (0 : ℝ)..π, cos (x * Real.sin θ - μ * θ)‖ ≤ 1 / π * π := by gcongr
      _ = 1 := by field_simp
  have h2 : ‖sin (μ * π) / π * ∫ t in Ioi (0 : ℝ), cexp (-(x * Real.sinh t : ℝ) - μ * t)‖ ≤ 1 := by
    rcases hμ.lt_or_eq with hμ | rfl
    · have hint : ‖∫ t in Ioi (0 : ℝ), cexp (-(x * Real.sinh t : ℝ) - μ * t)‖ ≤ 1 / μ := by
        have hle : ∀ t ∈ Ioi (0 : ℝ), ‖cexp (-(x * Real.sinh t : ℝ) - μ * t)‖ ≤ Real.exp (-μ * t) :=
          fun t ht => by
            rw [Complex.norm_exp]
            simp only [sub_re, neg_re, ofReal_re, mul_re, ofReal_im, mul_zero, sub_zero]
            refine Real.exp_le_exp.2 ?_
            have : 0 ≤ x * Real.sinh t := mul_nonneg hx.le (Real.sinh_nonneg_iff.2 (le_of_lt ht))
            linarith
        calc ‖∫ t in Ioi (0 : ℝ), cexp (-(x * Real.sinh t : ℝ) - μ * t)‖
            ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-μ * t) :=
              norm_integral_le_of_norm_le (integrableOn_exp_mul_Ioi (by linarith) 0)
                (ae_restrict_of_forall_mem measurableSet_Ioi hle)
          _ = 1 / μ := by rw [integral_exp_mul_Ioi (by linarith)]; field_simp; simp
      rw [norm_mul, norm_div]
      have hs : ‖sin (μ * π)‖ ≤ μ * π := by
        rw [show (μ : ℂ) * π = ((μ * π : ℝ) : ℂ) by push_cast; rfl, ← ofReal_sin, Complex.norm_real,
          Real.norm_eq_abs]
        exact (Real.abs_sin_le_abs).trans (by rw [abs_of_nonneg (by positivity)])
      rw [show ‖(π : ℂ)‖ = π by rw [Complex.norm_real, Real.norm_of_nonneg hπ.le]]
      calc ‖sin (μ * π)‖ / π * ‖∫ t in Ioi (0 : ℝ), cexp (-(x * Real.sinh t : ℝ) - μ * t)‖
          ≤ μ * π / π * (1 / μ) := by gcongr
        _ = 1 := by field_simp
    · simp
  calc _ ≤ ‖1 / π * ∫ θ in (0 : ℝ)..π, cos (x * Real.sin θ - μ * θ)‖ +
        ‖sin (μ * π) / π * ∫ t in Ioi (0 : ℝ), cexp (-(x * Real.sinh t : ℝ) - μ * t)‖ :=
        norm_sub_le _ _
    _ ≤ 2 := by linarith


/-- Neumann's product formula 10.9.26 squares a bound: if `|J_μ| ≤ B` for all `μ ≥ 0` on
`(0, ∞)` (with `B ≥ 1`), then `|J_ν|² ≤ B` there. -/
theorem norm_besselJ_sq_le {B : ℝ} (hB1 : 1 ≤ B)
    (hB : ∀ μ : ℝ, 0 ≤ μ → ∀ x : ℝ, 0 < x → ‖besselJ μ x‖ ≤ B) {ν : ℝ} (hν : 0 ≤ ν) {x : ℝ}
    (hx : 0 < x) : ‖besselJ ν x‖ ^ 2 ≤ B := by
  have hπ := Real.pi_pos
  have h := dlmf_10_9_26 (ν : ℂ) ν (by simp; linarith) (ofReal_ne_zero.2 hx.ne')
  simp only [sub_self, zero_mul, Complex.cos_zero] at h
  have hbd : ∀ θ ∈ uIoc (0 : ℝ) (π / 2),
      ‖besselJ ((ν : ℂ) + ν) (2 * x * Real.cos θ) * 1‖ ≤ B := by
    intro θ hθ
    rw [uIoc_of_le (by positivity)] at hθ
    rw [mul_one, show (ν : ℂ) + ν = ((2 * ν : ℝ) : ℂ) by push_cast; ring,
      show (2 : ℂ) * x * Real.cos θ = ((2 * x * Real.cos θ : ℝ) : ℂ) by push_cast; ring]
    rcases hθ.2.lt_or_eq with hlt | rfl
    · exact hB _ (by linarith) _ (by
        have := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hlt⟩; positivity)
    · rw [Real.cos_pi_div_two, mul_zero, ofReal_zero, besselJ_eq_complexBesselJ,
        Complex.besselJ_zero]
      split_ifs <;> simp [hB1, (zero_le_one.trans hB1)]
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [← pow_two] at h
  rw [← norm_pow, h, norm_mul]
  rw [show ‖(2 / π : ℂ)‖ = 2 / π by
    rw [show (2 / π : ℂ) = ((2 / π : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]]
  rw [sub_zero, abs_of_pos (by positivity)] at hI
  calc 2 / π * ‖∫ θ in (0 : ℝ)..π / 2, besselJ ((ν : ℂ) + ν) (2 * x * Real.cos θ) * 1‖
      ≤ 2 / π * (B * (π / 2)) := by gcongr
    _ = B := by field_simp

theorem norm_besselJ_le_iter (k : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) {x : ℝ} (hx : 0 < x) :
    ‖besselJ μ x‖ ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) ^ k) := by
  induction k generalizing μ x with
  | zero => simpa using norm_besselJ_le_two hμ hx
  | succ k ih =>
    have hB1 : (1 : ℝ) ≤ 2 ^ ((1 / 2 : ℝ) ^ k) := Real.one_le_rpow (by norm_num) (by positivity)
    have h2 := norm_besselJ_sq_le hB1 (fun μ hμ x hx => ih hμ hx) hμ hx
    have e : (2 : ℝ) ^ ((1 / 2 : ℝ) ^ k) = ((2 : ℝ) ^ ((1 / 2 : ℝ) ^ (k + 1))) ^ 2 := by
      rw [← Real.rpow_natCast (2 ^ ((1 / 2 : ℝ) ^ (k + 1))) 2, ← Real.rpow_mul (by norm_num)]
      congr 1; rw [pow_succ]; push_cast; ring
    rw [e] at h2
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

theorem norm_besselJ_neg_ofReal (ν : ℝ) (x : ℝ) : ‖besselJ ν (-x : ℝ)‖ = ‖besselJ ν x‖ := by
  rw [besselJ_eq_mul_besselE, besselJ_eq_mul_besselE, norm_mul, norm_mul, norm_cpow_real,
    norm_cpow_real]
  have he : besselE ν ((-x : ℝ) : ℂ) = besselE ν x := by
    have := besselE_neg_one_zpow ν x 1
    simpa using this
  rw [he]
  congr 2
  simp

/-- **DLMF 10.14.1** (first): `|J_ν(x)| ≤ 1`, `ν ≥ 0`, `x ∈ ℝ`. -/
theorem dlmf_10_14_1_one {ν : ℝ} (hν : 0 ≤ ν) (x : ℝ) : ‖besselJ ν x‖ ≤ 1 := by
  have hpos : ∀ y : ℝ, 0 < y → ‖besselJ ν y‖ ≤ 1 := by
    intro y hy
    have ht : Tendsto (fun k : ℕ => (2 : ℝ) ^ ((1 / 2 : ℝ) ^ k)) atTop (𝓝 1) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      have := ((Real.continuousAt_const_rpow (a := (2 : ℝ)) (b := 0) (by norm_num)).tendsto).comp h0
      rw [Real.rpow_zero] at this
      exact this
    exact ge_of_tendsto ht (Filter.Eventually.of_forall fun k => norm_besselJ_le_iter k hν hy)
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [show x = -(-x) by ring, norm_besselJ_neg_ofReal]
    exact hpos _ (by linarith)
  · rw [ofReal_zero, besselJ_eq_complexBesselJ, Complex.besselJ_zero]
    split_ifs <;> simp
  · exact hpos x h

end Azurite.DLMF
