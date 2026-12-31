/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section17Rep
public import Azurite.Texts.DLMF.Chapter10.Section32
public import Azurite.Texts.DLMF.Chapter11.Section2

@[expose] public section

/-!
# DLMF §11.5(i) Integrals along the real line

Formalizations from <https://dlmf.nist.gov/11.5>, those needed for the figures of §11.3 (the others are in `Section5Real.lean` and
`Section5MellinBarnes.lean`):

* **11.5.1** (`dlmf_11_5_1`, first form), `ℜν > −½`: termwise integration, `∫₀¹t^{2k+1}(1 − t²)^adt = ½B(k + 1, a + 1)`; the same for `𝐋_ν` with
  `sinh` (`struveL_poisson`, 11.5.6 before `t = cos θ`).
* **11.5.4** (`dlmf_11_5_4`): `𝐌_ν = 𝐋_ν − I_ν` with 10.32.2.
* **11.5.2** (`dlmf_11_5_2`), `ℜz > 0`, every `ν`: for `ℜν > ½` the integral of `(1 − t²)^{ν−½}e^{izt}` over `[0, 1]`, which is `J_ν + i𝐇_ν` up to a factor, is
  moved to `ℜt = 0` and `ℜt = 1`; the second line gives `H⁽¹⁾_ν`. Then both sides are entire in `ν`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat Interval

namespace Azurite.DLMF

/-! ### Poisson's integral with `sin` -/

/-- `∫₀¹ t^{2k+1} (1 − t²)^a dt = ½ B(k + 1, a + 1)`. -/
theorem integral_pow_odd_mul_one_sub_sq_cpow (k : ℕ) (a : ℂ) :
    ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (2 * k + 1) * ((1 - t ^ 2 : ℝ) : ℂ) ^ a = 1 / 2 * betaIntegral ((k : ℂ) + 1) (a + 1) := by
  rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  have himg : (fun t : ℝ => t ^ 2) '' Ioo 0 1 = Ioo 0 1 := by
    ext s; constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩; exact ⟨by positivity, by nlinarith⟩
    · rintro ⟨h0, h1⟩
      refine ⟨Real.sqrt s, ⟨Real.sqrt_pos.2 h0, ?_⟩, Real.sq_sqrt h0.le⟩
      rw [Real.sqrt_lt' one_pos]; linarith
  have hcv := integral_image_eq_integral_abs_deriv_smul (s := Ioo (0 : ℝ) 1) (f := fun t : ℝ => t ^ 2) (f' := fun t => 2 * t) measurableSet_Ioo
    (fun x _ => by simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt)
    (fun x hx y hy hxy => by
      have := hx.1; have := hy.1
      simp only at hxy
      nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)])
    (fun s : ℝ => (s : ℂ) ^ ((k : ℂ) + 1 - 1) * (1 - (s : ℂ)) ^ (a + 1 - 1))
  rw [himg] at hcv
  rw [hcv, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have ht0 : 0 < t := ht.1
  simp only [real_smul, abs_of_pos (by positivity : (0 : ℝ) < 2 * t), add_sub_cancel_right, cpow_natCast]
  push_cast; ring

/-- `Γ(k + 3/2)k! = π^{1/2}(2k + 1)!/(2·4^k)`. -/
theorem Gamma_three_halves_mul_factorial (k : ℕ) :
    Gamma ((k : ℂ) + 3 / 2) * k ! = ((2 * k + 1)! : ℂ) / (2 * 4 ^ k) * ((√π : ℝ) : ℂ) := by
  have h := Gamma_nat_add_half_mul_factorial k
  have hk : (k : ℂ) + 1 / 2 ≠ 0 := by
    rw [show (k : ℂ) + 1 / 2 = ((k + 1 / 2 : ℝ) : ℂ) by push_cast; ring]; exact ofReal_ne_zero.2 (by positivity)
  rw [show (k : ℂ) + 3 / 2 = (k + 1 / 2) + 1 by ring, Complex.Gamma_add_one _ hk, mul_assoc, h, Nat.factorial_succ]
  push_cast; field_simp

/-- `∫₀¹(1 − t²)^{ν−½}sin(zt)dt = ½√πΓ(ν + ½)·½z∑c_k(ν)(¼z²)^k`, `ℜν > −½`. -/
theorem integral_poisson_sin {ν : ℂ} (hν : -1 / 2 < ν.re) (z : ℂ) :
    ∫ t in (0 : ℝ)..1, ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * sin (z * t) =
      ((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2) / 2 * (1 / 2 * z * pseries (struveC ν) (1 / 4 * z ^ 2)) := by
  set c : ℂ := ν - 1 / 2
  have hcre : -1 < c.re := by
    simp only [c, sub_re, one_div, inv_re, re_ofNat, normSq_ofNat]; linarith
  set F : ℕ → ℝ → ℂ := fun k t => (-1) ^ k * z ^ (2 * k + 1) / ((2 * k + 1)! : ℂ) * ((t : ℂ) ^ (2 * k + 1) * ((1 - t ^ 2 : ℝ) : ℂ) ^ c)
  set bound : ℕ → ℝ → ℝ := fun k t => ‖z‖ ^ (2 * k + 1) / (2 * k + 1)! * (1 - t ^ 2) ^ c.re
  have hS : Summable fun k : ℕ => ‖z‖ ^ (2 * k + 1) / ((2 * k + 1)! : ℝ) :=
    (Real.summable_pow_div_factorial ‖z‖).comp_injective fun a b h => by simpa using h
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0) (b := 1) (F := F)
    (f := fun t => ((1 - t ^ 2 : ℝ) : ℂ) ^ c * sin (z * t)) bound
    (fun k => by
      refine (Measurable.aestronglyMeasurable ?_)
      simp only [F]
      fun_prop)
    (fun k => Eventually.of_forall fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht
      simp only [F, bound, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht.1]
      have h1 : t ^ (2 * k + 1) ≤ 1 := pow_le_one₀ ht.1.le ht.2
      have h2 := norm_ofReal_cpow_le (show (0 : ℝ) ≤ 1 - t ^ 2 by nlinarith [ht.1, ht.2]) c
      have h3 : 0 ≤ ‖z‖ ^ (2 * k + 1) / ((2 * k + 1)! : ℝ) := by positivity
      calc ‖z‖ ^ (2 * k + 1) / ((2 * k + 1)! : ℝ) * (t ^ (2 * k + 1) * ‖((1 - t ^ 2 : ℝ) : ℂ) ^ c‖)
          ≤ ‖z‖ ^ (2 * k + 1) / ((2 * k + 1)! : ℝ) * (1 * (1 - t ^ 2) ^ c.re) := by gcongr
        _ = _ := by ring)
    (Eventually.of_forall fun t _ => hS.mul_right _)
    (by
      simp only [bound]
      have : (fun t : ℝ => ∑' k : ℕ, ‖z‖ ^ (2 * k + 1) / ((2 * k + 1)! : ℝ) * (1 - t ^ 2) ^ c.re) =
          fun t => (∑' k : ℕ, ‖z‖ ^ (2 * k + 1) / ((2 * k + 1)! : ℝ)) * (1 - t ^ 2) ^ c.re := funext fun t => tsum_mul_right
      rw [this]
      exact (intervalIntegrable_one_sub_sq_rpow hcre).const_mul _)
    (Eventually.of_forall fun t _ => by
      have := (Complex.hasSum_sin (z * t)).mul_left (((1 - t ^ 2 : ℝ) : ℂ) ^ c)
      refine this.congr_fun fun k => ?_
      simp only [F]; rw [mul_pow]; ring)
  have hΓh : Gamma (ν + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hmom : ∀ k : ℕ, ∫ t in (0 : ℝ)..1, F k t =
      (-1) ^ k * z ^ (2 * k + 1) / ((2 * k + 1)! : ℂ) * (1 / 2 * (k ! * Gamma (ν + 1 / 2) / Gamma (ν + k + 3 / 2))) := by
    intro k
    simp only [F]
    rw [intervalIntegral.integral_const_mul, integral_pow_odd_mul_one_sub_sq_cpow]
    have hk : 0 < ((k : ℂ) + 1).re := by simp; positivity
    have hv : 0 < (c + 1).re := by rw [add_re, one_re]; linarith
    have hb := Complex.Gamma_mul_Gamma_eq_betaIntegral hk hv
    have hΓ : Gamma ((k : ℂ) + 1 + (c + 1)) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp only [add_re] at hk hv ⊢; linarith)
    rw [show (k : ℂ) + 1 + (c + 1) = ν + k + 3 / 2 by simp only [c]; ring] at hΓ hb
    rw [show c + 1 = ν + 1 / 2 by simp only [c]; ring, Complex.Gamma_nat_eq_factorial] at hb
    rw [show c + 1 = ν + 1 / 2 by simp only [c]; ring, hb, mul_div_cancel_left₀ _ hΓ]
  have hsum' := hsum.congr_fun fun k => (hmom k).symm
  rw [← hsum'.tsum_eq, pseries, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hG := Gamma_three_halves_mul_factorial k
  have hf : ((k ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hf2 : (((2 * k + 1)! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 Real.pi_pos)
  have h4 : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  have hGk : (Gamma ((k : ℂ) + 3 / 2))⁻¹ = k ! * (2 * 4 ^ k) / ((2 * k + 1)! * ((√π : ℝ) : ℂ)) := by
    have h0 : Gamma ((k : ℂ) + 3 / 2) = ((2 * k + 1)! : ℂ) / (2 * 4 ^ k) * ((√π : ℝ) : ℂ) / k ! := by rw [← hG, mul_div_cancel_right₀ _ hf]
    rw [h0]; field_simp
  rw [struveC, hGk, mul_pow, one_div_pow, ← pow_mul, pow_succ z]
  field_simp

/-- **DLMF 11.5.1** (first form): `𝐇_ν(z) = 2(½z)^ν/(√πΓ(ν + ½)) ∫₀¹(1 − t²)^{ν−½}sin(zt)dt`, `ℜν > −½`. -/
theorem dlmf_11_5_1 {ν : ℂ} (hν : -1 / 2 < ν.re) {z : ℂ} (hz : z ≠ 0) : struveH ν z =
    2 * (1 / 2 * z) ^ ν / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) * ∫ t in (0 : ℝ)..1, ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * sin (z * t) := by
  have hΓh : Gamma (ν + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 Real.pi_pos)
  rw [integral_poisson_sin hν, struveH_eq, half_cpow_add_one hz, qser]
  generalize Gamma (ν + 1 / 2) = G at hΓh ⊢
  field_simp

/-- 11.5.6 before `t = cos θ`: `𝐋_ν(z) = 2(½z)^ν/(√πΓ(ν + ½)) ∫₀¹(1 − t²)^{ν−½}sinh(zt)dt`, `ℜν > −½`. -/
theorem struveL_poisson {ν : ℂ} (hν : -1 / 2 < ν.re) {z : ℂ} (hz : z ≠ 0) : struveL ν z =
    2 * (1 / 2 * z) ^ ν / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) * ∫ t in (0 : ℝ)..1, ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * sinh (z * t) := by
  have hΓh : Gamma (ν + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 Real.pi_pos)
  have h := integral_poisson_sin hν (z * I)
  have e : ∫ t in (0 : ℝ)..1, ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * sin (z * I * t) =
      I * ∫ t in (0 : ℝ)..1, ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * sinh (z * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [show z * I * t = z * t * I by ring, Complex.sin_mul_I]; ring
  rw [e, show 1 / 4 * (z * I) ^ 2 = -(1 / 4 * z ^ 2) by rw [mul_pow, I_sq]; ring] at h
  have h' : ∫ t in (0 : ℝ)..1, ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * sinh (z * t) =
      ((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2) / 2 * (1 / 2 * z * pseries (struveC ν) (-(1 / 4 * z ^ 2))) :=
    mul_left_cancel₀ I_ne_zero (h.trans (by ring))
  rw [h', struveL_eq, half_cpow_add_one hz]
  generalize Gamma (ν + 1 / 2) = G at hΓh ⊢
  field_simp

/-- 10.9.4 for `I_ν`. -/
theorem besselI_poisson {ν : ℂ} (hν : -1 / 2 < ν.re) {z : ℂ} (hz : z ≠ 0) : besselI ν z =
    2 * (1 / 2 * z) ^ ν / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) * ∫ t in (0 : ℝ)..1, ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * cosh (z * t) := by
  have h := dlmf_10_9_4_t hν (I * z)
  have hq : (1 / 2 * (I * z)) ^ ν ≠ 0 := cpow_ne_zero_iff.2 (Or.inl (mul_ne_zero (by norm_num) (mul_ne_zero I_ne_zero hz)))
  rw [besselJ_eq_mul_besselE, show ∀ a b c : ℂ, 2 * a / b * c = a * (2 / b * c) from fun a b c => by ring] at h
  have h' := mul_left_cancel₀ hq h
  rw [besselI_eq_mul_besselE, h', show ∀ a b c : ℂ, 2 * a / b * c = a * (2 / b * c) from fun a b c => by ring]
  congr 2
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [show I * z * t = z * t * I by ring, Complex.cos_mul_I]

theorem intervalIntegrable_poisson_mul {ν : ℂ} (hν : -1 / 2 < ν.re) {f : ℝ → ℂ} (hf : Continuous f) :
    IntervalIntegrable (fun t : ℝ => ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * f t) volume 0 1 := by
  have hc : -1 < (ν - 1 / 2).re := by
    simp only [sub_re, one_div, inv_re, re_ofNat, normSq_ofNat]; linarith
  have h1 : IntervalIntegrable (fun t : ℝ => ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)) volume 0 1 := by
    refine (intervalIntegrable_one_sub_sq_rpow hc).mono_fun' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [uIoc_of_le zero_le_one] at ht
    exact norm_ofReal_cpow_le (by nlinarith [ht.1, ht.2]) _
  exact h1.mul_continuousOn hf.continuousOn

/-- **DLMF 11.5.4**: `𝐌_ν(z) = −2(½z)^ν/(√πΓ(ν + ½)) ∫₀¹e^{−zt}(1 − t²)^{ν−½}dt`, `ℜν > −½`. -/
theorem dlmf_11_5_4 {ν : ℂ} (hν : -1 / 2 < ν.re) {z : ℂ} (hz : z ≠ 0) : struveM ν z =
    -(2 * (1 / 2 * z) ^ ν / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) * ∫ t in (0 : ℝ)..1, cexp (-(z * t)) * ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)) := by
  rw [struveM, struveL_poisson hν hz, besselI_poisson hν hz, ← mul_sub, ← intervalIntegral.integral_sub
    (intervalIntegrable_poisson_mul hν (by fun_prop)) (intervalIntegrable_poisson_mul hν (by fun_prop)), ← mul_neg, ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  have := Complex.cosh_sub_sinh (z * t)
  linear_combination (-((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)) * this

/-! ### 11.5.2 -/

/-- `(1 + t²)^re^{−ct}` is integrable on `(0, ∞)`. -/
theorem integrableOn_one_add_sq_rpow_mul_exp (r : ℝ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => (1 + t ^ 2) ^ r * Real.exp (-(c * t))) (Ioi 0) := by
  set N := ⌈|r|⌉₊
  have hrN : r ≤ N := (le_abs_self r).trans (Nat.le_ceil _)
  have hcont : Continuous fun t : ℝ => (1 + t ^ 2) ^ r * Real.exp (-(c * t)) :=
    ((continuous_const.add (continuous_pow 2)).rpow_const fun t => Or.inl (show (1 + t ^ 2 : ℝ) ≠ 0 by positivity)).mul (by fun_prop)
  have hie : IntegrableOn (fun t : ℝ => Real.exp (-(c / 2 * t))) (Ioi 0) := by
    simpa using integrableOn_exp_mul_Ioi (a := -(c / 2)) (by linarith) 0
  refine (hie.const_mul (((2 * N)! : ℝ) * (2 / c) ^ (2 * N) * Real.exp (c / 2))).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : (0 : ℝ) < t := ht
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : (1 + t ^ 2) ^ r ≤ (1 + t) ^ (2 * N) := by
    calc (1 + t ^ 2) ^ r ≤ (1 + t ^ 2) ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le (by nlinarith) hrN
      _ = (1 + t ^ 2) ^ N := Real.rpow_natCast _ _
      _ ≤ ((1 + t) ^ 2) ^ N := pow_le_pow_left₀ (by positivity) (by nlinarith) N
      _ = _ := (pow_mul _ _ _).symm
  have h2 := Real.pow_div_factorial_le_exp (c / 2 * (1 + t)) (by positivity) (2 * N)
  rw [div_le_iff₀ (by positivity)] at h2
  have h3 : (1 + t) ^ (2 * N) = (2 / c) ^ (2 * N) * (c / 2 * (1 + t)) ^ (2 * N) := by rw [← mul_pow]; congr 1; field_simp
  have h4 : Real.exp (c / 2 * (1 + t)) * Real.exp (-(c * t)) = Real.exp (c / 2) * Real.exp (-(c / 2 * t)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc _ ≤ (2 / c) ^ (2 * N) * (Real.exp (c / 2 * (1 + t)) * (2 * N)!) * Real.exp (-(c * t)) := by
        gcongr; exact h1.trans (by rw [h3]; gcongr)
    _ = (2 / c) ^ (2 * N) * (2 * N)! * (Real.exp (c / 2 * (1 + t)) * Real.exp (-(c * t))) := by ring
    _ = _ := by rw [h4]; ring

/-- The integrand of 11.5.2. -/
noncomputable def struveKInt (ν z : ℂ) (t : ℝ) : ℂ := cexp (-(z * t)) * ((1 + t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2)

theorem norm_struveKInt (ν z : ℂ) (t : ℝ) : ‖struveKInt ν z t‖ = (1 + t ^ 2) ^ (ν.re - 1 / 2) * Real.exp (-(z.re * t)) := by
  have h : 0 < 1 + t ^ 2 := by positivity
  rw [struveKInt, norm_mul, Complex.norm_exp, norm_cpow_eq_rpow_re_of_pos h, mul_comm]
  congr 2 <;> simp

theorem continuous_struveKInt (ν z : ℂ) : Continuous (struveKInt ν z) := by
  unfold struveKInt
  refine (by fun_prop : Continuous fun t : ℝ => cexp (-(z * t))).mul ?_
  exact Continuous.cpow (by fun_prop) continuous_const fun t => ofReal_mem_slitPlane (show (0 : ℝ) < 1 + t ^ 2 by positivity)

theorem integrableOn_struveKInt (ν : ℂ) {z : ℂ} (hz : 0 < z.re) : IntegrableOn (struveKInt ν z) (Ioi 0) :=
  (integrableOn_one_add_sq_rpow_mul_exp (ν.re - 1 / 2) hz).mono' (continuous_struveKInt ν z).aestronglyMeasurable
    (Eventually.of_forall fun t => (norm_struveKInt ν z t).le)

/-- On `ℜt = 0`: `poissonC(iy) = (1 + y²)^{ν−½}e^{−zy}`. -/
theorem poissonC_mid (ν z : ℂ) (y : ℝ) : poissonC ν z (y * I) = struveKInt ν z y := by
  have h1 : (1 - y * I : ℂ) ≠ 0 := fun h => by have := congrArg re h; simp at this
  have h2 : (1 + y * I : ℂ) ≠ 0 := fun h => by have := congrArg re h; simp at this
  have hc : (1 - y * I : ℂ) = (starRingEnd ℂ) (1 + y * I) := by simp [sub_eq_add_neg]
  have hre : 0 < (1 + y * I : ℂ).re := by simp
  have ha := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
  have harg : arg (1 - y * I : ℂ) = -arg (1 + y * I : ℂ) := by
    rw [hc, arg_conj, ite_eq_right (by linarith [Real.pi_pos, ha.2] : ¬ arg (1 + y * I : ℂ) = π)]
  have h3 : (1 - y * I : ℂ) * (1 + y * I) = ((1 + y ^ 2 : ℝ) : ℂ) := by push_cast; linear_combination (-(y : ℂ) ^ 2) * I_sq
  unfold poissonC struveKInt
  rw [← mul_cpow (by rw [harg, neg_add_cancel]; exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩), h3, mul_comm]
  congr 2; linear_combination (z * y) * I_sq

/-- The top side of the rectangle `[0, 1] × [0, T]`. -/
theorem tendsto_poissonC_top_half {ν : ℂ} (hν : 1 / 2 < ν.re) {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun T : ℝ => ∫ x in (0 : ℝ)..1, poissonC ν z (x + T * I)) atTop (𝓝 0) := by
  set a := ν - 1 / 2
  have ha : 0 < a.re := by
    simp only [a, sub_re, one_div, inv_re, re_ofNat, normSq_ofNat]; norm_num; linarith
  set E := Real.exp (π * |a.im|)
  set K := E * E * 2 ^ (2 * a.re) * Real.exp |z.im|
  have ht := (tendsto_rpow_one_add_exp 0 (by positivity : (0 : ℝ) ≤ 2 * a.re) hz).const_mul K
  rw [mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hb : ∀ x ∈ Ι (0 : ℝ) 1, ‖poissonC ν z (x + T * I)‖ ≤ K * ((1 + T) ^ (2 * a.re) * Real.exp (-(z.re * T))) := by
    intro x hx
    rw [uIoc_of_le (by norm_num)] at hx
    have hx1 : |x| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], hx.2⟩
    have hT1 : (0 : ℝ) < 1 + T := by linarith
    have hn : ∀ w : ℂ, ‖w‖ ≤ 2 * (1 + T) → ‖w ^ a‖ ≤ 2 ^ a.re * (1 + T) ^ a.re * E := by
      intro w hw
      refine (norm_cpow_le_exp w a).trans ?_
      gcongr
      calc ‖w‖ ^ a.re ≤ (2 * (1 + T)) ^ a.re := Real.rpow_le_rpow (norm_nonneg _) hw ha.le
        _ = 2 ^ a.re * (1 + T) ^ a.re := Real.mul_rpow (by norm_num) (by linarith)
    have hxT : ‖(x : ℂ) + T * I‖ ≤ 1 + T := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (by linarith)]; linarith
    have h1 : ‖(1 : ℂ) - (x + T * I)‖ ≤ 2 * (1 + T) := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    have h2 : ‖(1 : ℂ) + (x + T * I)‖ ≤ 2 * (1 + T) := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    have h3 : ‖cexp (I * z * (x + T * I))‖ ≤ Real.exp |z.im| * Real.exp (-(z.re * T)) := by
      rw [Complex.norm_exp, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have e : (I * z * (x + T * I)).re = -(z.im * x) + -(z.re * T) := by simp; ring
      have : -(z.im * x) ≤ |z.im| := (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hx1)
      rw [e]; linarith
    unfold poissonC
    rw [norm_mul, norm_mul]
    have e1 := hn _ h1
    have e2 := hn _ h2
    have hpow : (1 + T) ^ a.re * (1 + T) ^ a.re = (1 + T) ^ (2 * a.re) := by rw [← Real.rpow_add hT1]; ring_nf
    have h2p : (2 : ℝ) ^ a.re * 2 ^ a.re = 2 ^ (2 * a.re) := by rw [← Real.rpow_add (by norm_num)]; ring_nf
    calc ‖(1 - (x + T * I)) ^ a‖ * ‖(1 + (x + T * I)) ^ a‖ * ‖cexp (I * z * (x + T * I))‖
        ≤ (2 ^ a.re * (1 + T) ^ a.re * E) * (2 ^ a.re * (1 + T) ^ a.re * E) * (Real.exp |z.im| * Real.exp (-(z.re * T))) := by gcongr
      _ = E * E * (2 ^ a.re * 2 ^ a.re) * Real.exp |z.im| * (((1 + T) ^ a.re * (1 + T) ^ a.re) * Real.exp (-(z.re * T))) := by ring
      _ = _ := by rw [hpow, h2p]
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [Real.rpow_zero, one_mul]
  rwa [sub_zero, abs_one, mul_one] at this

/-- **The contour shift**: `∫₀¹ = i∫₀^∞ poissonC(iy)dy − i∫₀^∞ poissonC(1 + iy)dy`, `ℜν > ½`, `ℜz > 0`. -/
theorem integral_poissonC_half {ν : ℂ} (hν : 1 / 2 < ν.re) {z : ℂ} (hz : 0 < z.re) :
    ∫ t in (0 : ℝ)..1, poissonC ν z t = I * (∫ y in Ioi (0 : ℝ), struveKInt ν z y) - I * ∫ y in Ioi (0 : ℝ), poissonC ν z (1 + y * I) := by
  have hν' : -1 / 2 < ν.re := by linarith
  have hrect : ∀ T : ℝ, 0 < T → (∫ x in (0 : ℝ)..1, poissonC ν z x) - (∫ x in (0 : ℝ)..1, poissonC ν z (x + T * I)) +
      I * (∫ y in (0 : ℝ)..T, poissonC ν z (1 + y * I)) - I * (∫ y in (0 : ℝ)..T, struveKInt ν z y) = 0 := by
    intro T hT
    have h := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn (poissonC ν z) (0 : ℂ) (1 + T * I) (fun t ht => by
        rw [mem_reProdIm] at ht
        simp only [zero_re, one_re, add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero] at ht
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        exact (continuousAt_poissonC hν z ht.1.2 (by linarith [ht.1.1])).continuousWithinAt)
      (fun t ht => by
        rw [mem_reProdIm] at ht
        simp only [zero_im, one_im, add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero, zero_add] at ht
        rw [min_eq_left hT.le, max_eq_right hT.le] at ht
        exact (differentiableAt_poissonC ν z ht.2.1.ne').differentiableWithinAt)
    simp only [zero_re, one_re, add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, zero_im, one_im, add_im,
      zero_add, ofReal_zero, zero_mul, smul_eq_mul, ofReal_one, mul_im, poissonC_mid] at h
    exact h
  have hR : Tendsto (fun T : ℝ => ∫ y in (0 : ℝ)..T, poissonC ν z (1 + y * I)) atTop (𝓝 (∫ y in Ioi (0 : ℝ), poissonC ν z (1 + y * I))) :=
    intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_poissonC_right hν' hz) tendsto_id
  have hL : Tendsto (fun T : ℝ => ∫ y in (0 : ℝ)..T, struveKInt ν z y) atTop (𝓝 (∫ y in Ioi (0 : ℝ), struveKInt ν z y)) :=
    intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_struveKInt ν hz) tendsto_id
  have hlim := ((((tendsto_const_nhds (x := ∫ x in (0 : ℝ)..1, poissonC ν z x)).sub (tendsto_poissonC_top_half hν hz)).add (hR.const_mul I)).sub
    (hL.const_mul I))
  have h0 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun T hT => (hrect T hT).symm))
  linear_combination h0

/-- 11.5.2 for `ℜν > ½`. -/
theorem struveK_eq_of_gt_half {ν : ℂ} (hν : 1 / 2 < ν.re) {z : ℂ} (hz : 0 < z.re) : struveK ν z =
    2 * (1 / 2 * z) ^ ν / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) * ∫ t in Ioi (0 : ℝ), struveKInt ν z t := by
  have hν' : -1 / 2 < ν.re := by linarith
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; exact lt_irrefl _ hz
  set C := 2 * (1 / 2 * z) ^ ν / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) with hC
  -- `J + i𝐇` on `[0, 1]`
  have h1 : besselJ ν z + I * struveH ν z = C * ∫ t in (0 : ℝ)..1, poissonC ν z t := by
    rw [dlmf_10_9_4_t hν', dlmf_11_5_1 hν' hz0, ← hC, mul_left_comm, ← mul_add, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (intervalIntegrable_poisson_mul hν' (by fun_prop)) ((intervalIntegrable_poisson_mul hν' (by fun_prop)).const_mul I)]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have e1 : ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) = ((1 - t : ℝ) : ℂ) ^ (ν - 1 / 2) * ((1 + t : ℝ) : ℂ) ^ (ν - 1 / 2) := by
      rw [← ofReal_mul_cpow (by linarith [ht.2])]; congr 2; push_cast; ring
    simp only [poissonC]
    rw [e1, show I * z * t = z * t * I by ring, Complex.exp_mul_I]; push_cast; ring
  -- `H⁽¹⁾` on `ℜt = 1`
  have h2 : hankelH1 ν z = -(C * (I * ∫ y in Ioi (0 : ℝ), poissonC ν z (1 + y * I))) := by
    rw [(hankel_eq_lap hν' hz).1, integral_poissonC_right_eq, hC, half_mul_cpow, two_cpow_sub_half]
    unfold hankCp hankW
    have hπ := Real.pi_pos
    have hG := Gamma_half_ne_zero hν'
    have hX : (2 : ℂ) ^ ν ≠ 0 := cpow_ne_zero_iff.2 (Or.inl two_ne_zero)
    have hs2 : (((√2 : ℝ) : ℂ)) ^ 2 = 2 := by rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
    have hs2' : ((√2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
    have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hπ).ne'
    have hsq : ((√(2 / π) : ℝ) : ℂ) = ((√2 : ℝ) : ℂ) / ((√π : ℝ) : ℂ) := by rw [Real.sqrt_div' _ hπ.le]; push_cast; ring
    have eR : cexp (-(π / 2) * I * (ν - 1 / 2)) * (-I) = cexp (-(I * (ν * π / 2 + π / 4))) := by
      rw [show -I = cexp (-(π / 2 * I)) by rw [Complex.exp_neg, cexp_pi_div_two_mul_I, inv_I], ← Complex.exp_add]; ring_nf
    rw [hsq, ← eR, ofReal_one, mul_one]
    generalize cexp (-(π / 2) * I * (ν - 1 / 2)) = A
    generalize Gamma (ν + 1 / 2) = G at *
    generalize hankLapK 1 ν 0 z = Λ
    generalize cexp (I * z) = X
    field_simp
    linear_combination (-(A * z ^ ν * X * Λ)) * hs2
  rw [integral_poissonC_half hν hz, mul_sub, mul_left_comm C I, sub_eq_add_neg, ← h2, hankelH1] at h1
  rw [struveK]
  refine mul_left_cancel₀ I_ne_zero ?_
  linear_combination h1

/-- The integral of 11.5.2 is entire in `ν`. -/
theorem differentiable_integral_struveKInt {z : ℂ} (hz : 0 < z.re) : Differentiable ℂ fun ν => ∫ t in Ioi (0 : ℝ), struveKInt ν z t := by
  intro ν₀
  set F' : ℂ → ℝ → ℂ := fun ν t => struveKInt ν z t * (Real.log (1 + t ^ 2) : ℝ)
  have hd (t : ℝ) (ν : ℂ) : HasDerivAt (fun ν => struveKInt ν z t) (F' ν t) ν := by
    have hp : ((1 + t ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
    have h := (((hasDerivAt_id ν).sub_const (1 / 2)).const_cpow (Or.inl hp)).const_mul (cexp (-(z * t)))
    refine h.congr_deriv ?_
    simp only [F', struveKInt, id]
    rw [ofReal_log (by positivity)]; ring
  set r := ν₀.re + 1 - 1 / 2 + 1
  have hbound : ∀ t : ℝ, ∀ ν ∈ Metric.ball ν₀ 1, ‖F' ν t‖ ≤ (1 + t ^ 2) ^ r * Real.exp (-(z.re * t)) := by
    intro t ν hν
    have hp : (1 : ℝ) ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
    have hre : ν.re ≤ ν₀.re + 1 := by
      have h1 := abs_re_le_norm (ν - ν₀)
      have h2 : ‖ν - ν₀‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hν
      rw [sub_re] at h1; linarith [(abs_le.1 (h1.trans h2.le)).2]
    have hl0 := Real.log_nonneg hp
    have hl : Real.log (1 + t ^ 2) ≤ 1 + t ^ 2 := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    rw [norm_mul, norm_struveKInt, norm_real, Real.norm_of_nonneg hl0]
    calc _ ≤ (1 + t ^ 2) ^ (ν₀.re + 1 - 1 / 2) * Real.exp (-(z.re * t)) * (1 + t ^ 2) := by
          gcongr
      _ = _ := by
          have : (1 + t ^ 2) ^ r = (1 + t ^ 2) ^ (ν₀.re + 1 - 1 / 2) * (1 + t ^ 2) := by rw [Real.rpow_add (by linarith), Real.rpow_one]
          rw [this]; ring
  have hF'm : AEStronglyMeasurable (F' ν₀) (volume.restrict (Ioi 0)) := by
    refine Continuous.aestronglyMeasurable ((continuous_struveKInt ν₀ z).mul (continuous_ofReal.comp ?_))
    exact (by fun_prop : Continuous fun t : ℝ => 1 + t ^ 2).log fun t => by positivity
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds ν₀ one_pos)
    (Eventually.of_forall fun ν => (continuous_struveKInt ν z).aestronglyMeasurable) (integrableOn_struveKInt ν₀ hz) hF'm
    (Eventually.of_forall fun t ν hν => hbound t ν hν) (integrableOn_one_add_sq_rpow_mul_exp r hz)
    (Eventually.of_forall fun t ν _ => hd t ν)).2.differentiableAt

/-- `𝐇_ν(z)` and `𝐊_ν(z)` are entire in `ν`, `z ≠ 0`. -/
theorem differentiable_struveK_nu {z : ℂ} (hz : z ≠ 0) : Differentiable ℂ (fun ν => struveH ν z) ∧ Differentiable ℂ (fun ν => struveK ν z) := by
  have hq : (1 / 2 * z) ≠ 0 := mul_ne_zero (by norm_num) hz
  have h1 : Differentiable ℂ fun ν => struveH ν z := by
    have e : (fun ν => struveH ν z) = fun ν => (1 / 2 * z) ^ (ν + 1) * pseries (struveC ν) (1 / 4 * z ^ 2) := funext fun ν => struveH_eq ν z
    rw [e]
    have h0 : Differentiable ℂ fun ν : ℂ => (1 / 2 * z) ^ (ν + 1) := fun ν => (differentiableAt_id.add_const 1).const_cpow (Or.inl hq)
    exact h0.mul
      (differentiable_pseries_struveC.comp (by fun_prop : Differentiable ℂ fun ν : ℂ => (ν, 1 / 4 * z ^ 2)))
  exact ⟨h1, h1.sub (dlmf_10_2_3_entire_nu hz)⟩

/-- **DLMF 11.5.2**: `𝐊_ν(z) = 2(½z)^ν/(√πΓ(ν + ½)) ∫₀^∞e^{−zt}(1 + t²)^{ν−½}dt`, `ℜz > 0`, every `ν`. -/
theorem dlmf_11_5_2 (ν : ℂ) {z : ℂ} (hz : 0 < z.re) : struveK ν z =
    2 * (1 / 2 * z) ^ ν / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) *
      ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) * ((1 + t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) := by
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hz; exact lt_irrefl _ hz
  have hq : (1 / 2 * z) ≠ 0 := mul_ne_zero (by norm_num) hz0
  have h0 : Differentiable ℂ fun ν : ℂ => (1 / 2 * z) ^ ν := fun ν => differentiableAt_id.const_cpow (Or.inl hq)
  have hR : Differentiable ℂ fun ν => 2 * (1 / 2 * z) ^ ν / ((√π : ℝ) : ℂ) * (Gamma (ν + 1 / 2))⁻¹ * ∫ t in Ioi (0 : ℝ), struveKInt ν z t :=
    (((h0.const_mul 2).div_const _).mul
      (Complex.differentiable_one_div_Gamma.comp (differentiable_id.add_const (1 / 2)))).mul (differentiable_integral_struveKInt hz)
  have hloc : (fun ν => struveK ν z) =ᶠ[𝓝 1] fun ν =>
      2 * (1 / 2 * z) ^ ν / ((√π : ℝ) : ℂ) * (Gamma (ν + 1 / 2))⁻¹ * ∫ t in Ioi (0 : ℝ), struveKInt ν z t := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (show 1 / 2 < (1 : ℂ).re by norm_num)] with ν hν
    rw [struveK_eq_of_gt_half hν hz]; congr 1; rw [div_eq_mul_inv, mul_inv]; ring
  have h := congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun ν _ => (differentiable_struveK_nu hz0).2.analyticAt ν) (fun ν _ => hR.analyticAt ν) hloc) ν
  rw [h]
  change _ = _ * ∫ t in Ioi (0 : ℝ), struveKInt ν z t
  congr 1; rw [div_eq_mul_inv _ (_ * _), mul_inv]; ring

end Azurite.DLMF
