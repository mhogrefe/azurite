/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section8
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Analysis.SpecialFunctions.Integrability.Log
public import Mathlib.Analysis.SpecialFunctions.Integrals.Log

@[expose] public section

/-!
# DLMF §10.9(i): Bessel's and Poisson's integrals

* **10.9.1** (`dlmf_10_9_1`), **10.9.2** (`dlmf_10_9_2`, `n ∈ ℤ`): from the Fourier coefficients
  `∫_{−π}^{π} e^{iz sin θ} e^{−inθ} dθ = 2π J_n(z)` (`integral_exp_sin_mul_exp`: exponential series
  integrated termwise, `sin^m θ` expanded binomially in `e^{±iθ}`, orthogonality of `e^{ipθ}`;
  only `m = n + 2k` survives), then symmetrization to `[0, π]`, a quarter-period shift for the
  second form, and `J_{−n} = (−1)ⁿ J_n` with `θ ↦ π − θ` for `n < 0`.
* **10.9.4** first form (`dlmf_10_9_4_theta`) from the second by `t = cos θ`.
* **10.9.3** (`dlmf_10_9_3`, Neumann): from 10.8.2, `∫₀^{π/2} cos(z cos θ) dθ = (π/2) J₀(z)` and the
  log-moments `∫₀^{π/2} cos^{2k}θ ln sin θ dθ = −(π/2) C(2k,k) 4^{−k} (ln 2 + H_k/2)`
  (`logMoment_eq`: integration by parts, `logMoment_rec`, Wallis `integral_cos_pow_two_mul`).

**10.9.4** (`dlmf_10_9_4_t`, second form): for `ℜν > −½`,
`J_ν(z) = 2(½z)^ν/(π^{1/2} Γ(ν+½)) ∫₀¹ (1−t²)^{ν−½} cos(zt) dt`.

Expanding `cos(zt) = ∑ (−1)^k (zt)^{2k}/(2k)!` and integrating term by term (dominated by
`cosh|z| · (1−t²)^{ℜν−½}`, integrable for `ℜν > −½`), the moments are Beta integrals,
`∫₀¹ t^{2k}(1−t²)^{ν−½} dt = ½ B(k+½, ν+½)` (substitution `s = t²`,
`integral_pow_mul_one_sub_sq_cpow`), and Legendre's duplication formula turns the result into the
series 10.2.2.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Preliminaries -/

theorem norm_ofReal_cpow_le {x : ℝ} (hx : 0 ≤ x) (c : ℂ) : ‖(x : ℂ) ^ c‖ ≤ x ^ c.re := by
  rcases hx.lt_or_eq with h | rfl
  · rw [norm_cpow_eq_rpow_re_of_pos h]
  · by_cases hc : c = 0
    · simp [hc]
    · rw [ofReal_zero, zero_cpow hc, norm_zero]; exact Real.rpow_nonneg le_rfl _

/-- `(1 − t²)^r` is integrable on `[0, 1]` for `r > −1`. -/
theorem intervalIntegrable_one_sub_sq_rpow {r : ℝ} (hr : -1 < r) :
    IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) ^ r) volume 0 1 := by
  have h1 : IntervalIntegrable (fun t : ℝ => (1 - t) ^ r) volume 0 1 := by
    have := (intervalIntegral.intervalIntegrable_rpow' (a := 1 - 1) (b := 1 - 0) hr).comp_sub_left 1
    simp only [sub_self, sub_zero] at this
    exact this.symm
  have h2 := h1.mul_continuousOn (g := fun t : ℝ => (1 + t) ^ r)
    (fun t ht => by
      have : 0 < 1 + t := by
        rw [uIcc_of_le zero_le_one] at ht; linarith [ht.1]
      exact (Real.continuousAt_rpow_const _ _ (Or.inl this.ne')).continuousWithinAt.comp
        (continuous_const.add continuous_id).continuousWithinAt (mapsTo_univ _ _) |>.mono
          (subset_univ _))
  refine h2.congr fun t ht => ?_
  rw [uIoc_of_le zero_le_one] at ht
  rw [← Real.mul_rpow (by linarith [ht.2]) (by linarith [ht.1])]
  ring_nf

/-- `Γ(k + ½) k! = 4^{−k} π^{1/2} (2k)!`. -/
theorem Gamma_nat_add_half_mul_factorial (k : ℕ) :
    Gamma ((k : ℂ) + 1 / 2) * k ! = ((2 * k) ! : ℂ) / 4 ^ k * ((√π : ℝ) : ℂ) := by
  have h := Complex.Gamma_mul_Gamma_add_half ((k : ℂ) + 1 / 2)
  rw [show (1 : ℂ) - 2 * ((k : ℂ) + 1 / 2) = -((2 * k : ℕ) : ℂ) by push_cast; ring,
    show (k : ℂ) + 1 / 2 + 1 / 2 = (k : ℂ) + 1 by ring,
    show 2 * ((k : ℂ) + 1 / 2) = ((2 * k : ℕ) : ℂ) + 1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial] at h
  have hp : (2 : ℂ) ^ (-((2 * k : ℕ) : ℂ)) = (4 ^ k)⁻¹ := by
    rw [cpow_neg, cpow_natCast, pow_mul]; norm_num
  rw [h, hp]
  field_simp

/-! ### The moments -/

/-- `∫₀¹ t^{2k} (1 − t²)^a dt = ½ B(k + ½, a + 1)`. -/
theorem integral_pow_mul_one_sub_sq_cpow (k : ℕ) (a : ℂ) :
    ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (2 * k) * ((1 - t ^ 2 : ℝ) : ℂ) ^ a =
      1 / 2 * betaIntegral ((k : ℂ) + 1 / 2) (a + 1) := by
  rw [betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  have himg : (fun t : ℝ => t ^ 2) '' Ioo 0 1 = Ioo 0 1 := by
    ext s; constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩; exact ⟨by positivity, by nlinarith⟩
    · rintro ⟨h0, h1⟩
      refine ⟨Real.sqrt s, ⟨Real.sqrt_pos.2 h0, ?_⟩, Real.sq_sqrt h0.le⟩
      rw [Real.sqrt_lt' one_pos]; linarith
  have hcv := integral_image_eq_integral_abs_deriv_smul (s := Ioo (0 : ℝ) 1)
    (f := fun t : ℝ => t ^ 2) (f' := fun t => 2 * t) measurableSet_Ioo
    (fun x _ => by simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt)
    (fun x hx y hy hxy => by
      have := hx.1; have := hy.1
      simp only at hxy
      nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)])
    (fun s : ℝ => (s : ℂ) ^ ((k : ℂ) + 1 / 2 - 1) * (1 - (s : ℂ)) ^ (a + 1 - 1))
  rw [himg] at hcv
  rw [hcv, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have ht0 : 0 < t := ht.1
  simp only [real_smul, abs_of_pos (by positivity : (0 : ℝ) < 2 * t), add_sub_cancel_right]
  have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht0.ne'
  have e1 : ((t ^ 2 : ℝ) : ℂ) ^ ((k : ℂ) + 1 / 2 - 1) = (t : ℂ) ^ (2 * k) / t := by
    rw [show (k : ℂ) + 1 / 2 - 1 = (((k : ℝ) - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow (by positivity), ← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le,
      show ((2 : ℕ) : ℝ) * ((k : ℝ) - 1 / 2) = ((2 * k : ℕ) : ℝ) - 1 by push_cast; ring,
      Real.rpow_sub_one ht0.ne', Real.rpow_natCast]
    push_cast; ring
  rw [e1, ofReal_sub, ofReal_one, ofReal_pow]
  push_cast
  field_simp

/-! ### 10.9.4 -/

/-- **DLMF 10.9.4** (second form): for `ℜν > −½`,
`J_ν(z) = 2(½z)^ν/(π^{1/2} Γ(ν+½)) ∫₀¹ (1−t²)^{ν−½} cos(zt) dt`. -/
theorem dlmf_10_9_4_t {ν : ℂ} (hν : -1 / 2 < ν.re) (z : ℂ) :
    besselJ ν z = 2 * (1 / 2 * z) ^ ν / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) *
      ∫ t in (0 : ℝ)..1, ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * cos (z * t) := by
  set c : ℂ := ν - 1 / 2
  have hcre : -1 < c.re := by
    simp only [c, sub_re, one_div, inv_re, re_ofNat, normSq_ofNat]; linarith
  -- termwise integration
  set F : ℕ → ℝ → ℂ := fun k t =>
    (-1) ^ k * z ^ (2 * k) / ((2 * k) ! : ℂ) * ((t : ℂ) ^ (2 * k) * ((1 - t ^ 2 : ℝ) : ℂ) ^ c)
  set bound : ℕ → ℝ → ℝ := fun k t => ‖z‖ ^ (2 * k) / (2 * k) ! * (1 - t ^ 2) ^ c.re
  have hS : Summable fun k : ℕ => ‖z‖ ^ (2 * k) / ((2 * k) ! : ℝ) :=
    (Real.summable_pow_div_factorial ‖z‖).comp_injective (mul_right_injective₀ two_ne_zero)
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := 1) (F := F)
    (f := fun t => ((1 - t ^ 2 : ℝ) : ℂ) ^ c * cos (z * t)) bound
    (fun k => by
      refine (Measurable.aestronglyMeasurable ?_)
      simp only [F]
      fun_prop)
    (fun k => Eventually.of_forall fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht
      simp only [F, bound, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      have h1 : t ^ (2 * k) ≤ 1 := pow_le_one₀ ht.1.le ht.2
      have h2 := norm_ofReal_cpow_le (show (0 : ℝ) ≤ 1 - t ^ 2 by nlinarith [ht.1, ht.2]) c
      have h3 : 0 ≤ ‖z‖ ^ (2 * k) / ((2 * k) ! : ℝ) := by positivity
      calc ‖z‖ ^ (2 * k) / ((2 * k) ! : ℝ) * (t ^ (2 * k) * ‖((1 - t ^ 2 : ℝ) : ℂ) ^ c‖)
          ≤ ‖z‖ ^ (2 * k) / ((2 * k) ! : ℝ) * (1 * (1 - t ^ 2) ^ c.re) := by
            gcongr
        _ = _ := by ring)
    (Eventually.of_forall fun t _ => hS.mul_right _)
    (by
      simp only [bound]
      have : (fun t : ℝ => ∑' k : ℕ, ‖z‖ ^ (2 * k) / ((2 * k) ! : ℝ) * (1 - t ^ 2) ^ c.re) =
          fun t => (∑' k : ℕ, ‖z‖ ^ (2 * k) / ((2 * k) ! : ℝ)) * (1 - t ^ 2) ^ c.re :=
        funext fun t => tsum_mul_right
      rw [this]
      exact (intervalIntegrable_one_sub_sq_rpow hcre).const_mul _)
    (Eventually.of_forall fun t _ => by
      have := (Complex.hasSum_cos (z * t)).mul_left (((1 - t ^ 2 : ℝ) : ℂ) ^ c)
      refine this.congr_fun fun k => ?_
      simp only [F]; rw [mul_pow]; ring)
  -- the moments
  have hmom : ∀ k : ℕ, ∫ t in (0 : ℝ)..1, F k t =
      (-1) ^ k * z ^ (2 * k) / ((2 * k) ! : ℂ) *
        (1 / 2 * (Gamma ((k : ℂ) + 1 / 2) * Gamma (ν + 1 / 2) / Gamma (ν + k + 1))) := by
    intro k
    simp only [F]
    rw [intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_sq_cpow]
    have hk : 0 < ((k : ℂ) + 1 / 2).re := by simp; positivity
    have hv : 0 < (c + 1).re := by rw [add_re, one_re]; linarith
    have hb := Complex.Gamma_mul_Gamma_eq_betaIntegral hk hv
    have hΓ : Gamma ((k : ℂ) + 1 / 2 + (c + 1)) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp only [add_re] at hk hv ⊢; linarith)
    rw [show (k : ℂ) + 1 / 2 + (c + 1) = ν + k + 1 by simp only [c]; ring] at hΓ hb
    rw [show c + 1 = ν + 1 / 2 by simp only [c]; ring] at hb
    rw [show betaIntegral ((k : ℂ) + 1 / 2) (c + 1) =
      Gamma ((k : ℂ) + 1 / 2) * Gamma (ν + 1 / 2) / Gamma (ν + k + 1) by
        rw [show c + 1 = ν + 1 / 2 by simp only [c]; ring, hb]; field_simp]
  have hsum' := hsum.congr_fun fun k => (hmom k).symm
  -- compare with the series of `J_ν`
  have hΓh : Gamma (ν + 1 / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 Real.pi_pos)
  rw [besselJ, ← hsum'.tsum_eq, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hG := Gamma_nat_add_half_mul_factorial k
  have hf : ((k ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hf2 : (((2 * k) ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hΓk : Gamma (ν + k + 1) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hGk : Gamma ((k : ℂ) + 1 / 2) = ((2 * k) ! : ℂ) / 4 ^ k * ((√π : ℝ) : ℂ) / k ! := by
    rw [← hG]; field_simp
  rw [hGk, pow_mul, mul_pow]
  generalize Gamma (ν + 1 / 2) = G at hΓh ⊢
  generalize Gamma (ν + k + 1) = H at hΓk ⊢
  rw [div_pow, one_pow]
  field_simp


/-! ### 10.9.4, first form -/

theorem norm_cos_le_exp (w : ℂ) : ‖cos w‖ ≤ Real.exp ‖w‖ := by
  rw [Complex.cos]
  have h1 : ‖exp (w * I)‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.2 ((re_le_norm _).trans (by simp))
  have h2 : ‖exp (-w * I)‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]; exact Real.exp_le_exp.2 ((re_le_norm _).trans (by simp))
  calc ‖(exp (w * I) + exp (-w * I)) / 2‖ ≤ (‖exp (w * I)‖ + ‖exp (-w * I)‖) / 2 := by
        rw [norm_div, Complex.norm_ofNat]; gcongr; exact norm_add_le _ _
    _ ≤ (Real.exp ‖w‖ + Real.exp ‖w‖) / 2 := by gcongr
    _ = _ := by ring

/-- The integrand `g(t) = (1 − t²)^c cos(zt)` of 10.9.4 is integrable on `[0, 1]` (`ℜc > −1`). -/
theorem intervalIntegrable_poisson {c : ℂ} (hc : -1 < c.re) (z : ℂ) :
    IntervalIntegrable (fun t : ℝ => ((1 - t ^ 2 : ℝ) : ℂ) ^ c * cos (z * t)) volume 0 1 := by
  refine ((intervalIntegrable_one_sub_sq_rpow hc).const_mul (Real.exp ‖z‖)).mono_fun'
    (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [uIoc_of_le zero_le_one] at ht
  rw [norm_mul, mul_comm]
  refine mul_le_mul ((norm_cos_le_exp _).trans (Real.exp_le_exp.2 ?_))
    (norm_ofReal_cpow_le (by nlinarith [ht.1, ht.2]) c) (norm_nonneg _) (Real.exp_pos _).le
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
  nlinarith [norm_nonneg z, ht.2]

/-- `((x²)^{ν−½}) · x = x^{2ν}` for `x > 0`. -/
theorem sq_cpow_mul_self {x : ℝ} (hx : 0 < x) (ν : ℂ) :
    ((x ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * x = (x : ℂ) ^ (2 * ν) := by
  have hx2 : ((x ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  rw [cpow_def_of_ne_zero hx2, cpow_def_of_ne_zero hxc, ← ofReal_log (by positivity),
    Real.log_pow, ← ofReal_log hx.le]
  conv_lhs => rw [show (x : ℂ) = exp (Real.log x) by rw [← ofReal_exp, Real.exp_log hx]]
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

theorem cos_image_Ioo : Real.cos '' Ioo 0 π = Ioo (-1) 1 := by
  ext s; constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    exact ⟨by simpa using Real.cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl h1,
      by simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h1.le h0⟩
  · rintro ⟨h0, h1⟩
    refine ⟨Real.arccos s, ⟨Real.arccos_pos.2 h1, Real.arccos_lt_pi.2 h0⟩,
      Real.cos_arccos h0.le h1.le⟩

/-- `∫₀^π cos(z cos θ) (sin θ)^{2ν} dθ = 2 ∫₀¹ (1 − t²)^{ν−½} cos(zt) dt` for `ℜν > −½`. -/
theorem integral_poisson_theta {ν : ℂ} (hν : -1 / 2 < ν.re) (z : ℂ) :
    ∫ θ in (0 : ℝ)..π, cos (z * Real.cos θ) * ((Real.sin θ : ℝ) : ℂ) ^ (2 * ν) =
      2 * ∫ t in (0 : ℝ)..1, ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * cos (z * t) := by
  set g : ℝ → ℂ := fun t => ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * cos (z * t)
  have hc : -1 < (ν - 1 / 2).re := by
    simp only [sub_re, one_div, inv_re, re_ofNat, normSq_ofNat]; linarith
  have hg : IntervalIntegrable g volume 0 1 := intervalIntegrable_poisson hc z
  have heven : ∀ t : ℝ, g (-t) = g t := fun t => by
    simp only [g, neg_sq, Complex.ofReal_neg, mul_neg, Complex.cos_neg]
  have hgn : IntervalIntegrable g volume (-1) 0 := by
    have := (IntervalIntegrable.iff_comp_neg (f := g)).1 hg
    simp only [neg_zero] at this
    exact this.symm.congr fun t _ => heven t
  -- change of variables `t = cos θ`
  have hcv := integral_image_eq_integral_abs_deriv_smul (s := Ioo (0 : ℝ) π)
    (f := Real.cos) (f' := fun θ => -Real.sin θ) measurableSet_Ioo
    (fun x _ => (Real.hasDerivAt_cos x).hasDerivWithinAt)
    (Real.injOn_cos.mono Ioo_subset_Icc_self) g
  rw [cos_image_Ioo] at hcv
  have hlhs : ∫ θ in (0 : ℝ)..π, cos (z * Real.cos θ) * ((Real.sin θ : ℝ) : ℂ) ^ (2 * ν) =
      ∫ θ in Ioo 0 π, |-Real.sin θ| • g (Real.cos θ) := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    simp only [g, abs_neg, abs_of_pos hs, real_smul]
    rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by rw [Real.sin_sq], ← sq_cpow_mul_self hs ν]
    ring
  rw [hlhs, ← hcv, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_add_adjacent_intervals hgn hg]
  have hneg : ∫ t in (-1 : ℝ)..0, g t = ∫ t in (0 : ℝ)..1, g t := by
    have e := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) (f := g)
    rw [neg_zero] at e
    rw [← e]
    exact intervalIntegral.integral_congr fun t _ => heven t
  rw [hneg]; ring

/-- **DLMF 10.9.4** (first form): for `ℜν > −½`,
`J_ν(z) = (½z)^ν/(π^{1/2} Γ(ν+½)) ∫₀^π cos(z cos θ) (sin θ)^{2ν} dθ`. -/
theorem dlmf_10_9_4_theta {ν : ℂ} (hν : -1 / 2 < ν.re) (z : ℂ) :
    besselJ ν z = (1 / 2 * z) ^ ν / (((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2)) *
      ∫ θ in (0 : ℝ)..π, cos (z * Real.cos θ) * ((Real.sin θ : ℝ) : ℂ) ^ (2 * ν) := by
  rw [integral_poisson_theta hν, dlmf_10_9_4_t hν]; ring


/-! ### 10.9.1 -/

theorem Gamma_one_half_eq_sqrt : Gamma (1 / 2) = ((√π : ℝ) : ℂ) := by
  rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]; push_cast; rfl

/-- `∫₀^π cos(z sin θ) dθ = ∫₀^π cos(z cos θ) dθ`. -/
theorem integral_cos_sin_eq_cos_cos (z : ℂ) :
    ∫ θ in (0 : ℝ)..π, cos (z * Real.sin θ) = ∫ θ in (0 : ℝ)..π, cos (z * Real.cos θ) := by
  have hper : Function.Periodic (fun θ : ℝ => cos (z * Real.sin θ)) π := fun θ => by
    simp only [Real.sin_add_pi, ofReal_neg, mul_neg, Complex.cos_neg]
  have h1 := hper.intervalIntegral_add_eq 0 (-(π / 2))
  rw [zero_add] at h1
  rw [h1]
  have h2 := intervalIntegral.integral_comp_add_right (a := -(π / 2)) (b := π / 2)
    (fun θ : ℝ => cos (z * Real.cos θ)) (π / 2)
  rw [show -(π / 2) + π / 2 = (0 : ℝ) by ring, show π / 2 + π / 2 = π by ring] at h2
  rw [← h2, show -(π / 2) + π = π / 2 by ring]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [Real.cos_add_pi_div_two, ofReal_neg, mul_neg, Complex.cos_neg]

/-- **DLMF 10.9.1**: `J₀(z) = (1/π) ∫₀^π cos(z sin θ) dθ = (1/π) ∫₀^π cos(z cos θ) dθ`. -/
theorem dlmf_10_9_1 (z : ℂ) :
    besselJ 0 z = 1 / π * ∫ θ in (0 : ℝ)..π, cos (z * Real.sin θ) ∧
      besselJ 0 z = 1 / π * ∫ θ in (0 : ℝ)..π, cos (z * Real.cos θ) := by
  have h : besselJ 0 z = 1 / π * ∫ θ in (0 : ℝ)..π, cos (z * Real.cos θ) := by
    have := dlmf_10_9_4_theta (ν := 0) (by norm_num) z
    simp only [cpow_zero, mul_zero, zero_add, Gamma_one_half_eq_sqrt, mul_one] at this
    rw [this]
    have hs : ((√π : ℝ) : ℂ) * ((√π : ℝ) : ℂ) = π := by
      rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
    rw [hs, one_div]
  exact ⟨h.trans (by rw [integral_cos_sin_eq_cos_cos]), h⟩


/-! ### Fourier coefficients of `e^{iz sin θ}` -/

theorem integral_exp_int_mul_I (p : ℤ) :
    ∫ θ in (-π)..π, exp ((p : ℂ) * θ * I) = if p = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hp
  · subst hp; simp; ring
  · have hc : (p : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hp) I_ne_zero
    have e : (fun θ : ℝ => exp ((p : ℂ) * θ * I)) = fun θ : ℝ => exp ((p * I) * θ) :=
      funext fun θ => by ring_nf
    rw [e, integral_exp_mul_complex hc]
    have h2 : exp ((p : ℂ) * I * (π : ℝ)) = exp ((p : ℂ) * I * ((-π : ℝ) : ℂ)) := by
      have h := Complex.exp_int_mul_two_pi_mul_I p
      rw [show (p : ℂ) * I * (π : ℝ) = (p : ℂ) * I * ((-π : ℝ) : ℂ) + p * (2 * π * I) by
        push_cast; ring, Complex.exp_add, h, mul_one]
    rw [h2, sub_self, zero_div]

theorem ofReal_sin_eq (θ : ℝ) :
    ((Real.sin θ : ℝ) : ℂ) = (2 * I)⁻¹ * (exp ((θ : ℂ) * I) - exp (-((θ : ℂ) * I))) := by
  rw [ofReal_sin, Complex.sin]
  field_simp
  ring_nf
  rw [I_sq]; ring

/-- `sin^m θ = (2i)^{−m} ∑_j C(m,j) (−1)^{m−j} e^{i(2j−m)θ}`. -/
theorem sin_pow_eq_sum (θ : ℝ) (m : ℕ) :
    ((Real.sin θ : ℝ) : ℂ) ^ m = (2 * I)⁻¹ ^ m * ∑ j ∈ Finset.range (m + 1),
      (m.choose j : ℂ) * (-1) ^ (m - j) * exp (((2 * j - m : ℤ) : ℂ) * θ * I) := by
  rw [ofReal_sin_eq, mul_pow, sub_eq_add_neg, add_pow]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [neg_pow, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
  have h := Complex.exp_add ((j : ℂ) * ((θ : ℂ) * I)) (((m - j : ℕ) : ℂ) * -((θ : ℂ) * I))
  have harg : (j : ℂ) * ((θ : ℂ) * I) + ((m - j : ℕ) : ℂ) * -((θ : ℂ) * I) =
      ((2 * j - m : ℤ) : ℂ) * θ * I := by
    push_cast [Nat.cast_sub hj']; ring
  rw [harg] at h
  rw [h]; ring

/-- The inner sum: `∑_j C(m,j)(−1)^{m−j} [2j − m = n]`. -/
noncomputable def fourierS (m n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (m + 1),
    (m.choose j : ℂ) * (-1) ^ (m - j) * (if (2 * j - m : ℤ) - n = 0 then 1 else 0)

theorem fourierS_add (n k : ℕ) :
    fourierS (n + 2 * k) n = ((n + 2 * k).choose (n + k) : ℂ) * (-1) ^ k := by
  rw [fourierS, Finset.sum_eq_single (n + k)]
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by push_cast; ring)), mul_one,
      show n + 2 * k - (n + k) = k by omega]
  · intro j _ hj
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

theorem fourierS_of_not (m n : ℕ) (h : ∀ k : ℕ, n + 2 * k ≠ m) : fourierS m n = 0 := by
  rw [fourierS]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [ite_eq_right_of_eq_false _ _ (eq_false fun he => h (j - n) (by omega)), mul_zero]

/-- `∫_{−π}^{π} sin^m θ e^{−inθ} dθ = 2π (2i)^{−m} fourierS m n`. -/
theorem integral_sin_pow_mul_exp (m n : ℕ) :
    ∫ θ in (-π)..π, ((Real.sin θ : ℝ) : ℂ) ^ m * exp (-((n : ℂ) * θ * I)) =
      2 * π * ((2 * I)⁻¹ ^ m * fourierS m n) := by
  have e : ∀ θ : ℝ, ((Real.sin θ : ℝ) : ℂ) ^ m * exp (-((n : ℂ) * θ * I)) =
      (2 * I)⁻¹ ^ m * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) * (-1) ^ (m - j) *
        exp ((((2 * j - m : ℤ) - n : ℤ) : ℂ) * θ * I) := by
    intro θ
    rw [sin_pow_eq_sum, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← Complex.exp_add]; push_cast; ring_nf
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I, fourierS,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  · intro j _
    apply Continuous.intervalIntegrable
    fun_prop

/-- `∫_{−π}^{π} e^{iz sin θ} e^{−inθ} dθ = 2π J_n(z)`. -/
theorem integral_exp_sin_mul_exp (n : ℕ) (z : ℂ) :
    ∫ θ in (-π)..π, exp (I * z * Real.sin θ) * exp (-((n : ℂ) * θ * I)) = 2 * π * besselJ n z := by
  -- termwise integration of the exponential series
  set F : ℕ → ℝ → ℂ := fun m θ =>
    (I * z) ^ m / m ! * (((Real.sin θ : ℝ) : ℂ) ^ m * exp (-((n : ℂ) * θ * I)))
  have hS := Real.summable_pow_div_factorial ‖z‖
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := -π) (b := π) (F := F)
    (f := fun θ => exp (I * z * Real.sin θ) * exp (-((n : ℂ) * θ * I)))
    (fun m _ => ‖z‖ ^ m / m !)
    (fun m => (by simp only [F]; fun_prop : Continuous (F m)).aestronglyMeasurable)
    (fun m => Eventually.of_forall fun θ _ => by
      simp only [F, norm_mul, norm_div, norm_pow, Complex.norm_natCast, norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      rw [show -((n : ℂ) * θ * I) = ((-(n * θ) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      have h1 : |Real.sin θ| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one θ)
      calc ‖z‖ ^ m / (m ! : ℝ) * |Real.sin θ| ^ m ≤ ‖z‖ ^ m / (m ! : ℝ) * 1 := by gcongr
        _ = _ := mul_one _)
    (Eventually.of_forall fun θ _ => hS)
    intervalIntegrable_const
    (Eventually.of_forall fun θ _ => by
      have h := (NormedSpace.expSeries_div_hasSum_exp (I * z * Real.sin θ)).mul_right
        (exp (-((n : ℂ) * θ * I)))
      rw [← Complex.exp_eq_exp_ℂ] at h
      refine h.congr_fun fun m => ?_
      simp only [F]; rw [mul_pow]; ring)
  have hmom : ∀ m, ∫ θ in (-π)..π, F m θ = 2 * π * ((I * z) ^ m / m ! * ((2 * I)⁻¹ ^ m *
      fourierS m n)) := by
    intro m
    simp only [F]
    rw [intervalIntegral.integral_const_mul, integral_sin_pow_mul_exp]; ring
  have hsum' := hsum.congr_fun fun m => (hmom m).symm
  -- the series of `J_n`
  have hJ : HasSum (fun k : ℕ => 2 * π * ((I * z) ^ (n + 2 * k) / (n + 2 * k) ! *
      ((2 * I)⁻¹ ^ (n + 2 * k) * fourierS (n + 2 * k) n))) (2 * π * besselJ n z) := by
    have hs := ((besselC_entire n).summable (1 / 4 * z ^ 2)).hasSum
    have h2 := (hs.mul_left ((1 / 2 * z) ^ (n : ℂ))).mul_left (2 * (π : ℂ))
    rw [besselJ_eq_G]
    refine h2.congr_fun fun k => ?_
    rw [fourierS_add, besselC, cpow_natCast]
    rw [show (n : ℂ) + k + 1 = ((n + k : ℕ) : ℂ) + 1 by push_cast; ring,
      Complex.Gamma_nat_eq_factorial]
    have hc := Nat.choose_mul_factorial_mul_factorial (show n + k ≤ n + 2 * k by omega)
    rw [show n + 2 * k - (n + k) = k by omega] at hc
    have hk : ((k ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hnk : (((n + k) ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hm : (((n + 2 * k) ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hc' : ((n + 2 * k).choose (n + k) : ℂ) = ((n + 2 * k) ! : ℂ) / ((n + k) ! * k !) := by
      rw [eq_div_iff (mul_ne_zero hnk hk)]
      exact_mod_cast (by rw [← mul_assoc]; exact hc)
    rw [hc']
    have hsq : (I * z) ^ 2 * (2 * I)⁻¹ ^ 2 = 1 / 4 * z ^ 2 := by
      rw [mul_pow, inv_pow, mul_pow, I_sq]; field_simp; ring
    have hI : (I * z) ^ (2 * k) * (2 * I)⁻¹ ^ (2 * k) = (1 / 4 * z ^ 2) ^ k := by
      rw [pow_mul, pow_mul, ← mul_pow, hsq]
    have hI2 : (I * z) ^ n * (2 * I)⁻¹ ^ n = (1 / 2 * z) ^ n := by
      rw [← mul_pow]; congr 1; field_simp
    rw [pow_add (I * z), pow_add (2 * I)⁻¹]
    rw [show (I * z) ^ n * (I * z) ^ (2 * k) / ((n + 2 * k) ! : ℂ) *
        ((2 * I)⁻¹ ^ n * (2 * I)⁻¹ ^ (2 * k) * (((n + 2 * k) ! : ℂ) / ((n + k) ! * k !) *
          (-1) ^ k)) = ((I * z) ^ n * (2 * I)⁻¹ ^ n) * ((I * z) ^ (2 * k) * (2 * I)⁻¹ ^ (2 * k)) *
          ((-1) ^ k / ((n + k) ! * k !)) by field_simp, hI, hI2]
    ring
  have hJ' : HasSum (fun m => 2 * π * ((I * z) ^ m / m ! * ((2 * I)⁻¹ ^ m * fourierS m n)))
      (2 * π * besselJ n z) := by
    have hinj : Function.Injective fun k : ℕ => n + 2 * k := fun a b h => by simp at h; omega
    refine (hinj.hasSum_iff fun m hm => ?_).1 hJ
    rw [fourierS_of_not m n fun k hk => hm ⟨k, hk⟩]; simp
  exact hsum'.unique hJ'


/-! ### 10.9.2 -/

/-- `∫_{−π}^{π} f = ∫₀^π (f(θ) + f(−θ)) dθ` for continuous `f`. -/
theorem integral_neg_pi_pi_eq_add_neg {f : ℝ → ℂ} (hf : Continuous f) :
    ∫ θ in (-π)..π, f θ = ∫ θ in (0 : ℝ)..π, (f θ + f (-θ)) := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _), intervalIntegral.integral_add (f := f) (g := fun θ => f (-θ))
    (hf.intervalIntegrable _ _) ((hf.comp continuous_neg).intervalIntegrable _ _)]
  have e := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := π) (f := f)
  rw [neg_zero] at e
  rw [← e]; ring

theorem cos_eq_half_exp (w : ℂ) : cos w = (exp (I * w) + exp (-(I * w))) / 2 := by
  rw [Complex.cos]; ring_nf

/-- **DLMF 10.9.2** for `n ∈ ℕ`, first form. -/
theorem besselJ_nat_integral_sin (n : ℕ) (z : ℂ) :
    besselJ n z = 1 / π * ∫ θ in (0 : ℝ)..π, cos (z * Real.sin θ - n * θ) := by
  have h := integral_exp_sin_mul_exp n z
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [integral_neg_pi_pi_eq_add_neg (by fun_prop)] at h
  have e : ∀ θ : ℝ, exp (I * z * Real.sin θ) * exp (-((n : ℂ) * θ * I)) +
      exp (I * z * Real.sin (-θ)) * exp (-((n : ℂ) * ((-θ : ℝ) : ℂ) * I)) =
      2 * cos (z * Real.sin θ - n * θ) := by
    intro θ
    rw [cos_eq_half_exp, Real.sin_neg, ← Complex.exp_add, ← Complex.exp_add]
    push_cast
    ring_nf
  simp_rw [e] at h
  rw [intervalIntegral.integral_const_mul] at h
  field_simp
  linear_combination (-1 / 2 : ℂ) * h

/-- **DLMF 10.9.2** for `n ∈ ℕ`, second form. -/
theorem besselJ_nat_integral_cos (n : ℕ) (z : ℂ) :
    besselJ n z = (I ^ n)⁻¹ / π * ∫ θ in (0 : ℝ)..π, exp (I * z * Real.cos θ) * cos (n * θ) := by
  have h := integral_exp_sin_mul_exp n z
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  set F : ℝ → ℂ := fun θ => exp (I * z * Real.sin θ) * exp (-((n : ℂ) * θ * I))
  have hper : Function.Periodic F (2 * π) := fun θ => by
    simp only [F, Real.sin_add_two_pi]
    rw [show -((n : ℂ) * ((θ + 2 * π : ℝ) : ℂ) * I) = -((n : ℂ) * θ * I) + -(n * (2 * π * I)) by
      push_cast; ring, Complex.exp_add, show -((n : ℂ) * (2 * π * I)) = ((-n : ℤ) : ℂ) *
        (2 * π * I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h1 := hper.intervalIntegral_add_eq (-π) (-(π / 2))
  rw [show -π + 2 * π = π by ring] at h1
  rw [h1] at h
  have h2 := intervalIntegral.integral_comp_add_right (a := -π) (b := π) F (π / 2)
  rw [show -π + π / 2 = -(π / 2) by ring, show π + π / 2 = -(π / 2) + 2 * π by ring] at h2
  rw [← h2] at h
  have hshift : ∀ θ : ℝ, F (θ + π / 2) = (I ^ n)⁻¹ * (exp (I * z * Real.cos θ) *
      exp (-((n : ℂ) * θ * I))) := by
    intro θ
    simp only [F, Real.sin_add_pi_div_two]
    have hi : exp (-((n : ℂ) * (π / 2 * I))) = (I ^ n)⁻¹ := by
      rw [show -((n : ℂ) * (π / 2 * I)) = -((n : ℂ) * (π / 2 * I)) from rfl, Complex.exp_neg,
        Complex.exp_natCast_mul, exp_pi_div_two_mul_I]
    rw [← hi, show -((n : ℂ) * ((θ + π / 2 : ℝ) : ℂ) * I) = -((n : ℂ) * θ * I) +
      -((n : ℂ) * (π / 2 * I)) by push_cast; ring, Complex.exp_add]
    ring
  simp_rw [hshift] at h
  rw [intervalIntegral.integral_const_mul, integral_neg_pi_pi_eq_add_neg (by fun_prop)] at h
  have e : ∀ θ : ℝ, exp (I * z * Real.cos θ) * exp (-((n : ℂ) * θ * I)) +
      exp (I * z * Real.cos (-θ)) * exp (-((n : ℂ) * ((-θ : ℝ) : ℂ) * I)) =
      2 * (exp (I * z * Real.cos θ) * cos (n * θ)) := by
    intro θ
    rw [cos_eq_half_exp, Real.cos_neg]
    push_cast
    ring_nf
  simp_rw [e] at h
  rw [intervalIntegral.integral_const_mul] at h
  have hI : (I ^ n) ≠ 0 := pow_ne_zero _ I_ne_zero
  field_simp
  field_simp at h
  linear_combination (-1 : ℂ) * h

theorem cos_add_nat_mul_pi (w : ℂ) (n : ℕ) : cos (w + n * π) = (-1) ^ n * cos w := by
  rw [Complex.cos_add, show (n : ℂ) * π = ((n * π : ℝ) : ℂ) by push_cast; ring, ← ofReal_cos,
    ← ofReal_sin, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
  push_cast; ring

/-- **DLMF 10.9.2**: for `n ∈ ℤ`,
`J_n(z) = (1/π) ∫₀^π cos(z sin θ − nθ) dθ = (i^{−n}/π) ∫₀^π e^{iz cos θ} cos(nθ) dθ`. -/
theorem dlmf_10_9_2 (n : ℤ) (z : ℂ) :
    besselJ n z = 1 / π * ∫ θ in (0 : ℝ)..π, cos (z * Real.sin θ - n * θ) ∧
      besselJ n z = I ^ (-n) / π * ∫ θ in (0 : ℝ)..π, exp (I * z * Real.cos θ) * cos (n * θ) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simp only [Int.cast_natCast, zpow_neg, zpow_natCast]
    exact ⟨besselJ_nat_integral_sin m z, besselJ_nat_integral_cos m z⟩
  · have hJ := besselJ_neg_int (m : ℤ) z
    simp only [Int.cast_neg, Int.cast_natCast, zpow_natCast] at hJ ⊢
    rw [hJ, neg_neg, zpow_natCast]
    constructor
    · rw [besselJ_nat_integral_sin]
      have e := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := π)
        (fun θ : ℝ => cos (z * Real.sin θ - -(m : ℂ) * θ)) π
      rw [sub_self, sub_zero] at e
      rw [← e]
      have e2 : ∀ θ : ℝ, cos (z * Real.sin (π - θ) - -(m : ℂ) * ((π - θ : ℝ) : ℂ)) =
          (-1) ^ m * cos (z * Real.sin θ - m * θ) := by
        intro θ
        rw [Real.sin_pi_sub, ← cos_add_nat_mul_pi]
        congr 1; push_cast; ring
      simp_rw [e2, intervalIntegral.integral_const_mul]
      ring
    · rw [besselJ_nat_integral_cos]
      have e2 : ∀ θ : ℝ, cos ((-(m : ℂ)) * θ) = cos ((m : ℂ) * θ) := fun θ => by
        rw [neg_mul, Complex.cos_neg]
      simp_rw [e2]
      have hI : (I ^ m) ≠ 0 := pow_ne_zero _ I_ne_zero
      have hII : I ^ m * I ^ m = (-1) ^ m := by rw [← mul_pow, I_mul_I]
      field_simp
      linear_combination (-(∫ θ in (0 : ℝ)..π, exp (I * z * Real.cos θ) * cos ((m : ℂ) * θ))) * hII


/-! ### 10.9.3: the log-moments -/

/-- `w_k = C(2k, k)/4^k`. -/
noncomputable def wallisW (k : ℕ) : ℝ := ((2 * k).choose k : ℝ) / 4 ^ k

theorem wallisW_succ (k : ℕ) : wallisW (k + 1) = wallisW k * (2 * k + 1) / (2 * k + 2) := by
  unfold wallisW
  have h := Nat.succ_mul_centralBinom_succ k
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
  have h' : ((2 * (k + 1)).choose (k + 1) : ℝ) * (k + 1) =
      2 * (2 * k + 1) * ((2 * k).choose k) := by
    exact_mod_cast (by linarith [h] : (2 * (k + 1)).choose (k + 1) * (k + 1) =
      2 * (2 * k + 1) * (2 * k).choose k)
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [pow_succ]
  field_simp
  linear_combination 2 * h'

/-- Wallis: `∫₀^{π/2} cos^{2k} = (π/2) w_k`. -/
theorem integral_cos_pow_two_mul (k : ℕ) :
    ∫ θ in (0 : ℝ)..(π / 2), Real.cos θ ^ (2 * k) = π / 2 * wallisW k := by
  induction k with
  | zero => simp [wallisW]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, integral_cos_pow, ih, wallisW_succ]
    simp only [Real.cos_pi_div_two, Real.sin_zero, ne_eq, add_eq_zero, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, zero_mul, mul_zero, sub_self, zero_div, zero_add]
    push_cast
    field_simp

/-- Integration by parts: `m_k − m_{k+1} = (m_{k+1} + W_{k+1})/(2k+1)`. -/
theorem logMoment_rec (k : ℕ) :
    (2 * k + 1) * ((∫ θ in (0 : ℝ)..(π / 2), Real.cos θ ^ (2 * k) * Real.log (Real.sin θ)) -
      ∫ θ in (0 : ℝ)..(π / 2), Real.cos θ ^ (2 * k + 2) * Real.log (Real.sin θ)) =
    (∫ θ in (0 : ℝ)..(π / 2), Real.cos θ ^ (2 * k + 2) * Real.log (Real.sin θ)) +
      ∫ θ in (0 : ℝ)..(π / 2), Real.cos θ ^ (2 * k + 2) := by
  set u : ℝ → ℝ := fun θ => Real.sin θ * Real.log (Real.sin θ)
  set u' : ℝ → ℝ := fun θ => Real.cos θ * Real.log (Real.sin θ) + Real.cos θ
  set v : ℝ → ℝ := fun θ => -(Real.cos θ ^ (2 * k + 1) / (2 * k + 1))
  set v' : ℝ → ℝ := fun θ => Real.cos θ ^ (2 * k) * Real.sin θ
  have hk : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hls : IntervalIntegrable (fun θ => Real.log (Real.sin θ)) volume 0 (π / 2) :=
    intervalIntegrable_log_sin
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    (a := 0) (b := π / 2) (u := u) (v := v) (u' := u') (v' := v')
    ((Real.continuous_mul_log.comp Real.continuous_sin).continuousOn)
    (by fun_prop)
    (fun x hx => by
      rw [min_eq_left (by positivity), max_eq_right (by positivity)] at hx
      have hs : 0 < Real.sin x :=
        Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
      have := ((Real.hasDerivAt_sin x).mul ((Real.hasDerivAt_sin x).log hs.ne')).hasDerivWithinAt
        (s := Ioi x)
      refine this.congr_deriv ?_
      simp only [u']; field_simp)
    (fun x _ => by
      have := (((Real.hasDerivAt_cos x).pow (2 * k + 1)).div_const (2 * k + 1)).neg
      refine (this.hasDerivWithinAt (s := Ioi x)).congr_deriv ?_
      simp only [v']; push_cast; field_simp)
    ((hls.continuousOn_mul Real.continuous_cos.continuousOn).add
      (Real.continuous_cos.intervalIntegrable _ _))
    ((by fun_prop : Continuous v').intervalIntegrable _ _)
  have hb : u (π / 2) * v (π / 2) - u 0 * v 0 = 0 := by
    simp [u, v, Real.sin_pi_div_two, Real.sin_zero]
  rw [hb, zero_sub] at hibp
  -- left side: `∫ u v' = m_k − m_{k+1}`
  have hL : ∫ θ in (0 : ℝ)..(π / 2), u θ * v' θ =
      (∫ θ in (0 : ℝ)..(π / 2), Real.cos θ ^ (2 * k) * Real.log (Real.sin θ)) -
        ∫ θ in (0 : ℝ)..(π / 2), Real.cos θ ^ (2 * k + 2) * Real.log (Real.sin θ) := by
    rw [← intervalIntegral.integral_sub (hls.continuousOn_mul (by fun_prop))
      (hls.continuousOn_mul (by fun_prop))]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [u, v']
    have := Real.sin_sq_add_cos_sq θ
    rw [pow_add]
    linear_combination (Real.cos θ ^ (2 * k) * Real.log (Real.sin θ)) * this
  -- right side
  have hR : ∫ θ in (0 : ℝ)..(π / 2), u' θ * v θ = -((∫ θ in (0 : ℝ)..(π / 2),
      Real.cos θ ^ (2 * k + 2) * Real.log (Real.sin θ)) +
      ∫ θ in (0 : ℝ)..(π / 2), Real.cos θ ^ (2 * k + 2)) / (2 * k + 1) := by
    rw [← intervalIntegral.integral_add
      (hls.continuousOn_mul (g := fun θ => Real.cos θ ^ (2 * k + 2)) (by fun_prop))
      ((by fun_prop : Continuous fun θ : ℝ => Real.cos θ ^ (2 * k + 2)).intervalIntegrable _ _),
      ← intervalIntegral.integral_neg, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [u', v]
    field_simp; ring
  rw [hL, hR] at hibp
  field_simp at hibp
  linear_combination hibp

/-- `∫₀^{π/2} cos^{2k} θ ln sin θ dθ = −(π/2) w_k (ln 2 + H_k/2)`. -/
theorem logMoment_eq (k : ℕ) :
    ∫ θ in (0 : ℝ)..(π / 2), Real.cos θ ^ (2 * k) * Real.log (Real.sin θ) =
      -(π / 2) * wallisW k * (Real.log 2 + harmonic k / 2) := by
  induction k with
  | zero =>
    simp only [mul_zero, pow_zero, one_mul]
    rw [integral_log_sin_zero_pi_div_two]
    simp [wallisW]
    ring
  | succ k ih =>
    have hr := logMoment_rec k
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, integral_cos_pow_two_mul, ih] at hr
    generalize ∫ θ in (0 : ℝ)..(π / 2), Real.cos θ ^ (2 * (k + 1)) * Real.log (Real.sin θ) = m
      at hr ⊢
    have hk : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hm : m = ((2 * k + 1) * (-(π / 2) * wallisW k * (Real.log 2 + harmonic k / 2)) -
        π / 2 * wallisW (k + 1)) / (2 * k + 2) := by
      field_simp; linarith [hr]
    rw [hm, wallisW_succ, harmonic_succ]
    push_cast
    field_simp
    ring


/-! ### 10.9.3 -/

/-- `∫₀^{π/2} cos(z cos θ) dθ = (π/2) J₀(z)`. -/
theorem integral_cos_cos_half (z : ℂ) :
    ∫ θ in (0 : ℝ)..(π / 2), cos (z * Real.cos θ) = π / 2 * besselJ 0 z := by
  have h := (dlmf_10_9_1 z).2
  have hc : Continuous fun θ : ℝ => cos (z * Real.cos θ) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π / 2) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)] at h
  have e := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := π / 2)
    (fun θ : ℝ => cos (z * Real.cos θ)) π
  rw [sub_zero, show π - π / 2 = π / 2 by ring] at e
  rw [← e] at h
  have e2 : ∀ θ : ℝ, cos (z * Real.cos (π - θ)) = cos (z * Real.cos θ) := fun θ => by
    rw [Real.cos_pi_sub, ofReal_neg, mul_neg, Complex.cos_neg]
  simp_rw [e2] at h
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp at h ⊢
  linear_combination (-1 : ℂ) * h

/-- `∫₀^{π/2} cos(z cos θ) ln sin θ dθ = ∑ (−1)^k z^{2k}/(2k)! m_k`. -/
theorem hasSum_integral_cos_cos_log_sin (z : ℂ) :
    HasSum (fun k : ℕ => (-1) ^ k * z ^ (2 * k) / ((2 * k) ! : ℂ) *
        ((-(π / 2) * wallisW k * (Real.log 2 + harmonic k / 2) : ℝ) : ℂ))
      (∫ θ in (0 : ℝ)..(π / 2), cos (z * Real.cos θ) * Real.log (Real.sin θ)) := by
  have hls : IntervalIntegrable (fun θ => Real.log (Real.sin θ)) volume 0 (π / 2) :=
    intervalIntegrable_log_sin
  have hS : Summable fun k : ℕ => ‖z‖ ^ (2 * k) / ((2 * k) ! : ℝ) :=
    (Real.summable_pow_div_factorial ‖z‖).comp_injective (mul_right_injective₀ two_ne_zero)
  set F : ℕ → ℝ → ℂ := fun k θ => (-1) ^ k * z ^ (2 * k) / ((2 * k) ! : ℂ) *
    ((Real.cos θ ^ (2 * k) * Real.log (Real.sin θ) : ℝ) : ℂ)
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := π / 2) (F := F)
    (f := fun θ => cos (z * Real.cos θ) * Real.log (Real.sin θ))
    (fun k θ => ‖z‖ ^ (2 * k) / ((2 * k) ! : ℝ) * |Real.log (Real.sin θ)|)
    (fun k => (Measurable.aestronglyMeasurable (by simp only [F]; fun_prop)))
    (fun k => Eventually.of_forall fun θ _ => by
      simp only [F, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |Real.cos θ| ^ (2 * k) ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ)
      calc ‖z‖ ^ (2 * k) / ((2 * k) ! : ℝ) * (|Real.cos θ| ^ (2 * k) * |Real.log (Real.sin θ)|)
          ≤ ‖z‖ ^ (2 * k) / ((2 * k) ! : ℝ) * (1 * |Real.log (Real.sin θ)|) := by gcongr
        _ = _ := by ring)
    (Eventually.of_forall fun θ _ => hS.mul_right _)
    (by
      have : (fun θ : ℝ => ∑' k : ℕ, ‖z‖ ^ (2 * k) / ((2 * k) ! : ℝ) * |Real.log (Real.sin θ)|)
          = fun θ => (∑' k : ℕ, ‖z‖ ^ (2 * k) / ((2 * k) ! : ℝ)) * |Real.log (Real.sin θ)| :=
        funext fun θ => tsum_mul_right
      rw [this]
      exact hls.abs.const_mul _)
    (Eventually.of_forall fun θ _ => by
      have := (Complex.hasSum_cos (z * Real.cos θ)).mul_right ((Real.log (Real.sin θ) : ℝ) : ℂ)
      refine this.congr_fun fun k => ?_
      simp only [F]; push_cast; rw [mul_pow]; ring)
  refine hsum.congr_fun fun k => ?_
  simp only [F]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, logMoment_eq]

/-- `z^{2k} w_k/(2k)! = (¼z²)^k/(k!)²`. -/
theorem pow_mul_wallisW (z : ℂ) (k : ℕ) :
    z ^ (2 * k) / ((2 * k) ! : ℂ) * (wallisW k : ℂ) = (1 / 4 * z ^ 2) ^ k / (k ! : ℂ) ^ 2 := by
  have hc := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  rw [show 2 * k - k = k by omega] at hc
  have hk : ((k ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have h2k : (((2 * k) ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hc' : ((2 * k).choose k : ℂ) * k ! * k ! = (2 * k) ! := by exact_mod_cast hc
  rw [wallisW]
  push_cast
  rw [mul_pow, pow_mul, div_pow, one_pow]
  field_simp
  linear_combination (z ^ 2) ^ k * hc'

/-- **DLMF 10.9.3** (Neumann's integral): for `z ≠ 0`,
`Y₀(z) = (4/π²) ∫₀^{π/2} cos(z cos θ) (γ + ln(2z sin²θ)) dθ`. -/
theorem dlmf_10_9_3 {z : ℂ} (hz : z ≠ 0) :
    besselY 0 z = 4 / π ^ 2 * ∫ θ in (0 : ℝ)..(π / 2), cos (z * Real.cos θ) *
      ((Real.eulerMascheroniConstant : ℝ) + log (2 * z * (Real.sin θ : ℂ) ^ 2)) := by
  set γ : ℂ := ((Real.eulerMascheroniConstant : ℝ) : ℂ)
  set u : ℂ := 1 / 4 * z ^ 2
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hls : IntervalIntegrable (fun θ => Real.log (Real.sin θ)) volume 0 (π / 2) :=
    intervalIntegrable_log_sin
  -- the integrand, a.e.
  have hcongr : ∫ θ in (0 : ℝ)..(π / 2), cos (z * Real.cos θ) *
      (γ + log (2 * z * (Real.sin θ : ℂ) ^ 2)) =
      ∫ θ in (0 : ℝ)..(π / 2), ((γ + Real.log 2 + log z) * cos (z * Real.cos θ) +
        2 * (cos (z * Real.cos θ) * Real.log (Real.sin θ))) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun θ hθ => ?_)
    rw [uIoc_of_le (by positivity)] at hθ
    have hs : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hl : log (2 * z * (Real.sin θ : ℂ) ^ 2) =
        Real.log 2 + 2 * Real.log (Real.sin θ) + log z := by
      rw [show 2 * z * (Real.sin θ : ℂ) ^ 2 = ((2 * Real.sin θ ^ 2 : ℝ) : ℂ) * z by push_cast; ring,
        log_ofReal_mul (by positivity) hz, Real.log_mul (by norm_num) (by positivity),
        Real.log_pow]
      push_cast; ring
    rw [hl]; ring
  have hc : Continuous fun θ : ℝ => cos (z * Real.cos θ) := by fun_prop
  have hint2 : IntervalIntegrable (fun θ : ℝ => cos (z * Real.cos θ) * Real.log (Real.sin θ))
      volume 0 (π / 2) := by
    refine (hls.abs.const_mul (Real.exp ‖z‖)).mono_fun' (by fun_prop) ?_
    refine Eventually.of_forall fun θ => ?_
    simp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ((norm_cos_le_exp _).trans (Real.exp_le_exp.2 ?_))
      (abs_nonneg _)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [Real.abs_cos_le_one θ, norm_nonneg z, abs_nonneg (Real.cos θ)]
  rw [hcongr, intervalIntegral.integral_add ((hc.intervalIntegrable _ _).const_mul _)
    (hint2.const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_cos_half, ← (hasSum_integral_cos_cos_log_sin z).tsum_eq]
  -- the series
  have hT : ∀ k : ℕ, (-1) ^ k * z ^ (2 * k) / ((2 * k) ! : ℂ) *
      ((-(π / 2) * wallisW k * (Real.log 2 + harmonic k / 2) : ℝ) : ℂ) =
      -(π / 2) * ((-u) ^ k / (k ! : ℂ) ^ 2 * Real.log 2 +
        1 / 2 * ((harmonic k : ℂ) * (-u) ^ k / (k ! : ℂ) ^ 2)) := by
    intro k
    have hw := pow_mul_wallisW z k
    push_cast
    rw [neg_pow u]
    linear_combination (-(π / 2) * (-1) ^ k * (Real.log 2 + (harmonic k : ℂ) / 2)) * hw
  simp_rw [hT]
  have sJ : Summable fun k : ℕ => (-u) ^ k / (k ! : ℂ) ^ 2 := by
    refine ((besselC_entire 0).summable u).congr fun k => ?_
    rw [besselC, zero_add, show (k : ℂ) + 1 = ((k : ℕ) : ℂ) + 1 from rfl,
      Complex.Gamma_nat_eq_factorial, neg_pow u]; ring
  have sAll : Summable fun k : ℕ => -(π / 2 : ℂ) * ((-u) ^ k / (k ! : ℂ) ^ 2 * Real.log 2 +
      1 / 2 * ((harmonic k : ℂ) * (-u) ^ k / (k ! : ℂ) ^ 2)) := by
    refine (hasSum_integral_cos_cos_log_sin z).summable.congr fun k => ?_
    exact hT k
  have sH : Summable fun k : ℕ => (harmonic k : ℂ) * (-u) ^ k / (k ! : ℂ) ^ 2 := by
    refine ((sAll.mul_left (-(4 / π : ℂ))).sub
      (sJ.mul_left ((2 : ℂ) * (Real.log 2 : ℂ)))).congr fun k => ?_
    field_simp; ring
  rw [tsum_mul_left, (sJ.mul_right _).tsum_add (sH.mul_left _), tsum_mul_right, tsum_mul_left,
    ← besselJ_zero_series, dlmf_10_8_2 hz]
  have hH : ∑' k : ℕ, (-1) ^ (k + 1) * (harmonic k : ℂ) * u ^ k / (k ! : ℂ) ^ 2 =
      -∑' k : ℕ, (harmonic k : ℂ) * (-u) ^ k / (k ! : ℂ) ^ 2 := by
    rw [← tsum_neg]; exact tsum_congr fun k => by rw [neg_pow u]; ring
  rw [hH, log_half_mul hz, show Real.log (1 / 2) = -Real.log 2 by rw [one_div, Real.log_inv]]
  push_cast
  field_simp
  ring

end Azurite.DLMF
