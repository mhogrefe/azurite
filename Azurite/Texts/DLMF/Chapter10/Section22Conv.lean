/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Rothe
public import Azurite.Texts.DLMF.Chapter10.Section22Fin
public import Azurite.Texts.DLMF.Chapter10.Section12

@[expose] public section

/-!
# DLMF §10.22(ii): convolutions, 10.22.31–10.22.35

**10.22.34** is 10.22.24 with `t = x sin²θ`, and **10.22.35** is two copies of it, by
`1/(t(x − t)) = (1/x)(1/t + 1/(x − t))`. For **10.22.31**, `J_μ + J_{μ+2} = (2(μ + 1)/t)J_{μ+1}` and
10.22.34 give `C(μ) = 2J_{μ+ν+1}(x) − C(μ + 2)` for the convolution `C(μ) = ∫₀^x J_μ(t)J_ν(x − t)dt`;
the iteration converges by the factorial decay of `J_{μ+2n}`. **10.22.32** and **10.22.33** are its
cases `μ + ν = 1` and `μ + ν = 0`, summed by 10.12.3.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The substitution `t = x sin²θ` -/

theorem hasDerivAt_mul_sin_sq (x θ : ℝ) :
    HasDerivAt (fun θ : ℝ => x * Real.sin θ ^ 2) (2 * x * Real.sin θ * Real.cos θ) θ :=
  (((Real.hasDerivAt_sin θ).pow 2).const_mul x).congr_deriv (by push_cast; ring)

theorem strictMonoOn_mul_sin_sq {x : ℝ} (hx : 0 < x) :
    StrictMonoOn (fun θ : ℝ => x * Real.sin θ ^ 2) (Icc 0 (π / 2)) := by
  intro a ha b hb hab
  have hπ := Real.pi_pos
  have h1 := Real.strictMonoOn_sin (a := a) (b := b) ⟨by linarith [ha.1], ha.2⟩
    ⟨by linarith [hb.1], hb.2⟩ hab
  have h0 := Real.sin_nonneg_of_nonneg_of_le_pi ha.1 (by linarith [ha.2])
  have h2 : Real.sin a ^ 2 < Real.sin b ^ 2 := pow_lt_pow_left₀ h1 h0 two_ne_zero
  exact mul_lt_mul_of_pos_left h2 hx

theorem image_mul_sin_sq {x : ℝ} (hx : 0 < x) :
    (fun θ : ℝ => x * Real.sin θ ^ 2) '' Ioo 0 (π / 2) = Ioo 0 x := by
  have hπ : (0 : ℝ) < π / 2 := by positivity
  have hm := strictMonoOn_mul_sin_sq hx
  ext t
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    have h1 := hm (left_mem_Icc.2 hπ.le) (Ioo_subset_Icc_self hθ) hθ.1
    have h2 := hm (Ioo_subset_Icc_self hθ) (right_mem_Icc.2 hπ.le) hθ.2
    simp only [Real.sin_zero, Real.sin_pi_div_two] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · intro ht
    have := intermediate_value_Ioo hπ.le (f := fun θ : ℝ => x * Real.sin θ ^ 2)
      (by fun_prop)
    simp only [Real.sin_zero, Real.sin_pi_div_two, one_pow, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero] at this
    exact this ht

theorem convolution_subst (μ ν : ℂ) {x θ : ℝ} (hx : 0 < x) (hθ : θ ∈ Ioo 0 (π / 2)) :
    |2 * x * Real.sin θ * Real.cos θ| • (((x * Real.sin θ ^ 2 : ℝ) : ℂ)⁻¹ *
      besselJ μ ((x * Real.sin θ ^ 2 : ℝ) : ℂ) * besselJ ν ((x - x * Real.sin θ ^ 2 : ℝ) : ℂ)) =
      2 * (besselJ μ (x * (Real.sin θ : ℂ) ^ 2) * besselJ ν (x * (Real.cos θ : ℂ) ^ 2) *
        (Real.cot θ : ℂ)) := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hsc : (Real.sin θ : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have e1 : ((x - x * Real.sin θ ^ 2 : ℝ) : ℂ) = x * (Real.cos θ : ℂ) ^ 2 := by
    rw [← ofReal_pow, ← ofReal_mul]; congr 1; rw [Real.cos_sq']; ring
  have e2 : ((x * Real.sin θ ^ 2 : ℝ) : ℂ) = x * (Real.sin θ : ℂ) ^ 2 := by
    rw [ofReal_mul, ofReal_pow]
  rw [abs_of_pos (by positivity), real_smul, e1, e2, Real.cot_eq_cos_div_sin, ofReal_div]
  generalize besselJ μ (x * (Real.sin θ : ℂ) ^ 2) = X
  generalize besselJ ν (x * (Real.cos θ : ℂ) ^ 2) = Y
  rw [ofReal_mul, ofReal_mul, ofReal_mul]
  generalize (Real.sin θ : ℂ) = s at *
  generalize (Real.cos θ : ℂ) = c
  push_cast
  field_simp

/-! ### DLMF 10.22.34 and 10.22.35 -/

/-- `t^{−1}J_μ(t)J_ν(x − t)` is integrable on `(0, x)` for `ℜμ > 0`, `ℜν > −1`. -/
theorem intervalIntegrable_inv_mul_convolution {μ ν : ℂ} (hμ : 0 < μ.re) (hν : -1 < ν.re) {x : ℝ}
    (hx : 0 < x) :
    IntervalIntegrable (fun t : ℝ => (t : ℂ)⁻¹ * besselJ μ t * besselJ ν ((x - t : ℝ) : ℂ))
      volume 0 x := by
  have hπ : (0 : ℝ) ≤ π / 2 := by positivity
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx.le, ← image_mul_sin_sq hx,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun θ _ => (hasDerivAt_mul_sin_sq x θ).hasDerivWithinAt)
      ((strictMonoOn_mul_sin_sq hx).injOn.mono Ioo_subset_Icc_self)]
  refine IntegrableOn.congr_fun (((intervalIntegrable_iff_integrableOn_Ioo_of_le hπ).1
    (intervalIntegrable_besselJ_sq_cot hμ hν (ofReal_ne_zero.2 hx.ne'))).const_mul 2)
    (fun θ hθ => (convolution_subst μ ν hx hθ).symm) measurableSet_Ioo

/-- **DLMF 10.22.34**: `∫₀^x t^{−1}J_μ(t)J_ν(x − t)dt = J_{μ+ν}(x)/μ` for `ℜμ > 0`, `ℜν > −1`,
`x > 0`. -/
theorem dlmf_10_22_34 {μ ν : ℂ} (hμ : 0 < μ.re) (hν : -1 < ν.re) {x : ℝ} (hx : 0 < x) :
    ∫ t in (0 : ℝ)..x, (t : ℂ)⁻¹ * besselJ μ t * besselJ ν ((x - t : ℝ) : ℂ) =
      besselJ (μ + ν) x / μ := by
  have hπ : (0 : ℝ) ≤ π / 2 := by positivity
  have h := dlmf_10_22_24 hμ hν (ofReal_ne_zero.2 hx.ne')
  rw [intervalIntegral.integral_of_le hπ, integral_Ioc_eq_integral_Ioo] at h
  rw [intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo, ← image_mul_sin_sq hx,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun θ _ => (hasDerivAt_mul_sin_sq x θ).hasDerivWithinAt)
      ((strictMonoOn_mul_sin_sq hx).injOn.mono Ioo_subset_Icc_self),
    setIntegral_congr_fun measurableSet_Ioo (fun θ hθ => convolution_subst μ ν hx hθ),
    integral_const_mul, h]
  ring

/-- **DLMF 10.22.35**: `∫₀^x J_μ(t)J_ν(x − t)/(t(x − t))dt = (μ + ν)J_{μ+ν}(x)/(μνx)` for
`ℜμ, ℜν > 0`, `x > 0`. -/
theorem dlmf_10_22_35 {μ ν : ℂ} (hμ : 0 < μ.re) (hν : 0 < ν.re) {x : ℝ} (hx : 0 < x) :
    ∫ t in (0 : ℝ)..x, besselJ μ t * besselJ ν ((x - t : ℝ) : ℂ) / (t * ((x - t : ℝ) : ℂ)) =
      (μ + ν) * besselJ (μ + ν) x / (μ * ν * x) := by
  have hμ0 : μ ≠ 0 := by intro e; rw [e, zero_re] at hμ; exact lt_irrefl _ hμ
  have hν0 : ν ≠ 0 := by intro e; rw [e, zero_re] at hν; exact lt_irrefl _ hν
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  set f : ℝ → ℂ := fun t => (t : ℂ)⁻¹ * besselJ ν t * besselJ μ ((x - t : ℝ) : ℂ) with hf
  have i1 := intervalIntegrable_inv_mul_convolution hμ (by linarith : -1 < ν.re) hx
  have i2 := (intervalIntegrable_inv_mul_convolution hν (by linarith : -1 < μ.re) hx).comp_sub_left x
  rw [sub_zero, sub_self] at i2
  have h1 := dlmf_10_22_34 hμ (by linarith : -1 < ν.re) hx
  have h2 := dlmf_10_22_34 hν (by linarith : -1 < μ.re) hx
  have h3 := intervalIntegral.integral_comp_sub_left (a := 0) (b := x) f x
  rw [sub_self, sub_zero] at h3
  have e : ∫ t in (0 : ℝ)..x, besselJ μ t * besselJ ν ((x - t : ℝ) : ℂ) /
      (t * ((x - t : ℝ) : ℂ)) = ∫ t in (0 : ℝ)..x, (x : ℂ)⁻¹ *
        ((t : ℂ)⁻¹ * besselJ μ t * besselJ ν ((x - t : ℝ) : ℂ) + f (x - t)) := by
    rw [intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_of_le hx.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have t0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.1.ne'
    have t1 : ((x - t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (sub_pos.2 ht.2).ne'
    simp only [hf, sub_sub_cancel]
    have hsum : (x : ℂ) = t + ((x - t : ℝ) : ℂ) := by push_cast; ring
    generalize besselJ ν ((x - t : ℝ) : ℂ) = Y
    generalize ((x - t : ℝ) : ℂ) = w at *
    rw [hsum] at hxc ⊢
    field_simp
    ring
  rw [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_add i1 i2.symm, h1, h3, h2,
    add_comm ν μ]
  field_simp
  ring

/-! ### DLMF 10.22.31 -/

/-- `J_μ(t)J_ν(x − t) = 2(μ + 1)t^{−1}J_{μ+1}(t)J_ν(x − t) − J_{μ+2}(t)J_ν(x − t)`. -/
theorem besselJ_eq_recurrence (μ : ℂ) {t : ℝ} (ht : 0 < t) :
    besselJ μ (t : ℂ) = 2 * (μ + 1) * ((t : ℂ)⁻¹ * besselJ (μ + 1) t) - besselJ (μ + 2) t := by
  have h := besselJ_rec (μ + 1) (ofReal_ne_zero.2 ht.ne')
  rw [add_sub_cancel_right, show μ + 1 + 1 = μ + 2 by ring] at h
  rw [eq_sub_iff_add_eq, h]; ring

theorem intervalIntegrable_convolution {μ ν : ℂ} (hμ : -1 < μ.re) (hν : -1 < ν.re) {x : ℝ}
    (hx : 0 < x) :
    IntervalIntegrable (fun t : ℝ => besselJ μ t * besselJ ν ((x - t : ℝ) : ℂ)) volume 0 x := by
  have i1 := (intervalIntegrable_inv_mul_convolution (μ := μ + 1) (by simp; linarith) hν
    hx).const_mul (2 * (μ + 1))
  have i2 := (intervalIntegrable_inv_mul_convolution (μ := μ + 2) (by simp; linarith) hν
    hx).mul_continuousOn (g := fun t : ℝ => (t : ℂ)) (by fun_prop)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le] at i1 i2 ⊢
  refine IntegrableOn.congr_fun (i1.sub i2) (fun t ht => ?_) measurableSet_Ioc
  have t0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.1.ne'
  simp only [Pi.sub_apply]
  rw [besselJ_eq_recurrence μ ht.1]
  field_simp

theorem integral_convolution_step {μ ν : ℂ} (hμ : -1 < μ.re) (hν : -1 < ν.re) {x : ℝ}
    (hx : 0 < x) :
    ∫ t in (0 : ℝ)..x, besselJ μ t * besselJ ν ((x - t : ℝ) : ℂ) =
      2 * besselJ (μ + ν + 1) x - ∫ t in (0 : ℝ)..x, besselJ (μ + 2) t *
        besselJ ν ((x - t : ℝ) : ℂ) := by
  have h1 : 0 < (μ + 1).re := by simp; linarith
  have hμ0 : μ + 1 ≠ 0 := by intro e; rw [e, zero_re] at h1; exact lt_irrefl _ h1
  have i1 := (intervalIntegrable_inv_mul_convolution h1 hν hx).const_mul (2 * (μ + 1))
  have i2 := intervalIntegrable_convolution (μ := μ + 2) (by simp; linarith) hν hx
  have e : ∫ t in (0 : ℝ)..x, besselJ μ t * besselJ ν ((x - t : ℝ) : ℂ) =
      ∫ t in (0 : ℝ)..x, (2 * (μ + 1) * ((t : ℂ)⁻¹ * besselJ (μ + 1) t *
        besselJ ν ((x - t : ℝ) : ℂ)) - besselJ (μ + 2) t * besselJ ν ((x - t : ℝ) : ℂ)) := by
    rw [intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_of_le hx.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [besselJ_eq_recurrence μ ht.1]; ring
  rw [e, intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
    dlmf_10_22_34 h1 hν hx, show μ + 1 + ν = μ + ν + 1 by ring]
  field_simp

theorem tendsto_integral_convolution_shift (μ : ℂ) {ν : ℂ} (hν : -1 < ν.re) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun m : ℕ => ∫ t in (0 : ℝ)..x, besselJ (μ + m) t * besselJ ν ((x - t : ℝ) : ℂ))
      atTop (𝓝 0) := by
  obtain ⟨N, B, hB0, hB⟩ := norm_besselJ_shift_le_on μ hx
  set K := B * Real.exp (x ^ 2 / 4) * (x / 2) ^ μ.re
  have hi := (intervalIntegrable_besselJ hν hx.le).comp_sub_left x
  rw [sub_zero, sub_self] at hi
  have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).1 hi.symm
  set A := ∫ t in Ioc 0 x, ‖besselJ ν ((x - t : ℝ) : ℂ)‖
  have hlim := ((summable_pow_div_factorial_sub (x / 2) N).tendsto_atTop_zero.const_mul K).mul_const A
  rw [mul_zero, zero_mul] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop N] with m hm
  rw [intervalIntegral.integral_of_le hx.le, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi'.norm.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hB m hm t ht) (norm_nonneg _)

/-- **DLMF 10.22.31**: `∫₀^x J_μ(t)J_ν(x − t)dt = 2∑_{k≥0} (−1)^kJ_{μ+ν+2k+1}(x)` for
`ℜμ, ℜν > −1`, `x > 0`. -/
theorem dlmf_10_22_31 {μ ν : ℂ} (hμ : -1 < μ.re) (hν : -1 < ν.re) {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ => 2 * ((-1) ^ k * besselJ (μ + ν + 2 * k + 1) x))
      (∫ t in (0 : ℝ)..x, besselJ μ t * besselJ ν ((x - t : ℝ) : ℂ)) := by
  set C : ℕ → ℂ := fun n => ∫ t in (0 : ℝ)..x, besselJ (μ + 2 * n) t *
    besselJ ν ((x - t : ℝ) : ℂ) with hC
  have hC0 : C 0 = ∫ t in (0 : ℝ)..x, besselJ μ t * besselJ ν ((x - t : ℝ) : ℂ) := by
    simp [hC]
  have hstep : ∀ n : ℕ, C n = 2 * besselJ (μ + ν + 2 * n + 1) x - C (n + 1) := fun n => by
    have h := integral_convolution_step (μ := μ + 2 * n) (ν := ν) (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      simp; linarith) hν hx
    simp only [hC]
    rw [h]; push_cast
    rw [show μ + 2 * (n : ℂ) + ν + 1 = μ + ν + 2 * n + 1 by ring,
      show μ + 2 * (n : ℂ) + 2 = μ + 2 * (n + 1) by ring]
  have hpart : ∀ n : ℕ, ∑ k ∈ Finset.range n, 2 * ((-1) ^ k * besselJ (μ + ν + 2 * k + 1) x) =
      C 0 - (-1) ^ n * C n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      linear_combination (-(-1 : ℂ) ^ n) * hstep n
  have h2 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn => by omega⟩
  have hC' : Tendsto C atTop (𝓝 0) :=
    ((tendsto_integral_convolution_shift μ hν hx).comp h2).congr fun n => by
      simp only [Function.comp_apply, hC]; push_cast; rfl
  have hrem : Tendsto (fun n : ℕ => (-1 : ℂ) ^ n * C n) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2
      ((tendsto_zero_iff_norm_tendsto_zero.1 hC').congr fun n => ?_)
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hsum : Summable fun k : ℕ => 2 * ((-1 : ℂ) ^ k * besselJ (μ + ν + 2 * k + 1) x) := by
    have h := (summable_besselJ_shift (μ + ν) hx).comp_injective (i := fun k : ℕ => 2 * k + 1)
      (by intro a b h; simp only at h; omega)
    have h' : Summable fun k : ℕ => (-1 : ℂ) ^ k * besselJ (μ + ν + 2 * k + 1) x := by
      refine (h.congr fun k => ?_).of_norm
      simp only [Function.comp_apply]
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      push_cast; rw [add_assoc (μ + ν)]
    exact h'.mul_left 2
  have hlim := hrem.const_sub (C 0)
  rw [sub_zero] at hlim
  rw [← hC0, ← tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat (hlim.congr fun n => (hpart n).symm)]
  exact hsum.hasSum

/-! ### DLMF 10.22.32 and 10.22.33 -/

/-- **DLMF 10.22.32**: `∫₀^x J_ν(t)J_{1−ν}(x − t)dt = J₀(x) − cos x` for `−1 < ℜν < 2`, `x > 0`. -/
theorem dlmf_10_22_32 {ν : ℂ} (h1 : -1 < ν.re) (h2 : ν.re < 2) {x : ℝ} (hx : 0 < x) :
    ∫ t in (0 : ℝ)..x, besselJ ν t * besselJ (1 - ν) ((x - t : ℝ) : ℂ) =
      besselJ 0 x - Complex.cos x := by
  have h := dlmf_10_22_31 h1 (by simp; linarith : -1 < (1 - ν).re) hx
  have h3 := (dlmf_10_12_3 (x : ℂ) 0).1.neg
  simp only [mul_zero, Complex.cos_zero, mul_one, neg_sub] at h3
  refine h.unique (h3.congr_fun fun k => ?_)
  rw [show ν + (1 - ν) + 2 * (k : ℂ) + 1 = 2 * (k + 1) by ring, pow_succ]; ring

/-- **DLMF 10.22.33**: `∫₀^x J_ν(t)J_{−ν}(x − t)dt = sin x` for `|ℜν| < 1`, `x > 0`. -/
theorem dlmf_10_22_33 {ν : ℂ} (hν : |ν.re| < 1) {x : ℝ} (hx : 0 < x) :
    ∫ t in (0 : ℝ)..x, besselJ ν t * besselJ (-ν) ((x - t : ℝ) : ℂ) = Complex.sin x := by
  rw [abs_lt] at hν
  have h := dlmf_10_22_31 hν.1 (by simp; linarith : -1 < (-ν).re) hx
  have h3 := (dlmf_10_12_3 (x : ℂ) 0).2
  simp only [mul_zero, Complex.cos_zero, mul_one] at h3
  refine h.unique (h3.congr_fun fun k => ?_)
  rw [show ν + -ν + 2 * (k : ℂ) + 1 = 2 * k + 1 by ring]; ring

end Azurite.DLMF
