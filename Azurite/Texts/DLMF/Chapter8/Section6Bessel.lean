/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section6Stieltjes
public import Azurite.Texts.DLMF.Chapter8.Section7
public import Azurite.Texts.DLMF.Chapter10.Section22Gauss
public import Azurite.Texts.DLMF.Chapter10.Section32

@[expose] public section

/-!
# DLMF 8.6.2, 8.6.6, 8.7.4: incomplete gamma functions through Bessel functions

* **8.6.2** (`ℜa > 0`, every `z`): with `t = s²`, the Gaussian integral of `J_a` (`hasSum_integral_gauss`, the
  termwise integral behind 10.22.54) at `s = ν = a`; its series is `½(√z)^a∑(−z)ᵏ/(k!(a + k))`.
* **8.6.6** (`ℜa < 1`, `|ph z| < π`): for `z = x > 0` insert 10.32.10,
  `K_a(2√(xt)) = ½(xt)^{a/2}∫₀^∞ e^{−s−xt/s}s^{−a−1} ds`, and integrate over `t` first: this gives 8.6.4. Both sides are
  analytic in the cut plane.
* **8.7.4** (`a ≠ 0, −1, …`; `z ∉ (−∞, 0]`, DLMF: `x > 0`): inserting the series of `I_{n+a}(2√z)` gives
  `z^a∑_{n,j} e_n(−1)z^{n+j}/(j!Γ(a+n+j+1))`, and `∑_{n+j=N} e_n(−1)/j! = 1` (`sum_antidiagonal_expPartialSum`), so the sum is
  8.7.1.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Powers -/

theorem mul_ofReal_cpow_of_pos (z : ℂ) {t : ℝ} (ht : 0 < t) (c : ℂ) :
    (z * (t : ℂ)) ^ c = z ^ c * (t : ℂ) ^ c := by
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  by_cases hz : z = 0
  · subst hz
    by_cases hc : c = 0
    · subst hc; simp
    · simp [zero_cpow hc]
  · rw [cpow_def_of_ne_zero (mul_ne_zero hz ht0), cpow_def_of_ne_zero hz, cpow_def_of_ne_zero ht0, mul_comm z,
      log_ofReal_mul ht hz, ← ofReal_log ht.le, ← Complex.exp_add]
    congr 1; ring

theorem half_cpow_cpow (z : ℂ) {a : ℂ} (ha : z ≠ 0 ∨ a ≠ 0) : (z ^ (1 / 2 : ℂ)) ^ a = z ^ (1 / 2 * a) := by
  by_cases hz : z = 0
  · have ha0 : a ≠ 0 := ha.resolve_left (not_not.2 hz)
    subst hz
    rw [zero_cpow (by norm_num), zero_cpow ha0, zero_cpow (mul_ne_zero (by norm_num) ha0)]
  · have h1 := neg_pi_lt_arg z
    have h2 := arg_le_pi z
    have hπ := Real.pi_pos
    have him : (log z * (1 / 2)).im = arg z / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, im_mul_ofReal, log_im]; ring
    rw [cpow_def_of_ne_zero hz (1 / 2), cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp
      (by rw [him]; linarith) (by rw [him]; linarith), cpow_def_of_ne_zero hz]
    congr 1; ring

theorem half_cpow_mul_self (z : ℂ) : z ^ (1 / 2 : ℂ) * z ^ (1 / 2 : ℂ) = z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [← cpow_add _ _ hz]; norm_num

/-! ### 8.6.2 -/

/-- **DLMF 8.6.2**: `γ(a, z) = z^{a/2}∫₀^∞ e^{−t}t^{a/2−1}J_a(2√(zt)) dt`, `ℜa > 0`, every `z`. -/
theorem dlmf_8_6_2 {a : ℂ} (ha : 0 < a.re) (z : ℂ) :
    incGammaLower a z = z ^ (1 / 2 * a) * ∫ t in Ioi (0 : ℝ),
      cexp (-(t : ℂ)) * (t : ℂ) ^ (1 / 2 * a - 1) * besselJ a (2 * (z * t) ^ (1 / 2 : ℂ)) := by
  have ha0 : a ≠ 0 := fun h => by rw [h, zero_re] at ha; exact lt_irrefl _ ha
  set r := z ^ (1 / 2 : ℂ) with hr
  have hrr : r * r = z := half_cpow_mul_self z
  -- `t = s²`
  have hsub : ∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ)) * (t : ℂ) ^ (1 / 2 * a - 1) * besselJ a (2 * (z * t) ^ (1 / 2 : ℂ)) =
      2 * ∫ s in Ioi (0 : ℝ), besselJ a (2 * r * s) * cexp (-(1 * (s : ℂ) ^ 2)) * (s : ℂ) ^ (a - 1) := by
    rw [← integral_const_mul, ← integral_comp_rpow_Ioi_of_pos (g := fun t : ℝ => cexp (-(t : ℂ)) *
      (t : ℂ) ^ (1 / 2 * a - 1) * besselJ a (2 * (z * t) ^ (1 / 2 : ℂ))) two_pos]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : (0 : ℝ) < s := hs
    have hsc : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs0.ne'
    have e2 : s ^ (2 : ℝ) = s ^ 2 := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hp : ∀ c : ℂ, ((s ^ 2 : ℝ) : ℂ) ^ c = (s : ℂ) ^ (2 * c) := fun c => by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 (by positivity)), cpow_def_of_ne_zero hsc, ← ofReal_log (by positivity),
        ← ofReal_log hs0.le, Real.log_pow]
      congr 1; push_cast; ring
    have h1 : (z * ((s ^ 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = r * s := by
      rw [mul_ofReal_cpow_of_pos z (by positivity), hp, ← hr]; norm_num
    have h3 : (s : ℂ) ^ (a - 1) = s * (s : ℂ) ^ (2 * (1 / 2 * a - 1)) := by
      rw [show a - 1 = 1 + 2 * (1 / 2 * a - 1) by ring, cpow_add _ _ hsc, cpow_one]
    simp only [e2]
    rw [h1, hp, h3, show (2 - 1 : ℝ) = 1 by norm_num, Real.rpow_one, real_smul]
    push_cast; ring_nf
  have h := hasSum_integral_gauss (ν := a) (s := a) (q := 1) (by rw [add_re]; linarith) (by simp) (2 * r)
  rw [hsub, ← h.tsum_eq, incGammaLower_eq_series ha, show 1 / 2 * (2 * r) = r by ring, tsum_mul_left, hr,
    half_cpow_cpow z (Or.inr ha0), ← hr]
  have hza : z ^ (1 / 2 * a) * z ^ (1 / 2 * a) = z ^ a := by
    by_cases hz : z = 0
    · subst hz; rw [zero_cpow (mul_ne_zero (by norm_num) ha0), zero_cpow ha0, mul_zero]
    · rw [← cpow_add _ _ hz]; ring_nf
  have hser : incGammaSeries a z = 2 * ∑' k : ℕ, besselC a k * (1 / 4 * (2 * r) ^ 2) ^ k *
      (1 / 2 * Gamma ((a + a) / 2 + k) * 1 ^ (-((a + a) / 2 + k))) := by
    rw [incGammaSeries, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have hk : a + k ≠ 0 := fun h => by
      have := congrArg Complex.re h
      simp only [add_re, natCast_re, zero_re] at this
      linarith [k.cast_nonneg (α := ℝ)]
    have hG : Gamma (a + k) ≠ 0 := Gamma_ne_zero_of_re_pos (by
      simp only [add_re, natCast_re]; linarith [k.cast_nonneg (α := ℝ)])
    have hf : ((k ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos k).ne'
    rw [one_cpow, show (a + a) / 2 = a by ring, besselC, Complex.Gamma_add_one _ hk,
      show 1 / 4 * (2 * r) ^ 2 = z by rw [← hrr]; ring, neg_pow]
    field_simp
  rw [hser, ← hza]; ring

/-! ### 8.6.6 -/

/-- `e^{−t}e^{−s−xt/s}s^{−a−1}`. -/
noncomputable def igKF (a : ℂ) (x t s : ℝ) : ℂ :=
  cexp (-(t : ℂ)) * (cexp (-(s : ℂ) - x * t / s) * (s : ℂ) ^ (-a - 1))

theorem norm_igKF (a : ℂ) (x t : ℝ) {s : ℝ} (hs : 0 < s) :
    ‖igKF a x t s‖ = Real.exp (-s) * s ^ (-a.re - 1) * Real.exp (-(1 + x / s) * t) := by
  have e : (-(s : ℂ) - x * t / s) = ((-s - x * t / s : ℝ) : ℂ) := by push_cast; ring
  rw [igKF, norm_mul, norm_mul, e, ← ofReal_neg, ← ofReal_exp, ← ofReal_exp, norm_real, norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le, norm_cpow_eq_rpow_re_of_pos hs,
    show (-a - 1).re = -a.re - 1 by simp, ← mul_assoc, ← Real.exp_add, mul_right_comm, ← Real.exp_add]
  congr 2; field_simp; ring

theorem integrable_igKF {a : ℂ} (ha : a.re < 1) {x : ℝ} (hx : 0 < x) :
    Integrable (Function.uncurry (igKF a x)) ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi 0))) := by
  have hm : AEStronglyMeasurable (Function.uncurry (igKF a x))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi 0))) := by
    rw [Measure.prod_restrict]
    refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod measurableSet_Ioi)
    intro p hp
    have hp2 : (0 : ℝ) < p.2 := hp.2
    have hc : (p.2 : ℂ) ≠ 0 := ofReal_ne_zero.2 hp2.ne'
    refine ContinuousAt.continuousWithinAt ?_
    unfold Function.uncurry igKF
    refine ContinuousAt.mul (by fun_prop) (ContinuousAt.mul (ContinuousAt.cexp ?_) ?_)
    · exact (by fun_prop : ContinuousAt (fun p : ℝ × ℝ => -(p.2 : ℂ)) p).sub
        ((by fun_prop : ContinuousAt (fun p : ℝ × ℝ => (x : ℂ) * p.1) p).div (by fun_prop) hc)
    · exact ContinuousAt.comp (g := fun w : ℂ => w ^ (-a - 1)) (f := fun p : ℝ × ℝ => (p.2 : ℂ))
        (continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.2 hp2)) (by fun_prop)
  rw [integrable_prod_iff' hm]
  have hin : ∀ s : ℝ, 0 < s → IntegrableOn (fun t : ℝ => Real.exp (-s) * s ^ (-a.re - 1) * Real.exp (-(1 + x / s) * t))
      (Ioi 0) := fun s hs => (exp_neg_integrableOn_Ioi 0 (by positivity : 0 < 1 + x / s)).const_mul _
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    refine (hin s hs).mono' ?_ (Eventually.of_forall fun t => ?_)
    · change AEStronglyMeasurable (fun t : ℝ => igKF a x t s) _
      unfold igKF
      exact (by fun_prop : Continuous fun t : ℝ => cexp (-(t : ℂ)) * (cexp (-(s : ℂ) - x * t / s) *
        (s : ℂ) ^ (-a - 1))).aestronglyMeasurable
    · exact (norm_igKF a x t hs).le
  · have hb := (integrableOn_rpow_neg_mul_exp ha).const_mul (1 / x)
    have hval : ∀ s : ℝ, 0 < s → ∫ t in Ioi (0 : ℝ), ‖Function.uncurry (igKF a x) (t, s)‖ =
        Real.exp (-s) * s ^ (-a.re - 1) * (s / (s + x)) := fun s hs => by
      have h1 : 0 < 1 + x / s := by positivity
      simp only [Function.uncurry, norm_igKF a x _ hs]
      rw [integral_const_mul]
      have h2 := integral_exp_mul_Ioi (a := -(1 + x / s)) (by linarith) 0
      rw [h2, mul_zero, Real.exp_zero]
      congr 1; field_simp
    refine hb.mono' hm.norm.prod_swap.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : (0 : ℝ) < s := hs
    rw [hval s hs, Real.norm_of_nonneg (by positivity)]
    have h3 : s ^ (-a.re) = s ^ (-a.re - 1) * s := by rw [Real.rpow_sub_one hs0.ne']; field_simp
    have h4 : s / (s + x) ≤ s / x := div_le_div_of_nonneg_left hs0.le hx (by linarith)
    calc _ ≤ Real.exp (-s) * s ^ (-a.re - 1) * (s / x) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by rw [h3]; ring

/-- `t ↦ e^{−t}t^{−a/2}K_a(2√(zt))`. -/
noncomputable def igK (a z : ℂ) (t : ℝ) : ℂ :=
  cexp (-(t : ℂ)) * (t : ℂ) ^ (-(1 / 2 * a)) * besselK a (2 * (z * t) ^ (1 / 2 : ℂ))

/-- 10.32.10: `e^{−t}t^{−a/2}K_a(2√(xt)) = ½x^{a/2}∫₀^∞ e^{−t}e^{−s−xt/s}s^{−a−1} ds`. -/
theorem igK_ofReal (a : ℂ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    igK a x t = 1 / 2 * (x : ℂ) ^ (1 / 2 * a) * ∫ s in Ioi (0 : ℝ), igKF a x t s := by
  have hxt : 0 < x * t := mul_pos hx ht
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have hw : (2 : ℂ) * ((x : ℂ) * t) ^ (1 / 2 : ℂ) = ((2 * (x * t) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [← ofReal_mul, ofReal_mul 2, ofReal_cpow hxt.le]; push_cast; rfl
  have hw0 : 0 < 2 * (x * t) ^ (1 / 2 : ℝ) := by positivity
  have h := dlmf_10_32_10 a (z := ((2 * (x * t) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) (ofReal_ne_zero.2 hw0.ne')
    (by rw [arg_ofReal_of_nonneg hw0.le, abs_zero]; positivity)
  have e1 : (1 / 2 * ((2 * (x * t) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) ^ a = (x : ℂ) ^ (1 / 2 * a) * (t : ℂ) ^ (1 / 2 * a) := by
    rw [← hw, show 1 / 2 * (2 * ((x : ℂ) * t) ^ (1 / 2 : ℂ)) = ((x : ℂ) * t) ^ (1 / 2 : ℂ) by ring,
      half_cpow_cpow _ (Or.inl (mul_ne_zero hxc htc)), mul_ofReal_cpow_of_pos _ ht]
  have e2 : (((2 * (x * t) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) ^ 2 = 4 * (x * t) := by
    rw [← hw, mul_pow, pow_two (((x : ℂ) * t) ^ (1 / 2 : ℂ)), half_cpow_mul_self]; norm_num
  have e3 : ∫ s in Ioi (0 : ℝ), igKF a x t s = cexp (-(t : ℂ)) * ∫ s in Ioi (0 : ℝ),
      cexp (-(s : ℂ) - ((2 * (x * t) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ^ 2 / (4 * s)) / (s : ℂ) ^ (a + 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hsc : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt hs)
    rw [igKF, e2, show -a - 1 = -(a + 1) by ring, cpow_neg, div_eq_mul_inv _ ((s : ℂ) ^ (a + 1)),
      show 4 * ((x : ℂ) * t) / (4 * s) = x * t / s by field_simp]
  have e4 : (t : ℂ) ^ (-(1 / 2 * a)) * (t : ℂ) ^ (1 / 2 * a) = 1 := by
    rw [← cpow_add _ _ htc, neg_add_cancel, cpow_zero]
  rw [igK, hw, h, e1, e3]
  linear_combination (1 / 2 * (x : ℂ) ^ (1 / 2 * a) * cexp (-(t : ℂ)) * ∫ s in Ioi (0 : ℝ),
      cexp (-(s : ℂ) - ((2 * (x * t) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ^ 2 / (4 * s)) / (s : ℂ) ^ (a + 1)) * e4

theorem integrableOn_igK_ofReal {a : ℂ} (ha : a.re < 1) {x : ℝ} (hx : 0 < x) : IntegrableOn (igK a x) (Ioi 0) :=
  (((integrable_igKF ha hx).integral_prod_left).const_mul (1 / 2 * (x : ℂ) ^ (1 / 2 * a))).congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (igK_ofReal a hx ht).symm)

/-- `∫₀^∞ e^{−t}t^{−a/2}K_a(2√(xt)) dt = ½x^{a/2}∫₀^∞ s^{−a}e^{−s}/(x + s) ds`. -/
theorem integral_igK_ofReal {a : ℂ} (ha : a.re < 1) {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), igK a x t = 1 / 2 * (x : ℂ) ^ (1 / 2 * a) * incGammaStieltjes a x := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht => igK_ofReal a hx ht, integral_const_mul,
    integral_integral_swap (integrable_igKF ha hx), incGammaStieltjes]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs0 : (0 : ℝ) < s := hs
  have hsc : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs0.ne'
  have hxs : (x : ℂ) + s ≠ 0 := by rw [← ofReal_add]; exact ofReal_ne_zero.2 (by positivity)
  have hre : (-(1 + (x : ℂ) / s)).re < 0 := by
    rw [show (-(1 + (x : ℂ) / s)) = ((-(1 + x / s) : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
    have : 0 < x / s := by positivity
    linarith
  have h1 : ∀ t : ℝ, igKF a x t s = cexp (-(s : ℂ)) * (s : ℂ) ^ (-a - 1) * cexp (-(1 + (x : ℂ) / s) * t) := fun t => by
    rw [igKF, ← mul_assoc, ← Complex.exp_add, mul_right_comm, ← Complex.exp_add]
    congr 2; field_simp; ring
  simp only [h1]
  rw [integral_const_mul, integral_exp_mul_complex_Ioi hre 0, ofReal_zero, mul_zero, Complex.exp_zero,
    show -a = -a - 1 + 1 by ring, cpow_add _ _ hsc, cpow_one]
  have hq : 1 + (x : ℂ) / s = (x + s) / s := by field_simp; ring
  rw [show -a - 1 + 1 - 1 = -a - 1 by ring, hq]
  field_simp

theorem re_half_cpow_pos {z : ℂ} (hz : z ∈ slitPlane) : 0 < (z ^ (1 / 2 : ℂ)).re := by
  have hz0 := slitPlane_ne_zero hz
  have h1 := (mem_slitPlane_iff_arg.1 hz).1
  have h2 := neg_pi_lt_arg z
  have h3 := lt_of_le_of_ne (arg_le_pi z) h1
  have him : (log z * (1 / 2)).im = arg z / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, im_mul_ofReal, log_im]; ring
  rw [cpow_def_of_ne_zero hz0, Complex.exp_re, him]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

theorem igK_arg_eq (z : ℂ) {t : ℝ} (ht : 0 < t) :
    2 * (z * t) ^ (1 / 2 : ℂ) = ((2 * t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) := by
  rw [mul_ofReal_cpow_of_pos z ht, ofReal_mul, ofReal_cpow ht.le]; push_cast; ring

theorem differentiableOn_integral_igK {a : ℂ} (ha : a.re < 1) :
    DifferentiableOn ℂ (fun z => ∫ t in Ioi (0 : ℝ), igK a z t) slitPlane := by
  have hrep : ∀ z : ℂ, ∀ t : ℝ, 0 < t → igK a z t = cexp (-(t : ℂ)) * (t : ℂ) ^ (-(1 / 2 * a)) *
      besselK a (((2 * t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ)) := fun z t ht => by rw [igK, igK_arg_eq z ht]
  have hwre : ∀ z ∈ slitPlane, ∀ t : ℝ, 0 < t → 0 < (((2 * t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ)).re :=
    fun z hz t ht => by rw [re_ofReal_mul]; exact mul_pos (by positivity) (re_half_cpow_pos hz)
  have hdK : ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ (besselK a) w := fun w hw =>
    (besselK_analytic a w (mem_slitPlane_iff.2 (Or.inl hw))).differentiableAt
  have hdz : ∀ z ∈ slitPlane, HasDerivAt (fun z : ℂ => z ^ (1 / 2 : ℂ)) (deriv (fun z : ℂ => z ^ (1 / 2 : ℂ)) z) z :=
    fun z hz => (differentiableAt_id.cpow (differentiableAt_const _) hz).hasDerivAt
  have hct : ∀ c : ℂ, ContinuousOn (fun t : ℝ => (t : ℂ) ^ c) (Ioi 0) := fun c t ht =>
    (ContinuousAt.comp (g := fun w : ℂ => w ^ c) (f := fun t : ℝ => (t : ℂ))
      (continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.2 ht)) continuous_ofReal.continuousAt).continuousWithinAt
  have hct2 : Continuous fun t : ℝ => ((2 * t ^ (1 / 2 : ℝ) : ℝ) : ℂ) :=
    continuous_ofReal.comp (continuous_const.mul (Real.continuous_rpow_const (by norm_num)))
  have hcomp : ∀ {g₀ : ℂ → ℂ}, ContinuousOn g₀ slitPlane → ∀ z ∈ slitPlane,
      ContinuousOn (fun t : ℝ => g₀ (((2 * t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ))) (Ioi 0) := fun hg₀ z hz =>
    hg₀.comp (hct2.mul continuous_const).continuousOn fun t ht => mem_slitPlane_iff.2 (Or.inl (hwre z hz t ht))
  have hpre : ContinuousOn (fun t : ℝ => cexp (-(t : ℂ)) * (t : ℂ) ^ (-(1 / 2 * a))) (Ioi 0) :=
    (by fun_prop : Continuous fun t : ℝ => cexp (-(t : ℂ))).continuousOn.mul (hct _)
  refine differentiableOn_integral_of_holo (F := fun z t => igK a z t)
    (F' := fun z (t : ℝ) => cexp (-(t : ℂ)) * (t : ℂ) ^ (-(1 / 2 * a)) *
      (deriv (besselK a) (((2 * t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ)) *
        (((2 * t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * deriv (fun z : ℂ => z ^ (1 / 2 : ℂ)) z)))
    (fun z hz => ((hpre.mul (hcomp (besselK_analytic a).continuousOn z hz)).congr
      fun t ht => hrep z t ht).aestronglyMeasurable measurableSet_Ioi)
    (fun z hz => (hpre.mul ((hcomp (besselK_analytic a).deriv.continuousOn z hz).mul
      (hct2.mul continuous_const).continuousOn)).aestronglyMeasurable measurableSet_Ioi) ?_
  intro z₀ hz₀
  set ρ := (z₀ ^ (1 / 2 : ℂ)).re / 2 with hρ
  have hρ0 : 0 < ρ := by have := re_half_cpow_pos hz₀; positivity
  -- near `z₀`: in the cut plane and `ℜ√z ≥ ρ`
  have hev : ∀ᶠ z in 𝓝 z₀, z ∈ slitPlane ∧ ρ < (z ^ (1 / 2 : ℂ)).re :=
    (show ∀ᶠ z in 𝓝 z₀, z ∈ slitPlane from isOpen_slitPlane.mem_nhds hz₀).and ((continuous_re.continuousAt.comp (hdz z₀ hz₀).continuousAt).eventually
      (eventually_gt_nhds (by simp only [Function.comp]; linarith)))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hcl : Metric.closedBall z₀ (2 * (r / 4)) ⊆ Metric.ball z₀ r := Metric.closedBall_subset_ball (by linarith)
  have hσ : ((a.re : ℂ)).re < 1 := by rwa [ofReal_re]
  refine ⟨r / 4, by positivity, fun z hz => (hball z (Metric.ball_subset_ball (by linarith) hz)).1,
    fun t => ‖igK (a.re : ℂ) ((ρ ^ 2 : ℝ) : ℂ) t‖, (integrableOn_igK_ofReal hσ (by positivity)).norm, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have hz' := (hball z (hcl hz)).1
    have h1 := (hdK _ (hwre z hz' t ht)).hasDerivAt.comp z ((hdz z hz').const_mul ((2 * t ^ (1 / 2 : ℝ) : ℝ) : ℂ))
    refine (h1.const_mul (cexp (-(t : ℂ)) * (t : ℂ) ^ (-(1 / 2 * a)))).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun z => hrep z t ht
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have ht0 : (0 : ℝ) < t := ht
    have hz' := hball z (hcl hz)
    have ht2 : 0 < 2 * t ^ (1 / 2 : ℝ) := by positivity
    have hsq : ((ρ ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (ρ : ℂ) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
        Real.sqrt_sq hρ0.le]
    have hK := norm_besselK_le a (w := ((2 * t ^ (1 / 2 : ℝ) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ))
      (ρ := 2 * t ^ (1 / 2 : ℝ) * ρ) (by positivity)
      (by rw [re_ofReal_mul]; exact mul_le_mul_of_nonneg_left hz'.2.le ht2.le)
    rw [hrep z t ht, igK, igK_arg_eq _ ht, hsq, ← ofReal_mul, norm_mul, norm_mul, norm_mul, norm_mul,
      norm_cpow_eq_rpow_re_of_pos ht0, norm_cpow_eq_rpow_re_of_pos ht0,
      show (-(1 / 2 * a)).re = -(1 / 2 * (a.re : ℂ)).re by
        rw [neg_re, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul, re_ofReal_mul, ofReal_re],
      neg_re]
    exact mul_le_mul_of_nonneg_left hK (by positivity)

/-- **DLMF 8.6.6**: `Γ(a, z) = (2z^{a/2}e^{−z}/Γ(1 − a))∫₀^∞ e^{−t}t^{−a/2}K_a(2√(zt)) dt`, `ℜa < 1`,
`z ∉ (−∞, 0]`. -/
theorem dlmf_8_6_6 {a : ℂ} (ha : a.re < 1) {z : ℂ} (hz : z ∈ slitPlane) :
    incGammaUpper a z = 2 * z ^ (1 / 2 * a) * cexp (-z) / Gamma (1 - a) * ∫ t in Ioi (0 : ℝ),
      cexp (-(t : ℂ)) * (t : ℂ) ^ (-(1 / 2 * a)) * besselK a (2 * (z * t) ^ (1 / 2 : ℂ)) := by
  have hf : DifferentiableOn ℂ (incGammaUpper a) slitPlane := fun w hw =>
    ((hasDerivAt_incGammaUpper a hw).differentiableAt).differentiableWithinAt
  have hg : DifferentiableOn ℂ (fun z => 2 * z ^ (1 / 2 * a) * cexp (-z) / Gamma (1 - a) *
      ∫ t in Ioi (0 : ℝ), igK a z t) slitPlane :=
    DifferentiableOn.mul (fun w hw => ((((differentiableAt_id.cpow (differentiableAt_const _) hw).const_mul 2).mul
      (differentiableAt_id.neg.cexp)).div_const _).differentiableWithinAt) (differentiableOn_integral_igK ha)
  refine eqOn_of_seq isOpen_slitPlane isPreconnected_slitPlane hf hg (z₀ := 1)
    (mem_slitPlane_iff.2 (Or.inl (by simp))) tendsto_one_add_inv_succ one_add_inv_succ_ne_one (fun n => ?_) hz
  have hx := one_add_inv_succ_pos n
  have hxs : (((1 + 1 / ((n : ℝ) + 1) : ℝ)) : ℂ) ∈ slitPlane := Complex.ofReal_mem_slitPlane.2 hx
  have h2 := dlmf_8_6_4 ha hxs
  have h1 := integral_igK_ofReal ha hx
  rw [incGammaStieltjes] at h1
  rw [h2, h1]
  have h3 : ∀ w : ℂ, w ≠ 0 → w ^ (1 / 2 * a) * w ^ (1 / 2 * a) = w ^ a := fun w hw => by
    rw [← cpow_add _ _ hw]; ring_nf
  rw [← h3 _ (slitPlane_ne_zero hxs)]
  ring

/-! ### 8.7.4 -/

theorem sum_antidiagonal_neg_one (M : ℕ) (hM : M ≠ 0) :
    ∑ p ∈ Finset.antidiagonal M, (-1 : ℂ) ^ p.1 / (p.1 ! : ℂ) * (1 / (p.2 ! : ℂ)) = 0 := by
  have h := (Commute.all (-1 : ℂ) 1).add_pow' M
  rw [neg_add_cancel, zero_pow hM] at h
  have hMf : ((M ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos M).ne'
  refine mul_left_cancel₀ hMf ?_
  rw [mul_zero, Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun p hp => ?_) h.symm
  have hs : p.1 + p.2 = M := Finset.mem_antidiagonal.1 hp
  have h1 : ((p.1 ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne'
  have h2 : ((p.2 ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne'
  have h3 : ((M.choose p.1 : ℕ) : ℂ) * p.1 ! * p.2 ! = M ! := by
    have := Nat.add_choose_mul_factorial_mul_factorial p.1 p.2
    rw [hs, ← Nat.choose_symm_of_eq_add hs.symm] at this; exact_mod_cast this
  rw [← h3, one_pow, mul_one, nsmul_eq_mul]
  field_simp

/-- `∑_{n+j=N} e_n(−1)/j! = 1` (the coefficient of `t^N` in `(e^{−t}/(1 − t))·e^t`). -/
theorem sum_antidiagonal_expPartialSum (N : ℕ) :
    ∑ p ∈ Finset.antidiagonal N, expPartialSum p.1 (-1) * (1 / (p.2 ! : ℂ)) = 1 := by
  induction N with
  | zero => simp [expPartialSum]
  | succ N ih =>
    have h0 := sum_antidiagonal_neg_one (N + 1) (by omega)
    rw [Finset.Nat.sum_antidiagonal_succ] at h0 ⊢
    have h1 : ∀ n, expPartialSum (n + 1) (-1) = expPartialSum n (-1) + (-1 : ℂ) ^ (n + 1) / ((n + 1)! : ℂ) := fun n => by
      rw [expPartialSum, Finset.sum_range_succ, ← expPartialSum]
    have h2 : expPartialSum 0 (-1) = 1 := by simp [expPartialSum]
    simp only [h1, add_mul, Finset.sum_add_distrib]
    rw [ih, h2]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul] at h0 ⊢
    linear_combination h0

theorem norm_expPartialSum_neg_one_le (n : ℕ) : ‖expPartialSum n (-1)‖ ≤ Real.exp 1 := by
  rw [expPartialSum]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) (Real.sum_le_exp_of_nonneg zero_le_one (n + 1))
  simp

/-- The double series `e_n(−1)z^{n+j}/(j!Γ(a+n+j+1))`. -/
noncomputable def ig74 (a z : ℂ) (p : ℕ × ℕ) : ℂ :=
  expPartialSum p.1 (-1) * (1 / (p.2 ! : ℂ)) * (z ^ (p.1 + p.2) * (Gamma (a + (p.1 + p.2 : ℕ) + 1))⁻¹)

theorem ig74_antidiagonal (a z : ℂ) (N : ℕ) :
    ∑ p ∈ Finset.antidiagonal N, ig74 a z p = z ^ N / Gamma (a + N + 1) := by
  have h : ∀ p ∈ Finset.antidiagonal N, ig74 a z p =
      expPartialSum p.1 (-1) * (1 / (p.2 ! : ℂ)) * (z ^ N * (Gamma (a + N + 1))⁻¹) := fun p hp => by
    rw [ig74, Finset.mem_antidiagonal.1 hp]
  rw [Finset.sum_congr rfl h, ← Finset.sum_mul, sum_antidiagonal_expPartialSum, one_mul, div_eq_mul_inv]

theorem summable_ig74 (a z : ℂ) : Summable (ig74 a z) := by
  have hS : Summable fun N : ℕ => Real.exp 1 * ((2 * ‖z‖) ^ N * ‖(Gamma (a + N + 1))⁻¹‖) := by
    refine ((summable_norm_besselC_mul_Gamma a one_pos (by positivity : 0 ≤ 2 * ‖z‖)).congr fun k => ?_).mul_left _
    have hk : ((k ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos k).ne'
    rw [besselC, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast, add_comm (1 : ℝ),
      Real.Gamma_nat_eq_factorial, norm_inv]
    field_simp
  rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff]
  refine Summable.of_norm ((summable_sigma_of_nonneg fun _ => norm_nonneg _).2 ⟨fun N => (hasSum_fintype _).summable,
    hS.of_nonneg_of_le (fun N => tsum_nonneg fun _ => norm_nonneg _) fun N => ?_⟩)
  rw [tsum_fintype]
  have hb : ∀ p : Finset.antidiagonal N, ‖(ig74 a z ∘ Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) ⟨N, p⟩‖ ≤
      Real.exp 1 * (‖z‖ ^ N * ‖(Gamma (a + N + 1))⁻¹‖) := fun p => by
    have hp := Finset.mem_antidiagonal.1 p.2
    simp only [Function.comp, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
    rw [ig74, hp, norm_mul, norm_mul, norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h1 : ‖(1 / (p.1.2 ! : ℂ))‖ ≤ 1 := by
      rw [norm_div, norm_one, Complex.norm_natCast]
      exact div_le_one_of_le₀ (by exact_mod_cast Nat.factorial_pos _) (by positivity)
    exact (mul_le_mul (norm_expPartialSum_neg_one_le _) h1 (norm_nonneg _) (Real.exp_pos _).le).trans (by rw [mul_one])
  refine (Finset.sum_le_card_nsmul _ _ _ fun p _ => hb p).trans ?_
  have hc : ((Finset.univ : Finset (Finset.antidiagonal N)).card : ℝ) ≤ 2 ^ N := by
    rw [Finset.card_univ, Fintype.card_coe, Finset.Nat.card_antidiagonal]
    exact_mod_cast Nat.lt_two_pow_self
  rw [nsmul_eq_mul, mul_pow]
  calc _ ≤ 2 ^ N * (Real.exp 1 * (‖z‖ ^ N * ‖(Gamma (a + N + 1))⁻¹‖)) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

/-- `z^{n/2}I_{n+a}(2√z) = z^{a/2}∑_j z^{n+j}/(j!Γ(a+n+j+1))`. -/
theorem cpow_mul_besselI_two_sqrt (a : ℂ) {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    z ^ (1 / 2 * n : ℂ) * besselI (n + a) (2 * z ^ (1 / 2 : ℂ)) =
      z ^ (1 / 2 * a) * ∑' j : ℕ, 1 / (j ! : ℂ) * (z ^ (n + j) * (Gamma (a + (n + j : ℕ) + 1))⁻¹) := by
  have h1 : z ^ (1 / 2 * n : ℂ) * z ^ (1 / 2 * (n + a)) = z ^ (1 / 2 * a) * z ^ n := by
    rw [← cpow_add _ _ hz, ← cpow_natCast z n, ← cpow_add _ _ hz]; congr 1; ring
  have h2 : 1 / 4 * (2 * z ^ (1 / 2 : ℂ)) ^ 2 = z := by
    rw [mul_pow, pow_two (z ^ (1 / 2 : ℂ)), half_cpow_mul_self]; ring
  rw [besselI, show 1 / 2 * (2 * z ^ (1 / 2 : ℂ)) = z ^ (1 / 2 : ℂ) by ring, half_cpow_cpow z (Or.inl hz),
    ← mul_assoc, h1, h2, mul_assoc, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun j => ?_
  rw [show a + ((n + j : ℕ) : ℂ) + 1 = n + a + j + 1 by push_cast; ring, pow_add, div_eq_mul_inv, mul_inv]
  ring

/-- **DLMF 8.7.4**: `γ(a, z) = Γ(a)z^{a/2}e^{−z}∑_{n=0}^∞ e_n(−1)z^{n/2}I_{n+a}(2z^{1/2})`, `a ≠ 0, −1, −2, …`,
`z ∉ (−∞, 0]` (DLMF: `x > 0`), `e_n(z) = ∑_{k ≤ n} zᵏ/k!` (8.4.11). -/
theorem dlmf_8_7_4 {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) {z : ℂ} (hz : z ∈ slitPlane) :
    HasSum (fun n : ℕ => Gamma a * z ^ (1 / 2 * a) * cexp (-z) *
      (expPartialSum n (-1) * z ^ (1 / 2 * n : ℂ) * besselI (n + a) (2 * z ^ (1 / 2 : ℂ)))) (incGammaLowerCont a z) := by
  have hz0 := slitPlane_ne_zero hz
  have hT := summable_ig74 a z
  have h1 := hT.hasSum.prod_fiberwise fun n => (hT.prod_factor n).hasSum
  have h2 : HasSum (fun N : ℕ => z ^ N / Gamma (a + N + 1)) (∑' p, ig74 a z p) := by
    have h3 := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.2 hT.hasSum).sigma fun N => hasSum_fintype _
    refine h3.congr_fun fun N => ?_
    rw [← ig74_antidiagonal, ← Finset.sum_coe_sort]
    rfl
  have hza : z ^ (1 / 2 * a) * z ^ (1 / 2 * a) = z ^ a := by rw [← cpow_add _ _ hz0]; ring_nf
  have hval : incGammaLowerCont a z = Gamma a * z ^ (1 / 2 * a) * cexp (-z) * z ^ (1 / 2 * a) * ∑' p, ig74 a z p := by
    rw [← h2.tsum_eq]
    have h4 := (dlmf_8_7_3 ha hz).2
    rw [incGammaLowerCont, h4, ← hza]; ring
  rw [hval]
  refine (h1.mul_left (Gamma a * z ^ (1 / 2 * a) * cexp (-z) * z ^ (1 / 2 * a))).congr_fun fun n => ?_
  have h5 : ∑' j, ig74 a z (n, j) = expPartialSum n (-1) *
      ∑' j : ℕ, 1 / (j ! : ℂ) * (z ^ (n + j) * (Gamma (a + (n + j : ℕ) + 1))⁻¹) := by
    rw [← tsum_mul_left]; exact tsum_congr fun j => by rw [ig74]; ring
  have h6 := cpow_mul_besselI_two_sqrt a hz0 n
  rw [h5]
  linear_combination (Gamma a * z ^ (1 / 2 * a) * cexp (-z) * expPartialSum n (-1)) * h6

end Azurite.DLMF
