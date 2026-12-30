/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Log
public import Azurite.Texts.DLMF.Chapter10.Section22WSK
public import Azurite.Texts.DLMF.Chapter10.Section23Examples
public import Azurite.Texts.DLMF.Chapter10.Section26
public import Azurite.Texts.DLMF.Chapter10.Section31
public import Azurite.Texts.DLMF.Chapter10.Section35

@[expose] public section

/-!
# DLMF 10.43.4 and 10.43.5: `∫_0^x (I₀(t) − 1)dt/t` and `∫_x^∞ K₀(t)dt/t`

With `A(z) = ∑_{n≥1} (−1)^{n−1}(¼z²)ⁿ/(2n(n!)²)` (`qser oneSubJ0Coeff`), `∫_0^x (I₀(t) − 1)dt/t = −A(ix)`
(`integral_besselI_zero_sub_one_div`), and **10.43.4** is the pair of Neumann-type series 10.22.11, 10.22.12 at `z = ix`,
where `J_n(ix) = iⁿI_n(x)`.

**10.43.5** is the limit `s → 0+` of the Mellin transform 10.43.19 at `ν = 0`. On `(0, x)` the singular part
`−(ln(½t) + γ)` of `K₀` is integrated exactly; the rest is `t` times a continuous function
(`besselK_zero_add_log_eq`). The double pole at `s = 0` differs from that of 10.22.40 by
`2^sΓ(1 + ½s)²(1 − cos(½πs))/s² → ⅛π²`, which turns the constant `−½·⅙π²` into `π²/24`.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### DLMF 10.43.4 -/

/-- `J_n(iz) = iⁿI_n(z)` for `n ∈ ℕ`, `ℜz > 0`. -/
theorem besselJ_nat_I_mul (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    besselJ (n : ℂ) (I * z) = I ^ n * besselI n z := by
  have h0 : z ≠ 0 := fun h => by simp [h] at hz
  have ha : arg z ≤ π / 2 := (le_abs_self _).trans (abs_arg_le_pi_div_two_iff.2 hz.le)
  rw [besselI_eq_besselJ n h0 ha, ← mul_assoc,
    show -((n : ℂ) * π * I / 2) = n * (-(π / 2 * I)) by ring, Complex.exp_natCast_mul, ← mul_pow,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I, mul_inv_cancel₀ I_ne_zero, one_pow, one_mul]

/-- `d/dt A(it) = (1 − I₀(t))/t`. -/
theorem I_mul_qser1_oneSubJ0Coeff {t : ℝ} (ht : 0 < t) :
    I * qser1 oneSubJ0Coeff (I * t) = (1 - besselI 0 t) / t := by
  have h0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  rw [qser1_oneSubJ0Coeff (mul_ne_zero I_ne_zero h0), besselJ_zero_I_mul]
  field_simp [I_ne_zero]

theorem hasDerivAt_qser_I_mul {a : ℕ → ℂ} (ha : IsEntireCoeff a) (t : ℝ) :
    HasDerivAt (fun t : ℝ => qser a (I * t)) (I * qser1 a (I * t)) t := by
  have h1 : HasDerivAt (fun z : ℂ => I * z) I (t : ℂ) := by
    simpa using (hasDerivAt_id (t : ℂ)).const_mul I
  exact (((ha.hasDerivAt_qser (I * t)).comp (t : ℂ) h1).comp_ofReal).congr_deriv (mul_comm _ _)

theorem continuous_qser1_I_mul {a : ℕ → ℂ} (ha : IsEntireCoeff a) :
    Continuous fun t : ℝ => qser1 a (I * t) := by
  have : Continuous (qser1 a) := continuous_iff_continuousAt.2 fun z => (ha.hasDerivAt_qser1 z).continuousAt
  exact this.comp (by fun_prop)

/-- `∫_0^x (I₀(t) − 1)/t dt = −A(ix) = ∑_{n≥1} (¼x²)ⁿ/(2n(n!)²)`; the integrand is integrable. -/
theorem integral_besselI_zero_sub_one_div {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (fun t : ℝ => (besselI 0 t - 1) / t) volume 0 x ∧
    ∫ t in (0 : ℝ)..x, (besselI 0 t - 1) / t = -qser oneSubJ0Coeff (I * x) := by
  have hA := oneSubJ0Coeff_entire
  have hc : Continuous fun t : ℝ => -(I * qser1 oneSubJ0Coeff (I * t)) :=
    (continuous_const.mul (continuous_qser1_I_mul hA)).neg
  have e : ∀ t ∈ uIoc 0 x, -(I * qser1 oneSubJ0Coeff (I * t)) = (besselI 0 t - 1) / t := fun t ht => by
    rw [uIoc_of_le hx] at ht
    rw [I_mul_qser1_oneSubJ0Coeff ht.1]; ring
  refine ⟨(hc.intervalIntegrable 0 x).congr e, ?_⟩
  rw [← intervalIntegral.integral_congr_ae (Eventually.of_forall e),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hasDerivAt_qser_I_mul hA t).neg)
      (hc.intervalIntegrable 0 x)]
  simp [qser, pseries_zero, oneSubJ0Coeff]

/-- **DLMF 10.43.4**, first equality: for `x > 0`,
`∫_0^x (I₀(t) − 1)/t dt = ½∑_{k≥1} (−1)^{k−1}(ψ(k+1) − ψ(1))/k! · (½x)^kI_k(x)` (summed over `k + 1`, `k ≥ 0`). -/
theorem dlmf_10_43_4 {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ => 1 / 2 * ((-1) ^ k * (digamma ((k + 1 : ℕ) + 1) - digamma 1) / ((k + 1) ! : ℂ) *
        (1 / 2 * (x : ℂ)) ^ (k + 1) * besselI ((k + 1 : ℕ) : ℂ) x))
      (∫ t in (0 : ℝ)..x, (besselI 0 t - 1) / t) := by
  rw [(integral_besselI_zero_sub_one_div hx.le).2]
  have h1 := (hasSum_nat_add_iff' 1).2 (hasSum_harmonic_half_pow_besselJ (I * x)).neg
  simp only [Finset.range_one, Finset.sum_singleton] at h1
  rw [show harmonicC 0 = 0 by simp [harmonicC], zero_div, mul_zero, zero_mul, neg_zero, sub_zero] at h1
  refine h1.congr_fun fun k => ?_
  have hI : (I * I) ^ (k + 1) = (-1) ^ (k + 1) := by rw [I_mul_I]
  rw [digamma_succ_sub_one, besselJ_nat_I_mul (k + 1) (by simpa using hx),
    show 1 / 2 * (I * (x : ℂ)) = I * (1 / 2 * x) by ring, mul_pow]
  rw [mul_pow, pow_succ (-1 : ℂ)] at hI
  linear_combination (1 / 2 * (harmonicC (k + 1) / ((k + 1) ! : ℂ)) * (1 / 2 * (x : ℂ)) ^ (k + 1) *
    besselI ((k + 1 : ℕ) : ℂ) x) * hI

/-- **DLMF 10.43.4**, second equality: for `x > 0`,
`∫_0^x (I₀(t) − 1)/t dt = (2/x)∑_{k≥0} (−1)^k(2k+3)(ψ(k+2) − ψ(1))I_{2k+3}(x)`. -/
theorem dlmf_10_43_4_second {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ => 2 / (x : ℂ) * ((-1) ^ k * (2 * k + 3) * (digamma (k + 2) - digamma 1) *
      besselI (2 * k + 3) x)) (∫ t in (0 : ℝ)..x, (besselI 0 t - 1) / t) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  rw [(integral_besselI_zero_sub_one_div hx.le).2]
  have h := ((hasSum_nat_add_iff' 1).2 (hasSum_harmonic_besselJ_odd_complex (I * x))).mul_left (-(I * x)⁻¹)
  rw [Finset.sum_range_one, show harmonicC 0 = 0 by simp [harmonicC], mul_zero, zero_mul, mul_zero,
    sub_zero, neg_mul, inv_mul_cancel_left₀ (mul_ne_zero I_ne_zero hx0)] at h
  refine h.congr_fun fun k => ?_
  have hJ := besselJ_nat_I_mul (2 * k + 3) (z := (x : ℂ)) (by simpa using hx)
  rw [show ((2 * k + 3 : ℕ) : ℂ) = 2 * k + 3 by push_cast; ring,
    show I ^ (2 * k + 3) = -(-1) ^ k * I by rw [pow_add, pow_mul, I_sq, I_pow_three]; ring] at hJ
  have hψ := digamma_succ_sub_one (k + 1)
  rw [show ((k + 1 : ℕ) : ℂ) + 1 = k + 2 by push_cast; ring] at hψ
  rw [hψ, show 1 + 2 * ((k + 1 : ℕ) : ℂ) = 2 * k + 3 by push_cast; ring, hJ]
  field_simp [I_ne_zero]

/-! ### The regular part of `K₀` -/

/-- `ln(½t) + γ`. -/
noncomputable def logHalfAddEuler (t : ℝ) : ℂ := Complex.log (1 / 2 * t) + Real.eulerMascheroniConstant

/-- `2(½t)ln(½t)`, the continuous extension of `t ln(½t)`. -/
noncomputable def mulLogHalf (t : ℝ) : ℂ := ((2 * (t / 2 * Real.log (t / 2)) : ℝ) : ℂ)

theorem continuous_mulLogHalf : Continuous mulLogHalf :=
  continuous_ofReal.comp (continuous_const.mul (Real.continuous_mul_log.comp (continuous_id.div_const 2)))

/-- The continuous extension of `(K₀(t) + ln(½t) + γ)/t`. -/
noncomputable def besselK0Z (t : ℝ) : ℂ :=
  -(I * qser1 mellinY0Coeff (I * t)) -
    t / 4 * pseries (fun k => oneSubJ0Coeff (k + 1)) (1 / 4 * (I * (t : ℂ)) ^ 2) -
    mulLogHalf t * (1 / 2 * pseries (pshift oneSubJ0Coeff) (1 / 4 * (I * (t : ℂ)) ^ 2))

/-- The continuous extension of `B(it) − ln(½t)A(it)`. -/
noncomputable def besselK0W (t : ℝ) : ℂ :=
  qser mellinY0Coeff (I * t) + mulLogHalf t *
    (t / 4 * pseries (fun k => oneSubJ0Coeff (k + 1)) (1 / 4 * (I * (t : ℂ)) ^ 2))

theorem continuous_besselK0Z : Continuous besselK0Z := by
  have q : Continuous fun t : ℝ => 1 / 4 * (I * (t : ℂ)) ^ 2 := by fun_prop
  have c2 := (continuous_pseries oneSubJ0Coeff_succ_entire).comp q
  have c3 := (continuous_pseries oneSubJ0Coeff_entire.shift).comp q
  exact ((continuous_const.mul (continuous_qser1_I_mul mellinY0Coeff_entire)).neg.sub
    ((by fun_prop : Continuous fun t : ℝ => (t : ℂ) / 4).mul c2)).sub
      (continuous_mulLogHalf.mul (continuous_const.mul c3))

theorem continuous_besselK0W : Continuous besselK0W := by
  have q : Continuous fun t : ℝ => 1 / 4 * (I * (t : ℂ)) ^ 2 := by fun_prop
  have c2 := (continuous_pseries oneSubJ0Coeff_succ_entire).comp q
  have c1 : Continuous fun t : ℝ => qser mellinY0Coeff (I * t) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_qser_I_mul mellinY0Coeff_entire t).continuousAt
  exact c1.add (continuous_mulLogHalf.mul
    ((by fun_prop : Continuous fun t : ℝ => (t : ℂ) / 4).mul c2))

theorem qser_oneSubJ0Coeff_I_mul (t : ℝ) : qser oneSubJ0Coeff (I * t) =
    -(t * (t / 4 * pseries (fun k => oneSubJ0Coeff (k + 1)) (1 / 4 * (I * (t : ℂ)) ^ 2))) := by
  rw [qser, pseries_eq_zero_add _ oneSubJ0Coeff_entire]
  simp only [oneSubJ0Coeff, ↓reduceIte]
  rw [show (1 / 4 : ℂ) * (I * t) ^ 2 = -(1 / 4 * (t : ℂ) ^ 2) by rw [mul_pow, I_sq]; ring]
  ring

theorem besselK0W_eq {t : ℝ} (ht : 0 < t) : besselK0W t =
    qser mellinY0Coeff (I * t) - Complex.log (1 / 2 * t) * qser oneSubJ0Coeff (I * t) := by
  rw [besselK0W, qser_oneSubJ0Coeff_I_mul, mulLogHalf, ← clog_half_eq ht]; ring

/-- `K₀(t) + ln(½t) + γ = tZ(t)`, `Z` continuous on `ℝ`. -/
theorem besselK_zero_add_log_eq {t : ℝ} (ht : 0 < t) :
    besselK 0 t + logHalfAddEuler t = t * besselK0Z t := by
  have h0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have hY := mellinY0_identity (I * t)
  rw [besselJ_zero_I_mul] at hY
  have e : (∑' k : ℕ, (-1) ^ (k + 1) * (harmonic k : ℂ) * (1 / 4 * (I * (t : ℂ)) ^ 2) ^ k / (k ! : ℂ) ^ 2) =
      -∑' k : ℕ, (harmonic k : ℂ) * (1 / 4 * (t : ℂ) ^ 2) ^ k / (k ! : ℂ) ^ 2 := by
    rw [← tsum_neg]
    refine tsum_congr fun k => ?_
    have h1 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
    rw [show (1 / 4 : ℂ) * (I * t) ^ 2 = -1 * (1 / 4 * (t : ℂ) ^ 2) by rw [mul_pow, I_sq]; ring,
      mul_pow (-1 : ℂ), pow_succ]
    linear_combination (-(harmonic k : ℂ) * (1 / 4 * (t : ℂ) ^ 2) ^ k / (k ! : ℂ) ^ 2) * h1
  rw [e] at hY
  have hq := I_mul_qser1_oneSubJ0Coeff ht
  rw [qser1, eq_div_iff h0] at hq
  have hA := qser_oneSubJ0Coeff_I_mul t
  have hI := I_mul_I
  rw [besselK0Z, mulLogHalf, ← clog_half_eq ht, dlmf_10_31_2 h0, logHalfAddEuler]
  generalize Complex.log (1 / 2 * t) = L
  generalize pseries (pshift oneSubJ0Coeff) (1 / 4 * (I * (t : ℂ)) ^ 2) = P at hq ⊢
  linear_combination hY + hA - L * hq + (L * P * (t : ℂ) ^ 2 / 2) * hI

theorem hasDerivAt_besselK0W {t : ℝ} (ht : 0 < t) : HasDerivAt besselK0W (-besselK0Z t) t := by
  have h0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have h := (hasDerivAt_qser_I_mul mellinY0Coeff_entire t).sub
    ((hasDerivAt_clog_half ht).mul (hasDerivAt_qser_I_mul oneSubJ0Coeff_entire t))
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds ht] with s hs
    exact besselK0W_eq hs
  · have hA := qser_oneSubJ0Coeff_I_mul t
    rw [besselK0Z, mulLogHalf, ← clog_half_eq ht, hA, qser1, qser1]
    have hI := I_mul_I
    field_simp
    ring_nf
    simp only [I_sq]
    ring

/-- `∫_0^x (K₀(t) + ln(½t) + γ)dt/t = −W(x)`. -/
theorem integral_besselK0Z {x : ℝ} (hx : 0 ≤ x) : ∫ t in (0 : ℝ)..x, besselK0Z t = -besselK0W x := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx continuous_besselK0W.continuousOn
    (fun t ht => hasDerivAt_besselK0W ht.1) (continuous_besselK0Z.neg.intervalIntegrable 0 x)
  rw [intervalIntegral.integral_neg] at h
  have h0 : besselK0W 0 = 0 := by simp [besselK0W, qser, pseries_zero, mellinY0Coeff]
  rw [h0, sub_zero] at h
  rw [← h, neg_neg]

theorem integrableOn_cpow_mul_besselK0Reg {c : ℂ} (hc : -2 < c.re) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ c * (besselK 0 t + logHalfAddEuler t)) (Ioc 0 x) := by
  have h : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (c + 1) * besselK0Z t) volume 0 x :=
    (intervalIntegral.intervalIntegrable_cpow' (by rw [add_re, one_re]; linarith)).mul_continuousOn
      continuous_besselK0Z.continuousOn
  refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).1 h).congr_fun (fun t ht => ?_)
    measurableSet_Ioc
  simp only
  rw [besselK_zero_add_log_eq ht.1, cpow_add_one_eq (ofReal_ne_zero.2 ht.1.ne'), mul_assoc]

/-! ### The Mellin transform near `s = 0` -/

/-- `K₀(t)t^{s−1}` on `(0, ∞)`, `s > 0` (10.43.19 at `ν = 0`, `x = 1`). -/
theorem integral_cpow_mul_besselK_zero {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((s : ℂ) - 1) * besselK 0 t) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ ((s : ℂ) - 1) * besselK 0 t =
      (2 : ℂ) ^ (s : ℂ) * Gamma (1 + s / 2) ^ 2 / (s : ℂ) ^ 2 := by
  have hsc : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have h := integral_besselK_mellin (s := (s : ℂ)) (ν := 0) (by simpa using hs) one_pos
  have e : (fun t : ℝ => besselK 0 (((1 : ℝ) : ℂ) * t) * (t : ℂ) ^ ((s : ℂ) - 1)) =
      fun t : ℝ => (t : ℂ) ^ ((s : ℂ) - 1) * besselK 0 t := by
    funext t; rw [ofReal_one, one_mul, mul_comm]
  rw [e] at h
  refine ⟨h.1, h.2.trans ?_⟩
  have hG := Complex.Gamma_add_one (s / 2 : ℂ) (div_ne_zero hsc two_ne_zero)
  have h2 : (((1 / 2 : ℝ)) : ℂ) ^ (-(s : ℂ)) = 2 ^ (s : ℂ) := by
    rw [show ((1 / 2 : ℝ) : ℂ) = ((2 : ℝ) : ℂ)⁻¹ by push_cast; ring, cpow_neg,
      inv_cpow _ _ (by rw [arg_ofReal_of_nonneg two_pos.le]; exact Real.pi_pos.ne), inv_inv]
    norm_num
  rw [h2, add_zero, sub_zero, add_comm (1 : ℂ), hG]
  field_simp
  ring

/-- `t^μK₀(t)` on `(x, ∞)`, `ℜμ ≤ 0`. -/
theorem integrableOn_Ioi_cpow_mul_besselK_zero {μ : ℂ} (hμ : μ.re ≤ 0) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ μ * besselK 0 t) (Ioi x) := by
  have h1 := (integral_cpow_mul_besselK_zero one_pos).1.mono_set (Ioi_subset_Ioi hx.le)
  simp only [ofReal_one, sub_self, cpow_zero, one_mul] at h1
  refine h1.bdd_mul (c := x ^ μ.re) (ContinuousOn.aestronglyMeasurable (fun t ht =>
    (hasDerivAt_cpow_ofReal μ (hx.trans ht)).continuousAt.continuousWithinAt) measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_cpow_ofReal_pos (hx.trans ht)]
  exact Real.rpow_le_rpow_of_nonpos hx (le_of_lt ht) hμ

/-- `∫_x^∞ t^{s−1}K₀` in terms of the Mellin transform. -/
theorem integral_Ioi_cpow_mul_besselK_zero {x s : ℝ} (hx : 0 < x) (hs : 0 < s) :
    ∫ t in Ioi x, (t : ℂ) ^ ((s : ℂ) - 1) * besselK 0 t =
      ((2 : ℂ) ^ (s : ℂ) * Gamma (1 + s / 2) ^ 2 * ((1 - Complex.cos (π / 2 * s)) / (s : ℂ) ^ 2) -
        mellinYPole x s / (s : ℂ) ^ 2) -
        ∫ t in Ioc 0 x, (t : ℂ) ^ ((s : ℂ) - 1) * (besselK 0 t + logHalfAddEuler t) := by
  have hsc : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  obtain ⟨hi, hM⟩ := integral_cpow_mul_besselK_zero hs
  have hi0 := hi.mono_set (Ioc_subset_Ioi_self : Ioc 0 x ⊆ Ioi 0)
  have hsplit := setIntegral_union (Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := x)) measurableSet_Ioi
    hi0 (hi.mono_set (Ioi_subset_Ioi hx.le))
  rw [Ioc_union_Ioi_eq_Ioi hx.le, hM] at hsplit
  have hreg := integrableOn_cpow_mul_besselK0Reg (c := (s : ℂ) - 1) (by simp; linarith) hx
  have hlogi : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((s : ℂ) - 1) *
      (Complex.log (1 / 2 * t) + Real.eulerMascheroniConstant)) (Ioc 0 x) := by
    refine (hreg.sub hi0).congr (Eventually.of_forall fun t => ?_)
    simp only [Pi.sub_apply, logHalfAddEuler]; ring
  have hhead : ∫ t in Ioc 0 x, (t : ℂ) ^ ((s : ℂ) - 1) * besselK 0 t =
      (∫ t in Ioc 0 x, (t : ℂ) ^ ((s : ℂ) - 1) * (besselK 0 t + logHalfAddEuler t)) -
      (x : ℂ) ^ (s : ℂ) * ((Complex.log (1 / 2 * x) + Real.eulerMascheroniConstant) / s -
        1 / (s : ℂ) ^ 2) := by
    rw [← integral_Ioc_cpow_mul_log hx hs hlogi, ← integral_sub hreg hlogi]
    congr 1; funext t; simp only [logHalfAddEuler]; ring
  rw [hhead] at hsplit
  have hfin : (2 : ℂ) ^ (s : ℂ) * Gamma (1 + s / 2) ^ 2 / (s : ℂ) ^ 2 +
      (x : ℂ) ^ (s : ℂ) * ((Complex.log (1 / 2 * x) + Real.eulerMascheroniConstant) / s -
        1 / (s : ℂ) ^ 2) =
      (2 : ℂ) ^ (s : ℂ) * Gamma (1 + s / 2) ^ 2 * ((1 - Complex.cos (π / 2 * s)) / (s : ℂ) ^ 2) -
        mellinYPole x s / (s : ℂ) ^ 2 := by
    rw [mellinYPole]; field_simp; ring
  linear_combination -hsplit + hfin

/-- `(1 − cos(½πs))/s² → ⅛π²`. -/
theorem tendsto_one_sub_cos_div_sq :
    Tendsto (fun s : ℝ => (1 - Complex.cos (π / 2 * s)) / (s : ℂ) ^ 2) (𝓝[>] 0) (𝓝 ((π : ℂ) ^ 2 / 4 / 2)) := by
  have hlin : ∀ s : ℂ, HasDerivAt (fun s : ℂ => π / 2 * s) (π / 2 : ℂ) s := fun s => by
    simpa using (hasDerivAt_id s).const_mul (π / 2 : ℂ)
  refine tendsto_div_sq_of_hasDerivAt (h := fun s : ℝ => 1 - Complex.cos (π / 2 * s))
    (h' := fun s : ℝ => π / 2 * Complex.sin (π / 2 * s)) (fun s _ _ => ?_) (by simp) (by simp) ?_
  · refine ((hlin (s : ℂ)).ccos.const_sub 1).comp_ofReal.congr_deriv ?_
    ring
  · have h := ((hlin ((0 : ℝ) : ℂ)).csin.const_mul (π / 2 : ℂ)).comp_ofReal
    refine h.congr_deriv ?_
    simp only [ofReal_zero, mul_zero, Complex.cos_zero]; ring

theorem tendsto_mellinKPole {x : ℝ} (hx : 0 < x) :
    Tendsto (fun s : ℝ => (2 : ℂ) ^ (s : ℂ) * Gamma (1 + s / 2) ^ 2 *
        ((1 - Complex.cos (π / 2 * s)) / (s : ℂ) ^ 2) - mellinYPole x s / (s : ℂ) ^ 2) (𝓝[>] 0)
      (𝓝 (1 / 2 * logHalfAddEuler x ^ 2 + (π : ℂ) ^ 2 / 24)) := by
  have hG : Tendsto (fun s : ℝ => (2 : ℂ) ^ (s : ℂ) * Gamma (1 + s / 2) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have h := (((hasDerivAt_two_cpow 0).mul ((hasDerivAt_Gamma_one_add_half (s := 0) le_rfl).pow 2)).comp_ofReal
      (z := (0 : ℝ))).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h
  have h := (hG.mul tendsto_one_sub_cos_div_sq).sub (tendsto_mellinYPole hx)
  convert h using 2
  rw [logHalfAddEuler]; ring

/-! ### DLMF 10.43.5 -/

/-- `∫_x^∞ K₀(t)/t dt = ½(ln(½x) + γ)² + π²/24 + W(x)`; the integrand is integrable. -/
theorem integral_Ioi_besselK_zero_div {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => besselK 0 t / t) (Ioi x) ∧
    ∫ t in Ioi x, besselK 0 t / t = 1 / 2 * logHalfAddEuler x ^ 2 + (π : ℂ) ^ 2 / 24 + besselK0W x := by
  have hc : ∀ t : ℝ, 0 < t → ContinuousAt (fun t : ℝ => besselK 0 t) t := fun t ht => by
    have := (continuousOn_besselK_scaled 0 (z := 1) (by simp)).continuousAt (Ioi_mem_nhds ht)
    simpa only [one_mul] using this
  have hcr : ∀ t : ℝ, 0 < t → ContinuousAt (fun t : ℝ => besselK 0 t + logHalfAddEuler t) t := fun t ht =>
    (hc t ht).add ((hasDerivAt_clog_half ht).continuousAt.add continuousAt_const)
  have i1 := integrableOn_Ioi_cpow_mul_besselK_zero (μ := -1) (by simp) hx
  have l1 := tendsto_integral_cpow_sub_one measurableSet_Ioi (Ioi_subset_Ioi hx.le)
    (f := fun t : ℝ => besselK 0 t) (fun t ht => (hc t (hx.trans ht)).continuousWithinAt) i1
    (integrableOn_Ioi_cpow_mul_besselK_zero (by rw [re_neg_three_quarters]; norm_num) hx)
  have l2 := tendsto_integral_cpow_sub_one measurableSet_Ioc (fun t ht => ht.1 : Ioc 0 x ⊆ Ioi 0)
    (f := fun t : ℝ => besselK 0 t + logHalfAddEuler t) (fun t ht => (hcr t ht.1).continuousWithinAt)
    (integrableOn_cpow_mul_besselK0Reg (by simp) hx)
    (integrableOn_cpow_mul_besselK0Reg (by rw [re_neg_three_quarters]; norm_num) hx)
  have heq := tendsto_nhds_unique l1 (((tendsto_mellinKPole hx).sub l2).congr' (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (integral_Ioi_cpow_mul_besselK_zero hx hs).symm))
  have e2 : ∫ t in Ioc 0 x, (t : ℂ) ^ (-1 : ℂ) * (besselK 0 t + logHalfAddEuler t) = -besselK0W x := by
    rw [← integral_besselK0Z hx.le, intervalIntegral.integral_of_le hx.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [besselK_zero_add_log_eq ht.1, cpow_neg_one, inv_mul_cancel_left₀ (ofReal_ne_zero.2 ht.1.ne')]
  have e1 : (fun t : ℝ => besselK 0 t / t) = fun t : ℝ => (t : ℂ) ^ (-1 : ℂ) * besselK 0 t := by
    funext t; rw [cpow_neg_one]; ring
  rw [e1]
  exact ⟨i1, by rw [heq, e2, sub_neg_eq_add]⟩

/-- **DLMF 10.43.5**: for `x > 0`,
`∫_x^∞ K₀(t)/t dt = ½(ln(½x) + γ)² + π²/24
  − ∑_{k≥1} (ψ(k + 1) + 1/(2k) − ln(½x))(½x)^{2k}/(2k(k!)²)`
(the series is summed over `k + 1`, `k ≥ 0`). -/
theorem dlmf_10_43_5 {x : ℝ} (hx : 0 < x) :
    HasSum (fun k : ℕ => (digamma ((k + 1 : ℕ) + 1) + 1 / (2 * (k + 1 : ℕ)) - (Real.log (1 / 2 * x) : ℝ)) *
        ((1 / 2 * x) ^ (2 * (k + 1)) / (2 * (k + 1 : ℕ) * ((k + 1)! : ℂ) ^ 2)))
      (1 / 2 * ((Real.log (1 / 2 * x) : ℝ) + Real.eulerMascheroniConstant) ^ 2 + (π : ℂ) ^ 2 / 24 -
        ∫ t in Ioi x, besselK 0 t / t) := by
  have e3 : ((Real.log (1 / 2 * x) : ℝ) : ℂ) = Complex.log (1 / 2 * x) := by
    rw [ofReal_log (by positivity)]; push_cast; rfl
  have hA := (oneSubJ0Coeff_entire.summable (1 / 4 * (I * (x : ℂ)) ^ 2)).hasSum
  have hB := (mellinY0Coeff_entire.summable (1 / 4 * (I * (x : ℂ)) ^ 2)).hasSum
  have hS := (hasSum_nat_add_iff' 1).2 ((hA.mul_left (Complex.log (1 / 2 * x))).sub hB)
  simp only [Finset.sum_range_one] at hS
  rw [show oneSubJ0Coeff 0 = 0 by simp [oneSubJ0Coeff],
    show mellinY0Coeff 0 = 0 by simp [mellinY0Coeff]] at hS
  simp only [zero_mul, mul_zero, sub_zero] at hS
  rw [(integral_Ioi_besselK_zero_div hx).2, e3]
  convert hS using 1
  · funext k
    have h1 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
    rw [oneSubJ0Coeff, mellinY0Coeff, ite_eq_right (Nat.succ_ne_zero k),
      ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel, pow_mul,
      show (1 / 4 : ℂ) * (I * x) ^ 2 = -1 * (1 / 2 * (x : ℂ)) ^ 2 by rw [mul_pow, I_sq]; ring,
      mul_pow (-1 : ℂ), pow_succ (-1 : ℂ)]
    generalize ((1 / 2 * (x : ℂ)) ^ 2) ^ (k + 1) = X
    generalize digamma _ = d
    push_cast
    linear_combination (-(d + 1 / (2 * ((k : ℂ) + 1)) - Complex.log (1 / 2 * x)) *
      (X / (2 * ((k : ℂ) + 1) * ((k + 1)! : ℂ) ^ 2))) * h1
  · rw [besselK0W_eq hx, qser, qser, pseries, pseries, logHalfAddEuler]
    ring

end Azurite.DLMF
