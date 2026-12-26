/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Analysis.Convolution
public import Azurite.Texts.DLMF.Chapter10.Section22Cauchy
public import Azurite.Texts.DLMF.Chapter10.Section32

@[expose] public section

/-!
# DLMF 10.32.17, 10.32.18: products of `K`

`4K_μ(z)K_ν(ζ)` is the integral of the convolution of `e^{−z cosh t − μt}` and `e^{−ζ cosh t − νt}`
(`besselK_mul_eq_conv`).

* **10.32.17**: for `ζ = z` the convolution at `u` is `2K_{μ−ν}(2z cosh ½u)e^{−½(μ+ν)u}`.
* **10.32.18**: for `z, ζ > 0`, `μ = ν` the convolution is `e^{−νu}∫₀^∞ exp(−½t − (z²+ζ²+2zζ cosh u)/(2t)) dt/t`
  (`integral_conv_eq`); Fubini. Then continuation in `z`, and in `ζ`, with a bound for `K_ν` on the logarithmic
  surface (`exists_norm_besselKL_le`). In DLMF's region `|ph z + ph ζ|` can exceed `π` (it is `< 5π/4`), and
  `K_ν(zζ/t)` must be taken with `ph(zζ/t) = ph z + ph ζ` (`dlmf_10_32_18`); this is the principal value when
  `−π < ph z + ph ζ ≤ π` (`dlmf_10_32_18_principal`).
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### The convolution -/

/-- `e^{−z cosh t − νt}`. -/
noncomputable def besselKf (z ν : ℂ) (t : ℝ) : ℂ := cexp (-(z * Real.cosh t) - ν * t)

theorem integral_besselKf {z : ℂ} (hz : 0 < z.re) (ν : ℂ) : ∫ t : ℝ, besselKf z ν t = 2 * besselK ν z := by
  rw [besselK_eq_integral ν hz]; simp only [besselKf]; ring

theorem integrable_besselKf {z : ℂ} (hz : 0 < z.re) (ν : ℂ) : Integrable (besselKf z ν) :=
  integrable_besselK_integrand ν hz

theorem besselK_mul_eq_conv {z ζ : ℂ} (hz : 0 < z.re) (hζ : 0 < ζ.re) (μ ν : ℂ) :
    Integrable (fun u : ℝ => ∫ t : ℝ, besselKf z μ t * besselKf ζ ν (u - t)) ∧
    ∫ u : ℝ, ∫ t : ℝ, besselKf z μ t * besselKf ζ ν (u - t) = 4 * (besselK μ z * besselK ν ζ) := by
  have h1 := integrable_besselKf hz μ
  have h2 := integrable_besselKf hζ ν
  constructor
  · exact h1.integrable_convolution (ContinuousLinearMap.mul ℝ ℂ) h2
  · have h := integral_convolution (ContinuousLinearMap.mul ℝ ℂ) h1 h2 (μ := volume) (ν := volume)
    simp only [ContinuousLinearMap.mul_apply', integral_besselKf hz, integral_besselKf hζ] at h
    refine Eq.trans ?_ (h.trans (by ring))
    rfl

/-! ### 10.32.17 -/

theorem conv_same_eq {z : ℂ} (hz : 0 < z.re) (μ ν : ℂ) (u : ℝ) :
    ∫ t : ℝ, besselKf z μ t * besselKf z ν (u - t) =
      2 * besselK (μ - ν) (2 * z * Real.cosh (u / 2)) * cexp (-((μ + ν) * ((u / 2 : ℝ) : ℂ))) := by
  have hz' : 0 < (2 * z * Real.cosh (u / 2)).re := by
    rw [re_mul_ofReal, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, re_ofReal_mul]
    have := Real.cosh_pos (u / 2); positivity
  rw [← integral_besselKf hz', ← integral_mul_const,
    ← integral_add_left_eq_self (fun t : ℝ => besselKf z μ t * besselKf z ν (u - t)) (u / 2)]
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  simp only [besselKf]
  rw [← Complex.exp_add, ← Complex.exp_add, show u - (u / 2 + b) = u / 2 - b by ring, Real.cosh_add,
    Real.cosh_sub]
  congr 1; push_cast; ring

/-- 10.32.17 with the lower signs. -/
theorem dlmf_10_32_17_lower (μ ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    besselK μ z * besselK ν z =
      2 * ∫ t in Ioi (0 : ℝ), besselK (μ - ν) (2 * z * Real.cosh t) * cosh ((μ + ν) * t) := by
  obtain ⟨hi, hv⟩ := besselK_mul_eq_conv hz hz μ ν
  set G : ℝ → ℂ := fun a => 2 * besselK (μ - ν) (2 * z * Real.cosh a) * cexp (-((μ + ν) * (a : ℂ))) with hG
  have e : (fun u : ℝ => ∫ t : ℝ, besselKf z μ t * besselKf z ν (u - t)) = fun u => G (u / 2) :=
    funext fun u => conv_same_eq hz μ ν u
  rw [e] at hi hv
  have hGi : Integrable G := by
    have := hi.comp_mul_left' (two_ne_zero (α := ℝ))
    refine this.congr (Eventually.of_forall fun a => ?_)
    simp only [mul_div_cancel_left₀ a (two_ne_zero (α := ℝ))]
  rw [Measure.integral_comp_div G 2, abs_two, integral_eq_integral_Ioi_add_neg hGi, real_smul] at hv
  have e2 : ∫ y in Ioi (0 : ℝ), (G y + G (-y)) =
      4 * ∫ t in Ioi (0 : ℝ), besselK (μ - ν) (2 * z * Real.cosh t) * cosh ((μ + ν) * t) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [hG, Real.cosh_neg, Complex.cosh]; push_cast; ring_nf
  rw [e2, show ((2 : ℝ) : ℂ) = 2 by norm_num] at hv
  linear_combination (-1 / 4 : ℂ) * hv

/-- **DLMF 10.32.17**: for `|ph z| < ½π`,
`K_μ(z)K_ν(z) = 2∫₀^∞ K_{μ±ν}(2z cosh t) cosh((μ∓ν)t) dt`. -/
theorem dlmf_10_32_17 (μ ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    besselK μ z * besselK ν z =
      2 * ∫ t in Ioi (0 : ℝ), besselK (μ + ν) (2 * z * Real.cosh t) * cosh ((μ - ν) * t) ∧
    besselK μ z * besselK ν z =
      2 * ∫ t in Ioi (0 : ℝ), besselK (μ - ν) (2 * z * Real.cosh t) * cosh ((μ + ν) * t) := by
  refine ⟨?_, dlmf_10_32_17_lower μ ν hz⟩
  have h := dlmf_10_32_17_lower μ (-ν) hz
  rwa [besselK_neg ν hz, sub_neg_eq_add, ← sub_eq_add_neg] at h

/-! ### 10.32.18 for `z, ζ > 0` -/

/-- `exp(−½t − (x²+y²+2xy cosh u)/(2t))`. -/
noncomputable def macQ (x y u t : ℝ) : ℝ :=
  Real.exp (-(t / 2) - (x ^ 2 + y ^ 2 + 2 * x * y * Real.cosh u) / (2 * t))

theorem macR_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (u : ℝ) :
    0 < x ^ 2 + y ^ 2 + 2 * x * y * Real.cosh u := by
  have := Real.cosh_pos u; positivity

/-- `t^{κ−1}exp(−½t − m/(2t))` is integrable on `(0, ∞)`, `m > 0`. -/
theorem integrableOn_rpow_mul_exp_inv {m : ℝ} (hm : 0 < m) (κ : ℝ) :
    IntegrableOn (fun t : ℝ => t ^ (κ - 1) * Real.exp (-(t / 2) - m / (2 * t))) (Ioi 0) := by
  have hs : 0 < √m := Real.sqrt_pos.2 hm
  have h := (integrableOn_cpow_mul_exp_add_inv hs hs (κ : ℂ)).norm
  refine IntegrableOn.congr_fun h (fun t ht => ?_) measurableSet_Ioi
  have ht' : (0 : ℝ) < t := ht
  have hm2 : √m * √m = m := Real.mul_self_sqrt hm.le
  have e' : ∀ q : ℝ, 0 < q → -((q : ℂ) / 2 * (t / (q : ℂ) + (q : ℂ) / t)) =
      ((-(t / 2) - q * q / (2 * t) : ℝ) : ℂ) := fun q hq => by
    have : (q : ℂ) ≠ 0 := ofReal_ne_zero.2 hq.ne'
    have : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht'.ne'
    push_cast; field_simp; ring
  have e := e' (√m) hs
  rw [hm2] at e
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht', e, ← ofReal_exp, norm_real, Real.norm_eq_abs, Real.abs_exp]
  simp

theorem integrableOn_macQ {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (u : ℝ) :
    IntegrableOn (fun t : ℝ => macQ x y u t / t) (Ioi 0) := by
  refine IntegrableOn.congr_fun (integrableOn_rpow_mul_exp_inv (macR_pos hx hy u) 0) (fun t ht => ?_)
    measurableSet_Ioi
  simp only [macQ]
  rw [zero_sub, Real.rpow_neg_one, mul_comm]
  exact (div_eq_mul_inv _ _).symm

theorem integral_conv_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (ν : ℂ) (u : ℝ) :
    ∫ t : ℝ, besselKf x ν t * besselKf y ν (u - t) =
      ∫ t in Ioi (0 : ℝ), cexp (-(ν * u)) * ((macQ x y u t / t : ℝ) : ℂ) := by
  set A := (x * Real.exp (u / 2) + y * Real.exp (-(u / 2))) / 2 with hA
  set B := (x * Real.exp (-(u / 2)) + y * Real.exp (u / 2)) / 2 with hB
  have hA0 : 0 < A := by positivity
  have h2A : 0 < 2 * A := by positivity
  have hAB : 4 * (A * B) = x ^ 2 + y ^ 2 + 2 * x * y * Real.cosh u := by
    have e1 : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have e2 : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by rw [← Real.exp_add]; ring_nf
    have e3 : Real.exp (-(u / 2)) * Real.exp (-(u / 2)) = Real.exp (-u) := by rw [← Real.exp_add]; ring_nf
    rw [Real.cosh_eq, ← e2, ← e3, hA, hB]
    linear_combination (x ^ 2 + y ^ 2) * e1
  have h := integral_comp_exp (fun t : ℝ => cexp (-(ν * u)) * ((macQ x y u t / t : ℝ) : ℂ))
  rw [← h, ← integral_add_left_eq_self (fun t : ℝ => besselKf x ν t * besselKf y ν (u - t)) (u / 2),
    ← integral_add_right_eq_self (fun b : ℝ => Real.exp b • (cexp (-(ν * u)) *
      ((macQ x y u (Real.exp b) / Real.exp b : ℝ) : ℂ))) (Real.log (2 * A))]
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  simp only
  have hE : Real.exp (b + Real.log (2 * A)) = 2 * A * Real.exp b := by
    rw [Real.exp_add, Real.exp_log h2A]; ring
  have hEb := Real.exp_pos b
  rw [hE, real_smul, macQ, ← hAB]
  have e4 : 4 * (A * B) / (2 * (2 * A * Real.exp b)) = B * Real.exp (-b) := by
    rw [Real.exp_neg]; field_simp; ring
  rw [e4]
  have e5 : ((2 * A * Real.exp b : ℝ) : ℂ) * (cexp (-(ν * u)) *
      ((Real.exp (-(2 * A * Real.exp b / 2) - B * Real.exp (-b)) / (2 * A * Real.exp b) : ℝ) : ℂ)) =
      cexp (-(ν * u)) * ((Real.exp (-(2 * A * Real.exp b / 2) - B * Real.exp (-b)) : ℝ) : ℂ) := by
    have : ((2 * A * Real.exp b : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
    rw [ofReal_div]; field_simp
  rw [e5, ofReal_exp, besselKf, besselKf, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have e6 : x * Real.cosh (u / 2 + b) + y * Real.cosh (u - (u / 2 + b)) = A * Real.exp b + B * Real.exp (-b) := by
    rw [show u - (u / 2 + b) = u / 2 - b by ring, Real.cosh_eq, Real.cosh_eq, neg_add, neg_sub,
      sub_eq_add_neg (u / 2), sub_eq_add_neg b, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, hA, hB]
    ring
  have e7 := congrArg (fun r : ℝ => (r : ℂ)) e6
  push_cast at e7 ⊢
  linear_combination -e7

theorem besselK_mul_real {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (ν : ℂ) :
    besselK ν x * besselK ν y = 1 / 2 * ∫ t in Ioi (0 : ℝ),
      cexp (-(t / 2 : ℂ) - ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) / (2 * t)) * besselK ν ((x * y / t : ℝ) : ℂ) / t := by
  have hx' : 0 < (x : ℂ).re := by simpa using hx
  have hy' : 0 < (y : ℂ).re := by simpa using hy
  obtain ⟨-, hv⟩ := besselK_mul_eq_conv hx' hy' ν ν
  obtain ⟨hir, -⟩ := besselK_mul_eq_conv hx' hy' (ν.re : ℂ) (ν.re : ℂ)
  simp only [integral_conv_eq hx hy] at hv hir
  set f : ℝ → ℝ → ℂ := fun u t => cexp (-(ν * u)) * ((macQ x y u t / t : ℝ) : ℂ) with hf
  have hq0 : ∀ u, ∀ t ∈ Ioi (0 : ℝ), 0 ≤ macQ x y u t / t := fun u t ht =>
    div_nonneg (Real.exp_pos _).le (le_of_lt ht)
  have hne : ∀ u : ℝ, ‖cexp (-(ν * u))‖ = Real.exp (-(ν.re * u)) := fun u => by
    rw [norm_exp, neg_re, re_mul_ofReal]
  have hfm : AEStronglyMeasurable (Function.uncurry f) (volume.prod (volume.restrict (Ioi 0))) := by
    refine Measurable.aestronglyMeasurable ?_
    simp only [hf, macQ]; unfold Function.uncurry; fun_prop
  have hfi : Integrable (Function.uncurry f) (volume.prod (volume.restrict (Ioi 0))) := by
    rw [integrable_prod_iff hfm]
    refine ⟨Eventually.of_forall fun u => by
      have h : Integrable (fun t : ℝ => ((macQ x y u t / t : ℝ) : ℂ)) (volume.restrict (Ioi 0)) :=
        (integrableOn_macQ hx hy u).ofReal
      exact h.const_mul (cexp (-(ν * u))), ?_⟩
    refine hir.norm.congr (Eventually.of_forall fun u => ?_)
    simp only [Function.uncurry, hf]
    have e1 : ∫ t in Ioi (0 : ℝ), cexp (-((ν.re : ℂ) * u)) * ((macQ x y u t / t : ℝ) : ℂ) =
        ((∫ t in Ioi (0 : ℝ), Real.exp (-(ν.re * u)) * (macQ x y u t / t) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only; push_cast; ring_nf
    rw [e1, norm_real, Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (Real.exp_pos _).le (hq0 u t ht))]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [norm_mul, hne, norm_real, Real.norm_eq_abs, abs_of_nonneg (hq0 u t ht)]
  rw [integral_integral_swap hfi] at hv
  have hin : ∀ t ∈ Ioi (0 : ℝ), ∫ u : ℝ, f u t = 2 * (cexp (-(t / 2 : ℂ) - ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) / (2 * t)) *
      besselK ν ((x * y / t : ℝ) : ℂ) / t) := fun t ht => by
    have ht' : (0 : ℝ) < t := ht
    have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht'.ne'
    have hp : 0 < (((x * y / t : ℝ)) : ℂ).re := by rw [ofReal_re]; positivity
    have h := integral_besselKf hp ν
    have e : ∀ u : ℝ, f u t = cexp (-(t / 2 : ℂ) - ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) / (2 * t)) / t *
        besselKf ((x * y / t : ℝ) : ℂ) ν u := fun u => by
      simp only [hf, macQ, besselKf]
      rw [ofReal_div, ofReal_exp, div_mul_eq_mul_div, ← Complex.exp_add, mul_div_assoc', ← Complex.exp_add]
      congr 2; push_cast; field_simp; ring
    simp only [e]
    rw [integral_const_mul, h]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hin, integral_const_mul] at hv
  linear_combination (-1 / 4 : ℂ) * hv

/-! ### A bound for `K_ν` on the logarithmic surface -/

theorem norm_besselK_disk_le (ν : ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, |w.im| ≤ π → w.re ≤ 0 →
    -π < w.im → ‖besselKL ν w‖ ≤ C * Real.exp (-((|ν.re| + 1 / 2) * w.re)) ∧
      ‖besselIL ν w‖ ≤ C * Real.exp (-((|ν.re| + 1 / 2) * w.re)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_hankel_disk_le ν (δ := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨A, hA0, hA⟩ := exists_norm_besselJ_disk_le (ρ := ‖ν‖) (norm_nonneg _)
  set E := ‖cexp (ν * π * I / 2)‖ + ‖cexp (-(ν * π * I / 2))‖ with hE
  refine ⟨(‖(π * I / 2 : ℂ)‖ * C₁ + A) * E, by positivity, fun w h1 h2 h3 => ?_⟩
  set z := cexp w with hz
  have hz0 : z ≠ 0 := Complex.exp_ne_zero w
  have hlog : log z = w := log_exp h3 (abs_le.1 h1).2
  have hzn : ‖z‖ = Real.exp w.re := norm_exp w
  have hz1 : ‖z‖ ≤ 1 := by rw [hzn]; exact Real.exp_le_one_iff.2 h2
  have hn0 : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have n1 : ‖I * z‖ = ‖z‖ := by rw [norm_mul, norm_I, one_mul]
  have n2 : ‖-I * z‖ = ‖z‖ := by rw [norm_mul, norm_neg, norm_I, one_mul]
  have hpw : ‖z‖ ^ (-(|ν.re| + 1 / 2)) = Real.exp (-((|ν.re| + 1 / 2) * w.re)) := by
    rw [hzn, ← Real.exp_mul]; congr 1; ring
  have hJp : ‖z‖ ^ ν.re ≤ ‖z‖ ^ (-(|ν.re| + 1 / 2)) :=
    Real.rpow_le_rpow_of_exponent_ge hn0 hz1 (by linarith [neg_abs_le ν.re])
  rw [← hlog, besselKL_log ν hz0, besselIL_log ν hz0, hlog, ← hpw]
  have hP : 0 ≤ ‖z‖ ^ (-(|ν.re| + 1 / 2)) := by positivity
  set P := ‖z‖ ^ (-(|ν.re| + 1 / 2))
  have hE1 : ‖cexp (ν * π * I / 2)‖ ≤ E := by rw [hE]; linarith [norm_nonneg (cexp (-(ν * π * I / 2)))]
  have hE2 : ‖cexp (-(ν * π * I / 2))‖ ≤ E := by rw [hE]; linarith [norm_nonneg (cexp (ν * π * I / 2))]
  have hE0 : 0 ≤ E := (norm_nonneg _).trans hE1
  have fin1 : ‖(π * I / 2 : ℂ)‖ * E * (C₁ * P) ≤ (‖(π * I / 2 : ℂ)‖ * C₁ + A) * E * P := by
    have : 0 ≤ A * E * P := by positivity
    nlinarith
  have fin2 : E * (A * P) ≤ (‖(π * I / 2 : ℂ)‖ * C₁ + A) * E * P := by
    have : 0 ≤ ‖(π * I / 2 : ℂ)‖ * C₁ * E * P := by positivity
    nlinarith
  rcases le_or_gt (arg z) (π / 2) with h | h
  · have b1 := (h₁ (I * z) (mul_ne_zero I_ne_zero hz0) (by rw [n1]; exact hz1)).1
    have b2 := (hA ν le_rfl (I * z) (mul_ne_zero I_ne_zero hz0) (by rw [n1]; exact hz1))
    rw [n1] at b1 b2
    rw [(dlmf_10_27_8 ν hz0).1 h, (dlmf_10_27_6 ν hz0).1 h]
    constructor
    · rw [norm_mul, norm_mul]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hE1 (norm_nonneg _)) b1 (norm_nonneg _)
        (by positivity)).trans fin1
    · rw [norm_mul]
      exact (mul_le_mul hE2 (b2.trans (mul_le_mul_of_nonneg_left hJp hA0)) (norm_nonneg _) hE0).trans fin2
  · have h' : -(π / 2) < arg z := by linarith [Real.pi_pos]
    have b1 := (h₁ (-I * z) (neg_I_mul_ne hz0) (by rw [n2]; exact hz1)).2
    have b2 := (hA ν le_rfl (-I * z) (neg_I_mul_ne hz0) (by rw [n2]; exact hz1))
    rw [n2] at b1 b2
    rw [(dlmf_10_27_8 ν hz0).2 h', (dlmf_10_27_6 ν hz0).2 h']
    constructor
    · rw [norm_neg, norm_mul, norm_mul]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hE2 (norm_nonneg _)) b1 (norm_nonneg _)
        (by positivity)).trans fin1
    · rw [norm_mul]
      exact (mul_le_mul hE1 (b2.trans (mul_le_mul_of_nonneg_left hJp hA0)) (norm_nonneg _) hE0).trans fin2

/-- `‖K_ν(e^w)‖ ≤ C e^{p|ℜw|}`, `ℜw ≤ 0`, `|ℑw| < 2π`. -/
theorem exists_norm_besselKL_left (ν : ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, |w.im| < 2 * π → w.re ≤ 0 →
    ‖besselKL ν w‖ ≤ C * Real.exp (-((|ν.re| + 1 / 2) * w.re)) := by
  have hπ := Real.pi_pos
  obtain ⟨C, hC, h⟩ := norm_besselK_disk_le ν
  set E := ‖cexp (ν * π * I)‖ + ‖cexp (-(ν * π * I))‖ with hE
  have hE0 : 0 ≤ E := by positivity
  have hE1 : ‖cexp (ν * π * I)‖ ≤ E := by rw [hE]; linarith [norm_nonneg (cexp (-(ν * π * I)))]
  have hE2 : ‖cexp (-(ν * π * I))‖ ≤ E := by rw [hE]; linarith [norm_nonneg (cexp (ν * π * I))]
  have hπI : ‖(π * I : ℂ)‖ = π := by rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg hπ.le]
  refine ⟨C * (1 + E + π), by positivity, fun w h1 h2 => ?_⟩
  have h1' := abs_lt.1 h1
  set P := Real.exp (-((|ν.re| + 1 / 2) * w.re)) with hP
  have hP0 : 0 < P := Real.exp_pos _
  have fin : E * (C * P) + π * (C * P) ≤ C * (1 + E + π) * P := by
    have : 0 ≤ C * P := by positivity
    nlinarith
  have key : ∀ v : ℂ, v.re = w.re → -π < v.im → v.im ≤ π → ‖besselKL ν v‖ ≤ C * P ∧ ‖besselIL ν v‖ ≤ C * P :=
    fun v hv a1 a2 => by
      have := h v (abs_le.2 ⟨a1.le, a2⟩) (by rw [hv]; exact h2) a1
      rwa [hv] at this
  rcases le_or_gt w.im (-π) with a | a
  · have hv := key (w + π * I) (by simp) (by simp; linarith) (by simp; linarith)
    have e := (pi_I_mul_besselIL ν (w + π * I)).2
    rw [add_sub_cancel_right] at e
    rw [show besselKL ν w = cexp (ν * π * I) * besselKL ν (w + π * I) + π * I * besselIL ν (w + π * I) by
      linear_combination -e]
    refine (norm_add_le _ _).trans (le_trans ?_ fin)
    rw [norm_mul, norm_mul (π * I : ℂ), hπI]
    exact add_le_add (mul_le_mul hE1 hv.1 (norm_nonneg _) hE0) (mul_le_mul_of_nonneg_left hv.2 hπ.le)
  · rcases le_or_gt w.im π with b | b
    · refine (key w rfl a b).1.trans ?_
      have : 0 ≤ C * P := by positivity
      nlinarith
    · have hv := key (w - π * I) (by simp) (by simp; linarith) (by simp; linarith)
      have e := (pi_I_mul_besselIL ν (w - π * I)).1
      rw [sub_add_cancel] at e
      rw [show besselKL ν w = cexp (-(ν * π * I)) * besselKL ν (w - π * I) - π * I * besselIL ν (w - π * I) by
        linear_combination e]
      refine (norm_sub_le _ _).trans (le_trans ?_ fin)
      rw [norm_mul, norm_mul (π * I : ℂ), hπI]
      exact add_le_add (mul_le_mul hE2 hv.1 (norm_nonneg _) hE0) (mul_le_mul_of_nonneg_left hv.2 hπ.le)

/-- `‖K_ν(e^w)‖ ≤ C e^{p|ℜw|}‖e^{−e^w}‖` for `|ℑw| ≤ 3π/2 − δ`. -/
theorem exists_norm_besselKL_le (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ w : ℂ, |w.im| ≤ 3 * π / 2 - δ →
      ‖besselKL ν w‖ ≤ C * Real.exp ((|ν.re| + 1 / 2) * |w.re|) * ‖cexp (-cexp w)‖ := by
  have hπ := Real.pi_pos
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_besselKL_left ν
  obtain ⟨C₂, R, h₂⟩ := dlmf_10_25_3 ν hδ hδ'
  set R' := max R 0 with hR'
  have hK : IsCompact ((Icc (0 : ℝ) R') ×ℂ (Icc (-(3 * π / 2 - δ)) (3 * π / 2 - δ))) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨C₃, hC₃⟩ := hK.exists_bound_of_continuousOn (differentiable_besselKL ν).continuous.continuousOn
  set M := Real.exp (Real.exp R') with hM
  have hM0 : 0 < M := Real.exp_pos _
  have hs : 0 < √(2 / π) := Real.sqrt_pos.2 (by positivity)
  have hlow : ∀ w : ℂ, w.re ≤ R' → 1 ≤ M * ‖cexp (-cexp w)‖ := fun w hw => by
    rw [norm_exp, hM, ← Real.exp_add]
    refine Real.one_le_exp ?_
    have h1 : (cexp w).re ≤ Real.exp R' := by
      refine (re_le_norm _).trans ?_
      rw [norm_exp]; exact Real.exp_le_exp.2 hw
    rw [neg_re]; linarith
  refine ⟨C₁ * M + |C₃| * M + (|C₂| + 1) / √(2 / π), by positivity, fun w hw => ?_⟩
  set P := Real.exp ((|ν.re| + 1 / 2) * |w.re|) with hP
  have hP1 : 1 ≤ P := Real.one_le_exp (by positivity)
  set q := ‖cexp (-cexp w)‖ with hq
  have hq0 : 0 ≤ q := norm_nonneg _
  have hPq : 0 ≤ P * q := by positivity
  have t1 : 0 ≤ C₁ * M * (P * q) := by positivity
  have t2 : 0 ≤ |C₃| * M * (P * q) := by positivity
  have t3 : 0 ≤ (|C₂| + 1) / √(2 / π) * (P * q) := by positivity
  suffices h : ‖besselKL ν w‖ ≤ C₁ * M * (P * q) ∨ ‖besselKL ν w‖ ≤ |C₃| * M * (P * q) ∨
      ‖besselKL ν w‖ ≤ (|C₂| + 1) / √(2 / π) * (P * q) by
    have e : (C₁ * M + |C₃| * M + (|C₂| + 1) / √(2 / π)) * P * q = C₁ * M * (P * q) + |C₃| * M * (P * q) +
      (|C₂| + 1) / √(2 / π) * (P * q) := by ring
    rw [e]
    rcases h with h | h | h <;> linarith
  rcases le_or_gt w.re 0 with a | a
  · left
    have h := h₁ w (by linarith) a
    have e : -((|ν.re| + 1 / 2) * w.re) = (|ν.re| + 1 / 2) * |w.re| := by rw [abs_of_nonpos a]; ring
    rw [e] at h
    refine h.trans ?_
    have := hlow w (a.trans (le_max_right _ _))
    calc C₁ * P = C₁ * P * 1 := (mul_one _).symm
      _ ≤ C₁ * P * (M * q) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  · rcases le_or_gt w.re R' with b | b
    · right; left
      have h := hC₃ w (mem_reProdIm.2 ⟨⟨a.le, b⟩, abs_le.1 hw⟩)
      have h' := hlow w b
      calc _ ≤ |C₃| := h.trans (le_abs_self _)
        _ = |C₃| * 1 * 1 := by ring
        _ ≤ |C₃| * P * (M * q) := mul_le_mul (mul_le_mul_of_nonneg_left hP1 (abs_nonneg _)) h' zero_le_one
            (by positivity)
        _ = _ := by ring
    · right; right
      have h := h₂ w hw ((le_max_left _ _).trans b.le)
      have hn := norm_add_le (((√(2 / π) : ℝ) : ℂ) * cexp (w / 2) * cexp (cexp w) * besselKL ν w - 1) 1
      rw [sub_add_cancel, norm_one] at hn
      have he1 : Real.exp (-w.re) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h5 : C₂ * Real.exp (-w.re) ≤ |C₂| := by
        calc _ ≤ |C₂| * Real.exp (-w.re) := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
          _ ≤ _ := mul_le_of_le_one_right (abs_nonneg _) he1
      have h6 : √(2 / π) * ‖cexp (w / 2)‖ * ‖cexp (cexp w)‖ * ‖besselKL ν w‖ ≤ |C₂| + 1 := by
        rw [norm_mul, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hs.le] at hn
        linarith
      have h7 : 1 ≤ ‖cexp (w / 2)‖ := by
        rw [norm_exp]; refine Real.one_le_exp ?_
        rw [show w / 2 = ((1 / 2 : ℝ) : ℂ) * w by push_cast; ring, re_ofReal_mul]; linarith
      have h8 : ‖cexp (cexp w)‖ * q = 1 := by
        rw [hq, ← norm_mul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, norm_one]
      have hK0 := norm_nonneg (besselKL ν w)
      have h9 : √(2 / π) * ‖cexp (cexp w)‖ * ‖besselKL ν w‖ ≤ |C₂| + 1 := by
        refine le_trans ?_ h6
        have : 0 ≤ √(2 / π) * ‖cexp (cexp w)‖ * ‖besselKL ν w‖ := by positivity
        nlinarith
      have h10 : √(2 / π) * ‖besselKL ν w‖ ≤ (|C₂| + 1) * q := by
        calc _ = √(2 / π) * ‖cexp (cexp w)‖ * ‖besselKL ν w‖ * q := by
              linear_combination (-(√(2 / π) * ‖besselKL ν w‖)) * h8
          _ ≤ _ := mul_le_mul_of_nonneg_right h9 hq0
      have h11 : ‖besselKL ν w‖ ≤ (|C₂| + 1) / √(2 / π) * q := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hs]; linarith
      refine h11.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact le_mul_of_one_le_left hq0 hP1

/-! ### Continuation -/

/-- DLMF's region of 10.32.18 in `z` for given `ζ`: `|ph z| < π`, `|ph(z + ζ)| < ¼π`. -/
def macS (ζ : ℂ) : Set ℂ := slitPlane ∩ {z | |(z + ζ).im| < (z + ζ).re}

theorem macS_subset (ζ : ℂ) : macS ζ ⊆ slitPlane := inter_subset_left

theorem isOpen_macS (ζ : ℂ) : IsOpen (macS ζ) :=
  isOpen_slitPlane.inter (isOpen_lt (by fun_prop) (by fun_prop))

theorem isPreconnected_macS (ζ : ℂ) : IsPreconnected (macS ζ) ∧
    ∀ P : ℝ, 0 < P → |ζ.im| < P + ζ.re → (P : ℂ) ∈ macS ζ := by
  have hmem : ∀ P : ℝ, 0 < P → |ζ.im| < P + ζ.re → (P : ℂ) ∈ macS ζ := fun P hP h =>
    ⟨Complex.ofReal_mem_slitPlane.2 hP, by simpa using h⟩
  refine ⟨?_, hmem⟩
  set P : ℝ := |ζ.im| + |ζ.re| + 1 with hP
  have hP0 : 0 < P := by positivity
  have hPm := hmem P hP0 (by rw [hP]; linarith [neg_abs_le ζ.re])
  have hconv : Convex ℝ {z : ℂ | |(z + ζ).im| < (z + ζ).re} := by
    have : {z : ℂ | |(z + ζ).im| < (z + ζ).re} =
        {z : ℂ | ζ.im - ζ.re < z.re - z.im} ∩ {z : ℂ | -ζ.im - ζ.re < z.re + z.im} := by
      ext z; simp only [mem_ofPred_eq, mem_inter_iff, abs_lt, add_im, add_re]
      constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    rw [this]
    exact (convex_halfSpace_gt (f := fun z : ℂ => z.re - z.im) (reLm - imLm).isLinear _).inter
      (convex_halfSpace_gt (f := fun z : ℂ => z.re + z.im) (reLm + imLm).isLinear _)
  have hst : StarConvex ℝ (P : ℂ) (macS ζ) :=
    (starConvex_ofReal_slitPlane hP0).inter (hconv.starConvex hPm.2)
  exact (StarConvex.isPathConnected (s := macS ζ) hst hPm).isConnected.isPreconnected

theorem re_le_im_of_arg {w : ℂ} (h1 : π / 4 ≤ arg w) (h2 : arg w < π) (hw : w ≠ 0) :
    w.re ≤ w.im ∧ 0 < w.im := by
  have hπ := Real.pi_pos
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hs : 0 < Real.sin (arg w) := Real.sin_pos_of_pos_of_lt_pi (by linarith) h2
  constructor
  · rw [← norm_mul_cos_arg w, ← norm_mul_sin_arg w]
    refine mul_le_mul_of_nonneg_left ?_ hn.le
    rcases le_or_gt (arg w) (π / 2) with h | h
    · calc Real.cos (arg w) ≤ Real.cos (π / 4) :=
            Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h1
        _ = Real.sin (π / 4) := by rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
        _ ≤ _ := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h h1
    · exact (Real.cos_nonpos_of_pi_div_two_le_of_le h.le (by linarith)).trans hs.le
  · rw [← norm_mul_sin_arg w]; positivity

theorem arg_add_arg_lt {z ζ : ℂ} (hz : z ∈ slitPlane) (hζ : ζ ∈ slitPlane)
    (h : |(z + ζ).im| < (z + ζ).re) : arg z + arg ζ < 5 * π / 4 := by
  have a1 : arg z < π := lt_of_le_of_ne (arg_le_pi z) (mem_slitPlane_iff_arg.1 hz).1
  have a2 : arg ζ < π := lt_of_le_of_ne (arg_le_pi ζ) (mem_slitPlane_iff_arg.1 hζ).1
  by_cases h1 : π / 4 ≤ arg z
  · by_cases h2 : π / 4 ≤ arg ζ
    · have b1 := re_le_im_of_arg h1 a1 (slitPlane_ne_zero hz)
      have b2 := re_le_im_of_arg h2 a2 (slitPlane_ne_zero hζ)
      rw [add_im, add_re] at h
      have := (abs_lt.1 h).2
      linarith [b1.1, b2.1]
    · push Not at h2; linarith
  · push Not at h1; linarith

theorem abs_arg_add_arg_lt {z ζ : ℂ} (hz : z ∈ slitPlane) (hζ : ζ ∈ slitPlane)
    (h : |(z + ζ).im| < (z + ζ).re) : |arg z + arg ζ| < 5 * π / 4 := by
  have h1 := arg_add_arg_lt hz hζ h
  have hc : ∀ w : ℂ, w ∈ slitPlane → conj w ∈ slitPlane ∧ arg (conj w) = -arg w := fun w hw => by
    have := (mem_slitPlane_iff_arg.1 hw).1
    refine ⟨?_, by rw [arg_conj, ite_eq_right this]⟩
    rw [mem_slitPlane_iff] at hw ⊢
    simpa using hw
  obtain ⟨c1, c2⟩ := hc z hz
  obtain ⟨c3, c4⟩ := hc ζ hζ
  have h2 := arg_add_arg_lt c1 c3 (by rw [← map_add, conj_im, conj_re, abs_neg]; exact h)
  rw [c2, c4] at h2
  exact abs_lt.2 ⟨by linarith, h1⟩

/-- The integrand of 10.32.18. -/
noncomputable def macF (ν ζ z : ℂ) (t : ℝ) : ℂ :=
  cexp (-(t / 2 : ℂ) - (z ^ 2 + ζ ^ 2) / (2 * t)) * besselKL ν (log z + log ζ - Real.log t) / t

theorem macF_symm (ν ζ z : ℂ) (t : ℝ) : macF ν ζ z t = macF ν z ζ t := by
  rw [macF, macF, add_comm (z ^ 2), add_comm (log z)]

theorem exp_mul_abs_log_le {p : ℝ} (_hp : 0 ≤ p) {t : ℝ} (ht : 0 < t) :
    Real.exp (p * |Real.log t|) ≤ t ^ p + t ^ (-p) := by
  have h1 : 0 < t ^ p := Real.rpow_pos_of_pos ht _
  have h2 : 0 < t ^ (-p) := Real.rpow_pos_of_pos ht _
  rcases abs_cases (Real.log t) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · rw [mul_comm, ← Real.rpow_def_of_pos ht]; linarith
  · rw [show p * -Real.log t = Real.log t * -p by ring, ← Real.rpow_def_of_pos ht]; linarith

theorem differentiableOn_macF (ν : ℂ) {ζ : ℂ} (hζ : ζ ∈ slitPlane) :
    DifferentiableOn ℂ (fun z => ∫ t in Ioi (0 : ℝ), macF ν ζ z t) (macS ζ) := by
  have hπ := Real.pi_pos
  have hKc : Continuous (besselKL ν) := (differentiable_besselKL ν).continuous
  have hKc' : Continuous (deriv (besselKL ν)) :=
    (differentiable_besselKL ν).contDiff.continuous_deriv (n := 1) le_rfl
  have hKm := hKc.measurable
  have hKm' := hKc'.measurable
  obtain ⟨C, hC, hKb⟩ := exists_norm_besselKL_le ν (δ := π / 4) (by positivity) (by linarith)
  set p := |ν.re| + 1 / 2 with hp
  have hp0 : 0 ≤ p := by positivity
  refine differentiableOn_integral_of_holo (F := macF ν ζ)
    (F' := fun z (t : ℝ) => (cexp (-(t / 2 : ℂ) - (z ^ 2 + ζ ^ 2) / (2 * t)) * (-(2 * z / (2 * t))) *
      besselKL ν (log z + log ζ - Real.log t) + cexp (-(t / 2 : ℂ) - (z ^ 2 + ζ ^ 2) / (2 * t)) *
        (deriv (besselKL ν) (log z + log ζ - Real.log t) * (1 / z))) / t)
    (fun z _ => Measurable.aestronglyMeasurable (by unfold macF; fun_prop))
    (fun z _ => Measurable.aestronglyMeasurable (by fun_prop)) ?_
  intro z₀ hz₀
  have hsum := hz₀.2
  have hz₀0 := slitPlane_ne_zero hz₀.1
  have hsq : 0 < ((z₀ + ζ) ^ 2).re := by
    have h1 := abs_lt.1 (show |(z₀ + ζ).im| < (z₀ + ζ).re from hsum)
    rw [sq, mul_re]; nlinarith [h1.1, h1.2]
  set m := ((z₀ + ζ) ^ 2).re / 2 with hm
  have hm0 : 0 < m := by positivity
  set L := |Real.log ‖z₀‖| + 1 + |Real.log ‖ζ‖| with hL
  have hev : ∀ᶠ z in 𝓝 z₀, z ∈ macS ζ ∧ m < ((z + ζ) ^ 2).re ∧ |Real.log ‖z‖| < |Real.log ‖z₀‖| + 1 := by
    have a1 : ∀ᶠ z in 𝓝 z₀, z ∈ macS ζ := (isOpen_macS ζ).mem_nhds hz₀
    have a2 : ∀ᶠ z in 𝓝 z₀, m < ((z + ζ) ^ 2).re :=
      (by fun_prop : ContinuousAt (fun z : ℂ => ((z + ζ) ^ 2).re) z₀).eventually
        (lt_mem_nhds (half_lt_self hsq))
    have a3 : ∀ᶠ z in 𝓝 z₀, |Real.log ‖z‖| < |Real.log ‖z₀‖| + 1 := by
      have : ContinuousAt (fun z : ℂ => |Real.log ‖z‖|) z₀ :=
        ((continuous_norm.continuousAt).log (norm_ne_zero_iff.2 hz₀0)).abs
      exact this.eventually (gt_mem_nhds (lt_add_one _))
    exact a1.and (a2.and a3)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hin : ∀ z ∈ Metric.closedBall z₀ (2 * (ε / 4)), z ∈ macS ζ ∧ m < ((z + ζ) ^ 2).re ∧
      |Real.log ‖z‖| < |Real.log ‖z₀‖| + 1 := fun z hz => hball (by
    rw [Metric.mem_closedBall] at hz; linarith)
  set g : ℝ → ℝ := fun t => C * Real.exp (p * L) * (t ^ (p - 1) * Real.exp (-(t / 2) - m / (2 * t)) +
    t ^ (-p - 1) * Real.exp (-(t / 2) - m / (2 * t))) with hg
  have hgi : IntegrableOn g (Ioi 0) :=
    ((integrableOn_rpow_mul_exp_inv hm0 p).add (integrableOn_rpow_mul_exp_inv hm0 (-p))).const_mul _
  refine ⟨ε / 4, by positivity, fun z hz => (hin z (Metric.ball_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall (by linarith)) hz)).1, g, hgi, ?_, ?_⟩
  · refine Eventually.of_forall fun t z hz => ?_
    have hzs := (hin z hz).1.1
    have h1 : HasDerivAt (fun z : ℂ => -(t / 2 : ℂ) - (z ^ 2 + ζ ^ 2) / (2 * t)) (-(2 * z / (2 * t))) z := by
      have : HasDerivAt (fun z : ℂ => z ^ 2 + ζ ^ 2) (2 * z) z := by
        simpa using (hasDerivAt_pow 2 z).add_const (ζ ^ 2)
      simpa using (this.div_const (2 * (t : ℂ))).const_sub (-(t / 2 : ℂ))
    have h2 : HasDerivAt (fun z : ℂ => log z + log ζ - Real.log t) (1 / z) z := by
      have := ((hasDerivAt_log hzs).add_const (log ζ)).sub_const ((Real.log t : ℝ) : ℂ)
      rwa [← one_div] at this
    have h3 := ((differentiable_besselKL ν) (log z + log ζ - Real.log t)).hasDerivAt.comp z h2
    exact (h1.cexp.mul h3).div_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have ht' : (0 : ℝ) < t := ht
    have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht'.ne'
    obtain ⟨hzS, hzm, hzl⟩ := hin z hz
    have hz0 := slitPlane_ne_zero hzS.1
    have hζ0 := slitPlane_ne_zero hζ
    set w := log z + log ζ - Real.log t with hw
    have him : w.im = arg z + arg ζ := by rw [hw]; simp [log_im]
    have hre : w.re = Real.log ‖z‖ + Real.log ‖ζ‖ - Real.log t := by rw [hw]; simp [log_re]
    have hexp : cexp w = z * ζ / t := by
      rw [hw, Complex.exp_sub, Complex.exp_add, Complex.exp_log hz0, Complex.exp_log hζ0, ← ofReal_exp,
        Real.exp_log ht']
    have hK := hKb w (by rw [him]; have := abs_arg_add_arg_lt hzS.1 hζ hzS.2; linarith)
    have habs : |w.re| ≤ L + |Real.log t| := by
      rw [hre, hL]
      refine (abs_sub _ _).trans ?_
      linarith [abs_add_le (Real.log ‖z‖) (Real.log ‖ζ‖)]
    have hPle : Real.exp (p * |w.re|) ≤ Real.exp (p * L) * (t ^ p + t ^ (-p)) := by
      calc _ ≤ Real.exp (p * L + p * |Real.log t|) :=
            Real.exp_le_exp.2 (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left habs hp0)
        _ = Real.exp (p * L) * Real.exp (p * |Real.log t|) := Real.exp_add _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (exp_mul_abs_log_le hp0 ht') (Real.exp_pos _).le
    have hQ : ‖cexp (-(t / 2 : ℂ) - (z ^ 2 + ζ ^ 2) / (2 * t))‖ * ‖cexp (-cexp w)‖ ≤
        Real.exp (-(t / 2) - m / (2 * t)) := by
      rw [← norm_mul, ← Complex.exp_add, hexp, norm_exp]
      refine Real.exp_le_exp.2 ?_
      have e : -(t / 2 : ℂ) - (z ^ 2 + ζ ^ 2) / (2 * t) + -(z * ζ / t) =
          ((-(t / 2) : ℝ) : ℂ) - (z + ζ) ^ 2 / ((2 * t : ℝ) : ℂ) := by
        push_cast; field_simp; ring
      rw [e, sub_re, ofReal_re, div_ofReal_re]
      have := div_le_div_of_nonneg_right hzm.le (by positivity : 0 ≤ 2 * t)
      linarith
    rw [macF, norm_div, norm_mul, norm_real, Real.norm_of_nonneg ht'.le, div_le_iff₀ ht']
    have hgt : g t * t = C * (Real.exp (p * L) * (t ^ p + t ^ (-p))) * Real.exp (-(t / 2) - m / (2 * t)) := by
      simp only [hg]
      rw [Real.rpow_sub_one ht'.ne', Real.rpow_sub_one ht'.ne']; field_simp
    rw [hgt]
    calc _ ≤ ‖cexp (-(t / 2 : ℂ) - (z ^ 2 + ζ ^ 2) / (2 * t))‖ *
          (C * Real.exp (p * |w.re|) * ‖cexp (-cexp w)‖) := mul_le_mul_of_nonneg_left hK (norm_nonneg _)
      _ = C * Real.exp (p * |w.re|) *
          (‖cexp (-(t / 2 : ℂ) - (z ^ 2 + ζ ^ 2) / (2 * t))‖ * ‖cexp (-cexp w)‖) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hPle hC) hQ (by positivity) (by positivity)

theorem frequently_real_near {P : ℂ → Prop} (p : ℝ) (h : ∀ x : ℝ, p < x → P x) :
    ∃ᶠ z in 𝓝[≠] (p : ℂ), P z := by
  have hseq : Tendsto (fun n : ℕ => ((p + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (p : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add p
      rw [add_zero] at h1
      exact (continuous_ofReal.tendsto p).comp h1
    · have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      change ((p + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) ≠ p
      rw [Ne, ofReal_inj]; linarith
  exact hseq.frequently (Eventually.frequently (Eventually.of_forall fun n =>
    h _ (by have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            linarith)))

theorem macF_real {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) (ν : ℂ) : macF ν y x t =
    cexp (-(t / 2 : ℂ) - ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) / (2 * t)) * besselK ν ((x * y / t : ℝ) : ℂ) / t := by
  have hp : 0 < x * y / t := by positivity
  rw [macF, ← besselKL_log ν (ofReal_ne_zero.2 hp.ne'), ← ofReal_log hx.le, ← ofReal_log hy.le,
    ← ofReal_log hp.le, Real.log_div (by positivity) ht.ne', Real.log_mul hx.ne' hy.ne']
  push_cast; rfl

/-- **DLMF 10.32.18**: for `|ph z| < π`, `|ph ζ| < π`, `|ph(z + ζ)| < ¼π`,
`K_ν(z)K_ν(ζ) = ½∫₀^∞ exp(−½t − (z²+ζ²)/(2t)) K_ν(zζ/t) dt/t`, where `ph(zζ/t) = ph z + ph ζ` (between `−5π/4`
and `5π/4`, not necessarily principal). -/
theorem dlmf_10_32_18 (ν : ℂ) {z ζ : ℂ} (hz : z ∈ slitPlane) (hζ : ζ ∈ slitPlane) (hzζ : z + ζ ≠ 0)
    (h : |arg (z + ζ)| < π / 4) :
    besselK ν z * besselK ν ζ = 1 / 2 * ∫ t in Ioi (0 : ℝ),
      cexp (-(t / 2 : ℂ) - (z ^ 2 + ζ ^ 2) / (2 * t)) * besselKL ν (log z + log ζ - Real.log t) / t := by
  have hQ := abs_im_lt_re_of_arg hzζ h
  -- `ζ = y > 0`
  have step1 : ∀ y : ℝ, 0 < y → ∀ z ∈ macS y,
      besselK ν z * besselK ν y = 1 / 2 * ∫ t in Ioi (0 : ℝ), macF ν y z t := fun y hy z hz => by
    have hys : (y : ℂ) ∈ slitPlane := Complex.ofReal_mem_slitPlane.2 hy
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      ((((besselK_analytic ν).differentiableOn.mono (macS_subset _)).mul_const _).analyticOnNhd
        (isOpen_macS _)) (((differentiableOn_macF ν hys).const_mul _).analyticOnNhd (isOpen_macS _))
      (isPreconnected_macS _).1 ((isPreconnected_macS (y : ℂ)).2 1 one_pos (by simp; linarith)) ?_ hz
    rw [ofReal_one]
    refine frequently_real_near_one fun x hx => ?_
    rw [besselK_mul_real hx hy ν]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => (macF_real hx hy ht ν).symm
  -- general `ζ`
  set P : ℝ := |z.im| + |z.re| + 1 with hP
  have hP0 : 0 < P := by positivity
  have hPz : ∀ y : ℝ, P < y → |z.im| < y + z.re := fun y hy => by
    rw [hP] at hy; linarith [neg_abs_le z.re]
  have hζS : ζ ∈ macS z := ⟨hζ, by rw [mem_ofPred_eq, add_comm]; exact hQ⟩
  have key : besselK ν ζ * besselK ν z = 1 / 2 * ∫ t in Ioi (0 : ℝ), macF ν z ζ t := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      ((((besselK_analytic ν).differentiableOn.mono (macS_subset _)).mul_const _).analyticOnNhd
        (isOpen_macS _)) (((differentiableOn_macF ν hz).const_mul _).analyticOnNhd (isOpen_macS _))
      (isPreconnected_macS _).1 ((isPreconnected_macS z).2 (P + 1) (by linarith) (hPz _ (by linarith)))
      (frequently_real_near _ fun y hy => ?_) hζS
    have hy0 : 0 < y := by linarith
    have hzy : z ∈ macS y := ⟨hz, by
      rw [mem_ofPred_eq, add_im, add_re, ofReal_im, ofReal_re, add_zero, add_comm z.re]
      exact hPz y (by linarith)⟩
    rw [mul_comm, step1 y hy0 z hzy]
    simp only [macF_symm ν (y : ℂ) z]
  rw [mul_comm, key]
  simp only [macF_symm ν z ζ]
  rfl

/-- 10.32.18 with the principal value of `K_ν(zζ/t)`, for `−π < ph z + ph ζ ≤ π`. -/
theorem dlmf_10_32_18_principal (ν : ℂ) {z ζ : ℂ} (hz : z ∈ slitPlane) (hζ : ζ ∈ slitPlane)
    (hzζ : z + ζ ≠ 0) (h : |arg (z + ζ)| < π / 4) (h1 : -π < arg z + arg ζ) (h2 : arg z + arg ζ ≤ π) :
    besselK ν z * besselK ν ζ = 1 / 2 * ∫ t in Ioi (0 : ℝ),
      cexp (-(t / 2 : ℂ) - (z ^ 2 + ζ ^ 2) / (2 * t)) * besselK ν (z * ζ / t) / t := by
  rw [dlmf_10_32_18 ν hz hζ hzζ h]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht' : (0 : ℝ) < t := ht
  have hz0 := slitPlane_ne_zero hz
  have hζ0 := slitPlane_ne_zero hζ
  have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht'.ne'
  have hexp : cexp (log z + log ζ - Real.log t) = z * ζ / t := by
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_log hz0, Complex.exp_log hζ0, ← ofReal_exp,
      Real.exp_log ht']
  have hl : log (z * ζ / t) = log z + log ζ - Real.log t := by
    rw [← hexp]
    exact log_exp (by simpa [log_im] using h1) (by simpa [log_im] using h2)
  rw [← hl, besselKL_log ν (div_ne_zero (mul_ne_zero hz0 hζ0) htc)]

end Azurite.DLMF
