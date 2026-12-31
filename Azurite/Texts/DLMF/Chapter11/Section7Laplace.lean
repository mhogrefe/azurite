/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter1.Section14LaplaceInversion
public import Azurite.Texts.DLMF.Chapter4.Section24
public import Azurite.Texts.DLMF.Chapter6.Section12Sine
public import Azurite.Texts.DLMF.Chapter11.Section4Series
public import Azurite.Texts.DLMF.Chapter11.Section5Real

@[expose] public section

/-!
# DLMF §11.7(iii) Laplace Transforms (of the Struve functions)

11.7.13–11.7.14 for `ℜa > 0`, 11.7.15–11.7.16 for `ℜa > 1`, complex `a`, principal values. For real `a`: integrate
`𝐇₀(t) = (2/π)∫₀^{π/2} sin(t cos θ)dθ`, `𝐋₀(t) = (2/π)∫₀^{π/2} sinh(t cos θ)dθ` first over `t`, which leaves `∫₀^{π/2} cos θ/(a² ± cos²θ)dθ`. Both sides are
holomorphic in `a` (`eq_of_eq_real`). The transforms of `𝐇₁`, `𝐋₁` follow from 11.4.32, 11.4.33 and 1.14.27.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat Interval

namespace Azurite.DLMF

/-- Functions holomorphic in `ℜa > c` that agree for real `a` agree. -/
theorem eq_of_eq_real {f g : ℂ → ℂ} {c : ℝ} (hf : DifferentiableOn ℂ f {a | c < a.re}) (hg : DifferentiableOn ℂ g {a | c < a.re})
    (h : ∀ x : ℝ, c < x → f x = g x) {a : ℂ} (ha : c < a.re) : f a = g a := by
  have ho : IsOpen {a : ℂ | c < a.re} := isOpen_lt continuous_const continuous_re
  have hp : IsPreconnected {a : ℂ | c < a.re} := (convex_halfSpace_re_gt c).isPreconnected
  have hx : ((c + 1 : ℝ) : ℂ) ∈ {a : ℂ | c < a.re} := by simp
  refine (hf.analyticOnNhd ho).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd ho) hp hx ?_ ha
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (c + 1)) (𝓝[≠] ((c + 1 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx'
    exact fun h => (ne_of_gt hx') (ofReal_injective h)
  refine ht.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx'
  exact h x (by have : c + 1 < x := hx'; linarith)

/-! ### The double integral -/

theorem integral_cexp_neg_mul_Ioi {p : ℂ} (hp : 0 < p.re) : IntegrableOn (fun t : ℝ => cexp (-(p * t))) (Ioi 0) ∧ ∫ t in Ioi (0 : ℝ), cexp (-(p * t)) = 1 / p := by
  constructor
  · simpa only [neg_mul] using integrableOn_exp_mul_complex_Ioi (a := -p) (by simpa using hp) 0
  · have h := integral_cexp_mul_pow hp 0
    simpa using h

/-- `∫₀^∞ e^{−at}∑_σ …`: for a kernel `k(t, θ)` with `|k| ≤ e^{αt}`, `α < ℜa`, the integrals over `t` and `θ` may be exchanged. -/
theorem laplace_theta_swap {α : ℝ} {a : ℂ} (ha : α < a.re) {k : ℝ → ℝ → ℂ} (hk : Continuous (Function.uncurry k))
    (hb : ∀ t θ, 0 ≤ t → 0 ≤ θ → θ ≤ π / 2 → ‖k t θ‖ ≤ Real.exp (α * t)) :
    laplace (fun t => ∫ θ in (0 : ℝ)..(π / 2), k t θ) a = ∫ θ in (0 : ℝ)..(π / 2), laplace (fun t => k t θ) a := by
  have hπ := Real.pi_pos
  simp only [laplace, intervalIntegral.integral_of_le (show (0 : ℝ) ≤ π / 2 by positivity)]
  simp_rw [← integral_const_mul]
  refine integral_integral_swap (f := fun t θ : ℝ => cexp (-(a * t)) * k t θ) ?_
  have hc : Continuous (Function.uncurry fun t θ : ℝ => cexp (-(a * t)) * k t θ) := (by fun_prop : Continuous fun p : ℝ × ℝ => cexp (-(a * p.1))).mul hk
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-((a.re - α) * t))) (Ioi 0) := by
    simpa only [neg_mul] using integrableOn_exp_mul_Ioi (a := -(a.re - α)) (by linarith) 0
  have h2 : Integrable (fun p : ℝ × ℝ => Real.exp (-((a.re - α) * p.1)) * 1) ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc 0 (π / 2)))) :=
    Integrable.mul_prod h1 (integrableOn_const (by simp))
  refine h2.mono' hc.aestronglyMeasurable ?_
  rw [Measure.prod_restrict]
  refine (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioc)).2 (Eventually.of_forall fun p hp => ?_)
  have h3 := hb p.1 p.2 (le_of_lt hp.1) hp.2.1.le hp.2.2
  simp only [Function.uncurry]
  rw [norm_mul, Complex.norm_exp, show (-(a * (p.1 : ℂ))).re = -(a.re * p.1) by simp, mul_one]
  calc _ ≤ Real.exp (-(a.re * p.1)) * Real.exp (α * p.1) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem struveL_zero_eq_integral (z : ℂ) : struveL 0 z = 2 / π * ∫ θ in (0 : ℝ)..(π / 2), sinh (z * Real.cos θ) := by
  rcases eq_or_ne z 0 with rfl | hz
  · have h : struveL 0 0 = 0 := by simp [struveL]
    rw [h]; simp
  · rw [dlmf_11_5_6 (by norm_num) hz, struve_factor_zero]
    simp only [mul_zero, cpow_zero, mul_one]

theorem norm_sin_ofReal_mul_cos_le (t θ : ℝ) : ‖sin ((t : ℂ) * Real.cos θ)‖ ≤ 1 := by
  rw [← ofReal_mul, ← ofReal_sin, norm_real]; exact Real.abs_sin_le_one _

theorem norm_sinh_ofReal_mul_le {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) : ‖sinh ((t : ℂ) * Real.cos θ)‖ ≤ Real.exp t := by
  rw [← ofReal_mul, ← ofReal_sinh, norm_real, Real.norm_eq_abs, Real.sinh_eq]
  have h1 : t * Real.cos θ ≤ t := mul_le_of_le_one_right ht (Real.cos_le_one θ)
  have h2 : -(t * Real.cos θ) ≤ t := by nlinarith [Real.neg_one_le_cos θ]
  have h3 := Real.exp_le_exp.2 h1
  have h4 := Real.exp_le_exp.2 h2
  rw [abs_le]
  constructor <;> linarith [Real.exp_pos (t * Real.cos θ), Real.exp_pos (-(t * Real.cos θ)), Real.exp_pos t]

theorem norm_two_div_pi_mul_integral_le {f : ℝ → ℂ} {M : ℝ} (hf : ∀ θ, 0 ≤ θ → θ ≤ π / 2 → ‖f θ‖ ≤ M) :
    ‖(2 / π : ℂ) * ∫ θ in (0 : ℝ)..(π / 2), f θ‖ ≤ M := by
  have hπ := Real.pi_pos
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π / 2) (f := f) (C := M) fun θ hθ => by
    rw [uIoc_of_le (by positivity)] at hθ; exact hf θ hθ.1.le hθ.2
  rw [sub_zero, abs_of_pos (by positivity)] at h
  rw [norm_mul, norm_div, Complex.norm_ofNat, norm_real, Real.norm_of_nonneg hπ.le]
  calc _ ≤ 2 / π * (M * (π / 2)) := by gcongr
    _ = M := by field_simp

theorem expGrowth_struve : ExpGrowth 1 0 (fun t : ℝ => struveH 0 t) ∧ ExpGrowth 1 1 (fun t : ℝ => struveL 0 t) ∧
    ExpGrowth 2 0 (fun t : ℝ => struveH 1 t) := by
  refine ⟨fun t _ => ?_, fun t ht => ?_, fun t _ => ?_⟩
  · change ‖struveH 0 t‖ ≤ _
    rw [struveH_zero_eq_integral, zero_mul, Real.exp_zero, mul_one]
    exact norm_two_div_pi_mul_integral_le fun θ _ _ => norm_sin_ofReal_mul_cos_le t θ
  · change ‖struveL 0 t‖ ≤ _
    rw [struveL_zero_eq_integral, one_mul, one_mul]
    exact norm_two_div_pi_mul_integral_le fun θ _ _ => norm_sinh_ofReal_mul_le ht θ
  · change ‖struveH 1 t‖ ≤ _
    rw [struveH_one_eq_integral, zero_mul, Real.exp_zero, mul_one]
    refine norm_two_div_pi_mul_integral_le fun θ _ _ => ?_
    have h1 : ‖cos ((t : ℂ) * Real.cos θ)‖ ≤ 1 := by rw [← ofReal_mul, ← ofReal_cos, norm_real]; exact Real.abs_cos_le_one _
    have h2 : ‖(Real.cos θ : ℂ)‖ ≤ 1 := by rw [norm_real]; exact Real.abs_cos_le_one _
    calc _ ≤ (‖(1 : ℂ)‖ + ‖cos ((t : ℂ) * Real.cos θ)‖) * ‖(Real.cos θ : ℂ)‖ := by rw [norm_mul]; gcongr; exact norm_sub_le _ _
      _ ≤ (1 + 1) * 1 := by rw [norm_one]; gcongr
      _ = 2 := by norm_num

theorem meas_struve (n : ℕ) : AEStronglyMeasurable (fun t : ℝ => struveH n t) (volume.restrict (Ioi 0)) ∧
    AEStronglyMeasurable (fun t : ℝ => struveL n t) (volume.restrict (Ioi 0)) :=
  ⟨((continuous_struveH_nat n).1.comp continuous_ofReal).aestronglyMeasurable, ((continuous_struveH_nat n).2.comp continuous_ofReal).aestronglyMeasurable⟩

/-- `∫₀^∞ e^{−at}sin(bt)dt = b/(a² + b²)`, `∫₀^∞ e^{−at}sinh(bt)dt = b/(a² − b²)`. -/
theorem laplace_sin_sinh {a b : ℝ} : (0 < a → laplace (fun t => sin ((t : ℂ) * b)) a = b / (a ^ 2 + b ^ 2)) ∧
    (|b| < a → laplace (fun t => sinh ((t : ℂ) * b)) a = b / (a ^ 2 - b ^ 2)) := by
  have key : ∀ (p q c d : ℂ), 0 < p.re → 0 < q.re → ∫ t in Ioi (0 : ℝ), (c * cexp (-(p * t)) + d * cexp (-(q * t))) = c * (1 / p) + d * (1 / q) :=
    fun p q c d hp hq => by
      obtain ⟨i1, e1⟩ := integral_cexp_neg_mul_Ioi hp
      obtain ⟨i2, e2⟩ := integral_cexp_neg_mul_Ioi hq
      rw [integral_add (i1.const_mul c) (i2.const_mul d), integral_const_mul, integral_const_mul, e1, e2]
  constructor
  · intro ha
    have hp : 0 < ((a : ℂ) + b * I).re := by simpa using ha
    have hq : 0 < ((a : ℂ) - b * I).re := by simpa using ha
    have n1 : (a : ℂ) + b * I ≠ 0 := fun h => by rw [h, zero_re] at hp; exact lt_irrefl _ hp
    have n2 : (a : ℂ) - b * I ≠ 0 := fun h => by rw [h, zero_re] at hq; exact lt_irrefl _ hq
    rw [laplace, show (fun t : ℝ => cexp (-((a : ℂ) * t)) * sin ((t : ℂ) * b)) =
      fun t : ℝ => I / 2 * cexp (-(((a : ℂ) + b * I) * t)) + -(I / 2) * cexp (-(((a : ℂ) - b * I) * t)) from funext fun t => by
        rw [Complex.sin, show -(((a : ℂ) + b * I) * t) = -((a : ℂ) * t) + -((t : ℂ) * b) * I by ring,
          show -(((a : ℂ) - b * I) * t) = -((a : ℂ) * t) + ((t : ℂ) * b) * I by ring, Complex.exp_add, Complex.exp_add]; ring, key _ _ _ _ hp hq]
    have e : (a : ℂ) ^ 2 + b ^ 2 = (a + b * I) * (a - b * I) := by linear_combination (b : ℂ) ^ 2 * I_sq
    rw [e, eq_div_iff (mul_ne_zero n1 n2)]
    have m1 : 1 / ((a : ℂ) + b * I) * (a + b * I) = 1 := one_div_mul_cancel n1
    have m2 : 1 / ((a : ℂ) - b * I) * (a - b * I) = 1 := one_div_mul_cancel n2
    linear_combination I / 2 * (a - b * I) * m1 - I / 2 * (a + b * I) * m2 - (b : ℂ) * I_sq
  · intro ha
    obtain ⟨h1, h2⟩ := abs_lt.1 ha
    have hp : 0 < ((a : ℂ) - b).re := by simp; linarith
    have hq : 0 < ((a : ℂ) + b).re := by simp; linarith
    have n1 : (a : ℂ) - b ≠ 0 := fun h => by rw [h, zero_re] at hp; exact lt_irrefl _ hp
    have n2 : (a : ℂ) + b ≠ 0 := fun h => by rw [h, zero_re] at hq; exact lt_irrefl _ hq
    rw [laplace, show (fun t : ℝ => cexp (-((a : ℂ) * t)) * sinh ((t : ℂ) * b)) =
      fun t : ℝ => 1 / 2 * cexp (-(((a : ℂ) - b) * t)) + -(1 / 2) * cexp (-(((a : ℂ) + b) * t)) from funext fun t => by
        rw [Complex.sinh, show -(((a : ℂ) - b) * t) = -((a : ℂ) * t) + (t : ℂ) * b by ring,
          show -(((a : ℂ) + b) * t) = -((a : ℂ) * t) + -((t : ℂ) * b) by ring, Complex.exp_add, Complex.exp_add]; ring, key _ _ _ _ hp hq]
    have e : (a : ℂ) ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
    rw [e]; field_simp; ring

/-! ### Real `a` -/

theorem laplace_struveH_zero_real {a : ℝ} (ha : 0 < a) :
    laplace (fun t => struveH 0 t) a = ((2 / (π * √(1 + a ^ 2)) * Real.log ((1 + √(1 + a ^ 2)) / a) : ℝ) : ℂ) := by
  have hπ := Real.pi_pos
  set c := √(1 + a ^ 2)
  have hc2 : c ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hc0 : 0 < c := by positivity
  have hc1 : 1 < c := by nlinarith
  have hs := laplace_theta_swap (α := 0) (a := (a : ℂ)) (by simpa using ha) (k := fun t θ => sin ((t : ℂ) * Real.cos θ))
    (by simp only [Function.uncurry_def]; fun_prop) (fun t θ _ _ _ => by rw [zero_mul, Real.exp_zero]; exact norm_sin_ofReal_mul_cos_le t θ)
  have e1 : laplace (fun t => struveH 0 t) a = 2 / π * laplace (fun t => ∫ θ in (0 : ℝ)..(π / 2), sin ((t : ℂ) * Real.cos θ)) a := by
    simp only [laplace]; rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    beta_reduce
    rw [struveH_zero_eq_integral]; ring
  have hpos : ∀ θ : ℝ, 0 < c + Real.sin θ ∧ 0 < c - Real.sin θ := fun θ => ⟨by linarith [Real.neg_one_le_sin θ], by linarith [Real.sin_le_one θ]⟩
  have hd : ∀ θ ∈ uIcc 0 (π / 2), HasDerivAt (fun θ => 1 / (2 * c) * (Real.log (c + Real.sin θ) - Real.log (c - Real.sin θ)))
      (Real.cos θ / (a ^ 2 + Real.cos θ ^ 2)) θ := fun θ _ => by
    obtain ⟨p1, p2⟩ := hpos θ
    have h1 := ((((Real.hasDerivAt_sin θ).const_add c).log p1.ne').sub (((Real.hasDerivAt_sin θ).const_sub c).log p2.ne')).const_mul (1 / (2 * c))
    refine h1.congr_deriv ?_
    have e : a ^ 2 + Real.cos θ ^ 2 = (c + Real.sin θ) * (c - Real.sin θ) := by nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [e]; have := p1.ne'; have := p2.ne'; field_simp; ring
  have hint : IntervalIntegrable (fun θ => Real.cos θ / (a ^ 2 + Real.cos θ ^ 2)) volume 0 (π / 2) :=
    (Real.continuous_cos.div (by fun_prop) fun θ => by positivity).intervalIntegrable _ _
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  have e2 : ∫ θ in (0 : ℝ)..(π / 2), laplace (fun t => sin ((t : ℂ) * Real.cos θ)) a = ((∫ θ in (0 : ℝ)..(π / 2), Real.cos θ / (a ^ 2 + Real.cos θ ^ 2) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [laplace_sin_sinh.1 ha]; push_cast; rfl
  rw [e1, hs, e2, hI, Real.sin_pi_div_two, Real.sin_zero, add_zero, sub_zero, sub_self, mul_zero, sub_zero]
  have hl : Real.log (c + 1) - Real.log (c - 1) = 2 * Real.log ((1 + c) / a) := by
    rw [← Real.log_div (by linarith) (by linarith), ← Real.log_rpow (by positivity)]
    congr 1
    rw [Real.rpow_two, div_pow, div_eq_div_iff (by linarith) (by positivity)]
    linear_combination (-(c + 1)) * hc2
  rw [hl]; push_cast; field_simp

theorem laplace_struveL_zero_real {a : ℝ} (ha : 1 < a) : laplace (fun t => struveL 0 t) a = ((2 / (π * √(a ^ 2 - 1)) * Real.arctan (1 / √(a ^ 2 - 1)) : ℝ) : ℂ) ∧
    Real.arcsin (1 / a) = Real.arctan (1 / √(a ^ 2 - 1)) := by
  have hπ := Real.pi_pos
  have ha0 : 0 < a := by linarith
  have hp : 0 < a ^ 2 - 1 := by nlinarith
  set d := √(a ^ 2 - 1)
  have hd2 : d ^ 2 = a ^ 2 - 1 := Real.sq_sqrt hp.le
  have hd0 : 0 < d := Real.sqrt_pos.2 hp
  constructor
  · have hs := laplace_theta_swap (α := 1) (a := (a : ℂ)) (by simpa using ha) (k := fun t θ => sinh ((t : ℂ) * Real.cos θ))
      (by simp only [Function.uncurry_def]; fun_prop) (fun t θ ht _ _ => by rw [one_mul]; exact norm_sinh_ofReal_mul_le ht θ)
    have e1 : laplace (fun t => struveL 0 t) a = 2 / π * laplace (fun t => ∫ θ in (0 : ℝ)..(π / 2), sinh ((t : ℂ) * Real.cos θ)) a := by
      simp only [laplace]; rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      beta_reduce
      rw [struveL_zero_eq_integral]; ring
    have hq : ∀ θ : ℝ, a ^ 2 - Real.cos θ ^ 2 = d ^ 2 + Real.sin θ ^ 2 := fun θ => by nlinarith [Real.sin_sq_add_cos_sq θ]
    have hd : ∀ θ ∈ uIcc 0 (π / 2), HasDerivAt (fun θ => 1 / d * Real.arctan (Real.sin θ / d)) (Real.cos θ / (a ^ 2 - Real.cos θ ^ 2)) θ := fun θ _ => by
      refine ((((Real.hasDerivAt_sin θ).div_const d).arctan).const_mul (1 / d)).congr_deriv ?_
      rw [hq]
      have : 0 < d ^ 2 + Real.sin θ ^ 2 := by positivity
      field_simp
    have hint : IntervalIntegrable (fun θ => Real.cos θ / (a ^ 2 - Real.cos θ ^ 2)) volume 0 (π / 2) :=
      (Real.continuous_cos.div (by fun_prop) fun θ => by rw [hq]; positivity).intervalIntegrable _ _
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    have e2 : ∫ θ in (0 : ℝ)..(π / 2), laplace (fun t => sinh ((t : ℂ) * Real.cos θ)) a = ((∫ θ in (0 : ℝ)..(π / 2), Real.cos θ / (a ^ 2 - Real.cos θ ^ 2) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [laplace_sin_sinh.2 (lt_of_le_of_lt (Real.abs_cos_le_one θ) ha)]; push_cast; rfl
    rw [e1, hs, e2, hI, Real.sin_pi_div_two, Real.sin_zero, zero_div, Real.arctan_zero, mul_zero, sub_zero]
    push_cast; field_simp
  · rw [Real.arcsin_eq_arctan ⟨by have : 0 < 1 / a := by positivity
                                  linarith, by rw [div_lt_one ha0]; exact ha⟩]
    congr 1
    have h1 : 1 - (1 / a) ^ 2 = (d / a) ^ 2 := by rw [div_pow d, hd2]; field_simp
    rw [h1, Real.sqrt_sq (by positivity)]; field_simp

/-! ### Complex `a` -/

theorem one_add_sq_slit {a : ℂ} (ha : 0 < a.re) : 1 + a ^ 2 ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  simp only [add_re, one_re, add_im, one_im, sq, mul_re, mul_im] at h1 h2
  have h3 : a.im = 0 := by
    have : a.re * a.im = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left ha.ne'
  rw [h3] at h1; nlinarith

theorem sq_sub_one_slit {a : ℂ} (ha : 1 < a.re) : a ^ 2 - 1 ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  simp only [sub_re, one_re, sub_im, one_im, sq, mul_re, mul_im] at h1 h2
  have h3 : a.im = 0 := by
    have : a.re * a.im = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  rw [h3] at h1; nlinarith

theorem cpow_half_facts {w : ℂ} (hw : w ∈ slitPlane) : 0 < (w ^ (1 / 2 : ℂ)).re ∧ (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  have hw0 := slitPlane_ne_zero hw
  constructor
  · obtain ⟨h1, -⟩ := mem_slitPlane_iff_arg.1 hw
    have h2 := neg_pi_lt_arg w
    have h3 := lt_of_le_of_ne (arg_le_pi w) h1
    rw [cpow_def_of_ne_zero hw0, Complex.exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
    have e : (log w * (1 / 2)).im = arg w / 2 := by
      rw [show log w * (1 / 2) = ((1 / 2 : ℝ) : ℂ) * log w by push_cast; ring, im_ofReal_mul, log_im]; ring
    rw [e]; constructor <;> linarith
  · have h := Complex.cpow_nat_inv_pow w two_ne_zero
    rw [one_div]; exact_mod_cast h

theorem ofReal_cpow_sqrt {x : ℝ} (hx : 0 ≤ x) : ((x : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((√x : ℝ) : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow hx, Real.sqrt_eq_rpow]

/-- **DLMF 11.7.13**: `∫₀^∞ e^{−at}𝐇₀(t)dt = 2/(π√(1+a²)) ln((1 + √(1+a²))/a)`, `ℜa > 0`. -/
theorem dlmf_11_7_13 {a : ℂ} (ha : 0 < a.re) : ∫ t in Ioi (0 : ℝ), cexp (-(a * t)) * struveH 0 t =
    2 / (π * (1 + a ^ 2) ^ (1 / 2 : ℂ)) * log ((1 + (1 + a ^ 2) ^ (1 / 2 : ℂ)) / a) := by
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hm := (meas_struve 0).1
  rw [Nat.cast_zero] at hm
  refine eq_of_eq_real (f := laplace fun t => struveH 0 t) (g := fun a => 2 / (π * (1 + a ^ 2) ^ (1 / 2 : ℂ)) * log ((1 + (1 + a ^ 2) ^ (1 / 2 : ℂ)) / a)) (c := 0)
    (fun b hb => (hasDerivAt_laplace hm expGrowth_struve.1 hb).differentiableAt.differentiableWithinAt) (fun b hb => ?_) (fun x hx => ?_) ha
  · have hb' : 0 < b.re := hb
    have hb0 : b ≠ 0 := fun h => by rw [h, zero_re] at hb'; exact lt_irrefl _ hb'
    have hs := one_add_sq_slit hb'
    obtain ⟨h1, h2⟩ := cpow_half_facts hs
    have d1 : DifferentiableAt ℂ (fun a : ℂ => (1 + a ^ 2) ^ (1 / 2 : ℂ)) b := (by fun_prop : DifferentiableAt ℂ (fun a : ℂ => 1 + a ^ 2) b).cpow_const hs
    have hc0 : (1 + b ^ 2) ^ (1 / 2 : ℂ) ≠ 0 := fun h => by rw [h, zero_re] at h1; exact lt_irrefl _ h1
    have hsl : (1 + (1 + b ^ 2) ^ (1 / 2 : ℂ)) / b ∈ slitPlane := by
      rw [mem_slitPlane_iff]
      by_contra hc
      push Not at hc
      set q := (1 + (1 + b ^ 2) ^ (1 / 2 : ℂ)) / b with hq
      have e1 : 1 + (1 + b ^ 2) ^ (1 / 2 : ℂ) = (q.re : ℂ) * b := by
        rw [show ((q.re : ℝ) : ℂ) = q from Complex.ext (by simp) (by simp [hc.2]), hq, div_mul_cancel₀ _ hb0]
      have e2 := congrArg re e1
      rw [add_re, one_re, re_ofReal_mul] at e2
      nlinarith [hc.1]
    exact (((differentiableAt_const _).div ((differentiableAt_const _).mul d1) (mul_ne_zero hπ0 hc0)).mul
      (((differentiableAt_const _).add d1).div differentiableAt_id hb0 |>.clog hsl)).differentiableWithinAt
  · rw [laplace_struveH_zero_real hx, show 1 + (x : ℂ) ^ 2 = ((1 + x ^ 2 : ℝ) : ℂ) by push_cast; rfl, ofReal_cpow_sqrt (by positivity), ofReal_mul,
      ofReal_log (by positivity)]
    push_cast; rfl

/-- **DLMF 11.7.14**: `∫₀^∞ e^{−at}𝐇₁(t)dt = 2/(πa) − 2a/(π√(1+a²)) ln((1 + √(1+a²))/a)`, `ℜa > 0`. -/
theorem dlmf_11_7_14 {a : ℂ} (ha : 0 < a.re) : ∫ t in Ioi (0 : ℝ), cexp (-(a * t)) * struveH 1 t =
    2 / (π * a) - 2 * a / (π * (1 + a ^ 2) ^ (1 / 2 : ℂ)) * log ((1 + (1 + a ^ 2) ^ (1 / 2 : ℂ)) / a) := by
  have ha0 : a ≠ 0 := fun h => by rw [h, zero_re] at ha; exact lt_irrefl _ ha
  have hm := (meas_struve 0).1
  have hm1 := (meas_struve 1).1
  rw [Nat.cast_zero] at hm
  rw [Nat.cast_one] at hm1
  have hc0 := (continuous_struveH_nat 0).1
  rw [Nat.cast_zero] at hc0
  have hg' : ExpGrowth 3 0 (fun t : ℝ => 2 / π - struveH 1 t) := fun t ht => by
    have h1 := expGrowth_struve.2.2 t ht
    rw [zero_mul, Real.exp_zero, mul_one] at h1 ⊢
    have h2 : ‖(2 / π : ℂ)‖ ≤ 1 := by
      rw [norm_div, Complex.norm_ofNat, norm_real, Real.norm_of_nonneg Real.pi_pos.le, div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
    exact (norm_sub_le _ _).trans (by linarith)
  have h := dlmf_1_14_27 (f := fun t : ℝ => struveH 0 t) (f' := fun t : ℝ => 2 / π - struveH 1 t) (A := 0)
    (fun x _ => ((dlmf_11_4_32 (x : ℂ)).1).comp_ofReal) (by
      have h1 := ((hc0.comp continuous_ofReal).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      have h2 : struveH 0 0 = 0 := by simp [struveH]
      simpa [Function.comp_def, h2] using h1) hm expGrowth_struve.1 (aestronglyMeasurable_const.sub hm1) hg' ha
  obtain ⟨i1, e1⟩ := integral_cexp_neg_mul_Ioi ha
  have i2 : IntegrableOn (fun t : ℝ => cexp (-(a * t)) * struveH 1 t) (Ioi 0) := by
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-(a.re * t))) (Ioi 0) := by simpa only [neg_mul] using integrableOn_exp_mul_Ioi (a := -a.re) (by linarith) 0
    refine (h1.mul_const 2).mono' ((by fun_prop : Continuous fun t : ℝ => cexp (-(a * t))).aestronglyMeasurable.mul hm1) ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun t ht => ?_))
    have h2 := expGrowth_struve.2.2 t (le_of_lt ht)
    rw [zero_mul, Real.exp_zero, mul_one] at h2
    rw [norm_mul, norm_cexp_neg_mul]; gcongr
  have e2 : laplace (fun t : ℝ => 2 / π - struveH 1 t) a = 2 / π * (1 / a) - ∫ t in Ioi (0 : ℝ), cexp (-(a * t)) * struveH 1 t := by
    rw [laplace, ← e1, ← integral_const_mul, ← integral_sub (i1.const_mul _) i2]
    exact integral_congr_ae (Eventually.of_forall fun t => by simp only; ring)
  have h13 := dlmf_11_7_13 ha
  rw [e2, laplace, h13] at h
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [show 2 / (π * a) = 2 / π * (1 / a) by field_simp]
  linear_combination -h

theorem inv_mem_arcsinCut {a : ℂ} (ha : 1 < a.re) : 1 / a ∈ arcsinCut := by
  have hn : 1 < normSq a := by rw [normSq_apply]; nlinarith [sq_nonneg a.im]
  right
  rw [one_div, inv_re, abs_of_nonneg (div_nonneg (by linarith) (by linarith)), div_lt_one (by linarith), normSq_apply]
  nlinarith [sq_nonneg a.im]

/-- **DLMF 11.7.15**: `∫₀^∞ e^{−at}𝐋₀(t)dt = 2/(π√(a²−1)) arcsin(1/a)`, `ℜa > 1`. -/
theorem dlmf_11_7_15 {a : ℂ} (ha : 1 < a.re) : ∫ t in Ioi (0 : ℝ), cexp (-(a * t)) * struveL 0 t =
    2 / (π * (a ^ 2 - 1) ^ (1 / 2 : ℂ)) * arcsinD (1 / a) := by
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hm := (meas_struve 0).2
  rw [Nat.cast_zero] at hm
  refine eq_of_eq_real (f := laplace fun t => struveL 0 t) (g := fun a => 2 / (π * (a ^ 2 - 1) ^ (1 / 2 : ℂ)) * arcsinD (1 / a)) (c := 1)
    (fun b hb => (hasDerivAt_laplace hm expGrowth_struve.2.1 hb).differentiableAt.differentiableWithinAt) (fun b hb => ?_) (fun x hx => ?_) ha
  · have hb' : 1 < b.re := hb
    have hb0 : b ≠ 0 := fun h => by rw [h, zero_re] at hb'; linarith
    have hs := sq_sub_one_slit hb'
    obtain ⟨h1, -⟩ := cpow_half_facts hs
    have d1 : DifferentiableAt ℂ (fun a : ℂ => (a ^ 2 - 1) ^ (1 / 2 : ℂ)) b := (by fun_prop : DifferentiableAt ℂ (fun a : ℂ => a ^ 2 - 1) b).cpow_const hs
    have hc0 : (b ^ 2 - 1) ^ (1 / 2 : ℂ) ≠ 0 := fun h => by rw [h, zero_re] at h1; exact lt_irrefl _ h1
    exact (((differentiableAt_const _).div ((differentiableAt_const _).mul d1) (mul_ne_zero hπ0 hc0)).mul
      ((dlmf_4_24_7 (inv_mem_arcsinCut hb')).differentiableAt.comp b ((differentiableAt_const _).div differentiableAt_id hb0))).differentiableWithinAt
  · have hx0 : 0 < x := by linarith
    obtain ⟨h1, h2⟩ := laplace_struveL_zero_real hx
    rw [h1, ← h2, show (x : ℂ) ^ 2 - 1 = ((x ^ 2 - 1 : ℝ) : ℂ) by push_cast; rfl, ofReal_cpow_sqrt (by nlinarith), show 1 / (x : ℂ) = ((1 / x : ℝ) : ℂ) by push_cast; rfl,
      arcsinD_ofReal ⟨by have : 0 < 1 / x := by positivity
                         linarith, by rw [div_lt_one hx0]; exact hx⟩]
    push_cast; rfl

/-- `arcsin(1/a) = arctan(1/√(a²−1))`, `ℜa > 1`. -/
theorem arcsinD_inv_eq_arctanD {a : ℂ} (ha : 1 < a.re) : arcsinD (1 / a) = arctanD (1 / (a ^ 2 - 1) ^ (1 / 2 : ℂ)) := by
  refine eq_of_eq_real (f := fun a => arcsinD (1 / a)) (g := fun a => arctanD (1 / (a ^ 2 - 1) ^ (1 / 2 : ℂ))) (c := 1) (fun b hb => ?_) (fun b hb => ?_)
    (fun x hx => ?_) ha
  · have hb' : 1 < b.re := hb
    have hb0 : b ≠ 0 := fun h => by rw [h, zero_re] at hb'; linarith
    exact ((dlmf_4_24_7 (inv_mem_arcsinCut hb')).differentiableAt.comp b ((differentiableAt_const _).div differentiableAt_id hb0)).differentiableWithinAt
  · have hb' : 1 < b.re := hb
    have hs := sq_sub_one_slit hb'
    obtain ⟨h1, -⟩ := cpow_half_facts hs
    have d1 : DifferentiableAt ℂ (fun a : ℂ => (a ^ 2 - 1) ^ (1 / 2 : ℂ)) b := (by fun_prop : DifferentiableAt ℂ (fun a : ℂ => a ^ 2 - 1) b).cpow_const hs
    have hc0 : (b ^ 2 - 1) ^ (1 / 2 : ℂ) ≠ 0 := fun h => by rw [h, zero_re] at h1; exact lt_irrefl _ h1
    have hcut : 1 / (b ^ 2 - 1) ^ (1 / 2 : ℂ) ∈ arctanCut := by
      left
      rw [one_div, inv_re]
      exact (div_pos h1 (normSq_pos.2 hc0)).ne'
    exact ((dlmf_4_24_9 hcut).differentiableAt.comp b ((differentiableAt_const _).div d1 hc0)).differentiableWithinAt
  · have hx0 : 0 < x := by linarith
    obtain ⟨-, h2⟩ := laplace_struveL_zero_real hx
    rw [show (x : ℂ) ^ 2 - 1 = ((x ^ 2 - 1 : ℝ) : ℂ) by push_cast; rfl, ofReal_cpow_sqrt (by nlinarith), show 1 / (x : ℂ) = ((1 / x : ℝ) : ℂ) by push_cast; rfl,
      arcsinD_ofReal ⟨by have : 0 < 1 / x := by positivity
                         linarith, by rw [div_lt_one hx0]; exact hx⟩, h2,
      show 1 / ((√(x ^ 2 - 1) : ℝ) : ℂ) = ((1 / √(x ^ 2 - 1) : ℝ) : ℂ) by push_cast; rfl, arctanD_ofReal]

theorem struveL_one_growth {ε : ℝ} (hε : 0 < ε) : ∃ M : ℝ, 0 ≤ M ∧ ExpGrowth M (1 + ε) (fun t : ℝ => struveL 1 t) := by
  have hf : ∀ t : ℝ, t ≠ 0 → struveL 1 t = (2 / π : ℂ) * ∫ θ in (0 : ℝ)..(π / 2), (t : ℂ) * (sinh ((t : ℂ) * Real.cos θ) * (Real.sin θ : ℂ) ^ 2) := fun t ht => by
    rw [dlmf_11_5_6 (by norm_num) (ofReal_ne_zero.2 ht), intervalIntegral.integral_const_mul]
    have hg := inv_sqrt_pi_Gamma_three_halves
    rw [show (1 : ℂ) + 1 / 2 = 3 / 2 by norm_num, cpow_one]
    simp only [mul_one, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast]
    push_cast
    rw [div_eq_mul_one_div _ (_ * _), hg]; ring
  refine ⟨1 / ε, by positivity, fun t ht => ?_⟩
  rcases ht.eq_or_lt with h0 | h0
  · change ‖struveL 1 t‖ ≤ _
    rw [← h0, ofReal_zero, show struveL 1 0 = 0 by simp [struveL], norm_zero]; positivity
  change ‖struveL 1 t‖ ≤ _
  rw [hf t h0.ne']
  refine norm_two_div_pi_mul_integral_le fun θ _ _ => ?_
  have h1 : ‖(Real.sin θ : ℂ) ^ 2‖ ≤ 1 := by
    rw [norm_pow, norm_real]; exact pow_le_one₀ (norm_nonneg _) (Real.abs_sin_le_one θ)
  have h2 : t ≤ 1 / ε * Real.exp (ε * t) := by
    have := Real.add_one_le_exp (ε * t)
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hε]; linarith
  rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg ht]
  calc _ ≤ 1 / ε * Real.exp (ε * t) * (Real.exp t * 1) := by gcongr; exact norm_sinh_ofReal_mul_le ht θ
    _ = _ := by rw [mul_one, mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **DLMF 11.7.16**: `∫₀^∞ e^{−at}𝐋₁(t)dt = 2a/(π√(a²−1)) arctan(1/√(a²−1)) − 2/(πa)`, `ℜa > 1`. -/
theorem dlmf_11_7_16 {a : ℂ} (ha : 1 < a.re) : ∫ t in Ioi (0 : ℝ), cexp (-(a * t)) * struveL 1 t =
    2 * a / (π * (a ^ 2 - 1) ^ (1 / 2 : ℂ)) * arctanD (1 / (a ^ 2 - 1) ^ (1 / 2 : ℂ)) - 2 / (π * a) := by
  have ha' : 0 < a.re := by linarith
  have ha0 : a ≠ 0 := fun h => by rw [h, zero_re] at ha; linarith
  have hm := (meas_struve 0).2
  have hm1 := (meas_struve 1).2
  rw [Nat.cast_zero] at hm
  rw [Nat.cast_one] at hm1
  have hc0 := (continuous_struveH_nat 0).2
  rw [Nat.cast_zero] at hc0
  set ε := (a.re - 1) / 2 with hε
  have hε0 : 0 < ε := by simp only [hε]; linarith
  have hεa : 1 + ε < a.re := by simp only [hε]; linarith
  obtain ⟨M, hM, hg⟩ := struveL_one_growth hε0
  have hexp1 : ∀ t : ℝ, 0 ≤ t → 1 ≤ Real.exp ((1 + ε) * t) := fun t ht => Real.one_le_exp (by positivity)
  have hg0 : ExpGrowth 1 (1 + ε) (fun t : ℝ => struveL 0 t) := fun t ht => (expGrowth_struve.2.1 t ht).trans (by
    gcongr; linarith)
  have hg' : ExpGrowth (1 + M) (1 + ε) (fun t : ℝ => 2 / π + struveL 1 t) := fun t ht => by
    have h2 : ‖(2 / π : ℂ)‖ ≤ 1 := by
      rw [norm_div, Complex.norm_ofNat, norm_real, Real.norm_of_nonneg Real.pi_pos.le, div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
    refine (norm_add_le _ _).trans ?_
    rw [add_mul, one_mul]
    exact add_le_add (h2.trans (hexp1 t ht)) (hg t ht)
  have h := dlmf_1_14_27 (f := fun t : ℝ => struveL 0 t) (f' := fun t : ℝ => 2 / π + struveL 1 t) (A := 0)
    (fun x _ => ((dlmf_11_4_33 (x : ℂ)).1).comp_ofReal) (by
      have h1 := ((hc0.comp continuous_ofReal).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      have h2 : struveL 0 0 = 0 := by simp [struveL]
      simpa [Function.comp_def, h2] using h1) hm hg0 (aestronglyMeasurable_const.add hm1) hg' hεa
  obtain ⟨i1, e1⟩ := integral_cexp_neg_mul_Ioi ha'
  have i2 : IntegrableOn (fun t : ℝ => cexp (-(a * t)) * struveL 1 t) (Ioi 0) := by
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-((a.re - (1 + ε)) * t))) (Ioi 0) := by
      simpa only [neg_mul] using integrableOn_exp_mul_Ioi (a := -(a.re - (1 + ε))) (by linarith) 0
    refine (h1.mul_const M).mono' ((by fun_prop : Continuous fun t : ℝ => cexp (-(a * t))).aestronglyMeasurable.mul hm1) ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun t ht => ?_))
    rw [norm_mul, norm_cexp_neg_mul]
    calc _ ≤ Real.exp (-(a.re * t)) * (M * Real.exp ((1 + ε) * t)) := by gcongr; exact hg t (le_of_lt ht)
      _ = Real.exp (-(a.re * t)) * Real.exp ((1 + ε) * t) * M := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have e2 : laplace (fun t : ℝ => 2 / π + struveL 1 t) a = 2 / π * (1 / a) + ∫ t in Ioi (0 : ℝ), cexp (-(a * t)) * struveL 1 t := by
    rw [laplace, ← e1, ← integral_const_mul, ← integral_add (i1.const_mul _) i2]
    exact integral_congr_ae (Eventually.of_forall fun t => by simp only; ring)
  have h15 := dlmf_11_7_15 ha
  rw [e2, laplace, h15, arcsinD_inv_eq_arctanD ha] at h
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [show 2 / (π * a) = 2 / π * (1 / a) by field_simp]
  linear_combination h

end Azurite.DLMF
