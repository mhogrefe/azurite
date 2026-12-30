/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter1.Section13Primitive
public import Azurite.Texts.DLMF.Chapter8.Section12W
public import Azurite.Texts.DLMF.Chapter4.Section13Moments
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-!
# Contour integrals for §9.13(ii): rays, the branch `t^{−p}`, decay

Toolkit for Reid's generalized Airy functions `∫ t^{−p} exp(zt − t³/3) dt`:

* `argTwoPi t ∈ [0, 2π)` and `cutPow p t = exp(−p(ln|t| + i ph t))` with `0 ≤ ph t < 2π`, the branch
  of `t^{−p}` used in DLMF 9.13.25; `reidF z p t = t^{−p} exp(zt − t³/3)`.
* `vray f a ω = ∫_0^∞ ω f(a + rω) dr`, the integral along the ray from `a` in direction `ω`.
* Bounds: on `t = c + Rω` with `ω³ = 1`, `|reidF z p t| ≤ C e^{−R}` uniformly for bounded `z`, `c`
  (`reidF_bound`), from `ℜ t³ ≥ R³ − 3KR² − 3K²R − K³` and `BR + KR² − R³/3 ≤ C − R` (`cubic_le`).
* Primitives: if `F′ = f` along a ray, `F(a + Rω) → F(a) + vray f a ω` (`tendsto_vray`); two rays
  with the same direction differ by `F(b) − F(a)` when `F(b + Rω) − F(a + Rω) → 0`
  (`vray_sub_vray`, `tendsto_sub_of_seg`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### Elementary bounds -/

/-- `BR + KR² − R³/3 ≤ 6(B + 1)² + 36K³ − R` for `B, K, R ≥ 0`. -/
theorem cubic_le {B K R : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) (hR : 0 ≤ R) :
    B * R + K * R ^ 2 - R ^ 3 / 3 ≤ 6 * (B + 1) ^ 2 + 36 * K ^ 3 - R := by
  have h1 : (B + 1) * R ≤ R ^ 3 / 6 + 6 * (B + 1) ^ 2 := by
    rcases le_or_gt (6 * (B + 1)) (R ^ 2) with h | h
    · nlinarith [mul_le_mul_of_nonneg_left h hR]
    · have : R ≤ 6 * (B + 1) := by
        rcases le_or_gt R 1 with h' | h'
        · linarith
        · nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ B + 1)]
  have h2 : K * R ^ 2 ≤ R ^ 3 / 6 + 36 * K ^ 3 := by
    rcases le_or_gt (6 * K) R with h | h
    · nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg R), pow_nonneg hK 3]
    · nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR h.le 2) hK]
  nlinarith

/-- `ℜ(c + Rω)³ ≥ R³ − 3KR² − 3K²R − K³` for `ω³ = 1`, `|ω| = 1`, `|c| ≤ K`. -/
theorem re_cube_ge {c ω : ℂ} {K R : ℝ} (hω : ω ^ 3 = 1) (hω1 : ‖ω‖ = 1) (hc : ‖c‖ ≤ K)
    (hR : 0 ≤ R) :
    R ^ 3 - 3 * K * R ^ 2 - 3 * K ^ 2 * R - K ^ 3 ≤ ((c + R * ω) ^ 3).re := by
  set w := 3 * (R : ℂ) ^ 2 * (ω ^ 2 * c) + 3 * R * (ω * c ^ 2) + c ^ 3
  have e : (c + R * ω) ^ 3 = (R : ℂ) ^ 3 + w := by
    simp only [w]; linear_combination (R : ℂ) ^ 3 * hω
  have hK : 0 ≤ K := (norm_nonneg c).trans hc
  have hn : ‖w‖ ≤ 3 * K * R ^ 2 + 3 * K ^ 2 * R + K ^ 3 := by
    refine (norm_add₃_le).trans ?_
    simp only [norm_mul, norm_pow, hω1, Complex.norm_real, Real.norm_of_nonneg hR,
      show ‖(3 : ℂ)‖ = 3 by norm_num, one_pow, one_mul]
    have h2 : ‖c‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg c) hc 2
    have h3 : ‖c‖ ^ 3 ≤ K ^ 3 := pow_le_pow_left₀ (norm_nonneg c) hc 3
    nlinarith [mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 3 * R ^ 2),
      mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 3 * R)]
  rw [e, add_re, ← ofReal_pow, ofReal_re]
  have := abs_re_le_norm w
  linarith [neg_abs_le w.re]

theorem norm_cexp_reid_le (z t : ℂ) :
    ‖cexp (z * t - t ^ 3 / 3)‖ ≤ Real.exp (‖z‖ * ‖t‖ - (t ^ 3).re / 3) := by
  rw [norm_exp]
  refine Real.exp_le_exp.2 ?_
  have h1 : (z * t).re ≤ ‖z‖ * ‖t‖ := (re_le_norm _).trans (norm_mul z t).le
  have h2 : (z * t - t ^ 3 / 3).re = (z * t).re - (t ^ 3).re / 3 := by
    simp [sub_re]
  rw [h2]; linarith

/-! ### The branch `t^{−p}`, `0 ≤ ph t < 2π` -/

/-- `ph t` in `[0, 2π)`. -/
noncomputable def argTwoPi (t : ℂ) : ℝ := if 0 ≤ arg t then arg t else arg t + 2 * π

theorem argTwoPi_nonneg (t : ℂ) : 0 ≤ argTwoPi t := by
  unfold argTwoPi
  split_ifs with h
  · exact h
  · linarith [neg_pi_lt_arg t]

theorem argTwoPi_lt (t : ℂ) : argTwoPi t < 2 * π := by
  unfold argTwoPi
  split_ifs with h
  · linarith [arg_le_pi t, Real.pi_pos]
  · push Not at h; linarith

/-- `t^{−p} = exp(−p(ln|t| + i ph t))`, `0 ≤ ph t < 2π` (the branch of DLMF 9.13.25). -/
noncomputable def cutPow (p t : ℂ) : ℂ := cexp (-p * ((Real.log ‖t‖ : ℂ) + (argTwoPi t : ℂ) * I))

/-- The integrand `t^{−p} exp(zt − t³/3)` of 9.13.25–9.13.27. -/
noncomputable def reidF (z p t : ℂ) : ℂ := cutPow p t * cexp (z * t - t ^ 3 / 3)

theorem norm_cutPow (p t : ℂ) :
    ‖cutPow p t‖ = Real.exp (-(p.re * Real.log ‖t‖) + p.im * argTwoPi t) := by
  rw [cutPow, norm_exp]
  congr 1
  simp only [neg_mul, neg_re, mul_re, add_re, ofReal_re, mul_im, ofReal_im, I_re, I_im, add_im]
  ring

theorem norm_cutPow_le (p t : ℂ) (n : ℕ) (hn : |p.re| ≤ n) (h : 1 ≤ ‖t‖ ∨ p.re ≤ 0) :
    ‖cutPow p t‖ ≤ Real.exp (2 * π * |p.im|) * (1 + ‖t‖) ^ n := by
  rw [norm_cutPow, Real.exp_add, mul_comm]
  have hA : p.im * argTwoPi t ≤ 2 * π * |p.im| := by
    have h0 := argTwoPi_nonneg t
    have h1 := argTwoPi_lt t
    calc p.im * argTwoPi t ≤ |p.im| * argTwoPi t :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h0
      _ ≤ |p.im| * (2 * π) := mul_le_mul_of_nonneg_left h1.le (abs_nonneg _)
      _ = _ := by ring
  refine mul_le_mul (Real.exp_le_exp.2 hA) ?_ (Real.exp_pos _).le (Real.exp_pos _).le
  have hpow : 1 ≤ (1 + ‖t‖) ^ n := one_le_pow₀ (by linarith [norm_nonneg t])
  rcases h with h | h
  · have hl : 0 ≤ Real.log ‖t‖ := Real.log_nonneg h
    have hl2 : Real.log ‖t‖ ≤ Real.log (1 + ‖t‖) :=
      Real.log_le_log (by linarith) (by linarith)
    calc Real.exp (-(p.re * Real.log ‖t‖)) ≤ Real.exp (n * Real.log (1 + ‖t‖)) := by
          refine Real.exp_le_exp.2 ?_
          have : -(p.re * Real.log ‖t‖) ≤ |p.re| * Real.log ‖t‖ := by
            rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs _) hl
          nlinarith
      _ = (1 + ‖t‖) ^ n := by
          rw [Real.exp_natCast_mul, Real.exp_log (by linarith [norm_nonneg t])]
  · rcases le_or_gt ‖t‖ 1 with ht | ht
    · have hl : Real.log ‖t‖ ≤ 0 := Real.log_nonpos (norm_nonneg t) ht
      calc Real.exp (-(p.re * Real.log ‖t‖)) ≤ Real.exp 0 :=
            Real.exp_le_exp.2 (by nlinarith)
        _ = 1 := Real.exp_zero
        _ ≤ _ := hpow
    · have hl : 0 ≤ Real.log ‖t‖ := Real.log_nonneg ht.le
      have hl2 : Real.log ‖t‖ ≤ Real.log (1 + ‖t‖) :=
        Real.log_le_log (by linarith) (by linarith)
      calc Real.exp (-(p.re * Real.log ‖t‖)) ≤ Real.exp (n * Real.log (1 + ‖t‖)) := by
            refine Real.exp_le_exp.2 ?_
            have : -(p.re * Real.log ‖t‖) ≤ |p.re| * Real.log ‖t‖ := by
              rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs _) hl
            nlinarith
        _ = (1 + ‖t‖) ^ n := by
            rw [Real.exp_natCast_mul, Real.exp_log (by linarith [norm_nonneg t])]

/-- **Decay along shifted rays**: `|t^{−p} exp(zt − t³/3)| ≤ C e^{−R}` on `t = c + Rω`, `ω³ = 1`,
uniformly for `|z| ≤ Z`, `|c| ≤ K` (where `|t| ≥ 1` or `ℜp ≤ 0`). -/
theorem reidF_bound (p : ℂ) (n : ℕ) (hn : |p.re| ≤ n) {Z K : ℝ} (hZ : 0 ≤ Z) (hK : 0 ≤ K) :
    ∃ C, ∀ (z c ω : ℂ) (R : ℝ), ‖z‖ ≤ Z → ‖c‖ ≤ K → ω ^ 3 = 1 → ‖ω‖ = 1 → 0 ≤ R →
      (1 ≤ ‖c + R * ω‖ ∨ p.re ≤ 0) → ‖reidF z p (c + R * ω)‖ ≤ C * Real.exp (-R) := by
  set E := Real.exp (2 * π * |p.im|)
  refine ⟨E * n.factorial * Real.exp (1 + K + Z * K + K ^ 3 / 3 + 6 * (Z + K ^ 2 + 2) ^ 2 + 36 * K ^ 3),
    fun z c ω R hz hc hω hω1 hR h1 => ?_⟩
  set t := c + R * ω
  have ht : ‖t‖ ≤ K + R := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hω1, mul_one, Complex.norm_real, Real.norm_of_nonneg hR]; linarith
  have hcube := re_cube_ge hω hω1 hc hR
  rw [reidF, norm_mul]
  have hP := norm_cutPow_le p t n hn h1
  have hP2 : (1 + ‖t‖) ^ n ≤ n.factorial * Real.exp (1 + K + R) := by
    have := Real.pow_div_factorial_le_exp (1 + K + R) (by linarith) n
    rw [div_le_iff₀ (by positivity)] at this
    calc (1 + ‖t‖) ^ n ≤ (1 + K + R) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith) n
      _ ≤ _ := by linarith
  have hX := norm_cexp_reid_le z t
  have hX2 : Real.exp (‖z‖ * ‖t‖ - (t ^ 3).re / 3) ≤
      Real.exp (Z * (K + R) - (R ^ 3 - 3 * K * R ^ 2 - 3 * K ^ 2 * R - K ^ 3) / 3) :=
    Real.exp_le_exp.2 (by nlinarith [mul_le_mul hz ht (norm_nonneg t) hZ, norm_nonneg z])
  have hcub := cubic_le (B := Z + K ^ 2 + 1) (K := K) (by positivity) hK hR
  calc ‖cutPow p t‖ * ‖cexp (z * t - t ^ 3 / 3)‖
      ≤ (E * (n.factorial * Real.exp (1 + K + R))) *
          Real.exp (Z * (K + R) - (R ^ 3 - 3 * K * R ^ 2 - 3 * K ^ 2 * R - K ^ 3) / 3) := by
        refine mul_le_mul (hP.trans (mul_le_mul_of_nonneg_left hP2 (Real.exp_pos _).le))
          (hX.trans hX2) (norm_nonneg _) (by positivity)
    _ = E * n.factorial * Real.exp (1 + K + Z * K + K ^ 3 / 3 +
          ((Z + K ^ 2 + 1) * R + K * R ^ 2 - R ^ 3 / 3)) := by
        rw [show 1 + K + Z * K + K ^ 3 / 3 + ((Z + K ^ 2 + 1) * R + K * R ^ 2 - R ^ 3 / 3) =
          (1 + K + R) + (Z * (K + R) - (R ^ 3 - 3 * K * R ^ 2 - 3 * K ^ 2 * R - K ^ 3) / 3) by ring,
          Real.exp_add (1 + K + R)]
        ring
    _ ≤ E * n.factorial * Real.exp (1 + K + Z * K + K ^ 3 / 3 +
          (6 * (Z + K ^ 2 + 1 + 1) ^ 2 + 36 * K ^ 3 - R)) := by
        gcongr
    _ = _ := by
        rw [show 1 + K + Z * K + K ^ 3 / 3 + (6 * (Z + K ^ 2 + 1 + 1) ^ 2 + 36 * K ^ 3 - R) =
          (1 + K + Z * K + K ^ 3 / 3 + 6 * (Z + K ^ 2 + 2) ^ 2 + 36 * K ^ 3) + -R by ring,
          Real.exp_add]
        ring

/-! ### Rays and primitives -/

/-- `∫_0^∞ ω f(a + rω) dr`: the integral of `f` along the ray from `a` in direction `ω`. -/
noncomputable def vray (f : ℂ → ℂ) (a ω : ℂ) : ℂ := ∫ r in Ioi (0 : ℝ), ω * f (a + r * ω)

theorem integrableOn_vray {f : ℂ → ℂ} {a ω : ℂ} (hω : ‖ω‖ = 1)
    (hc : ContinuousOn (fun r : ℝ => f (a + r * ω)) (Ioi 0)) {C : ℝ}
    (hb : ∀ r : ℝ, 0 < r → ‖f (a + r * ω)‖ ≤ C * Real.exp (-r)) :
    IntegrableOn (fun r : ℝ => ω * f (a + r * ω)) (Ioi 0) := by
  have hi : IntegrableOn (fun r : ℝ => C * Real.exp (-1 * r)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 one_pos).const_mul C
  refine hi.mono' ((continuousOn_const.mul hc).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_))
  rw [norm_mul, hω, one_mul, neg_one_mul]
  exact hb r hr

theorem hasDerivAt_ray_param (a ω : ℂ) (r : ℝ) :
    HasDerivAt (fun r : ℝ => a + (r : ℂ) * ω) ω r := by
  have := ((hasDerivAt_id r).ofReal_comp.mul_const ω).const_add a
  simpa using this

/-- If `F′ = f` along the ray, `F(a + Rω) → F(a) + ∫_ray f`. -/
theorem tendsto_vray {f F : ℂ → ℂ} {a ω : ℂ}
    (hF : ∀ r : ℝ, 0 ≤ r → HasDerivAt F (f (a + r * ω)) (a + r * ω))
    (hcont : ContinuousOn (fun r : ℝ => f (a + r * ω)) (Ici 0))
    (hint : IntegrableOn (fun r : ℝ => ω * f (a + r * ω)) (Ioi 0)) :
    Tendsto (fun R : ℝ => F (a + R * ω)) atTop (𝓝 (F a + vray f a ω)) := by
  have hI := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have heq : ∀ᶠ R in atTop, F a + ∫ r in (0 : ℝ)..R, ω * f (a + r * ω) = F (a + R * ω) := by
    filter_upwards [eventually_ge_atTop 0] with R hR
    have hderiv : ∀ r ∈ uIcc (0 : ℝ) R,
        HasDerivAt (fun r : ℝ => F (a + r * ω)) (ω * f (a + r * ω)) r := fun r hr => by
      have hr0 : 0 ≤ r := by rw [uIcc_of_le hR] at hr; exact hr.1
      exact ((hF r hr0).comp r (hasDerivAt_ray_param a ω r)).congr_deriv (mul_comm _ _)
    have hii : IntervalIntegrable (fun r : ℝ => ω * f (a + r * ω)) volume 0 R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hR]
      exact continuousOn_const.mul (hcont.mono Icc_subset_Ici_self)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hii]
    simp
  exact (tendsto_const_nhds.add hI).congr' heq

/-- `F(b + Rω) − F(a + Rω) → 0` when `|f| ≤ Ce^{−R}` on the segments `[a + Rω, b + Rω]`. -/
theorem tendsto_sub_of_seg {f F : ℂ → ℂ} {U : Set ℂ} (hF : ∀ t ∈ U, HasDerivAt F (f t) t)
    (hfc : ContinuousOn f U) {a b ω : ℂ} {R₀ C : ℝ}
    (hU : ∀ R : ℝ, R₀ ≤ R → ∀ s ∈ Icc (0 : ℝ) 1, a + R * ω + s * (b - a) ∈ U)
    (hb : ∀ R : ℝ, R₀ ≤ R → ∀ s ∈ Icc (0 : ℝ) 1,
      ‖f (a + R * ω + s * (b - a))‖ ≤ C * Real.exp (-R)) :
    Tendsto (fun R : ℝ => F (b + R * ω) - F (a + R * ω)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun R : ℝ => ‖b - a‖ * (C * Real.exp (-R))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C).const_mul ‖b - a‖
    simpa using this
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop R₀] with R hR
  have hseg : F (b + R * ω) - F (a + R * ω) =
      ∫ s in (0 : ℝ)..1, (b - a) * f (a + R * ω + s * (b - a)) := by
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => F (a + R * ω + s * (b - a)))
        ((b - a) * f (a + R * ω + s * (b - a))) s := fun s hs => by
      rw [uIcc_of_le zero_le_one] at hs
      exact ((hF _ (hU R hR s hs)).comp s (hasDerivAt_ray_param (a + R * ω) (b - a) s)).congr_deriv
        (mul_comm _ _)
    have hii : IntervalIntegrable (fun s : ℝ => (b - a) * f (a + R * ω + s * (b - a))) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_const.mul (hfc.comp (by fun_prop) fun s hs => hU R hR s hs)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hii]
    simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero]
    rw [show a + (R : ℂ) * ω + (b - a) = b + R * ω by ring]
  rw [hseg]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := ‖b - a‖ * (C * Real.exp (-R)))
    (f := fun s : ℝ => (b - a) * f (a + R * ω + s * (b - a))) fun s hs => by
      rw [uIoc_of_le zero_le_one] at hs
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb R hR s ⟨hs.1.le, hs.2⟩) (norm_nonneg _)
  simpa using this

/-- Two rays with the same direction: `∫_{ray a} f − ∫_{ray b} f = F(b) − F(a)`. -/
theorem vray_sub_vray {f F : ℂ → ℂ} {a b ω : ℂ}
    (ha : Tendsto (fun R : ℝ => F (a + R * ω)) atTop (𝓝 (F a + vray f a ω)))
    (hb : Tendsto (fun R : ℝ => F (b + R * ω)) atTop (𝓝 (F b + vray f b ω)))
    (hd : Tendsto (fun R : ℝ => F (b + R * ω) - F (a + R * ω)) atTop (𝓝 0)) :
    vray f a ω - vray f b ω = F b - F a := by
  have h := tendsto_nhds_unique (hb.sub ha) hd
  linear_combination -h

/-! ### Analytic properties of `cutPow` -/

/-- The cut plane `ℂ ∖ [0, ∞)`, where `cutPow p` is holomorphic. -/
def cutPlane : Set ℂ := {t | -t ∈ slitPlane}

theorem isOpen_cutPlane : IsOpen cutPlane := isOpen_slitPlane.preimage continuous_neg

theorem arg_neg_eq_argTwoPi {t : ℂ} (h : -t ∈ slitPlane) : arg (-t) = argTwoPi t - π := by
  unfold argTwoPi
  rcases lt_trichotomy t.im 0 with hi | hi | hi
  · simp only [not_le.2 (arg_neg_iff.2 hi), ↓reduceIte]
    rw [arg_neg_eq_arg_add_pi_of_im_neg hi]; ring
  · have hre : t.re < 0 := by
      rcases mem_slitPlane_iff.1 h with h' | h'
      · simp only [neg_re] at h'; linarith
      · simp only [neg_im] at h'; exact absurd (neg_eq_zero.2 hi) h'
    have h1 : arg t = π := arg_eq_pi_iff.2 ⟨hre, hi⟩
    have h2 : arg (-t) = 0 := arg_eq_zero_iff.2 ⟨by simp only [neg_re]; linarith, by simp [hi]⟩
    simp only [show 0 ≤ arg t by rw [h1]; exact Real.pi_pos.le, ↓reduceIte]
    rw [h1, h2]; ring
  · simp only [arg_nonneg_iff.2 hi.le, ↓reduceIte]
    rw [arg_neg_eq_arg_sub_pi_of_im_pos hi]

/-- On the cut plane, `t^{−p} = e^{−πip}(−t)^{−p}` (principal power). -/
theorem cutPow_eq_of_cut {t : ℂ} (h : -t ∈ slitPlane) (p : ℂ) :
    cutPow p t = cexp (-(π * I * p)) * (-t) ^ (-p) := by
  have h0 : -t ≠ 0 := slitPlane_ne_zero h
  rw [cutPow, cpow_def_of_ne_zero h0, ← Complex.exp_add]
  congr 1
  have hl : Complex.log (-t) = (Real.log ‖t‖ : ℂ) + ((argTwoPi t - π : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [log_re, log_im, arg_neg_eq_argTwoPi h]
  rw [hl]; push_cast; ring

theorem exp_logTwoPi {t : ℂ} (ht : t ≠ 0) :
    cexp ((Real.log ‖t‖ : ℂ) + (argTwoPi t : ℂ) * I) = t := by
  have hl : (Real.log ‖t‖ : ℂ) + (arg t : ℂ) * I = Complex.log t := by
    apply Complex.ext <;> simp [log_re, log_im]
  unfold argTwoPi
  split_ifs
  · rw [hl, exp_log ht]
  · rw [show (Real.log ‖t‖ : ℂ) + ((arg t + 2 * π : ℝ) : ℂ) * I =
        ((Real.log ‖t‖ : ℂ) + (arg t : ℂ) * I) + 2 * π * I by push_cast; ring, hl,
      Complex.exp_add, exp_log ht, exp_two_pi_mul_I, mul_one]

/-- `t · t^{−p} = t^{1−p}`. -/
theorem mul_cutPow {t : ℂ} (ht : t ≠ 0) (p : ℂ) : t * cutPow p t = cutPow (p - 1) t := by
  have he := exp_logTwoPi ht
  rw [cutPow, cutPow]
  set L := (Real.log ‖t‖ : ℂ) + (argTwoPi t : ℂ) * I
  calc t * cexp (-p * L) = cexp L * cexp (-p * L) := by rw [he]
    _ = _ := by rw [← Complex.exp_add]; ring_nf

/-- For integer `p`, `cutPow p t = t^{−p}`. -/
theorem cutPow_intCast {t : ℂ} (ht : t ≠ 0) (p : ℤ) : cutPow p t = t ^ (-p) := by
  rw [cutPow, show -(p : ℂ) * ((Real.log ‖t‖ : ℂ) + (argTwoPi t : ℂ) * I) =
    ((-p : ℤ) : ℂ) * ((Real.log ‖t‖ : ℂ) + (argTwoPi t : ℂ) * I) by push_cast; ring,
    Complex.exp_intCast_mul, exp_logTwoPi ht]

theorem cutPow_zero (t : ℂ) : cutPow 0 t = 1 := by simp [cutPow]

theorem reidF_zero (z t : ℂ) : reidF z 0 t = cexp (z * t - t ^ 3 / 3) := by
  rw [reidF, cutPow_zero, one_mul]

theorem hasDerivAt_cutPow {t : ℂ} (h : -t ∈ slitPlane) (p : ℂ) :
    HasDerivAt (cutPow p) (-p * cutPow (p + 1) t) t := by
  have hev : (fun u => cexp (-(π * I * p)) * (-u) ^ (-p)) =ᶠ[𝓝 t] cutPow p :=
    Filter.eventually_of_mem (isOpen_cutPlane.mem_nhds h) fun u hu => (cutPow_eq_of_cut hu p).symm
  have hd : HasDerivAt (fun u => cexp (-(π * I * p)) * (-u) ^ (-p))
      (cexp (-(π * I * p)) * (-p * (-t) ^ (-p - 1) * (-1))) t :=
    ((hasDerivAt_neg t).cpow_const h).const_mul _
  refine (hd.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [cutPow_eq_of_cut h (p + 1)]
  have he : cexp (-(π * I * (p + 1))) = -cexp (-(π * I * p)) := by
    have hpi : cexp (-(π * I)) = -1 := by rw [Complex.exp_neg, exp_pi_mul_I]; norm_num
    rw [show -(π * I * (p + 1)) = -(π * I * p) + -(π * I) by ring, Complex.exp_add, hpi]
    ring
  rw [he, show -(p + 1) = -p - 1 by ring]
  ring

theorem continuousOn_cutPow (p : ℂ) : ContinuousOn (cutPow p) cutPlane := fun _ ht =>
  (hasDerivAt_cutPow ht p).continuousAt.continuousWithinAt

/-- `d/dt [t^{−q} e^{zt − t³/3}] = −q t^{−q−1}e^{…} + (z − t²) t^{−q} e^{…}` on the cut plane. -/
theorem hasDerivAt_reidF {t : ℂ} (h : -t ∈ slitPlane) (z q : ℂ) :
    HasDerivAt (reidF z q) (-q * reidF z (q + 1) t + z * reidF z q t - t ^ 2 * reidF z q t) t := by
  have he : HasDerivAt (fun u => cexp (z * u - u ^ 3 / 3)) (cexp (z * t - t ^ 3 / 3) * (z - t ^ 2)) t := by
    have := (((hasDerivAt_id t).const_mul z).sub ((hasDerivAt_pow 3 t).div_const 3)).cexp
    exact this.congr_deriv (by simp only [Pi.sub_apply, id]; push_cast; ring_nf)
  refine ((hasDerivAt_cutPow h q).mul he).congr_deriv ?_
  simp only [reidF]; ring

theorem continuousOn_reidF (z p : ℂ) : ContinuousOn (reidF z p) cutPlane :=
  (continuousOn_cutPow p).mul (by fun_prop)

/-- For integer `p`, `reidF z p` is holomorphic off `0`. -/
theorem reidF_intCast_eventuallyEq {t : ℂ} (ht : t ≠ 0) (z : ℂ) (p : ℤ) :
    (fun u => u ^ (-p) * cexp (z * u - u ^ 3 / 3)) =ᶠ[𝓝 t] reidF z p :=
  Filter.eventually_of_mem (isOpen_ne.mem_nhds ht) fun u hu => by
    simp only [reidF, cutPow_intCast hu]

theorem differentiableAt_reidF_intCast {t : ℂ} (ht : t ≠ 0) (z : ℂ) (p : ℤ) :
    DifferentiableAt ℂ (reidF z p) t :=
  ((((differentiableAt_zpow).2 (Or.inl ht)).mul (by fun_prop)).congr_of_eventuallyEq
    (reidF_intCast_eventuallyEq ht z p).symm)

end Azurite.DLMF
