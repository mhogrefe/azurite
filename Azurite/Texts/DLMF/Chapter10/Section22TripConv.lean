/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22WeberMix
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.Inversion

@[expose] public section

/-!
# DLMF §10.22(iv): the convolution behind the triple products

`tripW ν δ u = ∫ (1 − w²)_+^{ν−½}(u − w)_+^{δ−1}dw`: its Laplace transform is
`Γ(δ)S^{−δ}·√πΓ(ν+½)(½S)^{−ν}I_ν(S)` (Poisson's integral), it vanishes for `u ≤ −1`, is Euler's
integral for `|u| < 1`, and a series in `1/u²` for `u > 1`. `eq_of_laplace_line` is uniqueness of
two-sided Laplace transforms of continuous functions on a vertical line (Fourier inversion).
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real Nat FourierTransform

namespace Azurite.DLMF

/-! ### Uniqueness -/

theorem eq_of_laplace_line {f g : ℝ → ℂ} (cf : Continuous f) (cg : Continuous g)
    (hf : Integrable fun x : ℝ => cexp (-(1 * x)) * f x)
    (hg : Integrable fun x : ℝ => cexp (-(1 * x)) * g x)
    (h : ∀ y : ℝ, ∫ x : ℝ, cexp (-((1 + y * I) * x)) * f x =
      ∫ x : ℝ, cexp (-((1 + y * I) * x)) * g x) : f = g := by
  set d : ℝ → ℂ := fun x => cexp (-(1 * x)) * f x - cexp (-(1 * x)) * g x with hd
  have cd : Continuous d := by simp only [hd]; fun_prop
  have hdi : Integrable d := hf.sub hg
  have hmod : ∀ {k : ℝ → ℂ}, Integrable (fun x : ℝ => cexp (-(1 * x)) * k x) → ∀ y : ℝ,
      Integrable fun x : ℝ => cexp (-((1 + y * I) * x)) * k x := fun {k} hk y => by
    have h1 := hk.bdd_mul (c := 1) (f := fun x : ℝ => cexp (-(y * I * x)))
      (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [show -((y : ℂ) * I * x) = ((-(y * x) : ℝ) : ℂ) * I by push_cast; ring,
          norm_exp_ofReal_mul_I])
    refine h1.congr (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
  have hF : 𝓕 d = 0 := funext fun w => by
    rw [Real.fourier_real_eq_integral_exp_smul]
    have h1 := h (2 * π * w)
    rw [← sub_eq_zero, ← integral_sub (hmod hf _) (hmod hg _)] at h1
    rw [Pi.zero_apply, ← h1]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hd, smul_eq_mul]
    rw [← mul_sub, ← mul_sub, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have h2 := cd.fourierInv_fourier_eq hdi (by rw [hF]; exact integrable_zero _ _ _)
  have h3 : d = 0 := by
    rw [← h2, hF]; funext x
    rw [Real.fourierInv_eq]; simp
  funext x
  have h4 := congrFun h3 x
  simp only [hd, Pi.zero_apply, ← mul_sub] at h4
  exact sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_left (Complex.exp_ne_zero _))

/-! ### The two factors -/

/-- `(1 − w²)_+^{ν−½}`. -/
noncomputable def tripF0 (ν : ℂ) (w : ℝ) : ℂ := ((max (1 - w ^ 2) 0 : ℝ) : ℂ) ^ (ν - 1 / 2)

/-- `v_+^{δ−1}`. -/
noncomputable def tripG0 (d : ℂ) : ℝ → ℂ := (Ioi (0 : ℝ)).indicator fun v => (v : ℂ) ^ (d - 1)

/-- The convolution. -/
noncomputable def tripW (ν d : ℂ) : ℝ → ℂ :=
  convolution (tripF0 ν) (tripG0 d) (ContinuousLinearMap.mul ℝ ℂ) volume

theorem half_re_pos {ν : ℂ} (hν : 1 / 2 < ν.re) : 0 < (ν - 1 / 2).re := by
  rw [show (ν - 1 / 2 : ℂ) = ν - ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, sub_re, ofReal_re]; linarith

theorem continuous_tripF0 {ν : ℂ} (hν : 1 / 2 < ν.re) : Continuous (tripF0 ν) :=
  (continuous_ofReal_cpow_const (half_re_pos hν)).comp (by fun_prop)

theorem tripF0_eq_zero {ν : ℂ} (hν : 1 / 2 < ν.re) {w : ℝ} (hw : w ∉ Ioo (-1 : ℝ) 1) :
    tripF0 ν w = 0 := by
  have h1 : 1 - w ^ 2 ≤ 0 := by
    by_contra h; push Not at h
    exact hw (abs_lt.1 ((sq_lt_one_iff_abs_lt_one w).1 (by linarith)))
  have h2 : ν - 1 / 2 ≠ 0 := by
    intro e; have := half_re_pos hν; rw [e, zero_re] at this; exact lt_irrefl _ this
  rw [tripF0, max_eq_right h1, ofReal_zero, zero_cpow h2]

theorem tripF0_of_mem (ν : ℂ) {w : ℝ} (hw : w ∈ Icc (-1 : ℝ) 1) :
    tripF0 ν w = ((1 - w ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) := by
  rw [tripF0, max_eq_left]
  nlinarith [hw.1, hw.2]

theorem hasCompactSupport_tripF0 {ν : ℂ} (hν : 1 / 2 < ν.re) : HasCompactSupport (tripF0 ν) :=
  HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun _ hw =>
    tripF0_eq_zero hν fun h => hw (Ioo_subset_Icc_self h)

theorem tripF0_neg (ν : ℂ) (w : ℝ) : tripF0 ν (-w) = tripF0 ν w := by
  rw [tripF0, tripF0, neg_sq]

theorem locallyIntegrable_tripG0 {d : ℂ} (hd : 0 < d.re) : LocallyIntegrable (tripG0 d) := by
  refine (locallyIntegrable_iff).2 fun K hK => ?_
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hR' : K ⊆ Icc (-max R 0) (max R 0) := fun x hx => by
    have h1 := hR hx
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h1
    exact abs_le.1 (h1.trans (le_max_left _ _))
  refine IntegrableOn.mono_set ?_ hR'
  rw [tripG0, IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
    Measure.restrict_restrict measurableSet_Ioi]
  refine IntegrableOn.mono_set ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_max_right R 0)).1
    (intervalIntegral.intervalIntegrable_cpow' (by rw [sub_re, one_re]; linarith)))
    fun x hx => ⟨hx.1, hx.2.2⟩

theorem continuous_tripW {ν d : ℂ} (hν : 1 / 2 < ν.re) (hd : 0 < d.re) :
    Continuous (tripW ν d) :=
  (hasCompactSupport_tripF0 hν).continuous_convolution_left _ (continuous_tripF0 hν)
    (locallyIntegrable_tripG0 hd)

theorem tripW_eq (ν d : ℂ) (u : ℝ) : tripW ν d u = ∫ w : ℝ, tripF0 ν w * tripG0 d (u - w) := rfl

/-- Poisson's integral for `I_ν`: `∫(1 − w²)_+^{ν−½}e^{−Sw}dw = √πΓ(ν+½)(½S)^{−ν}I_ν(S)`. -/
theorem integral_exp_tripF0 {ν : ℂ} (hν : 1 / 2 < ν.re) {S : ℂ} (hS : 0 < S.re) :
    ∫ w : ℝ, cexp (-(S * w)) * tripF0 ν w =
      ((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2) * (besselI ν S / (1 / 2 * S) ^ ν) := by
  have hS0 : S ≠ 0 := by intro e; rw [e, zero_re] at hS; exact lt_irrefl _ hS
  have h1 : ∫ w : ℝ, cexp (-(S * w)) * tripF0 ν w = ∫ w in (-1 : ℝ)..1, poissonC ν (I * S) w := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Ioc (-1 : ℝ) 1) fun w hw => by
        rw [tripF0_eq_zero hν fun h => hw (Ioo_subset_Ioc_self h), mul_zero]]
    refine setIntegral_congr_fun measurableSet_Ioc fun w hw => ?_
    beta_reduce
    rw [tripF0_of_mem ν (Ioc_subset_Icc_self hw), poissonC,
      show 1 - w ^ 2 = (1 - w) * (1 + w) by ring, ofReal_mul,
      mul_cpow_ofReal_nonneg (by linarith [hw.2]) (by linarith [hw.1])]
    push_cast
    rw [show I * (I * S) * (w : ℂ) = -(S * w) by linear_combination (S * w) * I_sq]; ring
  have hG : Gamma (ν + 1 / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    rw [show (ν + 1 / 2 : ℂ) = ν + ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, add_re, ofReal_re]; linarith)
  have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hp : (1 / 2 * S) ^ ν ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; push Not
    intro h; exact absurd h (mul_ne_zero (by norm_num) hS0)
  have hE := Complex.exp_ne_zero (ν * π * I / 2)
  have h2 := dlmf_10_9_4_t (ν := ν) (by linarith) (I * S)
  rw [besselJ_I_mul hS, half_I_mul_cpow hS] at h2
  rw [h1, integral_poissonC_eq hν]
  generalize ∫ t in (0 : ℝ)..1, ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * cos (I * S * t) = J at *
  generalize (1 / 2 * S) ^ ν = Q at *
  generalize Gamma (ν + 1 / 2) = G at *
  have h4 : besselI ν S = 2 * Q / (((√π : ℝ) : ℂ) * G) * J :=
    mul_left_cancel₀ hE (by rw [h2]; ring)
  rw [h4]; field_simp

/-- The Laplace transform of `tripW`. -/
theorem laplace_tripW {ν d : ℂ} (hν : 1 / 2 < ν.re) (hd : 0 < d.re) {S : ℂ} (hS : 0 < S.re) :
    Integrable (fun u : ℝ => cexp (-(S * u)) * tripW ν d u) ∧
    ∫ u : ℝ, cexp (-(S * u)) * tripW ν d u =
      ((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2) * (besselI ν S / (1 / 2 * S) ^ ν) *
        (S ^ (-d) * Gamma d) := by
  set f : ℝ → ℂ := fun w => cexp (-(S * w)) * tripF0 ν w
  set g : ℝ → ℂ := fun v => cexp (-(S * v)) * tripG0 d v
  have hf : Integrable f := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (hasCompactSupport_tripF0 hν).mul_left
    exact (by fun_prop : Continuous fun w : ℝ => cexp (-(S * w))).mul (continuous_tripF0 hν)
  have eg : g = (Ioi (0 : ℝ)).indicator fun v => (v : ℂ) ^ (d - 1) * cexp (-(S * v)) := by
    funext v
    simp only [g, tripG0]
    by_cases h : v ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem h, indicator_of_mem h, mul_comm]
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
  have hg : Integrable g := by
    rw [eg, integrable_indicator_iff measurableSet_Ioi]
    refine Integrable.mono' (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := d.re - 1)
      (by linarith) one_pos hS) (((ws_continuousOn_cpow (d - 1)).mul
      (by fun_prop)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [norm_mul, norm_cpow_ofReal_pos hv, norm_exp, neg_re, re_mul_ofReal, Real.rpow_one, sub_re,
      one_re, neg_mul]
  have hconv : (fun u : ℝ => cexp (-(S * u)) * tripW ν d u) =
      convolution f g (ContinuousLinearMap.mul ℝ ℂ) volume := by
    funext u
    rw [convolution_def, tripW_eq, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [ContinuousLinearMap.mul_apply', f, g]
    rw [show -(S * (u : ℂ)) = -(S * w) + -(S * ((u - w : ℝ) : ℂ)) by push_cast; ring,
      Complex.exp_add]; ring
  constructor
  · rw [hconv]; exact hf.integrable_convolution _ hg
  · rw [hconv, integral_convolution _ hf hg, ContinuousLinearMap.mul_apply',
      integral_exp_tripF0 hν hS]
    congr 1
    have h := dlmf_5_9_1 hd (μ := 1) one_pos hS
    simp only [ofReal_one, div_one, one_div, inv_one, one_mul, Real.rpow_one] at h
    rw [eg, integral_indicator measurableSet_Ioi, cpow_neg, mul_comm (S ^ d)⁻¹, h]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    beta_reduce
    ring_nf

/-! ### The values -/

theorem tripW_low {ν : ℂ} (hν : 1 / 2 < ν.re) (d : ℂ) {u : ℝ} (hu : u ≤ -1) : tripW ν d u = 0 := by
  rw [tripW_eq]
  refine (integral_congr_ae (Eventually.of_forall fun w => ?_)).trans (integral_zero _ _)
  beta_reduce
  by_cases hw : w ∈ Ioo (-1 : ℝ) 1
  · rw [tripG0, indicator_of_notMem (by simp only [mem_Ioi, not_lt]; linarith [hw.1]), mul_zero]
  · rw [tripF0_eq_zero hν hw, zero_mul]

theorem tripW_mid {ν d : ℂ} (hν : 1 / 2 < ν.re) (hd : 0 < d.re) {u : ℝ} (h1 : -1 < u) (h2 : u < 1) :
    tripW ν d u = ((1 + u : ℝ) : ℂ) ^ (ν + d - 1 / 2) * 2 ^ (ν - 1 / 2) * Gamma (ν + 1 / 2) *
      Gamma d * hypRegSeries (1 / 2 - ν) (ν + 1 / 2) (ν + 1 / 2 + d) (((1 + u) / 2 : ℝ) : ℂ) := by
  have hu : 0 < 1 + u := by linarith
  set y : ℝ := (1 + u) / 2 with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y < 1 := by rw [hy]; linarith
  have hb : 0 < (ν + 1 / 2).re := by
    rw [show (ν + 1 / 2 : ℂ) = ν + ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, add_re, ofReal_re]; linarith
  have hE := (isHypRegCont_euler (a := 1 / 2 - ν) (b := ν + 1 / 2) (c := ν + 1 / 2 + d) hb
    (by rw [add_re _ d]; linarith)).2 (y : ℂ) (by rw [norm_real, Real.norm_of_nonneg hy0.le]; exact hy1)
  rw [show ν + 1 / 2 + d - (ν + 1 / 2) = d by ring] at hE
  have hG1 := Gamma_ne_zero_of_re_pos hb
  have hG2 := Gamma_ne_zero_of_re_pos hd
  have hsub : ∫ w : ℝ, tripF0 ν w * tripG0 d (u - w) =
      ((1 + u : ℝ) : ℂ) * ∫ t : ℝ, tripF0 ν ((1 + u) * t - 1) * tripG0 d (u - ((1 + u) * t - 1)) := by
    have e1 := Measure.integral_comp_mul_left
      (fun x : ℝ => tripF0 ν (x - 1) * tripG0 d (u - (x - 1))) (1 + u)
    have e2 := integral_sub_right_eq_self (μ := volume)
      (fun w : ℝ => tripF0 ν w * tripG0 d (u - w)) (1 : ℝ)
    rw [e1, e2, abs_of_pos (inv_pos.2 hu), real_smul, ← mul_assoc, ← ofReal_mul,
      mul_inv_cancel₀ hu.ne', ofReal_one, one_mul]
  have hcut : ∫ t : ℝ, tripF0 ν ((1 + u) * t - 1) * tripG0 d (u - ((1 + u) * t - 1)) =
      ((1 + u : ℝ) : ℂ) ^ (ν - 1 / 2 + (d - 1)) * 2 ^ (ν - 1 / 2) * ∫ t in Ioo (0 : ℝ) 1,
        eulerWeight (ν + 1 / 2) d t * (1 - (y : ℂ) * t) ^ (-(1 / 2 - ν)) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (0 : ℝ) 1), ← integral_const_mul]
    · refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      have ht0 := ht.1
      have h3 : (1 + u) * t < 2 := by nlinarith [ht.2]
      have h4 : 0 < (1 + u) * t := by positivity
      have h5 : 0 < 1 - y * t := by rw [hy]; nlinarith
      have h6 : 0 < 1 - t := by linarith [ht.2]
      have e3 : 1 - ((1 + u) * t - 1) ^ 2 = (1 + u) * (2 * (t * (1 - y * t))) := by rw [hy]; ring
      have e4 : u - ((1 + u) * t - 1) = (1 + u) * (1 - t) := by ring
      beta_reduce
      rw [tripF0_of_mem ν ⟨by linarith, by linarith⟩, tripG0,
        indicator_of_mem (by rw [e4]; exact mul_pos hu h6), e3, e4, ofReal_mul (1 + u),
        ofReal_pos_mul_cpow hu, ofReal_mul 2, ofReal_pos_mul_cpow two_pos, ofReal_mul t,
        ofReal_pos_mul_cpow ht0, ofReal_mul (1 + u), ofReal_pos_mul_cpow hu,
        cpow_add _ _ (ofReal_ne_zero.2 hu.ne'), eulerWeight,
        show ν + 1 / 2 - 1 = ν - 1 / 2 by ring, show -(1 / 2 - ν) = ν - 1 / 2 by ring]
      push_cast; ring
    · intro t ht
      rcases le_or_gt t 0 with h | h
      · rw [tripF0_eq_zero hν (fun h7 => by
          have := mul_nonpos_of_nonneg_of_nonpos hu.le h; linarith [h7.1]), zero_mul]
      · have h8 : 1 ≤ t := by by_contra h9; push Not at h9; exact ht ⟨h, h9⟩
        rw [tripG0, indicator_of_notMem (by simp only [mem_Ioi, not_lt]; nlinarith), mul_zero]
  rw [tripW_eq, hsub, hcut, ← hE,
    show ν + d - 1 / 2 = 1 + (ν - 1 / 2 + (d - 1)) by ring,
    cpow_add 1 _ (ofReal_ne_zero.2 hu.ne'), cpow_one]
  beta_reduce
  generalize ∫ t in Ioo (0 : ℝ) 1, eulerWeight (ν + 1 / 2) d t *
    (1 - (y : ℂ) * t) ^ (-(1 / 2 - ν)) = J
  generalize Gamma (ν + 1 / 2) = G at hG1 ⊢
  field_simp

theorem tripW_big {ν d : ℂ} (hν : 1 / 2 < ν.re) (hd1 : d.re < 1) {u : ℝ} (hu : 1 < u) :
    tripW ν d u = ((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2) * (u : ℂ) ^ (d - 1) *
      hypRegSeries ((1 - d) / 2) ((2 - d) / 2) (ν + 1) ((1 / u ^ 2 : ℝ) : ℂ) := by
  have hu0 : 0 < u := by linarith
  have ha : 0 < (1 - d).re := by rw [sub_re, one_re]; linarith
  have hGa := Gamma_ne_zero_of_re_pos ha
  set F : ℝ → ℝ → ℂ := fun w s => tripF0 ν w * ((s : ℂ) ^ (1 - d - 1) *
    cexp (-(((u - w : ℝ) : ℂ) * s))) with hF
  have hin : ∀ w ∈ Ioo (-1 : ℝ) 1, tripF0 ν w * tripG0 d (u - w) =
      (Gamma (1 - d))⁻¹ * ∫ s in Ioi (0 : ℝ), F w s := fun w hw => by
    have h1 : 0 < u - w := by linarith [hw.2]
    simp only [hF]
    rw [integral_const_mul, integral_cpow_mul_exp_neg_mul_Ioi ha h1,
      tripG0, indicator_of_mem h1, one_div, inv_cpow _ _ (arg_ofReal_pos_ne_pi h1), ← cpow_neg,
      show -(1 - d) = d - 1 by ring]
    field_simp
  have hFi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioo (-1 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have i1 : IntegrableOn (tripF0 ν) (Ioo (-1) 1) :=
      ((continuous_tripF0 hν).integrable_of_hasCompactSupport
        (hasCompactSupport_tripF0 hν)).integrableOn
    have i2 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (1 - d).re - 1)
      (by linarith) one_pos (b := u - 1) (by linarith)
    refine (i1.norm.mul_prod i2).mono' ?_ ?_
    · rw [Measure.prod_restrict]
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioo.prod measurableSet_Ioi)
      refine ((continuous_tripF0 hν).comp continuous_fst).continuousOn.mul
        (((ws_continuousOn_cpow _).comp continuousOn_snd
          fun p (hp : p ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) => hp.2).mul (by fun_prop))
    · rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioi)] with p hp
      have h2 : (0 : ℝ) < p.2 := hp.2
      simp only [Function.uncurry, hF]
      rw [norm_mul, norm_mul, norm_cpow_ofReal_pos h2, norm_exp, ← ofReal_mul, ← ofReal_neg,
        ofReal_re, sub_re (1 - d), one_re, Real.rpow_one]
      have : -((u - p.1) * p.2) ≤ -(u - 1) * p.2 := by nlinarith [hp.1.2]
      gcongr
  have hinner : ∀ s ∈ Ioi (0 : ℝ), ∫ w in Ioo (-1 : ℝ) 1, F w s =
      ((√π : ℝ) : ℂ) * Gamma (ν + 1 / 2) * 2 ^ ν *
        ((s : ℂ) ^ ((1 - d - ν) - 1) * cexp (-((u : ℂ) * s)) * besselI ν ((1 : ℝ) * s)) := fun s hs => by
    have hs0 : (0 : ℝ) < s := hs
    have hsc : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs0.ne'
    have h3 : ∫ w in Ioo (-1 : ℝ) 1, F w s = (s : ℂ) ^ (1 - d - 1) * cexp (-((u : ℂ) * s)) *
        ∫ w : ℝ, cexp (-((s : ℂ) * w)) * tripF0 ν w := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw => by
        simp only [hF]; rw [tripF0_eq_zero hν hw, zero_mul]), ← integral_const_mul,
        ← integral_neg_eq_self]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      simp only [hF]
      rw [tripF0_neg, show -(((u - -w : ℝ) : ℂ) * (s : ℂ)) = -((u : ℂ) * s) + -((s : ℂ) * w) by
        push_cast; ring, Complex.exp_add]; ring
    rw [h3, integral_exp_tripF0 hν (by rwa [ofReal_re]),
      show (1 / 2 : ℂ) * s = (s : ℂ) * ((2 : ℝ) : ℂ)⁻¹ by push_cast; ring, ofReal_pos_mul_cpow hs0,
      inv_cpow _ _ (arg_ofReal_pos_ne_pi two_pos), show 1 - d - ν - 1 = 1 - d - 1 - ν by ring,
      cpow_sub (1 - d - 1) ν hsc, ofReal_one, one_mul]
    have n1 : (s : ℂ) ^ ν ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]; push Not; intro h; exact absurd h hsc
    have n2 : (2 : ℂ) ^ ν ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]; push Not; intro h; exact absurd h two_ne_zero
    generalize Gamma (ν + 1 / 2) = G
    generalize (s : ℂ) ^ (1 - d - 1) = X
    push_cast
    field_simp
  have hL := integral_besselI_laplace (m := 1 - d - ν) (ν := ν) (P := (u : ℂ)) (B := 1) one_pos
    (by rwa [ofReal_re]) (by rwa [sub_add_cancel])
  have hx : (((1 : ℝ) : ℂ) ^ 2 / (u : ℂ) ^ 2) = ((1 / u ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [sub_add_cancel, show 1 - d + 1 = 2 - d by ring, hx] at hL
  rw [tripW_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (-1 : ℝ) 1) (fun w hw => by
    rw [tripF0_eq_zero hν hw, zero_mul]), setIntegral_congr_fun measurableSet_Ioo hin,
    integral_const_mul, integral_integral_swap hFi, setIntegral_congr_fun measurableSet_Ioi hinner,
    integral_const_mul, hL, show (1 / 2 * ((1 : ℝ) : ℂ)) = ((2 : ℝ) : ℂ)⁻¹ by push_cast; ring,
    inv_cpow _ _ (arg_ofReal_pos_ne_pi two_pos), show d - 1 = -(1 - d) by ring, cpow_neg]
  have n2 : (2 : ℂ) ^ ν ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; push Not; intro h; exact absurd h two_ne_zero
  have n3 : (u : ℂ) ^ (1 - d) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; push Not; intro h; exact absurd h (ofReal_ne_zero.2 hu0.ne')
  push_cast
  field_simp

end Azurite.DLMF
