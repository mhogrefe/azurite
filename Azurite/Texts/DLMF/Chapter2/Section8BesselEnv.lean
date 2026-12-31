/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter2.Section8CaseIII
public import Azurite.Texts.DLMF.Chapter10.Section20YAsymp
public import Azurite.Texts.DLMF.Chapter10.Section21Interlace
public import Azurite.Texts.DLMF.Chapter10.Section21Ratio
public import Azurite.Texts.DLMF.Chapter10.Section21Rho
public import Azurite.Texts.DLMF.Chapter10.Section26

@[expose] public section

/-!
# The envelopes of `J_ν`, `Y_ν` (DLMF 2.8.32–2.8.34) for the error bounds of §2.8(iv)

`ν ≥ 0`, `θ_ν` the phase of `J_ν + iY_ν` (§10.18), which increases from `−½π`. The smallest positive root `X_ν` of `J_ν + Y_ν`
(2.8.32, `besselX`, `dlmf_2_8_32`) is the point where `θ_ν = −¼π`. With `φ = min(θ_ν, −¼π)` the envelopes are
`env J_ν = √2 M_ν cos φ` and `env Y_ν = −√2 M_ν sin φ` (`eJ_eq`, `eY_eq`), so that

* `|J_ν| ≤ env J_ν`, `|Y_ν| ≤ env Y_ν`, both envelopes are positive and continuous;
* `env J_ν/env Y_ν` is nondecreasing (`eJ_mul_eY_le`);
* `x env J_ν(x) env Y_ν(x)` is bounded (`exists_eJ_mul_eY_le`);
* an error `e` with `|e| ≤ K env J_ν(x)` is `J_ν(x)η₁ − xJ_{ν+1}(x)η₂` with `|η₁|, |η₂| ≤ CK` (`exists_decomp_J`, `exists_decomp_Y`), which
  turns 2.8.35, 2.8.36 into 2.8.29, 2.8.30.
-/

open Filter Topology Set
open scoped Real

namespace Azurite.DLMF

variable {ν : ℝ}

/-- `X_ν` of 2.8.32. -/
noncomputable def besselX (ν : ℝ) : ℝ := sInf {x | 0 < x ∧ besselJr ν x + besselYr ν x = 0}

theorem besselJr_add_besselYr (hν : 0 ≤ ν) {x : ℝ} (hx : 0 < x) :
    besselJr ν x + besselYr ν x = √2 * besselM ν x * Real.sin (besselTheta ν x + π / 4) := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [besselJr_eq_cos hν hx, besselYr_eq_sin hν hx, Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
  linear_combination -(besselM ν x * (Real.cos (besselTheta ν x) + Real.sin (besselTheta ν x)) / 2) * h2

/-- **DLMF 2.8.32**: `X_ν` is the smallest positive root of `J_ν + Y_ν`; it is the point where `θ_ν = −¼π`. -/
theorem dlmf_2_8_32 (hν : 0 ≤ ν) : IsLeast {x | 0 < x ∧ besselJr ν x + besselYr ν x = 0} (besselX ν) ∧
    besselTheta ν (besselX ν) = -(π / 4) := by
  have hp := Real.pi_pos
  obtain ⟨x₀, hx₀, hθ⟩ := exists_besselTheta_eq hν (c := -(π / 4)) (by linarith)
  have hl : IsLeast {x | 0 < x ∧ besselJr ν x + besselYr ν x = 0} x₀ := by
    refine ⟨⟨hx₀, by rw [besselJr_add_besselYr hν hx₀, hθ]; simp⟩, fun x hx => ?_⟩
    by_contra h
    have h1 := strictMonoOn_besselTheta hν (mem_Ioi.2 hx.1) (mem_Ioi.2 hx₀) (not_le.1 h)
    have h2 := neg_pi_div_two_lt_besselTheta hν hx.1
    have h3 : Real.sin (besselTheta ν x + π / 4) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    have h4 := hx.2
    rw [besselJr_add_besselYr hν hx.1] at h4
    exact (mul_neg_of_pos_of_neg (mul_pos (by positivity) (besselM_pos ν hx.1)) h3).ne h4
  have e : besselX ν = x₀ := hl.csInf_eq
  rw [e]; exact ⟨hl, hθ⟩

theorem besselX_pos (hν : 0 ≤ ν) : 0 < besselX ν := (dlmf_2_8_32 hν).1.1.1

/-- `env J_ν` of 2.8.33, 2.8.34. -/
noncomputable abbrev eJ (ν x : ℝ) : ℝ := envJ (besselJr ν) (besselYr ν) (besselX ν) x

/-- `env Y_ν` of 2.8.33, 2.8.34. -/
noncomputable abbrev eY (ν x : ℝ) : ℝ := envY (besselJr ν) (besselYr ν) (besselX ν) x

/-- `min(θ_ν, −¼π)`. -/
noncomputable def besselPh (ν x : ℝ) : ℝ := min (besselTheta ν x) (-(π / 4))

theorem besselPh_mem (hν : 0 ≤ ν) {x : ℝ} (hx : 0 < x) : -(π / 2) < besselPh ν x ∧ besselPh ν x ≤ -(π / 4) :=
  ⟨lt_min (neg_pi_div_two_lt_besselTheta hν hx) (by linarith [Real.pi_pos]), min_le_right _ _⟩

theorem theta_le_iff (hν : 0 ≤ ν) {x : ℝ} (hx : 0 < x) : besselTheta ν x ≤ -(π / 4) ↔ x ≤ besselX ν := by
  rw [← (dlmf_2_8_32 hν).2]
  exact (strictMonoOn_besselTheta hν).le_iff_le (mem_Ioi.2 hx) (mem_Ioi.2 (besselX_pos hν))

theorem besselM_eq_sqrt (ν x : ℝ) : √(besselJr ν x ^ 2 + besselYr ν x ^ 2) = besselM ν x := rfl

theorem eJ_eY_eq (hν : 0 ≤ ν) {x : ℝ} (hx : 0 < x) : eJ ν x = √2 * besselM ν x * Real.cos (besselPh ν x) ∧
    eY ν x = -(√2 * besselM ν x * Real.sin (besselPh ν x)) := by
  have hp := Real.pi_pos
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hM := besselM_pos ν hx
  rcases le_or_gt x (besselX ν) with h | h
  · have hθ := (theta_le_iff hν hx).2 h
    have h1 := neg_pi_div_two_lt_besselTheta hν hx
    have hs : Real.sin (besselTheta ν x) ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    rw [besselPh, min_eq_left hθ, eJ, eY, envJ, envY, ite_eq_left h, ite_eq_left h, besselJr_eq_cos hν hx, besselYr_eq_sin hν hx, abs_mul,
      abs_of_pos hM, abs_of_nonpos hs]
    constructor <;> ring
  · have hθ : -(π / 4) ≤ besselTheta ν x := (not_le.1 fun h' => absurd ((theta_le_iff hν hx).1 h') (not_le.2 h)).le
    rw [besselPh, min_eq_right hθ, eJ, eY, envJ, envY, ite_eq_right (not_le.2 h), ite_eq_right (not_le.2 h), besselM_eq_sqrt, Real.cos_neg,
      Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    constructor <;> linear_combination -(besselM ν x / 2) * h2

theorem eJ_eY_pos (hν : 0 ≤ ν) {x : ℝ} (hx : 0 < x) : 0 < eJ ν x ∧ 0 < eY ν x := by
  have hp := Real.pi_pos
  obtain ⟨a, b⟩ := besselPh_mem hν hx
  have hM := besselM_pos ν hx
  have hc : 0 < Real.cos (besselPh ν x) := Real.cos_pos_of_mem_Ioo ⟨a, by linarith⟩
  have hs : Real.sin (besselPh ν x) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  rw [(eJ_eY_eq hν hx).1, (eJ_eY_eq hν hx).2]
  exact ⟨by positivity, neg_pos.2 (mul_neg_of_pos_of_neg (by positivity) hs)⟩

theorem continuousOn_eJ_eY (hν : 0 ≤ ν) : ContinuousOn (eJ ν) (Ioi 0) ∧ ContinuousOn (eY ν) (Ioi 0) := by
  have hφ : ContinuousOn (besselPh ν) (Ioi 0) := 
    (continuous_id.min continuous_const).comp_continuousOn (continuousOn_besselTheta ν hν)
  have hM := continuousOn_const (c := √2) |>.mul (continuousOn_besselM ν)
  exact ⟨(hM.mul (Real.continuous_cos.comp_continuousOn hφ)).congr fun x hx => (eJ_eY_eq hν hx).1,
    (hM.mul (Real.continuous_sin.comp_continuousOn hφ)).neg.congr fun x hx => (eJ_eY_eq hν hx).2⟩

theorem one_le_sqrt_two' : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)

theorem abs_le_eJ_eY (hν : 0 ≤ ν) {x : ℝ} (_hx : 0 < x) : |besselJr ν x| ≤ eJ ν x ∧ |besselYr ν x| ≤ eY ν x := by
  rcases le_or_gt x (besselX ν) with h | h
  · have hJ : 0 ≤ eJ ν x := (eJ_eY_pos hν _hx).1.le
    rw [eJ, envJ, ite_eq_left h] at hJ
    have hJ' : 0 ≤ besselJr ν x := nonneg_of_mul_nonneg_right hJ (by positivity)
    rw [eJ, eY, envJ, envY, ite_eq_left h, ite_eq_left h, abs_of_nonneg hJ']
    exact ⟨le_mul_of_one_le_left hJ' one_le_sqrt_two', le_mul_of_one_le_left (abs_nonneg _) one_le_sqrt_two'⟩
  · rw [eJ, eY, envJ, envY, ite_eq_right (not_le.2 h), ite_eq_right (not_le.2 h)]
    exact ⟨Real.abs_le_sqrt (by nlinarith [sq_nonneg (besselYr ν x)]), Real.abs_le_sqrt (by nlinarith [sq_nonneg (besselJr ν x)])⟩

/-- `env J_ν/env Y_ν` is nondecreasing. -/
theorem eJ_mul_eY_le (hν : 0 ≤ ν) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : eJ ν x * eY ν y ≤ eY ν x * eJ ν y := by
  have hy := hx.trans_le hxy
  have hp := Real.pi_pos
  obtain ⟨a, b⟩ := besselPh_mem hν hx
  obtain ⟨c, d⟩ := besselPh_mem hν hy
  have hm : besselPh ν x ≤ besselPh ν y := min_le_min_right _
    ((strictMonoOn_besselTheta hν).monotoneOn (mem_Ioi.2 hx) (mem_Ioi.2 hy) hxy)
  have hs : Real.sin (besselPh ν x - besselPh ν y) ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
  rw [Real.sin_sub] at hs
  rw [(eJ_eY_eq hν hx).1, (eJ_eY_eq hν hx).2, (eJ_eY_eq hν hy).1, (eJ_eY_eq hν hy).2]
  have hM : 0 ≤ √2 * besselM ν x * (√2 * besselM ν y) := by have := besselM_pos ν hx; have := besselM_pos ν hy; positivity
  nlinarith

/-! ### `x → ∞` -/

theorem tendsto_sq_sub_sq {f c : ℝ → ℝ} (h : Tendsto (fun x => f x - c x) atTop (𝓝 0)) (hc : ∀ x, |c x| ≤ 1) :
    Tendsto (fun x => f x ^ 2 - c x ^ 2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x => |f x - c x| * |f x - c x| + 2 * |f x - c x|) atTop (𝓝 0) := by
    simpa using (h.abs.mul h.abs).add (h.abs.const_mul 2)
  refine squeeze_zero_norm (fun x => ?_) h1
  rw [Real.norm_eq_abs, show f x ^ 2 - c x ^ 2 = (f x - c x) * (f x - c x) + 2 * c x * (f x - c x) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_two]
  have := hc x
  have := abs_nonneg (f x - c x)
  nlinarith

/-- `½πx(F² + G²) → 1` when `F`, `G` behave like `cos`, `sin` (up to sign). -/
theorem tendsto_scaled_sq {F G c d : ℝ → ℝ} (hF : Tendsto (fun x => √(π / 2) * √x * F x - c x) atTop (𝓝 0))
    (hG : Tendsto (fun x => √(π / 2) * √x * G x - d x) atTop (𝓝 0)) (hcd : ∀ x, c x ^ 2 + d x ^ 2 = 1) :
    Tendsto (fun x => π / 2 * x * (F x ^ 2 + G x ^ 2)) atTop (𝓝 1) := by
  have h1 := tendsto_sq_sub_sq hF fun x => abs_le_one_iff_mul_self_le_one.2 (by nlinarith [hcd x, sq_nonneg (d x)])
  have h2 := tendsto_sq_sub_sq hG fun x => abs_le_one_iff_mul_self_le_one.2 (by nlinarith [hcd x, sq_nonneg (c x)])
  have h := (h1.add h2).add_const 1
  rw [add_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hx]
  linear_combination -(hcd x)

theorem tendsto_scaled_all (ν : ℝ) : Tendsto (fun x => π / 2 * x * (besselJr ν x ^ 2 + besselYr ν x ^ 2)) atTop (𝓝 1) ∧
    Tendsto (fun x => π / 2 * x * (besselJr ν x ^ 2 + besselJr (ν + 1) x ^ 2)) atTop (𝓝 1) ∧
    Tendsto (fun x => π / 2 * x * (besselYr ν x ^ 2 + besselYr (ν + 1) x ^ 2)) atTop (𝓝 1) := by
  obtain ⟨a, b⟩ := hankel_real ν
  obtain ⟨c, d⟩ := hankel_real (ν + 1)
  have e (x : ℝ) : x - (ν + 1) * π / 2 - π / 4 = x - ν * π / 2 - π / 4 - π / 2 := by ring
  refine ⟨tendsto_scaled_sq a b fun x => Real.cos_sq_add_sin_sq _, tendsto_scaled_sq a c fun x => ?_,
    tendsto_scaled_sq b d fun x => ?_⟩
  · rw [e, Real.cos_sub_pi_div_two]; exact Real.cos_sq_add_sin_sq _
  · rw [e, Real.sin_sub_pi_div_two, neg_sq]; exact Real.sin_sq_add_cos_sq _

/-! ### `x env J_ν(x) env Y_ν(x)` is bounded -/

theorem tendsto_mul_J_Y_zero (hν : 0 ≤ ν) : Tendsto (fun x => x * (besselJr ν x * besselYr ν x)) (𝓝[>] 0) (𝓝 0) := by
  have hx0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  rcases hν.eq_or_lt with rfl | hν'
  · have hY : Tendsto (fun x : ℝ => x * besselYr 0 x) (𝓝[>] 0) (𝓝 0) := by
      have h := dlmf_10_7_1.2
      obtain ⟨C, hC⟩ := h.isBigO.bound
      have hr : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := tendsto_ofReal_nhdsGT_nhdsNE
      have hlog : Tendsto (fun x : ℝ => |C| * (2 / π) * |x * Real.log x|) (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuous_mul_log.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        rw [Real.log_zero, mul_zero] at this
        simpa using this.abs.const_mul (|C| * (2 / π))
      refine squeeze_zero_norm' ?_ hlog
      filter_upwards [hr.eventually hC, self_mem_nhdsWithin] with x h1 hx
      have hx' : (0 : ℝ) < x := hx
      have h2 : |besselYr 0 x| ≤ |C| * (2 / π * |Real.log x|) := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [Complex.ofReal_zero]
        refine h1.trans ?_
        rw [← Complex.ofReal_log hx'.le, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Complex.norm_ofNat,
          Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
        gcongr; exact le_abs_self C
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hx']
      calc x * |besselYr 0 x| ≤ x * (|C| * (2 / π * |Real.log x|)) := by gcongr
        _ = _ := by ring
    refine squeeze_zero_norm (fun x => ?_) (by simpa using hY.abs)
    rw [Real.norm_eq_abs, ← mul_assoc, mul_right_comm, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_besselJr_le_one le_rfl x)).trans_eq (abs_mul _ _)
  · have hG : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by linarith)
    have h := (hx0.mul (tendsto_besselY_re_mul hν').abs).mul_const (Real.Gamma (ν + 1))⁻¹
    rw [zero_mul, zero_mul] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : (0 : ℝ) < x := hx
    have h1 := abs_besselJr_le hν hx'
    have hp : 0 < (x / 2) ^ ν := Real.rpow_pos_of_pos (by linarith) _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hx', abs_mul (besselY ν x).re, abs_of_pos hp]
    calc x * (|besselJr ν x| * |besselYr ν x|) ≤ x * ((x / 2) ^ ν / Real.Gamma (ν + 1) * |besselYr ν x|) := by gcongr
      _ = _ := by rw [besselYr]; ring

/-- `x env J_ν(x) env Y_ν(x) ≤ L`. -/
theorem exists_eJ_mul_eY_le (hν : 0 ≤ ν) : ∃ L : ℝ, 0 < L ∧ ∀ x, 0 < x → eJ ν x * eY ν x ≤ L / x := by
  have hp := Real.pi_pos
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hX := besselX_pos hν
  -- near `0`
  obtain ⟨a, ha, h0⟩ : ∃ a : ℝ, 0 < a ∧ ∀ x, 0 < x → x < a → x * (eJ ν x * eY ν x) ≤ 1 := by
    have h := (tendsto_mul_J_Y_zero hν).abs
    rw [abs_zero] at h
    have h1 := (h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).and (Ioo_mem_nhdsGT hX)
    obtain ⟨a, ha, h3⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
    refine ⟨a, ha, fun x hx hxa => ?_⟩
    obtain ⟨h4, h5⟩ := h3 ⟨hx, hxa⟩
    have hle : x ≤ besselX ν := h5.2.le
    have hJ := (eJ_eY_pos hν hx).1
    rw [eJ, envJ, ite_eq_left hle] at hJ
    have hJ' : 0 < besselJr ν x := pos_of_mul_pos_right hJ (by positivity)
    rw [abs_mul, abs_mul, abs_of_pos hx, abs_of_pos hJ'] at h4
    rw [eJ, eY, envJ, envY, ite_eq_left hle, ite_eq_left hle]
    have : x * (√2 * besselJr ν x * (√2 * |besselYr ν x|)) = 2 * (x * (besselJr ν x * |besselYr ν x|)) := by
      linear_combination x * besselJr ν x * |besselYr ν x| * h2
    rw [this]; linarith
  -- near `∞`
  obtain ⟨b, hb⟩ := eventually_atTop.1 ((tendsto_scaled_all ν).1.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num)))
  have hM : ∀ x, 0 < x → eJ ν x * eY ν x ≤ besselM ν x ^ 2 := fun x hx => by
    rw [(eJ_eY_eq hν hx).1, (eJ_eY_eq hν hx).2]
    have hs := Real.sin_sq_add_cos_sq (besselPh ν x)
    have : √2 * besselM ν x * Real.cos (besselPh ν x) * -(√2 * besselM ν x * Real.sin (besselPh ν x)) =
        besselM ν x ^ 2 * (-2 * Real.cos (besselPh ν x) * Real.sin (besselPh ν x)) := by
      linear_combination -(besselM ν x ^ 2 * Real.cos (besselPh ν x) * Real.sin (besselPh ν x)) * h2
    rw [this]
    refine mul_le_of_le_one_right (sq_nonneg _) ?_
    nlinarith [sq_nonneg (Real.cos (besselPh ν x) + Real.sin (besselPh ν x))]
  obtain ⟨cJ, cY⟩ := continuousOn_eJ_eY hν
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b)
    ((continuousOn_id.mul (cJ.mul cY)).mono fun x hx => ha.trans_le hx.1)
  refine ⟨max 1 (max (4 / π) B), by positivity, fun x hx => ?_⟩
  rw [le_div_iff₀ hx, mul_comm]
  rcases lt_or_ge x a with h | h
  · exact (h0 x hx h).trans (le_max_left _ _)
  rcases le_or_gt x b with h' | h'
  · exact ((le_abs_self _).trans (hB x ⟨h, h'⟩)).trans ((le_max_right _ _).trans (le_max_right _ _))
  · have h1 := hb x h'.le
    rw [← besselM_sq] at h1
    refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
    rw [le_div_iff₀ hp]
    have := mul_le_mul_of_nonneg_left (hM x hx) (mul_pos hx hp).le
    linarith

/-! ### Decomposition of errors -/

/-- `e = Fη₁ − xF₁η₂` when `env ≤ c(|F| + x|F₁|)`. -/
theorem exists_decomp_of_le {F F₁ E c K e x : ℝ} (hE : 0 < E) (hc : 0 ≤ c) (h : E ≤ c * (|F| + x * |F₁|)) (he : |e| ≤ K * E) :
    ∃ η₁ η₂ : ℝ, e = F * η₁ - x * F₁ * η₂ ∧ |η₁| ≤ c * K ∧ |η₂| ≤ c * K := by
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((abs_nonneg e).trans he) hE
  have hD : 0 < |F| + x * |F₁| := by
    by_contra h0
    have := mul_nonpos_of_nonneg_of_nonpos hc (not_lt.1 h0)
    linarith
  have hq : |e / (|F| + x * |F₁|)| ≤ c * K := by
    rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]
    calc |e| ≤ K * E := he
      _ ≤ K * (c * (|F| + x * |F₁|)) := by gcongr
      _ = _ := by ring
  have hs (y : ℝ) : ∃ s : ℝ, y * s = |y| ∧ |s| ≤ 1 := by
    rcases abs_cases y with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact ⟨1, by rw [h1, mul_one], by simp⟩
    · exact ⟨-1, by rw [h1]; ring, by simp⟩
  obtain ⟨s, s1, s2⟩ := hs F
  obtain ⟨t, t1, t2⟩ := hs F₁
  have hb (r : ℝ) (hr : |r| ≤ 1) : |r * (e / (|F| + x * |F₁|))| ≤ c * K := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hr).trans hq
  refine ⟨s * (e / (|F| + x * |F₁|)), -(t * (e / (|F| + x * |F₁|))), ?_, hb s s2, by rw [abs_neg]; exact hb t t2⟩
  have : F * (s * (e / (|F| + x * |F₁|))) - x * F₁ * -(t * (e / (|F| + x * |F₁|))) =
      (F * s + x * (F₁ * t)) * (e / (|F| + x * |F₁|)) := by ring
  rw [this, s1, t1, mul_div_cancel₀ _ hD.ne']

/-- `M_ν ≤ c(|F| + x|F₁|)` on `[X, ∞)`, when `F`, `F₁` have no common zero and `½πx(F² + F₁²) → 1`. -/
theorem exists_besselM_le (ν : ℝ) {F F₁ : ℝ → ℝ} {X : ℝ} (hX : 0 < X) (hF : ContinuousOn F (Ioi 0)) (hF₁ : ContinuousOn F₁ (Ioi 0))
    (h0 : ∀ x, 0 < x → ¬(F x = 0 ∧ F₁ x = 0)) (hl : Tendsto (fun x => π / 2 * x * (F x ^ 2 + F₁ x ^ 2)) atTop (𝓝 1)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x, X ≤ x → besselM ν x ≤ c * (|F x| + x * |F₁ x|) := by
  have hp := Real.pi_pos
  have hS : ∀ x, 0 < x → 0 < F x ^ 2 + F₁ x ^ 2 := fun x hx => by
    rcases eq_or_ne (F x) 0 with h | h
    · have := fun h' => h0 x hx ⟨h, h'⟩
      positivity
    · positivity
  -- `M² ≤ c₁(F² + F₁²)`
  obtain ⟨c₁, hc₁, h1⟩ : ∃ c₁ : ℝ, 0 ≤ c₁ ∧ ∀ x, X ≤ x → besselM ν x ^ 2 ≤ c₁ * (F x ^ 2 + F₁ x ^ 2) := by
    obtain ⟨b, hb⟩ := eventually_atTop.1 (((tendsto_scaled_all ν).1.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))).and
      (hl.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))))
    have hsub : Icc X b ⊆ Ioi 0 := fun x hx => hX.trans_le hx.1
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc X b)
      ((((continuousOn_besselM ν).pow 2).div ((hF.pow 2).add (hF₁.pow 2)) fun _ hx => (hS _ hx).ne').mono hsub)
    refine ⟨max 4 B, by positivity, fun x hx => ?_⟩
    have hx0 := hX.trans_le hx
    have hSx := hS x hx0
    rcases le_or_gt x b with h | h
    · have := (le_abs_self _).trans (hB x ⟨hx, h⟩)
      simp only [Pi.div_apply, Pi.pow_apply, Pi.add_apply] at this
      rw [div_le_iff₀ hSx] at this
      exact this.trans (by gcongr; exact le_max_right _ _)
    · obtain ⟨h2, h3⟩ := hb x h.le
      rw [← besselM_sq] at h2
      have h4 : π / 2 * x * besselM ν x ^ 2 ≤ π / 2 * x * (4 * (F x ^ 2 + F₁ x ^ 2)) := by linarith
      exact (le_of_mul_le_mul_left h4 (by positivity)).trans (by gcongr; exact le_max_left _ _)
  refine ⟨√(c₁ * (1 + 1 / X ^ 2)), Real.sqrt_nonneg _, fun x hx => ?_⟩
  have hx0 := hX.trans_le hx
  have hM := besselM_pos ν hx0
  refine le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine (h1 x hx).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc₁
  have h5 : F₁ x ^ 2 ≤ 1 / X ^ 2 * (x * |F₁ x|) ^ 2 := by
    rw [mul_pow, sq_abs, one_div, ← mul_assoc]
    refine le_mul_of_one_le_left (sq_nonneg _) ?_
    rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), one_mul]; gcongr
  have h6 : F x ^ 2 = |F x| ^ 2 := (sq_abs _).symm
  have h7 : 0 ≤ |F x| := abs_nonneg _
  have h8 : 0 ≤ x * |F₁ x| := by positivity
  have h9 : 0 ≤ 1 / X ^ 2 := by positivity
  calc F x ^ 2 + F₁ x ^ 2 ≤ |F x| ^ 2 + 1 / X ^ 2 * (x * |F₁ x|) ^ 2 := by rw [h6]; gcongr
    _ ≤ (|F x| + x * |F₁ x|) ^ 2 + 1 / X ^ 2 * (|F x| + x * |F₁ x|) ^ 2 := by gcongr <;> linarith
    _ = _ := by ring

theorem besselJrD_eq (ν : ℝ) {x : ℝ} (hx : 0 < x) : besselJrD ν x = ν / x * besselJr ν x - besselJr (ν + 1) x ∧
    besselYrD ν x = ν / x * besselYr ν x - besselYr (ν + 1) x := by
  have h1 := hasDerivAt_cylR ν 0 hx
  have h2 := hasDerivAt_cylR ν (1 / 2) hx
  rw [cylR_zero, cylR_zero, show cylR ν 0 = besselJr ν from funext (cylR_zero ν)] at h1
  rw [cylR_half, cylR_half, show cylR ν (1 / 2) = besselYr ν from funext (cylR_half ν)] at h2
  exact ⟨(hasDerivAt_besselJr ν hx).unique h1, (hasDerivAt_besselYr ν hx).unique h2⟩

theorem not_common_zero (ν : ℝ) {x : ℝ} (hx : 0 < x) : ¬(besselJr ν x = 0 ∧ besselJr (ν + 1) x = 0) ∧
    ¬(besselYr ν x = 0 ∧ besselYr (ν + 1) x = 0) := by
  have hw := besselJr_wronskian ν hx
  obtain ⟨a, b⟩ := besselJrD_eq ν hx
  have hpos : 2 / (π * x) ≠ 0 := by have := Real.pi_pos; positivity
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1, h2] at a
    rw [h1, a] at hw
    exact hpos (by rw [← hw]; ring)
  · rintro ⟨h1, h2⟩
    rw [h1, h2] at b
    rw [h1, b] at hw
    exact hpos (by rw [← hw]; ring)

/-- An error `≤ K env J_ν(x)`, resp. `≤ K env Y_ν(x)`, in the form of 2.8.29, 2.8.30. -/
theorem exists_decomp_J_Y (hν : 0 ≤ ν) : ∃ c : ℝ, 0 ≤ c ∧ ∀ x K e : ℝ, 0 < x →
    (|e| ≤ K * eJ ν x → ∃ η₁ η₂ : ℝ, e = besselJr ν x * η₁ - x * besselJr (ν + 1) x * η₂ ∧ |η₁| ≤ c * K ∧ |η₂| ≤ c * K) ∧
    (|e| ≤ K * eY ν x → ∃ η₁ η₂ : ℝ, e = besselYr ν x * η₁ - x * besselYr (ν + 1) x * η₂ ∧ |η₁| ≤ c * K ∧ |η₂| ≤ c * K) := by
  have hX := besselX_pos hν
  obtain ⟨c₁, h1, h1'⟩ := exists_besselM_le ν hX (continuousOn_besselJr' ν) (continuousOn_besselJr' (ν + 1))
    (fun x hx => (not_common_zero ν hx).1) (tendsto_scaled_all ν).2.1
  obtain ⟨c₂, h2, h2'⟩ := exists_besselM_le ν hX (continuousOn_besselYr' ν) (continuousOn_besselYr' (ν + 1))
    (fun x hx => (not_common_zero ν hx).2) (tendsto_scaled_all ν).2.2
  refine ⟨√2 + c₁ + c₂, by positivity, fun x K e hx => ?_⟩
  obtain ⟨p1, p2⟩ := eJ_eY_pos hν hx
  have key (F F₁ E c : ℝ) (hle : c ≤ √2 + c₁ + c₂) (h : E ≤ c * (|F| + x * |F₁|)) : E ≤ (√2 + c₁ + c₂) * (|F| + x * |F₁|) :=
    h.trans (mul_le_mul_of_nonneg_right hle (by positivity))
  have hs : 0 ≤ √2 := Real.sqrt_nonneg 2
  constructor
  · refine exists_decomp_of_le p1 (by positivity) ?_
    rcases le_or_gt x (besselX ν) with h | h
    · refine key _ _ _ √2 (by linarith) ?_
      rw [eJ, envJ, ite_eq_left h]
      gcongr
      exact (le_abs_self _).trans (le_add_of_nonneg_right (by positivity))
    · refine key _ _ _ c₁ (by linarith) ?_
      rw [eJ, envJ, ite_eq_right (not_le.2 h)]; exact h1' x h.le
  · refine exists_decomp_of_le p2 (by positivity) ?_
    rcases le_or_gt x (besselX ν) with h | h
    · refine key _ _ _ √2 (by linarith) ?_
      rw [eY, envY, ite_eq_left h]
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    · refine key _ _ _ c₂ (by linarith) ?_
      rw [eY, envY, ite_eq_right (not_le.2 h)]; exact h2' x h.le

end Azurite.DLMF
