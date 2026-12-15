/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12Bounds

@[expose] public section

/-!
# DLMF §8.12: `η` on the positive real axis

Real-variable facts for the proof of 8.12.7: for `λ > 0`, `η` is real (`etaR`) with derivative
`dη/dλ > 0` (`etaDR`), `η η′ = 1 − 1/λ` and `η′ h₀ = 1/λ` (`h₀ = η/(λ − 1)`, `h0R`);
`η → −∞` as `λ → 0+` and `η → ∞` as `λ → ∞`; the Gaussian factor
`e^{−aη²/2} = e^{−a(λ − 1 − ln λ)}` (`gaussR`) and its derivative; `|h₀| ≤ 2 + 2|η|`.
-/

open Complex Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-- `η(λ)` for real `λ > 0`. -/
noncomputable def etaR (t : ℝ) : ℝ := (etaFun t).re

/-- `dη/dλ` for real `λ > 0`. -/
noncomputable def etaDR (t : ℝ) : ℝ := (deriv etaFun t).re

/-- `h₀ = η/(λ − 1)` for real `λ > 0`. -/
noncomputable def h0R (t : ℝ) : ℝ := (etaH0 t).re

theorem etaFun_ofReal_eq {t : ℝ} (ht : 0 < t) : etaFun t = (etaR t : ℂ) := by
  obtain ⟨p, -, -, he⟩ := etaFun_ofReal ht
  rw [etaR, he, ofReal_re]

theorem deriv_etaFun_ofReal' {t : ℝ} (ht : 0 < t) : deriv etaFun t = (etaDR t : ℂ) := by
  obtain ⟨d, -, hd⟩ := deriv_etaFun_ofReal ht
  rw [etaDR, hd, ofReal_re]

theorem etaDR_pos {t : ℝ} (ht : 0 < t) : 0 < etaDR t := by
  obtain ⟨d, hd, hdt⟩ := deriv_etaFun_ofReal ht
  rw [etaDR, hdt, ofReal_re]; exact hd

theorem etaH0_ofReal {t : ℝ} (ht : 0 < t) : etaH0 t = (h0R t : ℂ) := by
  obtain ⟨p, -, hp, -⟩ := etaFun_ofReal ht
  rw [h0R, hp, ofReal_re]

theorem h0R_pos {t : ℝ} (ht : 0 < t) : 0 < h0R t := by
  obtain ⟨p, hp, hpt, -⟩ := etaFun_ofReal ht
  rw [h0R, hpt, ofReal_re]; exact hp

theorem etaR_eq {t : ℝ} (ht : 0 < t) : etaR t = (t - 1) * h0R t := by
  have h := etaFun_eq (t : ℂ)
  rw [etaFun_ofReal_eq ht, etaH0_ofReal ht] at h
  exact_mod_cast h

theorem etaR_sq {t : ℝ} (ht : 0 < t) : etaR t ^ 2 = 2 * (t - 1 - Real.log t) := by
  have h := etaFun_sq (t : ℂ)
  rw [etaFun_ofReal_eq ht, etaP, ← ofReal_log ht.le] at h
  exact_mod_cast h

theorem etaR_nonpos {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) : etaR t ≤ 0 := by
  rw [etaR_eq ht]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (h0R_pos ht).le

theorem etaR_nonneg {t : ℝ} (ht : 0 < t) (h1 : 1 ≤ t) : 0 ≤ etaR t := by
  rw [etaR_eq ht]; exact mul_nonneg (by linarith) (h0R_pos ht).le

theorem hasDerivAt_etaR {t : ℝ} (ht : 0 < t) : HasDerivAt etaR (etaDR t) t :=
  (hasDerivAt_etaFun (ofReal_mem_etaDom ht)).real_of_complex

/-- `η η′ = 1 − 1/λ`. -/
theorem etaR_mul_etaDR {t : ℝ} (ht : 0 < t) : etaR t * etaDR t = 1 - 1 / t := by
  by_cases h1 : t = 1
  · subst h1; rw [etaR_eq one_pos]; ring
  · have hd := deriv_etaFun_of_ne (ofReal_mem_etaDom ht) (by exact_mod_cast h1)
    rw [deriv_etaFun_ofReal' ht, etaFun_ofReal_eq ht] at hd
    have hη : etaR t ≠ 0 := by
      rw [etaR_eq ht]
      exact mul_ne_zero (sub_ne_zero.mpr h1) (h0R_pos ht).ne'
    have hd' : etaDR t = (t - 1) / (t * etaR t) := by exact_mod_cast hd
    rw [hd']
    field_simp

/-- `η′ h₀ = 1/λ`. -/
theorem etaDR_mul_h0R {t : ℝ} (ht : 0 < t) : etaDR t * h0R t = 1 / t := by
  by_cases h1 : t = 1
  · subst h1
    have hd := deriv_etaFun_one
    have hh := etaH0_one
    rw [← ofReal_one, deriv_etaFun_ofReal' one_pos] at hd
    rw [← ofReal_one, etaH0_ofReal one_pos] at hh
    have hd' : etaDR 1 = 1 := by exact_mod_cast hd
    have hh' : h0R 1 = 1 := by exact_mod_cast hh
    rw [hd', hh']; norm_num
  · have hs : t - 1 ≠ 0 := sub_ne_zero.mpr h1
    have h := etaR_mul_etaDR ht
    rw [etaR_eq ht] at h
    have : (t - 1) * (etaDR t * h0R t) = (t - 1) * (1 / t) := by
      rw [show 1 - 1 / t = (t - 1) * (1 / t) by field_simp] at h
      linear_combination h
    exact mul_left_cancel₀ hs this

/-- `e^{−aη²/2} = e^{−a(λ − 1 − ln λ)}`. -/
noncomputable def gaussR (a t : ℝ) : ℝ := Real.exp (-a * (t - 1 - Real.log t))

theorem gaussR_pos (a t : ℝ) : 0 < gaussR a t := Real.exp_pos _

theorem gaussR_eq {a t : ℝ} (ht : 0 < t) : gaussR a t = Real.exp (-a * etaR t ^ 2 / 2) := by
  rw [gaussR, etaR_sq ht]; ring_nf

theorem gaussR_one (a : ℝ) : gaussR a 1 = 1 := by simp [gaussR]

theorem hasDerivAt_gaussR (a : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (gaussR a) (-a * (etaR t * etaDR t) * gaussR a t) t := by
  have h := ((((hasDerivAt_id' (x := t)).sub_const 1).sub (Real.hasDerivAt_log ht.ne')).const_mul
    (-a)).exp
  rw [etaR_mul_etaDR ht]
  have hf : gaussR a = fun x => Real.exp (-a * (((fun x : ℝ => x - 1) - Real.log) x)) := by
    funext x; simp [gaussR]
  rw [hf]
  convert h using 1
  simp only [Pi.sub_apply, one_div]
  ring

/-! ### Limits -/

theorem tendsto_sub_one_sub_log_zero :
    Tendsto (fun t : ℝ => t - 1 - Real.log t) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun t : ℝ => -Real.log t) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have h2 : Tendsto (fun t : ℝ => t - 1) (𝓝[>] 0) (𝓝 (0 - 1)) :=
    ((continuous_id.sub continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
  have := h2.add_atTop h1
  refine this.congr fun t => ?_
  ring

theorem tendsto_sub_one_sub_log_atTop :
    Tendsto (fun t : ℝ => t - 1 - Real.log t) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 8))
  filter_upwards [eventually_ge_atTop 2] with t ht
  have := (etaSq_bounds_large ht).1
  dsimp only [id]
  linarith

theorem tendsto_etaR_zero : Tendsto etaR (𝓝[>] 0) atBot := by
  have hsq : Tendsto (fun t => Real.sqrt (2 * (t - 1 - Real.log t))) (𝓝[>] 0) atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_sub_one_sub_log_zero.const_mul_atTop (by norm_num))
  have hneg : Tendsto (fun t => -etaR t) (𝓝[>] 0) atTop := by
    refine hsq.congr' ?_
    filter_upwards [self_mem_nhdsWithin, (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))]
      with t ht ht1
    rw [← etaR_sq ht, Real.sqrt_sq_eq_abs, abs_of_nonpos (etaR_nonpos ht ht1.2.le)]
  have := tendsto_neg_atTop_atBot.comp hneg
  simpa [Function.comp_def] using this

theorem tendsto_etaR_atTop : Tendsto etaR atTop atTop := by
  have hsq : Tendsto (fun t => Real.sqrt (2 * (t - 1 - Real.log t))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_sub_one_sub_log_atTop.const_mul_atTop (by norm_num))
  refine hsq.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  rw [← etaR_sq (by linarith), Real.sqrt_sq (etaR_nonneg (by linarith) ht)]

theorem tendsto_gaussR_zero {a : ℝ} (ha : 0 < a) : Tendsto (gaussR a) (𝓝[>] 0) (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    (by simpa [neg_mul, Function.comp_def] using
      tendsto_neg_atTop_atBot.comp (tendsto_sub_one_sub_log_zero.const_mul_atTop ha))

theorem tendsto_gaussR_atTop {a : ℝ} (ha : 0 < a) : Tendsto (gaussR a) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    (by simpa [neg_mul, Function.comp_def] using
      tendsto_neg_atTop_atBot.comp (tendsto_sub_one_sub_log_atTop.const_mul_atTop ha))

/-- `|h₀| ≤ C (1 + |η|)` on `λ > 0`. -/
theorem h0R_bound : ∃ C, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → |h0R t| ≤ C * (1 + |etaR t|) := by
  have hcont : ContinuousOn (fun t : ℝ => etaH0 t) (Icc (1 / 2) 2) := by
    refine (differentiableOn_etaH0.continuousOn).comp Complex.continuous_ofReal.continuousOn
      fun t ht => ?_
    exact ofReal_mem_etaDom (by linarith [ht.1])
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max B 2, le_max_of_le_right (by norm_num), fun t ht => ?_⟩
  have h1 : 0 ≤ |etaR t| := abs_nonneg _
  by_cases hmid : t ∈ Icc (1 / 2 : ℝ) 2
  · have := hB t hmid
    rw [etaH0_ofReal ht, Complex.norm_real, Real.norm_eq_abs] at this
    calc |h0R t| ≤ B := this
      _ ≤ max B 2 := le_max_left _ _
      _ ≤ max B 2 * (1 + |etaR t|) :=
          le_mul_of_one_le_right (le_max_of_le_right (by norm_num)) (by linarith)
  · simp only [mem_Icc, not_and_or, not_le] at hmid
    have hh := etaR_eq ht
    have hp := h0R_pos ht
    rw [abs_of_pos hp]
    rcases hmid with h | h
    · -- `λ < 1/2`: `h₀ = η/(λ − 1)`, `|λ − 1| ≥ 1/2`
      have : h0R t ≤ 2 * |etaR t| := by
        rw [hh, abs_mul, abs_of_neg (by linarith : t - 1 < 0), abs_of_pos hp]
        nlinarith
      nlinarith [le_max_right B 2]
    · -- `λ > 2`: `h₀² = η²/(λ − 1)² ≤ 2λ/(λ²/4) ≤ 4`
      have hsq := etaR_sq ht
      have hb := (etaSq_bounds_large h.le).2
      have h4 : h0R t ^ 2 ≤ 4 := by
        have : (t - 1) ^ 2 * h0R t ^ 2 ≤ 2 * t := by
          rw [← mul_pow, ← hh, hsq]; exact hb
        nlinarith
      have : h0R t ≤ 2 := by nlinarith
      nlinarith [le_max_right B 2]

end Azurite.DLMF
