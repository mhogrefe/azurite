/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22Orth
public import Azurite.Texts.DLMF.Chapter10.Section17Derivs
public import Azurite.Texts.DLMF.Chapter10.Section9Schlafli
public import Azurite.Texts.DLMF.Chapter10.Section2Nu

@[expose] public section

/-!
# DLMF 10.22.55: orthogonality of `J_{ν+2ℓ+1}` on `(0, ∞)` with weight `1/t`

For `ℜ(μ + ρ) > 0`, `μ ≠ ρ`, the antiderivative 10.22.6 and the asymptotics 10.7.8 give
`∫₀^∞ J_μ(t)J_ρ(t)dt/t = (2/π) sin(½(μ − ρ)π)/(μ² − ρ²)` (`integral_inv_mul_besselJ_mul`).
Letting `ρ → μ` gives `∫₀^∞ J_μ(t)²dt/t = 1/(2μ)` (`integral_inv_mul_besselJ_sq`, `ℜμ > 0`); the
dominating function `B|J_μ(t)|/t` comes from Schläfli's integral 10.9.6, which bounds `J_ρ` on
`(0, ∞)` uniformly in `ρ`. **10.22.55** is the case `μ − ρ = 2(ℓ − m)`.
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### Decay at infinity -/

/-- `√(π/2) x^{1/2}J_μ(x)`, the amplitude-normalized Bessel function. -/
noncomputable def besselJAmp (μ : ℂ) (x : ℝ) : ℂ :=
  ((√(π / 2) : ℝ) : ℂ) * (x : ℂ) ^ (1 / 2 : ℂ) * besselJ μ x

theorem tendsto_besselJAmp_sub (μ : ℂ) :
    Tendsto (fun x : ℝ => besselJAmp μ x - Complex.cos (hankelOmega μ x)) atTop (𝓝 0) := by
  have h := (dlmf_10_7_8 μ).1.mul_const (Real.exp |μ.im|)
  rw [zero_mul] at h
  refine tendsto_zero_iff_norm_tendsto_zero.2 (h.congr fun x => ?_)
  rw [div_mul_cancel₀ _ (Real.exp_pos _).ne', besselJAmp]

/-- `xJ_μ(x)J_ρ(x) = (2/π)·(amplitudes)`. -/
theorem mul_besselJ_mul_eq_amp (μ ρ : ℂ) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) * (besselJ μ x * besselJ ρ x) = 2 / π * (besselJAmp μ x * besselJAmp ρ x) := by
  have h1 : (x : ℂ) ^ (1 / 2 : ℂ) * (x : ℂ) ^ (1 / 2 : ℂ) = x := by
    rw [← cpow_add _ _ (ofReal_ne_zero.2 hx.ne')]; norm_num
  have h2 : ((√(π / 2) : ℝ) : ℂ) * ((√(π / 2) : ℝ) : ℂ) = π / 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  calc (x : ℂ) * (besselJ μ x * besselJ ρ x) =
        2 / π * (π / 2) * x * (besselJ μ x * besselJ ρ x) := by field_simp
    _ = 2 / π * (((√(π / 2) : ℝ) : ℂ) * ((√(π / 2) : ℝ) : ℂ)) *
          ((x : ℂ) ^ (1 / 2 : ℂ) * (x : ℂ) ^ (1 / 2 : ℂ)) * (besselJ μ x * besselJ ρ x) := by
        rw [h1, h2]
    _ = _ := by simp only [besselJAmp]; ring

/-- `‖J_μ(t)‖ ≤ Kt^{−1/2}` for `t ≥ 1`. -/
theorem exists_norm_besselJ_le_rpow (μ : ℂ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 1 ≤ t →
    ‖besselJ μ (t : ℂ)‖ ≤ K * t ^ (-(1 / 2) : ℝ) := by
  have h1 : ∀ᶠ x : ℝ in atTop, ‖besselJAmp μ x - Complex.cos (hankelOmega μ x)‖ < 1 :=
    (tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_besselJAmp_sub μ)).eventually_lt_const one_pos
  obtain ⟨T, hT⟩ := eventually_atTop.1 h1
  set K := 1 + Real.exp (π / 2 * |μ.im|) with hK
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := max T 1)).exists_bound_of_continuousOn
    (f := fun t : ℝ => besselJ μ (t : ℂ)) (fun t ht =>
      (continuousAt_besselJ_ofReal μ (one_pos.trans_le ht.1)).continuousWithinAt)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 ⟨le_rfl, le_max_right _ _⟩)
  have hsq : 1 ≤ √(π / 2) := by
    rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]
  refine ⟨K + M * (max T 1) ^ (1 / 2 : ℝ), by positivity, fun t ht => ?_⟩
  have ht0 : 0 < t := one_pos.trans_le ht
  have hpos : 0 < t ^ (1 / 2 : ℝ) := by positivity
  rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv, le_div_iff₀ hpos]
  rcases le_total t (max T 1) with h | h
  · have h2 : t ^ (1 / 2 : ℝ) ≤ (max T 1) ^ (1 / 2 : ℝ) := by gcongr
    calc _ ≤ M * (max T 1) ^ (1 / 2 : ℝ) := by gcongr; exact hM t ⟨ht, h⟩
      _ ≤ _ := by have : 0 ≤ K := by positivity
                  linarith
  · have h2 : ‖besselJAmp μ t‖ ≤ K := by
      have a := hT t ((le_max_left _ _).trans h)
      have b := (norm_sin_cos_omega_le μ t).2
      have c := norm_add_le (besselJAmp μ t - Complex.cos (hankelOmega μ t))
        (Complex.cos (hankelOmega μ t))
      rw [sub_add_cancel] at c
      linarith
    have h3 : ‖besselJAmp μ t‖ = √(π / 2) * t ^ (1 / 2 : ℝ) * ‖besselJ μ t‖ := by
      rw [besselJAmp, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (by positivity),
        norm_cpow_eq_rpow_re_of_pos ht0]
      norm_num
    rw [h3] at h2
    have h4 : 0 ≤ t ^ (1 / 2 : ℝ) * ‖besselJ μ t‖ := by positivity
    have h5 : 0 ≤ M * (max T 1) ^ (1 / 2 : ℝ) := by positivity
    nlinarith

theorem tendsto_besselJ_ofReal_atTop (μ : ℂ) :
    Tendsto (fun t : ℝ => besselJ μ (t : ℂ)) atTop (𝓝 0) := by
  obtain ⟨K, -, hK⟩ := exists_norm_besselJ_le_rpow μ
  refine squeeze_zero_norm' (a := fun t : ℝ => K * t ^ (-(1 / 2) : ℝ)) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with t ht using hK t ht
  · simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul K

/-! ### Integrability -/

theorem continuousOn_inv_mul_besselJ_mul (μ ρ : ℂ) :
    ContinuousOn (fun t : ℝ => (t : ℂ)⁻¹ * besselJ μ t * besselJ ρ t) (Ioi 0) := fun _ ht =>
  (((continuous_ofReal.continuousAt.inv₀ (ofReal_ne_zero.2 (ne_of_gt ht))).mul
    (continuousAt_besselJ_ofReal μ ht)).mul (continuousAt_besselJ_ofReal ρ ht)).continuousWithinAt

/-- `t⁻¹J_μ(t)J_ρ(t)` is integrable on `(0, ∞)` for `ℜ(μ + ρ) > 0`. -/
theorem integrableOn_inv_mul_besselJ_mul {μ ρ : ℂ} (h : 0 < (μ + ρ).re) :
    IntegrableOn (fun t : ℝ => (t : ℂ)⁻¹ * besselJ μ t * besselJ ρ t) (Ioi 0) := by
  rw [add_re] at h
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · obtain ⟨C, hC0, hC⟩ := exists_norm_besselJ_mul_mul_le μ ρ one_pos one_pos
    have hg : IntegrableOn (fun t : ℝ => C * t ^ (μ.re + ρ.re - 1)) (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
    refine Integrable.mono' hg (((continuousOn_inv_mul_besselJ_mul μ ρ).mono
      Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 := ht.1.le
    have := hC t ht
    simp only [ofReal_one, one_mul] at this
    rw [mul_assoc, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg ht0,
      Real.rpow_sub_one ht.1.ne']
    calc _ ≤ t⁻¹ * (C * t ^ (μ.re + ρ.re)) := by gcongr
      _ = _ := by ring
  · obtain ⟨K, hK0, hK⟩ := exists_norm_besselJ_le_rpow μ
    obtain ⟨L, hL0, hL⟩ := exists_norm_besselJ_le_rpow ρ
    have hg : IntegrableOn (fun t : ℝ => K * L * t ^ (-2 : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul _
    refine Integrable.mono' hg (((continuousOn_inv_mul_besselJ_mul μ ρ).mono
      (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := one_pos.trans ht
    rw [mul_assoc, norm_mul, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg ht0.le]
    have e : t ^ (-2 : ℝ) = t⁻¹ * (t ^ (-(1 / 2) : ℝ) * t ^ (-(1 / 2) : ℝ)) := by
      rw [← Real.rpow_add ht0, ← Real.rpow_neg_one, ← Real.rpow_add ht0]; norm_num
    calc _ ≤ t⁻¹ * ((K * t ^ (-(1 / 2) : ℝ)) * (L * t ^ (-(1 / 2) : ℝ))) := by
          gcongr
          · exact hK t ht.le
          · exact hL t ht.le
      _ = _ := by rw [e]; ring

/-! ### Distinct orders -/

theorem tendsto_mul_sub_mul {u v c d : ℝ → ℂ} {K L : ℝ}
    (hu : Tendsto (fun x => u x - c x) atTop (𝓝 0)) (hv : Tendsto (fun x => v x - d x) atTop (𝓝 0))
    (hc : ∀ x, ‖c x‖ ≤ K) (hd : ∀ x, ‖d x‖ ≤ L) :
    Tendsto (fun x => u x * v x - c x * d x) atTop (𝓝 0) := by
  have hu' := tendsto_zero_iff_norm_tendsto_zero.1 hu
  have hv' := tendsto_zero_iff_norm_tendsto_zero.1 hv
  refine squeeze_zero_norm (a := fun x => ‖u x - c x‖ * ‖v x - d x‖ + K * ‖v x - d x‖ +
    L * ‖u x - c x‖) (fun x => ?_) ?_
  · have h1 : ‖c x * (v x - d x)‖ ≤ K * ‖v x - d x‖ := by
      rw [norm_mul]; gcongr; exact hc x
    have h2 : ‖d x * (u x - c x)‖ ≤ L * ‖u x - c x‖ := by
      rw [norm_mul]; gcongr; exact hd x
    calc _ = ‖(u x - c x) * (v x - d x) + c x * (v x - d x) + d x * (u x - c x)‖ := by ring_nf
      _ ≤ _ := (norm_add₃_le).trans (by rw [norm_mul]; linarith)
  · simpa using ((hu'.mul hv').add (hv'.const_mul K)).add (hu'.const_mul L)

theorem cos_hankelOmega_add_one (μ x : ℂ) :
    Complex.cos (hankelOmega (μ + 1) x) = Complex.sin (hankelOmega μ x) := by
  rw [← Complex.cos_sub_pi_div_two]; congr 1; simp only [hankelOmega]; ring

/-- `x(J_{μ+1}(x)J_ρ(x) − J_μ(x)J_{ρ+1}(x)) → −(2/π) sin(½(μ − ρ)π)`. -/
theorem tendsto_mul_besselJ_cross (μ ρ : ℂ) :
    Tendsto (fun x : ℝ => (x : ℂ) * (besselJ (μ + 1) x * besselJ ρ x -
      besselJ μ x * besselJ (ρ + 1) x)) atTop
      (𝓝 (-(2 / π * Complex.sin ((μ - ρ) * π / 2)))) := by
  have bd := fun (ν : ℂ) (x : ℝ) => (norm_sin_cos_omega_le ν x).2
  have h1 := tendsto_mul_sub_mul (tendsto_besselJAmp_sub (μ + 1)) (tendsto_besselJAmp_sub ρ)
    (bd _) (bd _)
  have h2 := tendsto_mul_sub_mul (tendsto_besselJAmp_sub μ) (tendsto_besselJAmp_sub (ρ + 1))
    (bd _) (bd _)
  have h3 := ((h1.sub h2).const_mul (2 / π : ℂ)).add_const
    (-(2 / π * Complex.sin ((μ - ρ) * π / 2)))
  rw [sub_zero, mul_zero, zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have e : Complex.sin (hankelOmega μ x) * Complex.cos (hankelOmega ρ x) -
      Complex.cos (hankelOmega μ x) * Complex.sin (hankelOmega ρ x) =
      -Complex.sin ((μ - ρ) * π / 2) := by
    rw [← Complex.sin_sub, ← Complex.sin_neg]; congr 1; simp only [hankelOmega]; ring
  rw [cos_hankelOmega_add_one, cos_hankelOmega_add_one, mul_sub (x : ℂ),
    mul_besselJ_mul_eq_amp _ _ hx, mul_besselJ_mul_eq_amp _ _ hx]
  linear_combination (-(2 / π : ℂ)) * e

/-- `∫₀^∞ J_μ(t)J_ρ(t)dt/t = (2/π) sin(½(μ − ρ)π)/(μ² − ρ²)` for `ℜ(μ + ρ) > 0`, `μ ≠ ρ`. -/
theorem integral_inv_mul_besselJ_mul {μ ρ : ℂ} (h : 0 < (μ + ρ).re) (hne : μ ≠ ρ) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ)⁻¹ * besselJ μ t * besselJ ρ t =
      2 / π * Complex.sin ((μ - ρ) * π / 2) / (μ ^ 2 - ρ ^ 2) := by
  have hs : μ + ρ ≠ 0 := by intro e; rw [e, zero_re] at h; exact lt_irrefl _ h
  have hq : μ ^ 2 - ρ ^ 2 ≠ 0 := by
    rw [show μ ^ 2 - ρ ^ 2 = (μ + ρ) * (μ - ρ) by ring]; exact mul_ne_zero hs (sub_ne_zero.2 hne)
  set F : ℝ → ℂ := fun t => -(t : ℂ) * (besselJ (μ + 1) t * besselJ ρ t -
    besselJ μ t * besselJ (ρ + 1) t) / (μ ^ 2 - ρ ^ 2) + besselJ μ t * besselJ ρ t / (μ + ρ) with hF
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt F ((t : ℂ)⁻¹ * besselJ μ t * besselJ ρ t) t := by
    intro t ht
    have h := (dlmf_10_22_6 1 0 1 0 μ ρ 1 (z := (t : ℂ)) hq
      (by rw [one_mul]; exact Complex.ofReal_mem_slitPlane.2 ht)).comp_ofReal
    simp only [← cylinderC_besselJ, one_mul] at h
    exact h.congr_deriv (by ring)
  have hF0 : F 0 = 0 := by
    have : besselJ μ 0 * besselJ ρ 0 = 0 := by
      by_cases hm : μ = 0
      · rw [besselJ_zero_arg (μ := ρ) (by rintro rfl; exact hne hm), mul_zero]
      · rw [besselJ_zero_arg hm, zero_mul]
    simp only [hF, ofReal_zero, this]; simp
  have hc : ContinuousWithinAt F (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, hF0]
    rw [add_re] at h
    have h1 := (tendsto_pow_mul_besselJ_mul 1 (μ := μ + 1) (ρ := ρ) (by simp; linarith)
      one_pos one_pos).const_mul (-1 / (μ ^ 2 - ρ ^ 2))
    have h2 := (tendsto_pow_mul_besselJ_mul 1 (μ := μ) (ρ := ρ + 1) (by simp; linarith)
      one_pos one_pos).const_mul (1 / (μ ^ 2 - ρ ^ 2))
    have h3 := (tendsto_pow_mul_besselJ_mul 0 (μ := μ) (ρ := ρ) (by simpa using h)
      one_pos one_pos).const_mul (1 / (μ + ρ))
    have h4 := (h1.add h2).add h3
    simp only [mul_zero, add_zero, ofReal_one, one_mul] at h4
    refine h4.congr fun t => ?_
    simp only [hF]; ring
  have hinf : Tendsto F atTop
      (𝓝 (2 / π * Complex.sin ((μ - ρ) * π / 2) / (μ ^ 2 - ρ ^ 2))) := by
    have h1 := (tendsto_mul_besselJ_cross μ ρ).const_mul (-1 / (μ ^ 2 - ρ ^ 2))
    have h2 := ((tendsto_besselJ_ofReal_atTop μ).mul (tendsto_besselJ_ofReal_atTop ρ)).div_const
      (μ + ρ)
    have h3 := h1.add h2
    rw [mul_zero, zero_div, add_zero, show -1 / (μ ^ 2 - ρ ^ 2) *
      -(2 / π * Complex.sin ((μ - ρ) * π / 2)) =
        2 / π * Complex.sin ((μ - ρ) * π / 2) / (μ ^ 2 - ρ ^ 2) by ring] at h3
    refine h3.congr fun t => ?_
    simp only [hF]; ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hc hd (integrableOn_inv_mul_besselJ_mul h) hinf, hF0,
    sub_zero]

/-! ### Equal orders -/

theorem norm_sin_cos_le_exp (w : ℂ) :
    ‖Complex.sin w‖ ≤ Real.exp |w.im| ∧ ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  have h1 : ‖cexp (w * I)‖ ≤ Real.exp |w.im| := by
    rw [norm_exp]; simp; exact neg_le_abs _
  have h2 : ‖cexp (-w * I)‖ ≤ Real.exp |w.im| := by
    rw [norm_exp]; simp; exact le_abs_self _
  constructor
  · rw [Complex.sin, norm_div, norm_mul, norm_I]; norm_num
    have := norm_sub_le (cexp (-w * I)) (cexp (w * I))
    rw [neg_mul] at this h2
    linarith
  · rw [Complex.cos, norm_div]; norm_num
    have := norm_add_le (cexp (w * I)) (cexp (-w * I))
    rw [neg_mul] at this h2
    linarith

/-- `J_{μ+s}` is bounded on `(0, ∞)` uniformly in `s ≥ 0` (`ℜμ > 0`), by Schläfli's integral. -/
theorem exists_norm_besselJ_add_le {μ : ℂ} (hμ : 0 < μ.re) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ s : ℝ, 0 ≤ s → ∀ x : ℝ, 0 < x → ‖besselJ (μ + s) (x : ℂ)‖ ≤ B := by
  set E := Real.exp (|μ.im| * π)
  set A := ∫ t in Ioi (0 : ℝ), Real.exp (-μ.re * t)
  have hA : 0 ≤ A := setIntegral_nonneg measurableSet_Ioi fun _ _ => (Real.exp_pos _).le
  refine ⟨1 / π * (E * π) + E / π * A, by positivity, fun s hs x hx => ?_⟩
  rw [dlmf_10_9_6_real (μ + s) hx]
  have h1 : ‖∫ θ in (0 : ℝ)..π, Complex.cos (x * Real.sin θ - (μ + s) * θ)‖ ≤ E * π := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π) (C := E)
      (f := fun θ : ℝ => Complex.cos (x * Real.sin θ - (μ + s) * θ)) (fun θ hθ => by
        rw [uIoc_of_le Real.pi_pos.le] at hθ
        refine (norm_sin_cos_le_exp _).2.trans (Real.exp_le_exp.2 ?_)
        have : ((x : ℂ) * Real.sin θ - (μ + s) * θ).im = -(μ.im * θ) := by
          rw [← ofReal_mul]; simp
        rw [this, abs_neg, abs_mul, abs_of_pos hθ.1]
        exact mul_le_mul_of_nonneg_left hθ.2 (abs_nonneg _))
    rwa [sub_zero, abs_of_pos Real.pi_pos] at this
  have h2 : ‖∫ t in Ioi (0 : ℝ), cexp (-(x * Real.sinh t : ℝ) - (μ + s) * t)‖ ≤ A := by
    refine norm_integral_le_of_norm_le (exp_neg_integrableOn_Ioi 0 hμ) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_exp]
    refine Real.exp_le_exp.2 ?_
    have : (-((x * Real.sinh t : ℝ) : ℂ) - (μ + s) * t).re =
        -(x * Real.sinh t) - (μ.re + s) * t := by
      rw [sub_re, neg_re, ofReal_re]; simp
    rw [this]
    have h3 : 0 ≤ x * Real.sinh t := mul_nonneg hx.le (Real.sinh_nonneg_iff.2 (le_of_lt ht))
    nlinarith [mul_nonneg hs (le_of_lt ht)]
  have h3 : ‖Complex.sin ((μ + s) * π)‖ ≤ E := by
    refine (norm_sin_cos_le_exp _).1.trans_eq ?_
    simp [E, abs_mul, abs_of_pos Real.pi_pos]
  have hπ : ‖(π : ℂ)‖ = π := by rw [norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_div, norm_one, hπ]; gcongr
  · rw [norm_mul, norm_div, hπ]; gcongr

/-- `∫₀^∞ J_μ(t)²dt/t = 1/(2μ)` for `ℜμ > 0`. -/
theorem integral_inv_mul_besselJ_sq {μ : ℂ} (hμ : 0 < μ.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ)⁻¹ * besselJ μ t * besselJ μ t = 1 / (2 * μ) := by
  have hμ0 : μ ≠ 0 := by intro e; rw [e, zero_re] at hμ; exact lt_irrefl _ hμ
  set s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hsdef
  have hs0 : ∀ n, 0 < s n := fun n => by positivity
  have hs : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hsC : Tendsto (fun n => (s n : ℂ)) atTop (𝓝 0) := by
    have := (continuous_ofReal.tendsto 0).comp hs
    rw [ofReal_zero] at this
    exact this
  obtain ⟨B, hB0, hB⟩ := exists_norm_besselJ_add_le hμ
  -- the dominating function
  have hdom : IntegrableOn (fun t : ℝ => B * (t⁻¹ * ‖besselJ μ (t : ℂ)‖)) (Ioi 0) := by
    suffices hw : IntegrableOn (fun t : ℝ => t⁻¹ * ‖besselJ μ (t : ℂ)‖) (Ioi 0) from
      hw.const_mul B
    have hcont : ContinuousOn (fun t : ℝ => t⁻¹ * ‖besselJ μ (t : ℂ)‖) (Ioi 0) := fun t ht =>
      ((continuousAt_inv₀ (ne_of_gt ht)).mul
        (continuousAt_besselJ_ofReal μ ht).norm).continuousWithinAt
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ?_ ?_
    · obtain ⟨C, hC0, hC⟩ := exists_norm_besselJ_mul_le μ one_pos
      have hg : IntegrableOn (fun t : ℝ => C * t ^ (μ.re - 1)) (Ioc 0 1) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
      refine Integrable.mono' hg ((hcont.mono
        Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 := ht.1.le
      have := hC t ht
      rw [ofReal_one, one_mul] at this
      rw [Real.norm_of_nonneg (by positivity), Real.rpow_sub_one ht.1.ne']
      calc _ ≤ t⁻¹ * (C * t ^ μ.re) := by gcongr
        _ = _ := by ring
    · obtain ⟨K, hK0, hK⟩ := exists_norm_besselJ_le_rpow μ
      have hg : IntegrableOn (fun t : ℝ => K * t ^ (-(3 / 2) : ℝ)) (Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul _
      refine Integrable.mono' hg ((hcont.mono
        (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := one_pos.trans ht
      have e : t ^ (-(3 / 2) : ℝ) = t⁻¹ * t ^ (-(1 / 2) : ℝ) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add ht0]; norm_num
      rw [Real.norm_of_nonneg (by positivity)]
      calc _ ≤ t⁻¹ * (K * t ^ (-(1 / 2) : ℝ)) := by gcongr; exact hK t ht.le
        _ = _ := by rw [e]; ring
  have hL := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (n : ℕ) (t : ℝ) => (t : ℂ)⁻¹ * besselJ μ t * besselJ (μ + s n) t)
    (f := fun t : ℝ => (t : ℂ)⁻¹ * besselJ μ t * besselJ μ t) _
    (fun n => (continuousOn_inv_mul_besselJ_mul μ _).aestronglyMeasurable measurableSet_Ioi) hdom
    (fun n => by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg (le_of_lt ht)]
      have h1 := hB (s n) (hs0 n).le t ht
      have h2 : 0 ≤ t⁻¹ * ‖besselJ μ (t : ℂ)‖ :=
        mul_nonneg (inv_nonneg.2 (le_of_lt ht)) (norm_nonneg _)
      exact (mul_le_mul_of_nonneg_left h1 h2).trans_eq (mul_comm _ _))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hc : Continuous fun ν : ℂ => besselJ ν (t : ℂ) :=
        (dlmf_10_2_2_entire_nu (ofReal_ne_zero.2 (ne_of_gt ht))).continuous
      have := (hc.tendsto (μ + 0)).comp (tendsto_const_nhds.add hsC)
      rw [add_zero] at this
      exact this.const_mul _)
  -- the values
  have hval : ∀ n, ∫ t in Ioi (0 : ℝ), (t : ℂ)⁻¹ * besselJ μ t * besselJ (μ + s n) t =
      2 / π * (Complex.sin (s n * (π / 2)) / s n) / (2 * μ + s n) := fun n => by
    have hsn : (s n : ℂ) ≠ 0 := ofReal_ne_zero.2 (hs0 n).ne'
    have h0 : 2 * μ + s n ≠ 0 := by
      intro e
      have := congrArg re e
      simp at this
      linarith [hs0 n]
    rw [integral_inv_mul_besselJ_mul (by simp; linarith [hs0 n])
      (by intro e; exact hsn (by linear_combination -e)),
      show (μ - (μ + s n)) * π / 2 = -(s n * (π / 2)) by ring, Complex.sin_neg,
      show μ ^ 2 - (μ + s n) ^ 2 = -(s n * (2 * μ + s n)) by ring]
    field_simp
  have hsin : Tendsto (fun n => Complex.sin (s n * (π / 2)) / s n) atTop (𝓝 (π / 2 : ℂ)) := by
    have h1 : HasDerivAt (fun z : ℂ => Complex.sin (z * (π / 2))) (π / 2 : ℂ) 0 := by
      have := ((Complex.hasDerivAt_sin (0 * (π / 2))).comp (0 : ℂ)
        ((hasDerivAt_id (0 : ℂ)).mul_const (π / 2 : ℂ)))
      exact this.congr_deriv (by simp)
    have h2 := h1.tendsto_slope_zero.comp (tendsto_nhdsWithin_iff.2
      ⟨hsC, Eventually.of_forall fun n => ofReal_ne_zero.2 (hs0 n).ne'⟩)
    refine h2.congr fun n => ?_
    simp [div_eq_inv_mul]
  have hR := (hsin.const_mul (2 / π : ℂ)).div (tendsto_const_nhds.add hsC : Tendsto
    (fun n => 2 * μ + (s n : ℂ)) atTop (𝓝 (2 * μ + 0))) (by simpa using hμ0)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [tendsto_nhds_unique hL (hR.congr fun n => (hval n).symm)]
  rw [add_zero]; field_simp

/-- **DLMF 10.22.55**: `∫₀^∞ t⁻¹J_{ν+2ℓ+1}(t)J_{ν+2m+1}(t)dt = δ_{ℓ,m}/(2(2ℓ + ν + 1))` for
`ℜ(ν + ℓ + m) > −1` (absolutely convergent). -/
theorem dlmf_10_22_55 {ν : ℂ} {l m : ℕ} (h : -1 < (ν + l + m).re) :
    IntegrableOn (fun t : ℝ => (t : ℂ)⁻¹ * besselJ (ν + 2 * l + 1) t * besselJ (ν + 2 * m + 1) t)
      (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), (t : ℂ)⁻¹ * besselJ (ν + 2 * l + 1) t * besselJ (ν + 2 * m + 1) t =
      if l = m then 1 / (2 * (2 * l + ν + 1)) else 0 := by
  have h' : 0 < ((ν + 2 * l + 1) + (ν + 2 * m + 1)).re := by
    simp at h ⊢; linarith
  refine ⟨integrableOn_inv_mul_besselJ_mul h', ?_⟩
  split_ifs with e
  · subst e
    rw [integral_inv_mul_besselJ_sq (by simp at h' ⊢; linarith)]
    ring
  · have hne : ν + 2 * (l : ℂ) + 1 ≠ ν + 2 * m + 1 := fun h1 => e (by
      have : (l : ℂ) = m := by linear_combination h1 / 2
      exact_mod_cast this)
    rw [integral_inv_mul_besselJ_mul h' hne,
      show (ν + 2 * (l : ℂ) + 1 - (ν + 2 * m + 1)) * π / 2 = ((l - m : ℤ) : ℂ) * π by
        push_cast; ring, Complex.sin_int_mul_pi]
    simp

end Azurite.DLMF
