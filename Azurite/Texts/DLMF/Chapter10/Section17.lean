/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section16
public import Azurite.Texts.DLMF.Chapter2.Section4Watson

@[expose] public section

/-!
# DLMF §10.17(i): Hankel's coefficients and the Laplace integrals

* 10.17.1 (`hankelA`, both forms), 10.17.8 (`hankelB`), 10.17.2 (`hankelOmega`).
* The Laplace integrals `𝓛_σ(z) = ∫₀^∞ s^{ν−½} (1 + σis/2)^{ν−½} e^{−zs} ds` (`hankLap`, `σ = ±1`)
  with their `z`-derivatives (`hankLapK`) and the differential equation
  `z𝓛″ + (2ν + 1 + 2iσz)𝓛′ + iσ(2ν + 1)𝓛 = 0` (`hankLap_ode`), from the exact derivative of
  `e^{−zs}(−2iσ) s^{ν+½}(1 + σis/2)^{ν+½}`.
-/

open Complex Filter Topology Set MeasureTheory Metric
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Coefficients -/

/-- **DLMF 10.17.1**: `a_k(ν) = (4ν² − 1²)(4ν² − 3²)⋯(4ν² − (2k−1)²)/(k! 8^k)`. -/
noncomputable def hankelA (ν : ℂ) (k : ℕ) : ℂ :=
  (∏ j ∈ Finset.range k, (4 * ν ^ 2 - (2 * j + 1) ^ 2)) / (k ! * 8 ^ k)

theorem hankelA_zero (ν : ℂ) : hankelA ν 0 = 1 := by simp [hankelA]

theorem hankelA_succ (ν : ℂ) (k : ℕ) :
    hankelA ν (k + 1) = hankelA ν k * (4 * ν ^ 2 - (2 * k + 1) ^ 2) / (8 * (k + 1)) := by
  unfold hankelA
  rw [Finset.prod_range_succ, Nat.factorial_succ]
  push_cast
  have : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  field_simp
  ring

theorem hankelA_neg (ν : ℂ) (k : ℕ) : hankelA (-ν) k = hankelA ν k := by simp [hankelA]

/-- **DLMF 10.17.1** (Pochhammer form): `a_k(ν) = (½ − ν)_k (½ + ν)_k / ((−2)^k k!)`. -/
theorem dlmf_10_17_1 (ν : ℂ) (k : ℕ) :
    hankelA ν k = (ascPochhammer ℂ k).eval (1 / 2 - ν) * (ascPochhammer ℂ k).eval (1 / 2 + ν) /
      ((-2) ^ k * k !) := by
  induction k with
  | zero => simp [hankelA]
  | succ k ih =>
    rw [hankelA_succ, ih, ascPochhammer_succ_eval, ascPochhammer_succ_eval, Nat.factorial_succ]
    push_cast
    have : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    field_simp
    ring

/-- **DLMF 10.17.8** (with `b₀ = 1`, `b₁ = (4ν² + 3)/8`): for `k ≥ 1`,
`b_k(ν) = (4ν² − 1²)⋯(4ν² − (2k−3)²)(4ν² + 4k² − 1)/(k! 8^k)`. -/
noncomputable def hankelB (ν : ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => (∏ j ∈ Finset.range k, (4 * ν ^ 2 - (2 * j + 1) ^ 2)) *
      (4 * ν ^ 2 + 4 * ((k : ℂ) + 1) ^ 2 - 1) / ((k + 1) ! * 8 ^ (k + 1))

theorem hankelB_one (ν : ℂ) : hankelB ν 1 = (4 * ν ^ 2 + 3) / 8 := by
  simp [hankelB]; ring

/-- **DLMF 10.17.8** for `k ≥ 2`. -/
theorem dlmf_10_17_8 (ν : ℂ) {k : ℕ} (hk : 2 ≤ k) :
    hankelB ν k = (∏ j ∈ Finset.range (k - 1), (4 * ν ^ 2 - (2 * j + 1) ^ 2)) *
      (4 * ν ^ 2 + 4 * (k : ℂ) ^ 2 - 1) / (k ! * 8 ^ k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp [hankelB]

/-- **DLMF 10.17.2**: `ω = z − ½νπ − ¼π`. -/
noncomputable def hankelOmega (ν z : ℂ) : ℂ := z - ν * π / 2 - π / 4

/-! ### The Laplace integrals -/

/-- `s^{ν−½}(1 + σis/2)^{ν−½}`. -/
noncomputable def hankF (σ : ℝ) (ν : ℂ) (s : ℝ) : ℂ :=
  (s : ℂ) ^ (ν - 1 / 2) * (1 + σ * I * s / 2) ^ (ν - 1 / 2)

/-- `∫₀^∞ s^k s^{ν−½}(1 + σis/2)^{ν−½} e^{−zs} ds`. -/
noncomputable def hankLapK (σ : ℝ) (ν : ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ k * hankF σ ν s * cexp (-z * s)

/-- **The Laplace integral** `∫₀^∞ s^{ν−½}(1 + σis/2)^{ν−½} e^{−zs} ds`. -/
noncomputable def hankLap (σ : ℝ) (ν z : ℂ) : ℂ := hankLapK σ ν 0 z

theorem one_add_sigma_re (σ s : ℝ) : (1 + σ * I * s / 2 : ℂ).re = 1 := by simp

theorem one_add_sigma_mem_slitPlane (σ s : ℝ) : (1 + σ * I * s / 2 : ℂ) ∈ slitPlane := by
  rw [mem_slitPlane_iff]; left; rw [one_add_sigma_re]; norm_num

theorem norm_one_add_sigma_le {σ : ℝ} (hσ : |σ| ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    ‖(1 + σ * I * s / 2 : ℂ)‖ ≤ 1 + s := by
  refine (norm_add_le _ _).trans ?_
  have : ‖(σ * I * s / 2 : ℂ)‖ = |σ| * s / 2 := by
    simp [abs_of_nonneg hs]
  rw [this, norm_one]; nlinarith [abs_nonneg σ]

theorem one_le_norm_one_add_sigma (σ s : ℝ) : 1 ≤ ‖(1 + σ * I * s / 2 : ℂ)‖ := by
  have := Complex.abs_re_le_norm (1 + σ * I * s / 2 : ℂ)
  rw [one_add_sigma_re, abs_one] at this; exact this

/-- `|(1 + σis/2)^a| ≤ e^{π|ℑa|/2} (1 + s)^{|ℜa|}`. -/
theorem norm_one_add_sigma_cpow_le {σ : ℝ} (hσ : |σ| ≤ 1) (a : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    ‖(1 + σ * I * s / 2 : ℂ) ^ a‖ ≤ Real.exp (π / 2 * |a.im|) * (1 + s) ^ |a.re| := by
  set h : ℂ := 1 + σ * I * s / 2
  have hh0 : h ≠ 0 := slitPlane_ne_zero (one_add_sigma_mem_slitPlane σ s)
  have hn1 := one_le_norm_one_add_sigma σ s
  have hn2 := norm_one_add_sigma_le hσ hs
  rw [norm_cpow_of_ne_zero hh0]
  have harg : |arg h| ≤ π / 2 := abs_arg_le_pi_div_two_iff.2 (by
    show 0 ≤ (1 + σ * I * s / 2 : ℂ).re
    rw [one_add_sigma_re]; norm_num)
  have e1 : ‖h‖ ^ a.re ≤ (1 + s) ^ |a.re| := by
    rcases le_total 0 a.re with ha | ha
    · rw [abs_of_nonneg ha]; exact Real.rpow_le_rpow (norm_nonneg _) hn2 ha
    · calc ‖h‖ ^ a.re ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 ha
        _ ≤ (1 + s) ^ |a.re| := Real.one_le_rpow (by linarith) (abs_nonneg _)
  have e2 : (Real.exp (arg h * a.im))⁻¹ ≤ Real.exp (π / 2 * |a.im|) := by
    rw [← Real.exp_neg]
    apply Real.exp_le_exp.2
    have := abs_mul (arg h) a.im
    have h3 : |arg h * a.im| ≤ π / 2 * |a.im| := by
      rw [this]; exact mul_le_mul_of_nonneg_right harg (abs_nonneg _)
    linarith [neg_abs_le (arg h * a.im)]
  rw [div_eq_mul_inv]
  calc ‖h‖ ^ a.re * (Real.exp (arg h * a.im))⁻¹ ≤ (1 + s) ^ |a.re| * Real.exp (π / 2 * |a.im|) :=
        mul_le_mul e1 e2 (by positivity) (by positivity)
    _ = _ := by ring

theorem norm_hankF_le {σ : ℝ} (hσ : |σ| ≤ 1) (ν : ℂ) {s : ℝ} (hs : 0 < s) :
    ‖hankF σ ν s‖ ≤ Real.exp (π / 2 * |(ν - 1 / 2).im|) *
      (s ^ (ν - 1 / 2).re * (1 + s) ^ |(ν - 1 / 2).re|) := by
  rw [hankF, norm_mul, norm_cpow_eq_rpow_re_of_pos hs]
  have := norm_one_add_sigma_cpow_le hσ (ν - 1 / 2) hs.le
  calc s ^ (ν - 1 / 2).re * ‖(1 + σ * I * s / 2 : ℂ) ^ (ν - 1 / 2)‖
      ≤ s ^ (ν - 1 / 2).re * (Real.exp (π / 2 * |(ν - 1 / 2).im|) * (1 + s) ^ |(ν - 1 / 2).re|) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

/-- `s^p (1 + s)^M e^{−cs}` is integrable on `(0, ∞)` for `p > −1`, `M ≥ 0`, `c > 0`. -/
theorem integrableOn_rpow_one_add_exp {p M c : ℝ} (hp : -1 < p) (hM : 0 ≤ M) (hc : 0 < c) :
    IntegrableOn (fun s : ℝ => s ^ p * (1 + s) ^ M * Real.exp (-(c * s))) (Ioi 0) := by
  have h1 := integrableOn_rpow_mul_exp_neg' (β := p + 1) (by linarith) hc
  have h2 := integrableOn_rpow_mul_exp_neg' (β := p + M + 1) (by linarith) hc
  simp only [add_sub_cancel_right] at h1 h2
  refine Integrable.mono' ((h1.add h2).const_mul (2 ^ M)) ?_ ?_
  · exact (ContinuousOn.aestronglyMeasurable (by
      intro s hs
      have hs' : 0 < s := hs
      exact (((Real.continuousAt_rpow_const _ _ (Or.inl hs'.ne')).mul
        (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt (show (0 : ℝ) < 1 + s by linarith))) |>.comp
          (continuousAt_const.add continuousAt_id))).mul
        (Real.continuous_exp.continuousAt.comp ((continuousAt_const.mul continuousAt_id).neg))
        ).continuousWithinAt) measurableSet_Ioi)
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_
    have hs' : 0 < s := hs
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hb : (1 + s) ^ M ≤ 2 ^ M * (1 + s ^ M) := by
      rcases le_total s 1 with h | h
      · calc (1 + s) ^ M ≤ 2 ^ M := Real.rpow_le_rpow (by linarith) (by linarith) hM
          _ ≤ 2 ^ M * (1 + s ^ M) := by
            have := Real.rpow_nonneg hs'.le M
            nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) M]
      · calc (1 + s) ^ M ≤ (2 * s) ^ M := Real.rpow_le_rpow (by linarith) (by linarith) hM
          _ = 2 ^ M * s ^ M := Real.mul_rpow (by norm_num) hs'.le
          _ ≤ 2 ^ M * (1 + s ^ M) := by
            have := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) M; nlinarith
    have hpM : s ^ (p + M) = s ^ p * s ^ M := Real.rpow_add hs' _ _
    calc s ^ p * (1 + s) ^ M * Real.exp (-(c * s))
        ≤ s ^ p * (2 ^ M * (1 + s ^ M)) * Real.exp (-(c * s)) := by gcongr
      _ = 2 ^ M * (s ^ p * Real.exp (-(c * s)) + s ^ (p + M) * Real.exp (-(c * s))) := by
          rw [hpM]; ring

theorem continuousAt_hankF (σ : ℝ) (ν : ℂ) {s : ℝ} (hs : 0 < s) : ContinuousAt (hankF σ ν) s := by
  unfold hankF
  refine ContinuousAt.mul ?_ ?_
  · exact (continuous_ofReal.continuousAt).cpow continuousAt_const (ofReal_mem_slitPlane hs)
  · exact (by fun_prop : ContinuousAt (fun s : ℝ => (1 + σ * I * s / 2 : ℂ)) s).cpow
      continuousAt_const (one_add_sigma_mem_slitPlane σ s)

theorem norm_hankLap_integrand_le {σ : ℝ} (hσ : |σ| ≤ 1) (ν : ℂ) (k : ℕ) (z : ℂ) {s : ℝ}
    (hs : 0 < s) :
    ‖(s : ℂ) ^ k * hankF σ ν s * cexp (-z * s)‖ ≤ Real.exp (π / 2 * |(ν - 1 / 2).im|) *
      (s ^ ((ν - 1 / 2).re + k) * (1 + s) ^ |(ν - 1 / 2).re| * Real.exp (-(z.re * s))) := by
  rw [norm_mul, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hs.le]
  have h1 := norm_hankF_le hσ ν hs
  have h2 : ‖cexp (-z * s)‖ = Real.exp (-(z.re * s)) := by
    rw [Complex.norm_exp]; simp
  rw [h2, Real.rpow_add hs, Real.rpow_natCast]
  calc s ^ k * ‖hankF σ ν s‖ * Real.exp (-(z.re * s))
      ≤ s ^ k * (Real.exp (π / 2 * |(ν - 1 / 2).im|) *
        (s ^ (ν - 1 / 2).re * (1 + s) ^ |(ν - 1 / 2).re|)) * Real.exp (-(z.re * s)) := by gcongr
    _ = _ := by ring

theorem integrableOn_hankLapK {σ : ℝ} (hσ : |σ| ≤ 1) {ν : ℂ} (hν : -1 / 2 < ν.re) (k : ℕ)
    {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun s : ℝ => (s : ℂ) ^ k * hankF σ ν s * cexp (-z * s)) (Ioi 0) := by
  have hp : -1 < (ν - 1 / 2).re + k := by
    simp only [sub_re, one_div, inv_re, re_ofNat, normSq_ofNat]
    have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); norm_num; linarith
  have hb := (integrableOn_rpow_one_add_exp hp (abs_nonneg (ν - 1 / 2).re) hz).const_mul
    (Real.exp (π / 2 * |(ν - 1 / 2).im|))
  refine Integrable.mono' hb ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
    norm_hankLap_integrand_le hσ ν k z hs)
  refine ContinuousOn.aestronglyMeasurable (fun s hs => ?_) measurableSet_Ioi
  exact (((by fun_prop : Continuous fun s : ℝ => (s : ℂ) ^ k).continuousAt.mul
    (continuousAt_hankF σ ν hs)).mul (by fun_prop : Continuous fun s : ℝ =>
      cexp (-z * s)).continuousAt).continuousWithinAt

/-- `d/dz 𝓛_k = −𝓛_{k+1}` on `ℜz > 0`. -/
theorem hasDerivAt_hankLapK {σ : ℝ} (hσ : |σ| ≤ 1) {ν : ℂ} (hν : -1 / 2 < ν.re) (k : ℕ)
    {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (hankLapK σ ν k) (-hankLapK σ ν (k + 1) z) z := by
  set ε := z.re / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hp : -1 < (ν - 1 / 2).re + (k + 1 : ℕ) := by
    simp only [sub_re, one_div, inv_re, re_ofNat, normSq_ofNat]
    have := (Nat.cast_nonneg (k + 1) : (0 : ℝ) ≤ (k + 1 : ℕ)); norm_num; linarith
  set K := Real.exp (π / 2 * |(ν - 1 / 2).im|)
  have hb := (integrableOn_rpow_one_add_exp hp (abs_nonneg (ν - 1 / 2).re) hε0).const_mul K
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun (w : ℂ) (s : ℝ) => (s : ℂ) ^ k * hankF σ ν s * cexp (-w * s))
    (F' := fun (w : ℂ) (s : ℝ) => (s : ℂ) ^ k * hankF σ ν s * (cexp (-w * s) * (-1 * s)))
    (x₀ := z) (bound := fun s => K * (s ^ ((ν - 1 / 2).re + (k + 1 : ℕ)) *
      (1 + s) ^ |(ν - 1 / 2).re| * Real.exp (-(ε * s)))) (ball_mem_nhds z hε0)
    (Eventually.of_forall fun w => ContinuousOn.aestronglyMeasurable (fun s hs =>
      (((by fun_prop : Continuous fun s : ℝ => (s : ℂ) ^ k).continuousAt.mul
        (continuousAt_hankF σ ν hs)).mul (by fun_prop : Continuous fun s : ℝ =>
          cexp (-w * s)).continuousAt).continuousWithinAt) measurableSet_Ioi)
    (integrableOn_hankLapK hσ hν k hz)
    (ContinuousOn.aestronglyMeasurable (fun s hs =>
      (((by fun_prop : Continuous fun s : ℝ => (s : ℂ) ^ k).continuousAt.mul
        (continuousAt_hankF σ ν hs)).mul (by fun_prop : Continuous fun s : ℝ =>
          cexp (-z * s) * (-1 * s)).continuousAt).continuousWithinAt) measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs (w : ℂ) (hw : w ∈ ball z ε) => by
      have hs' : 0 < s := hs
      have hwre : ε ≤ w.re := by
        have := (Complex.abs_re_le_norm (w - z)).trans (mem_ball_iff_norm.1 hw).le
        rw [sub_re] at this
        obtain ⟨h1, _⟩ := abs_le.1 this
        linarith
      have h := norm_hankLap_integrand_le hσ ν (k + 1) w hs'
      calc ‖(s : ℂ) ^ k * hankF σ ν s * (cexp (-w * s) * (-1 * s))‖
          = ‖(s : ℂ) ^ (k + 1) * hankF σ ν s * cexp (-w * s)‖ := by
            rw [pow_succ]; simp only [norm_mul, norm_neg, norm_one, one_mul]; ring
        _ ≤ _ := h
        _ ≤ K * (s ^ ((ν - 1 / 2).re + (k + 1 : ℕ)) * (1 + s) ^ |(ν - 1 / 2).re| *
            Real.exp (-(ε * s))) := by
          gcongr)
    hb
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ w _ => by
      have := (((hasDerivAt_id w).neg.mul_const (s : ℂ)).cexp).const_mul
        ((s : ℂ) ^ k * hankF σ ν s)
      simpa using this)
  refine key.2.congr_deriv ?_
  rw [hankLapK, ← integral_neg]
  refine integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ => ?_)
  simp only [pow_succ]; ring

theorem hankLap_eq_K0 (σ : ℝ) (ν z : ℂ) : hankLap σ ν z = hankLapK σ ν 0 z := rfl


/-- The primitive `e^{−zs}(−2iσ) s^{ν+½}(1 + σis/2)^{ν+½}`. -/
noncomputable def hankPhi (σ : ℝ) (ν z : ℂ) (s : ℝ) : ℂ :=
  cexp (-z * s) * (-2 * I * σ) * ((s : ℂ) ^ (ν + 1 / 2) * (1 + σ * I * s / 2) ^ (ν + 1 / 2))

theorem hasDerivAt_hankPhi {σ : ℝ} (hσ2 : σ ^ 2 = 1) (ν z : ℂ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (hankPhi σ ν z)
      (-((z * ((s : ℂ) ^ 2 - 2 * I * σ * s) - (2 * ν + 1) * (s - I * σ)) * hankF σ ν s *
        cexp (-z * s))) s := by
  have hsl := ofReal_mem_slitPlane hs
  have hh := one_add_sigma_mem_slitPlane σ s
  have d1 : HasDerivAt (fun s : ℝ => (s : ℂ) ^ (ν + 1 / 2)) ((ν + 1 / 2) * (s : ℂ) ^ (ν + 1 / 2 - 1)) s :=
    ((hasDerivAt_id (s : ℂ)).cpow_const hsl).comp_ofReal.congr_deriv (by simp)
  have dh : HasDerivAt (fun s : ℝ => (1 + σ * I * s / 2 : ℂ)) (σ * I / 2) s := by
    have := ((hasDerivAt_id (s : ℂ)).const_mul (σ * I / 2 : ℂ)).const_add 1 |>.comp_ofReal
    refine this.congr_deriv (by simp) |>.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    simp; ring
  have d2 : HasDerivAt (fun s : ℝ => (1 + σ * I * s / 2 : ℂ) ^ (ν + 1 / 2))
      ((ν + 1 / 2) * (1 + σ * I * s / 2 : ℂ) ^ (ν + 1 / 2 - 1) * (σ * I / 2)) s := by
    have := (hasDerivAt_id (1 + σ * I * s / 2 : ℂ)).cpow_const (c := ν + 1 / 2) hh
    have h2 := this.comp s dh
    simp only [id, mul_one] at h2
    exact h2
  have de : HasDerivAt (fun s : ℝ => cexp (-z * s)) (cexp (-z * s) * -z) s := by
    have := ((hasDerivAt_id (s : ℂ)).const_mul (-z)).cexp.comp_ofReal
    simpa using this
  refine ((de.mul_const (-2 * I * σ)).mul (d1.mul d2)).congr_deriv ?_
  simp only [Pi.mul_apply]
  have hs0 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have hh0 : (1 + σ * I * s / 2 : ℂ) ≠ 0 := slitPlane_ne_zero hh
  rw [show ν + 1 / 2 - 1 = ν - 1 / 2 by ring,
    show ν + 1 / 2 = (ν - 1 / 2) + 1 by ring, cpow_add _ _ hs0, cpow_add _ _ hh0, cpow_one, cpow_one]
  unfold hankF
  generalize (s : ℂ) ^ (ν - 1 / 2) = S
  generalize (1 + σ * I * s / 2 : ℂ) ^ (ν - 1 / 2) = H
  generalize cexp (-z * s) = e
  have hσ2' : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ2
  linear_combination (e * S * H * (σ : ℂ) ^ 2 * (z * (s : ℂ) ^ 2 - 2 * (ν + 1 / 2) * s)) * I_sq +
    (e * S * H * (2 * (ν + 1 / 2) * s - z * (s : ℂ) ^ 2)) * hσ2'


theorem one_add_rpow_le_hank {M s : ℝ} (hM : 0 ≤ M) (hs : 0 ≤ s) : (1 + s) ^ M ≤ 2 ^ M * (1 + s ^ M) := by
  rcases le_total s 1 with h | h
  · calc (1 + s) ^ M ≤ 2 ^ M := Real.rpow_le_rpow (by linarith) (by linarith) hM
      _ ≤ 2 ^ M * (1 + s ^ M) := by
        have := Real.rpow_nonneg hs M
        nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) M]
  · calc (1 + s) ^ M ≤ (2 * s) ^ M := Real.rpow_le_rpow (by linarith) (by linarith) hM
      _ = 2 ^ M * s ^ M := Real.mul_rpow (by norm_num) hs
      _ ≤ 2 ^ M * (1 + s ^ M) := by
        have := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) M; nlinarith

theorem tendsto_rpow_one_add_exp (q : ℝ) {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c) :
    Tendsto (fun s : ℝ => s ^ q * (1 + s) ^ M * Real.exp (-(c * s))) atTop (𝓝 0) := by
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero q c hc
  have h2 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (q + M) c hc
  have h3 := (h1.add h2).const_mul (2 ^ M)
  rw [add_zero, mul_zero] at h3
  refine squeeze_zero' ?_ ?_ h3
  · filter_upwards [eventually_ge_atTop 0] with s hs; positivity
  · filter_upwards [eventually_gt_atTop 0] with s hs
    have hb := one_add_rpow_le_hank hM hs.le
    rw [Real.rpow_add hs, ← neg_mul]
    have he := Real.exp_pos (-c * s)
    have hq := Real.rpow_nonneg hs.le q
    calc s ^ q * (1 + s) ^ M * Real.exp (-c * s) ≤ s ^ q * (2 ^ M * (1 + s ^ M)) * Real.exp (-c * s) := by
          gcongr
      _ = 2 ^ M * (s ^ q * Real.exp (-c * s) + s ^ q * s ^ M * Real.exp (-c * s)) := by ring


theorem abs_sigma_le {σ : ℝ} (hσ2 : σ ^ 2 = 1) : |σ| ≤ 1 := by
  have : |σ| ^ 2 = 1 := by rw [sq_abs, hσ2]
  nlinarith [abs_nonneg σ]

/-- `z𝓛₂ − (2ν + 1 + 2iσz)𝓛₁ + iσ(2ν + 1)𝓛₀ = 0` (i.e. `z𝓛″ + (2ν + 1 + 2iσz)𝓛′ + iσ(2ν + 1)𝓛 = 0`). -/
theorem hankLap_ode {σ : ℝ} (hσ2 : σ ^ 2 = 1) {ν : ℂ} (hν : -1 / 2 < ν.re) {z : ℂ}
    (hz : 0 < z.re) :
    z * hankLapK σ ν 2 z - (2 * ν + 1 + 2 * I * σ * z) * hankLapK σ ν 1 z +
      I * σ * (2 * ν + 1) * hankLapK σ ν 0 z = 0 := by
  have hσ := abs_sigma_le hσ2
  have i0 := integrableOn_hankLapK hσ hν 0 hz
  have i1 := integrableOn_hankLapK hσ hν 1 hz
  have i2 := integrableOn_hankLapK hσ hν 2 hz
  have hc : 0 < (ν + 1 / 2).re := by
    simp only [add_re, one_div, inv_re, re_ofNat, normSq_ofNat]; norm_num; linarith
  have hc0 : ν + 1 / 2 ≠ 0 := fun h => by rw [h, zero_re] at hc; exact lt_irrefl 0 hc
  have hint : IntegrableOn (fun s : ℝ => -(z * ((s : ℂ) ^ 2 * hankF σ ν s * cexp (-z * s)) -
      (2 * ν + 1 + 2 * I * σ * z) * ((s : ℂ) ^ 1 * hankF σ ν s * cexp (-z * s)) +
      I * σ * (2 * ν + 1) * ((s : ℂ) ^ 0 * hankF σ ν s * cexp (-z * s)))) (Ioi 0) :=
    (((i2.const_mul z).sub (i1.const_mul _)).add (i0.const_mul _)).neg
  have hcont : ContinuousWithinAt (hankPhi σ ν z) (Ici 0) 0 := by
    refine ContinuousAt.continuousWithinAt ?_
    unfold hankPhi
    refine ContinuousAt.mul (by fun_prop) (ContinuousAt.mul ?_ ?_)
    · have hA : ContinuousAt (fun x : ℂ => x ^ (ν + 1 / 2)) ((0 : ℝ) : ℂ) := by
        rw [ofReal_zero]; exact continuousAt_cpow_const_of_re_pos (Or.inl le_rfl) hc
      exact hA.comp continuous_ofReal.continuousAt
    · exact (by fun_prop : ContinuousAt (fun s : ℝ => (1 + σ * I * s / 2 : ℂ)) 0).cpow
        continuousAt_const (one_add_sigma_mem_slitPlane σ 0)
  have hlim : Tendsto (hankPhi σ ν z) atTop (𝓝 0) := by
    set q := (ν + 1 / 2).re
    set M := |(ν + 1 / 2).re|
    set K := Real.exp (π / 2 * |(ν + 1 / 2).im|)
    have ht := (tendsto_rpow_one_add_exp q (abs_nonneg (ν + 1 / 2).re) hz).const_mul (2 * K)
    rw [mul_zero] at ht
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [eventually_gt_atTop 0] with s hs
    unfold hankPhi
    simp only [norm_mul]
    rw [norm_cpow_eq_rpow_re_of_pos hs]
    have h1 : ‖cexp (-z * s)‖ = Real.exp (-(z.re * s)) := by rw [Complex.norm_exp]; simp
    have h2 : ‖(-2 : ℂ)‖ * ‖I‖ * ‖(σ : ℂ)‖ ≤ 2 := by
      simp; nlinarith [hσ, abs_nonneg σ]
    have h3 := norm_one_add_sigma_cpow_le hσ (ν + 1 / 2) hs.le
    rw [h1]
    calc _ ≤ Real.exp (-(z.re * s)) * 2 * (s ^ q * (K * (1 + s) ^ M)) := by gcongr
      _ = 2 * K * (s ^ q * (1 + s) ^ M * Real.exp (-(z.re * s))) := by ring
  have key := integral_Ioi_of_hasDerivAt_of_tendsto hcont
    (fun s hs => (hasDerivAt_hankPhi hσ2 ν z hs).congr_deriv (by
      show _ = -(z * ((s : ℂ) ^ 2 * hankF σ ν s * cexp (-z * s)) -
        (2 * ν + 1 + 2 * I * σ * z) * ((s : ℂ) ^ 1 * hankF σ ν s * cexp (-z * s)) +
        I * σ * (2 * ν + 1) * ((s : ℂ) ^ 0 * hankF σ ν s * cexp (-z * s)))
      ring)) hint hlim
  have hc0' : ν + 2⁻¹ ≠ 0 := by simpa using hc0
  have h0 : hankPhi σ ν z 0 = 0 := by simp [hankPhi, hc0']
  have e : ∫ s in Ioi (0 : ℝ), (z * ((s : ℂ) ^ 2 * hankF σ ν s * cexp (-z * s)) -
      (2 * ν + 1 + 2 * I * σ * z) * ((s : ℂ) ^ 1 * hankF σ ν s * cexp (-z * s)) +
      I * σ * (2 * ν + 1) * ((s : ℂ) ^ 0 * hankF σ ν s * cexp (-z * s))) =
      z * hankLapK σ ν 2 z - (2 * ν + 1 + 2 * I * σ * z) * hankLapK σ ν 1 z +
        I * σ * (2 * ν + 1) * hankLapK σ ν 0 z := by
    rw [integral_add, integral_sub, integral_const_mul, integral_const_mul, integral_const_mul]
    · rfl
    all_goals first | exact i2.const_mul z | exact i1.const_mul _ | exact i0.const_mul _ |
      exact (i2.const_mul z).sub (i1.const_mul _)
  rw [h0, sub_zero, integral_neg, e] at key
  linear_combination -key


/-! ### `z^ν e^{iσz} 𝓛_σ(z)` solves Bessel's equation -/

/-- `w(z) = z^ν e^{iσz} 𝓛_σ(z)`. -/
noncomputable def hankW (σ : ℝ) (ν z : ℂ) : ℂ := z ^ ν * cexp (I * σ * z) * hankLapK σ ν 0 z

noncomputable def hankQ (σ : ℝ) (ν z : ℂ) : ℂ :=
  ν / z * hankLapK σ ν 0 z + I * σ * hankLapK σ ν 0 z - hankLapK σ ν 1 z

noncomputable def hankW1 (σ : ℝ) (ν z : ℂ) : ℂ := z ^ ν * cexp (I * σ * z) * hankQ σ ν z

noncomputable def hankW2 (σ : ℝ) (ν z : ℂ) : ℂ :=
  z ^ ν * cexp (I * σ * z) * ((ν / z + I * σ) * hankQ σ ν z +
    (-ν / z ^ 2 * hankLapK σ ν 0 z - (ν / z + I * σ) * hankLapK σ ν 1 z + hankLapK σ ν 2 z))

theorem mem_slitPlane_of_hank_re {z : ℂ} (hz : 0 < z.re) : z ∈ slitPlane := by
  rw [mem_slitPlane_iff]; left; exact hz

theorem hasDerivAt_cpow_div {ν z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun z : ℂ => z ^ ν) (z ^ ν * (ν / z)) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero (mem_slitPlane_of_hank_re hz)
  refine ((hasDerivAt_id z).cpow_const (mem_slitPlane_of_hank_re hz)).congr_deriv ?_
  simp only [id, mul_one]
  rw [cpow_sub _ _ hz0, cpow_one]; field_simp

theorem hasDerivAt_exp_I_sigma (σ : ℝ) (z : ℂ) :
    HasDerivAt (fun z : ℂ => cexp (I * σ * z)) (cexp (I * σ * z) * (I * σ)) z := by
  have := ((hasDerivAt_id z).const_mul (I * σ : ℂ)).cexp
  simpa using this

theorem hasDerivAt_hankW {σ : ℝ} (hσ : |σ| ≤ 1) {ν : ℂ} (hν : -1 / 2 < ν.re) {z : ℂ}
    (hz : 0 < z.re) : HasDerivAt (hankW σ ν) (hankW1 σ ν z) z := by
  refine (((hasDerivAt_cpow_div hz).mul (hasDerivAt_exp_I_sigma σ z)).mul
    (hasDerivAt_hankLapK hσ hν 0 hz)).congr_deriv ?_
  unfold hankW1 hankQ; simp only [Pi.mul_apply]; ring

theorem hasDerivAt_hankQ {σ : ℝ} (hσ : |σ| ≤ 1) {ν : ℂ} (hν : -1 / 2 < ν.re) {z : ℂ}
    (hz : 0 < z.re) : HasDerivAt (hankQ σ ν)
      (-ν / z ^ 2 * hankLapK σ ν 0 z - (ν / z + I * σ) * hankLapK σ ν 1 z + hankLapK σ ν 2 z) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero (mem_slitPlane_of_hank_re hz)
  have hinv : HasDerivAt (fun z : ℂ => ν / z) (-ν / z ^ 2) z := by
    have := (hasDerivAt_inv hz0).const_mul ν
    refine this.congr_deriv (by field_simp) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun w => by simp [div_eq_mul_inv])
  have h0 := hasDerivAt_hankLapK hσ hν 0 hz
  have h1 := hasDerivAt_hankLapK hσ hν 1 hz
  refine (((hinv.mul h0).add (h0.const_mul (I * σ))).sub h1).congr_deriv ?_
  ring

theorem hasDerivAt_hankW1 {σ : ℝ} (hσ : |σ| ≤ 1) {ν : ℂ} (hν : -1 / 2 < ν.re) {z : ℂ}
    (hz : 0 < z.re) : HasDerivAt (hankW1 σ ν) (hankW2 σ ν z) z := by
  refine (((hasDerivAt_cpow_div hz).mul (hasDerivAt_exp_I_sigma σ z)).mul
    (hasDerivAt_hankQ hσ hν hz)).congr_deriv ?_
  unfold hankW2; simp only [Pi.mul_apply]; ring

/-- Bessel's equation `z²w″ + zw′ + (z² − ν²)w = 0` for `w = z^ν e^{iσz}𝓛_σ`, `ℜz > 0`. -/
theorem hankW_bessel {σ : ℝ} (hσ2 : σ ^ 2 = 1) {ν : ℂ} (hν : -1 / 2 < ν.re) {z : ℂ}
    (hz : 0 < z.re) :
    z ^ 2 * hankW2 σ ν z + z * hankW1 σ ν z + (z ^ 2 - ν ^ 2) * hankW σ ν z = 0 := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero (mem_slitPlane_of_hank_re hz)
  have hode := hankLap_ode hσ2 hν hz
  have hσ2' : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ2
  unfold hankW hankW1 hankW2 hankQ
  set P := z ^ ν
  set e := cexp (I * σ * z)
  set L0 := hankLapK σ ν 0 z
  linear_combination (norm := (field_simp; ring)) (P * e * z) * hode +
    (P * e * (σ : ℂ) ^ 2 * z ^ 2 * L0) * I_sq + (-(P * e * z ^ 2 * L0)) * hσ2'

end Azurite.DLMF
