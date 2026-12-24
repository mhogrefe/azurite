/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section9Zeta

@[expose] public section

/-!
# DLMF §10.9(ii): Schläfli–Sommerfeld and Schläfli integrals 10.9.17–10.9.19

The contours are written out: `∫_{∞−πi}^{∞+πi}` runs `∞ − πi → α − πi → α + πi → ∞ + πi` (any
real `α`), and `∫_{−∞}^{∞±πi}` runs `−∞ → 0 → ±πi → ∞ ± πi`.
-/

open Complex Filter Topology Set MeasureTheory intervalIntegral
open scoped Real Interval

namespace Azurite.DLMF

theorem zetaG_self (ν z w : ℂ) : zetaG ν z z w = sommerF z ν w := by
  rw [zetaG, sommerF, Complex.sinh]; congr 1; ring

theorem zetaSer_self (ν z : ℂ) : zetaSer ν z z = besselJ ν z := by
  rw [zetaSer, besselJ_eq_G, sq]

/-- **DLMF 10.9.17**: for `|ph z| < ½π`, `J_ν(z) = (2πi)⁻¹ ∫_{∞−πi}^{∞+πi} e^{z sinh t − νt} dt`,
along `∞ − πi → α − πi → α + πi → ∞ + πi` for any real `α`. -/
theorem dlmf_10_9_17 (ν : ℂ) {z : ℂ} (hz : 0 < z.re) (α : ℝ) :
    besselJ ν z = 1 / (2 * π * I) *
      (I * (∫ θ in (-π)..π, cexp (z * Complex.sinh (α + θ * I) - ν * (α + θ * I))) +
        ∫ t in Ioi α, (cexp (z * Complex.sinh (t + π * I) - ν * (t + π * I)) -
          cexp (z * Complex.sinh (t - π * I) - ν * (t - π * I)))) := by
  have h0 : (2 * π * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) I_ne_zero
  symm
  rw [one_div_mul_eq_div, div_eq_iff h0]
  convert (zetaLoop_eq ν hz z α).trans (zetaLoop_eq_ser ν hz z) using 1
  · simp only [zetaLoop, zetaG_self, sommerF]
  · rw [zetaSer_self]; ring


theorem sommerF_sub_pi (z ν : ℂ) (x : ℝ) :
    sommerF z ν (x - π * I) = cexp (ν * π * I) * cexp (-(z * Real.sinh x) - ν * x) := by
  have h := zetaH_zeta ν z 0 x
  simp only [add_zero, sub_zero, zero_mul, neg_zero, zero_sub] at h
  rw [← zetaG_self, zetaG_sub_pi, h]

theorem sommerF_add_pi' (z ν : ℂ) (x : ℝ) :
    sommerF z ν (x + π * I) = cexp (-(ν * π * I)) * cexp (-(z * Real.sinh x) - ν * x) := by
  have h := zetaH_zeta ν z 0 x
  simp only [add_zero, sub_zero, zero_mul, neg_zero, zero_sub] at h
  rw [← zetaG_self, zetaG_add_pi, h]

theorem integrableOn_sommerF_add {z : ℂ} (hz : 0 < z.re) (ν : ℂ) :
    IntegrableOn (fun x : ℝ => sommerF z ν (x + π * I)) (Ioi 0) := by
  simp_rw [sommerF_add_pi']; exact (integrableOn_schlafliT hz ν).const_mul _

theorem integrableOn_sommerF_sub {z : ℂ} (hz : 0 < z.re) (ν : ℂ) :
    IntegrableOn (fun x : ℝ => sommerF z ν (x - π * I)) (Ioi 0) := by
  simp_rw [sommerF_sub_pi]; exact (integrableOn_schlafliT hz ν).const_mul _

theorem integral_Iic_sommerF {z : ℂ} (ν : ℂ) :
    ∫ x in Iic (0 : ℝ), sommerF z ν x = schlafliT z (-ν) := by
  have := integral_comp_neg_Iic 0 (fun x : ℝ => sommerF z ν ((-x : ℝ) : ℂ))
  simp only [neg_neg, neg_zero] at this
  rw [this, schlafliT]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ => sommerF_neg z ν t

/-- **DLMF 10.9.18**, first line: for `|ph z| < ½π`, `H^{(1)}_ν(z) = (πi)⁻¹ ∫_{−∞}^{∞+πi} e^{z sinh t − νt} dt`
along `−∞ → 0 → πi → ∞ + πi`. -/
theorem dlmf_10_9_18_H1 (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    hankelH1 ν z = 1 / (π * I) * ((∫ x in Iic (0 : ℝ), cexp (z * Complex.sinh x - ν * x)) +
      I * (∫ y in (0 : ℝ)..π, cexp (z * Complex.sinh (y * I) - ν * (y * I))) +
        ∫ x in Ioi (0 : ℝ), cexp (z * Complex.sinh (x + π * I) - ν * (x + π * I))) := by
  have hπI : (π * I : ℂ) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  have e := pi_I_mul_hankelH1 ν hz
  have h1 : ∫ x in Iic (0 : ℝ), cexp (z * Complex.sinh x - ν * x) = schlafliT z (-ν) :=
    integral_Iic_sommerF ν
  have h2 : ∫ y in (0 : ℝ)..π, cexp (z * Complex.sinh (y * I) - ν * (y * I)) =
      ∫ θ in (0 : ℝ)..π, cexp (I * (z * Real.sin θ - ν * θ)) :=
    intervalIntegral.integral_congr fun y _ => sommerF_mul_I z ν y
  have h3 : ∫ x in Ioi (0 : ℝ), cexp (z * Complex.sinh (x + π * I) - ν * (x + π * I)) =
      cexp (-(ν * π * I)) * schlafliT z ν := by
    rw [schlafliT, ← MeasureTheory.integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => sommerF_add_pi' z ν x
  rw [h1, h2, h3, ← e]
  field_simp

/-- **DLMF 10.9.18**, second line: for `|ph z| < ½π`,
`H^{(2)}_ν(z) = −(πi)⁻¹ ∫_{−∞}^{∞−πi} e^{z sinh t − νt} dt` along `−∞ → 0 → −πi → ∞ − πi`. -/
theorem dlmf_10_9_18_H2 (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    hankelH2 ν z = -(1 / (π * I)) * ((∫ x in Iic (0 : ℝ), cexp (z * Complex.sinh x - ν * x)) +
      I * (∫ y in (0 : ℝ)..(-π), cexp (z * Complex.sinh (y * I) - ν * (y * I))) +
        ∫ x in Ioi (0 : ℝ), cexp (z * Complex.sinh (x - π * I) - ν * (x - π * I))) := by
  have hπI : (π * I : ℂ) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  have h0 : (2 * π * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) I_ne_zero
  have hH : hankelH2 ν z = 2 * besselJ ν z - hankelH1 ν z := by
    rw [hankelH1, hankelH2]; ring
  have hJ := (zetaLoop_eq_ser ν hz z).symm
  rw [zetaSer_self] at hJ
  simp only [zetaLoop, zetaG_self, ofReal_zero, zero_add] at hJ
  have hsplit := integral_sub (integrableOn_sommerF_add hz ν) (integrableOn_sommerF_sub hz ν)
  have hadj := integral_add_adjacent_intervals (a := -π) (b := 0) (c := π)
    (μ := volume) (f := fun y : ℝ => sommerF z ν (y * I))
    (((continuous_sommerF z ν).comp (continuous_ofReal.mul continuous_const)).intervalIntegrable _ _)
    (((continuous_sommerF z ν).comp (continuous_ofReal.mul continuous_const)).intervalIntegrable _ _)
  have hsymm := intervalIntegral.integral_symm (μ := volume) (f := fun y : ℝ => sommerF z ν (y * I))
    (0 : ℝ) (-π)
  have H1 : hankelH1 ν z = 1 / (π * I) * ((∫ x in Iic (0 : ℝ), sommerF z ν x) +
      I * (∫ y in (0 : ℝ)..π, sommerF z ν (y * I)) +
        ∫ x in Ioi (0 : ℝ), sommerF z ν (x + π * I)) := dlmf_10_9_18_H1 ν hz
  show hankelH2 ν z = -(1 / (π * I)) * ((∫ x in Iic (0 : ℝ), sommerF z ν x) +
      I * (∫ y in (0 : ℝ)..(-π), sommerF z ν (y * I)) +
        ∫ x in Ioi (0 : ℝ), sommerF z ν (x - π * I))
  rw [hH, H1]
  rw [hsplit] at hJ
  rw [show besselJ ν z = (2 * π * I) * besselJ ν z / (2 * π * I) by field_simp, hJ, ← hadj,
    hsymm]
  field_simp
  ring


/-- **DLMF 10.9.19** (Schläfli's integral): `J_ν(z) = (½z)^ν (2πi)⁻¹ ∫_{−∞}^{(0+)} e^{t − z²/(4t)} t^{−ν−1} dt`
along the keyhole: in along the lower side of the negative axis (`t = re^{−πi}`, `r` from `∞` to `δ`),
around `|t| = δ` counterclockwise, out along the upper side (`t = re^{πi}`), with `t^{−ν−1}` continuous
on the path and principal on the positive axis (`schlafliK ν z r ϑ = e^{t} t^{−ν−1} e^{−z²/(4t)}`,
`t = re^{iϑ}`). -/
theorem dlmf_10_9_19 (ν z : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    besselJ ν z = (1 / 2 * z) ^ ν / (2 * π * I) *
      ((∫ r in Ioi δ, schlafliK ν z r π * cexp (π * I)) -
        (∫ r in Ioi δ, schlafliK ν z r (-π) * cexp ((-π : ℝ) * I)) +
        ∫ θ in (-π)..π, schlafliK ν z δ θ * (I * δ * cexp (θ * I))) :=
  besselJ_eq_schlafliLoop ν z hδ

/-! ### 10.9.20: Hankel's loop around `t = 1` -/

/-- The integrand of Poisson's integral, `(1 − t²)^{ν−½} cos(zt)`. -/
noncomputable def poissonH (ν z : ℂ) (t : ℝ) : ℂ := ((1 - t ^ 2 : ℝ) : ℂ) ^ (ν - 1 / 2) * cos (z * t)

/-- The circle integrand in the logarithmic coordinate `w = ln δ + iφ` (`t = 1 + eʷ`):
`cos(zt) · e^{(ν−½)w} (2 + eʷ)^{ν−½} · i eʷ`, i.e. `cos(zt) (t² − 1)^{ν−½} dt/dφ` with the branch
continuous on the circle and principal at `t = 1 + δ`. -/
noncomputable def keyG (ν z w : ℂ) : ℂ :=
  cos (z * (1 + cexp w)) * cexp ((ν - 1 / 2) * w) * (2 + cexp w) ^ (ν - 1 / 2) * (I * cexp w)

/-- Hankel's loop `∫_0^{(1+)} cos(zt) (t² − 1)^{ν−½} dt` as a keyhole of radius `δ ∈ (0, 1)`: out
along `[0, 1 − δ]` on the lower side (`t² − 1 = (1 − t²) e^{−πi}`), around `t = 1 + δe^{iφ}`,
`−π ≤ φ ≤ π`, back along the upper side (`t² − 1 = (1 − t²) e^{πi}`). -/
noncomputable def hankelLoop20 (ν z : ℂ) (δ : ℝ) : ℂ :=
  cexp (-(π * I * (ν - 1 / 2))) * (∫ t in (0 : ℝ)..(1 - δ), poissonH ν z t) +
    (∫ φ in (-π)..π, keyG ν z (Real.log δ + φ * I)) -
      cexp (π * I * (ν - 1 / 2)) * ∫ t in (0 : ℝ)..(1 - δ), poissonH ν z t

theorem two_add_cexp_mem_slitPlane {w : ℂ} (hw : w.re < 0) : 2 + cexp w ∈ slitPlane := by
  rw [mem_slitPlane_iff]; left
  have h1 : ‖cexp w‖ < 1 := by rw [Complex.norm_exp]; exact Real.exp_lt_one_iff.mpr hw
  have h2 := neg_abs_le (cexp w).re
  have h3 := (abs_re_le_norm (cexp w))
  simp only [add_re]; norm_num; linarith

theorem differentiableOn_keyG (ν z : ℂ) : DifferentiableOn ℂ (keyG ν z) {w | w.re < 0} := by
  intro w hw
  have hs := two_add_cexp_mem_slitPlane (show w.re < 0 from hw)
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold keyG
  refine ((by fun_prop : DifferentiableAt ℂ (fun w => cos (z * (1 + cexp w)) * cexp ((ν - 1 / 2) * w)) w).mul
    (((differentiableAt_const _).add (differentiableAt_exp)).cpow (differentiableAt_const _) hs)).mul
    (by fun_prop)

theorem continuousOn_keyG (ν z : ℂ) : ContinuousOn (keyG ν z) {w | w.re < 0} :=
  (differentiableOn_keyG ν z).continuousOn

/-- The circle part `Φ(u) = ∫_{−π}^{π} G(u + iφ) dφ` moves by the horizontal sides:
`Φ(u) = Φ(u₀) − i ∫_{u₀}^{u} (G(x + πi) − G(x − πi)) dx` (`u, u₀ < 0`). -/
theorem keyCircle_eq (ν z : ℂ) {u₀ u : ℝ} (h₀ : u₀ < 0) (h : u < 0) :
    ∫ φ in (-π)..π, keyG ν z (u + φ * I) = (∫ φ in (-π)..π, keyG ν z (u₀ + φ * I)) -
      I * ∫ x in u₀..u, (keyG ν z (x + π * I) - keyG ν z (x - π * I)) := by
  have hsub : ([[(u₀ : ℝ), u]] ×ℂ [[(-π : ℝ), π]]) ⊆ {w : ℂ | w.re < 0} := by
    intro w hw
    have := (mem_reProdIm.1 hw).1
    rw [mem_uIcc] at this
    show w.re < 0
    rcases this with h1 | h1 <;> linarith [h1.2]
  have hC := integral_boundary_rect_eq_zero_of_differentiableOn (keyG ν z)
    ((u₀ : ℂ) + ((-π : ℝ) : ℂ) * I) ((u : ℂ) + ((π : ℝ) : ℂ) * I)
    (by
      refine (differentiableOn_keyG ν z).mono ?_
      simpa using hsub)
  simp only [ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, add_re, add_im, mul_zero,
    mul_one, add_zero, zero_add, sub_zero, smul_eq_mul] at hC
  have hm : ∀ x : ℝ, keyG ν z (x + ((-π : ℝ) : ℂ) * I) = keyG ν z (x - π * I) := fun x => by
    congr 1; push_cast; ring
  simp only [hm] at hC
  have hcont : ∀ c : ℂ, c.re = 0 → Continuous fun x : ℝ => x + c := fun c _ => by fun_prop
  have hi : ∀ c : ℝ, IntervalIntegrable (fun x : ℝ => keyG ν z (x + c * I)) volume u₀ u := by
    intro c
    refine ContinuousOn.intervalIntegrable ?_
    refine (continuousOn_keyG ν z).comp (by fun_prop) fun x hx => ?_
    rw [mem_uIcc] at hx
    show (x + c * I : ℂ).re < 0
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, sub_zero, mul_one,
      add_zero]
    rcases hx with h1 | h1 <;> linarith [h1.2]
  have e1 := hi π
  have e2 : IntervalIntegrable (fun x : ℝ => keyG ν z (x - π * I)) volume u₀ u := by
    have := hi (-π); simp only [ofReal_neg, neg_mul, ← sub_eq_add_neg] at this; exact this
  rw [intervalIntegral.integral_sub e1 e2]
  linear_combination -I * hC + ((∫ φ in (-π)..π, keyG ν z (u + φ * I)) -
    ∫ φ in (-π)..π, keyG ν z (u₀ + φ * I)) * I_sq


theorem continuousOn_keyG_line (ν z : ℂ) (c : ℝ) :
    ContinuousOn (fun x : ℝ => keyG ν z (x + c * I)) (Iio 0) :=
  (continuousOn_keyG ν z).comp (by fun_prop) fun x (hx : x < 0) => by
    show (x + c * I : ℂ).re < 0
    simpa using hx

theorem hasDerivAt_keyCircle (ν z : ℂ) {u : ℝ} (hu : u < 0) :
    HasDerivAt (fun u : ℝ => ∫ φ in (-π)..π, keyG ν z (u + φ * I))
      (-I * (keyG ν z (u + π * I) - keyG ν z (u - π * I))) u := by
  set u₀ : ℝ := u - 1
  have hu₀ : u₀ < 0 := by simp only [u₀]; linarith
  have hD : ContinuousOn (fun x : ℝ => keyG ν z (x + π * I) - keyG ν z (x - π * I)) (Iio 0) := by
    refine (continuousOn_keyG_line ν z π).sub ?_
    have := continuousOn_keyG_line ν z (-π)
    simp only [ofReal_neg, neg_mul, ← sub_eq_add_neg] at this
    exact this
  have hint : IntervalIntegrable (fun x : ℝ => keyG ν z (x + π * I) - keyG ν z (x - π * I))
      volume u₀ u := by
    refine (hD.mono fun x hx => ?_).intervalIntegrable
    rw [mem_uIcc] at hx; show x < 0
    rcases hx with h1 | h1 <;> linarith [h1.2, h1.1]
  have hF := intervalIntegral.integral_hasDerivAt_right hint
    ((hD.mono fun x hx => hx).stronglyMeasurableAtFilter isOpen_Iio u hu)
    (hD.continuousAt (Iio_mem_nhds hu))
  have h := (hF.const_mul (-I)).const_add (∫ φ in (-π)..π, keyG ν z (u₀ + φ * I))
  refine (h.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards [Iio_mem_nhds hu] with x hx
  rw [keyCircle_eq ν z hu₀ hx]; ring

theorem cexp_log_mul_cpow {δ : ℝ} (hδ : 0 < δ) (s : ℂ) :
    cexp (s * Real.log δ) = (δ : ℂ) ^ s := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 hδ.ne'), ← ofReal_log hδ.le, mul_comm]

theorem keyG_log_pm (ν z : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < 2) (σ : ℂ) (hσ : cexp (σ * I) = -1) :
    keyG ν z (Real.log δ + σ * I) =
      -(I * δ) * cexp ((ν - 1 / 2) * (σ * I)) * poissonH ν z (1 - δ) := by
  have he : cexp ((Real.log δ : ℂ) + σ * I) = -(δ : ℂ) := by
    rw [Complex.exp_add, ← ofReal_exp, Real.exp_log hδ, hσ]; ring
  rw [keyG, he, poissonH, show cexp ((ν - 1 / 2) * ((Real.log δ : ℂ) + σ * I)) =
      cexp ((ν - 1 / 2) * Real.log δ) * cexp ((ν - 1 / 2) * (σ * I)) by
      rw [mul_add, Complex.exp_add], cexp_log_mul_cpow hδ,
    show (2 : ℂ) + -(δ : ℂ) = ((2 - δ : ℝ) : ℂ) by push_cast; ring,
    show ((1 - (1 - δ) ^ 2 : ℝ) : ℂ) = ((δ * (2 - δ) : ℝ) : ℂ) by push_cast; ring,
    ofReal_mul, mul_cpow_ofReal_nonneg hδ.le (by linarith)]
  push_cast
  ring_nf

theorem continuousOn_poissonH (ν z : ℂ) : ContinuousOn (poissonH ν z) (Ioo (-1) 1) := by
  intro t ht
  have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  refine ContinuousAt.continuousWithinAt ?_
  unfold poissonH
  refine ContinuousAt.mul ?_ (by fun_prop)
  refine ContinuousAt.cpow (by fun_prop) continuousAt_const ?_
  exact ofReal_mem_slitPlane.2 hpos

theorem hasDerivAt_poissonSeg (ν z : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    HasDerivAt (fun δ : ℝ => ∫ t in (0 : ℝ)..(1 - δ), poissonH ν z t) (-poissonH ν z (1 - δ)) δ := by
  have hb : 1 - δ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hint : IntervalIntegrable (poissonH ν z) volume 0 (1 - δ) := by
    refine ((continuousOn_poissonH ν z).mono fun t ht => ?_).intervalIntegrable
    rw [mem_uIcc] at ht
    rcases ht with h1 | h1 <;> exact ⟨by linarith [h1.1, h1.2], by linarith [h1.1, h1.2]⟩
  have hF := intervalIntegral.integral_hasDerivAt_right hint
    ((continuousOn_poissonH ν z).stronglyMeasurableAtFilter isOpen_Ioo _ hb)
    ((continuousOn_poissonH ν z).continuousAt (isOpen_Ioo.mem_nhds hb))
  have := hF.scomp δ ((hasDerivAt_id' δ).const_sub 1)
  simp only [neg_smul, one_smul] at this
  exact this

/-- The loop does not depend on `δ ∈ (0, 1)`: its derivative vanishes. -/
theorem hasDerivAt_hankelLoop20 (ν z : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    HasDerivAt (hankelLoop20 ν z) 0 δ := by
  have hS := hasDerivAt_poissonSeg ν z hδ hδ1
  have hlog : Real.log δ < 0 := Real.log_neg hδ hδ1
  have hC := (hasDerivAt_keyCircle ν z hlog).scomp δ (Real.hasDerivAt_log hδ.ne')
  have h := ((hS.const_mul (cexp (-(π * I * (ν - 1 / 2))))).add hC).sub
    (hS.const_mul (cexp (π * I * (ν - 1 / 2))))
  refine h.congr_deriv ?_
  have hp := keyG_log_pm ν z hδ (by linarith) π exp_pi_mul_I
  have hm := keyG_log_pm ν z hδ (by linarith) (-π) (by
    rw [neg_mul, Complex.exp_neg, exp_pi_mul_I]; norm_num)
  rw [show ((Real.log δ : ℂ) - π * I) = Real.log δ + ((-π : ℂ)) * I by ring, hm, hp]
  have hδ0 : (δ : ℂ) ≠ 0 := ofReal_ne_zero.2 hδ.ne'
  rw [Complex.real_smul]
  push_cast
  field_simp
  ring_nf
  rw [I_sq]; ring

theorem hankelLoop20_const (ν z : ℂ) {δ δ' : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hδ' : 0 < δ')
    (hδ'1 : δ' < 1) : hankelLoop20 ν z δ = hankelLoop20 ν z δ' := by
  wlog hle : δ ≤ δ' generalizing δ δ'
  · exact (this hδ' hδ'1 hδ hδ1 (le_of_not_ge hle)).symm
  have := constant_of_has_deriv_right_zero (f := hankelLoop20 ν z) (a := δ) (b := δ')
    (fun x hx => (hasDerivAt_hankelLoop20 ν z (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt)
    (fun x hx => (hasDerivAt_hankelLoop20 ν z (by linarith [hx.1]) (by linarith [hx.2])).hasDerivWithinAt)
    δ' ⟨hle, le_rfl⟩
  exact this.symm


theorem rpow_le_three_rpow_abs {x a : ℝ} (h1 : 1 ≤ x) (h3 : x ≤ 3) : x ^ a ≤ 3 ^ |a| :=
  (Real.rpow_le_rpow_of_exponent_le h1 (le_abs_self a)).trans
    (Real.rpow_le_rpow (by linarith) h3 (abs_nonneg a))

/-- The circle integrand is `O(δ^{ℜν+½})`. -/
theorem norm_keyG_le (ν z : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) {φ : ℝ} (hφ : |φ| ≤ π) :
    ‖keyG ν z (Real.log δ + φ * I)‖ ≤
      Real.exp (2 * ‖z‖) * Real.exp (2 * π * |ν.im|) * 3 ^ |ν.re - 1 / 2| * δ ^ (ν.re + 1 / 2) := by
  set w : ℂ := Real.log δ + φ * I
  have hew : ‖cexp w‖ = δ := by
    rw [Complex.norm_exp]; simp [w, Real.exp_log hδ]
  have h1 : ‖cos (z * (1 + cexp w))‖ ≤ Real.exp (2 * ‖z‖) := by
    refine (norm_cos_le_exp _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul]
    have : ‖1 + cexp w‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one, hew]; linarith)
    nlinarith [norm_nonneg z]
  have h2 : ‖cexp ((ν - 1 / 2) * w)‖ ≤ δ ^ (ν.re - 1 / 2) * Real.exp (π * |ν.im|) := by
    rw [Complex.norm_exp, Real.rpow_def_of_pos hδ, ← Real.exp_add]
    apply Real.exp_le_exp.2
    simp only [w, mul_re, sub_re, add_re, ofReal_re, ofReal_im, mul_im, I_re, I_im, sub_im,
      add_im, one_div, inv_re, inv_im]
    norm_num
    have : -(ν.im * φ) ≤ π * |ν.im| := by
      have := abs_mul ν.im φ
      have := neg_abs_le (ν.im * φ)
      nlinarith [abs_nonneg ν.im]
    nlinarith
  have hn1 : 1 ≤ ‖2 + cexp w‖ := by
    have := norm_sub_norm_le (2 : ℂ) (-cexp w)
    rw [sub_neg_eq_add, norm_neg, hew] at this
    norm_num at this; linarith
  have hn3 : ‖2 + cexp w‖ ≤ 3 := (norm_add_le _ _).trans (by rw [hew]; norm_num; linarith)
  have h3 : ‖(2 + cexp w) ^ (ν - 1 / 2)‖ ≤ 3 ^ |ν.re - 1 / 2| * Real.exp (π * |ν.im|) := by
    refine (norm_cpow_le_exp _ _).trans ?_
    have : (ν - 1 / 2).re = ν.re - 1 / 2 := by simp
    have : (ν - 1 / 2).im = ν.im := by simp
    rw [‹(ν - 1 / 2).re = _›, ‹(ν - 1 / 2).im = _›]
    gcongr
    exact rpow_le_three_rpow_abs hn1 hn3
  have h4 : ‖I * cexp w‖ = δ := by rw [norm_mul, norm_I, one_mul, hew]
  rw [keyG, norm_mul, norm_mul, norm_mul, h4]
  calc ‖cos (z * (1 + cexp w))‖ * ‖cexp ((ν - 1 / 2) * w)‖ * ‖(2 + cexp w) ^ (ν - 1 / 2)‖ * δ
      ≤ Real.exp (2 * ‖z‖) * (δ ^ (ν.re - 1 / 2) * Real.exp (π * |ν.im|)) *
          (3 ^ |ν.re - 1 / 2| * Real.exp (π * |ν.im|)) * δ := by gcongr
    _ = _ := by
        rw [show ν.re + 1 / 2 = (ν.re - 1 / 2) + 1 by ring, Real.rpow_add_one hδ.ne',
          show 2 * π * |ν.im| = π * |ν.im| + π * |ν.im| by ring, Real.exp_add]
        ring

/-- As `δ → 0⁺` (`ℜν > −½`) the loop tends to `(e^{−πi(ν−½)} − e^{πi(ν−½)}) ∫₀¹ (1 − t²)^{ν−½} cos(zt) dt`. -/
theorem tendsto_hankelLoop20 {ν : ℂ} (hν : -1 / 2 < ν.re) (z : ℂ) :
    Tendsto (hankelLoop20 ν z) (𝓝[>] 0)
      (𝓝 ((cexp (-(π * I * (ν - 1 / 2))) - cexp (π * I * (ν - 1 / 2))) *
        ∫ t in (0 : ℝ)..1, poissonH ν z t)) := by
  have hc : -1 < (ν - 1 / 2).re := by simp; linarith
  have hint : IntervalIntegrable (poissonH ν z) volume 0 1 := intervalIntegrable_poisson hc z
  have hP := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  have hg : Tendsto (fun δ : ℝ => 1 - δ) (𝓝[>] 0) (𝓝[[[0, 1]]] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun δ : ℝ => 1 - δ) (𝓝 0) (𝓝 (1 - 0)) := tendsto_const_nhds.sub tendsto_id
      rw [sub_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with δ h0 h1
      rw [uIcc_of_le zero_le_one]
      exact ⟨by linarith [h1.out], by linarith [h0.out]⟩
  have hS : Tendsto (fun δ : ℝ => ∫ t in (0 : ℝ)..(1 - δ), poissonH ν z t) (𝓝[>] 0)
      (𝓝 (∫ t in (0 : ℝ)..1, poissonH ν z t)) :=
    (hP 1 right_mem_uIcc).tendsto.comp hg
  set K := Real.exp (2 * ‖z‖) * Real.exp (2 * π * |ν.im|) * 3 ^ |ν.re - 1 / 2|
  have hC : Tendsto (fun δ : ℝ => ∫ φ in (-π)..π, keyG ν z (Real.log δ + φ * I)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun δ => K * δ ^ (ν.re + 1 / 2) * |π - -π|) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with δ h0 h1
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun φ hφ => ?_
      have hφ' : |φ| ≤ π := by
        rw [uIoc_of_le (by linarith [Real.pi_pos])] at hφ; exact abs_le.2 ⟨hφ.1.le, hφ.2⟩
      exact norm_keyG_le ν z h0.out h1.out hφ'
    · have hr : Tendsto (fun δ : ℝ => δ ^ (ν.re + 1 / 2)) (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 (ν.re + 1 / 2) (Or.inr (by linarith))).tendsto
        rw [Real.zero_rpow (by linarith)] at this
        exact this.mono_left nhdsWithin_le_nhds
      have := (hr.const_mul K).mul_const |π - -π|
      simpa [mul_assoc] using this
  have := ((hS.const_mul (cexp (-(π * I * (ν - 1 / 2))))).add hC).sub
    (hS.const_mul (cexp (π * I * (ν - 1 / 2))))
  rw [add_zero, ← sub_mul] at this
  exact this

/-- For `ℜν > −½`: the loop equals `2i cos(νπ) ∫₀¹ (1 − t²)^{ν−½} cos(zt) dt` for every `δ ∈ (0, 1)`. -/
theorem hankelLoop20_eq {ν : ℂ} (hν : -1 / 2 < ν.re) (z : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    hankelLoop20 ν z δ = 2 * I * cos (ν * π) * ∫ t in (0 : ℝ)..1, poissonH ν z t := by
  have h := tendsto_hankelLoop20 hν z
  have hconst : Tendsto (hankelLoop20 ν z) (𝓝[>] 0) (𝓝 (hankelLoop20 ν z δ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with δ' h0 h1
    exact hankelLoop20_const ν z hδ hδ1 h0.out h1.out
  rw [tendsto_nhds_unique hconst h]
  congr 1
  rw [show -(π * I * (ν - 1 / 2)) = -((ν * π - π / 2) * I) by ring,
    show π * I * (ν - 1 / 2) = (ν * π - π / 2) * I by ring, exp_neg_sub_exp, sin_sub_pi_div_two]
  ring


/-! ### The loop is entire in `ν` -/

/-- `ν ↦ ∫_a^b A(t) e^{νB(t)} dt` is entire for `A`, `B` continuous on `[a, b]`. -/
theorem differentiable_intervalIntegral_mul_cexp {A B : ℝ → ℂ} {a b : ℝ} (hA : ContinuousOn A [[a, b]])
    (hB : ContinuousOn B [[a, b]]) :
    Differentiable ℂ fun ν : ℂ => ∫ t in a..b, A t * cexp (ν * B t) := by
  intro ν₀
  obtain ⟨MA, hMA⟩ := isCompact_uIcc.exists_bound_of_continuousOn hA
  obtain ⟨MB, hMB⟩ := isCompact_uIcc.exists_bound_of_continuousOn hB
  have hsub : Ι a b ⊆ [[a, b]] := uIoc_subset_uIcc
  have hcont : ∀ ν : ℂ, ContinuousOn (fun t => A t * cexp (ν * B t)) [[a, b]] := fun ν =>
    hA.mul ((continuousOn_const.mul hB).cexp)
  have hcont' : ContinuousOn (fun t => A t * B t * cexp (ν₀ * B t)) [[a, b]] :=
    (hA.mul hB).mul ((continuousOn_const.mul hB).cexp)
  have hd := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := a) (b := b) (x₀ := ν₀)
    (F := fun ν t => A t * cexp (ν * B t)) (F' := fun ν t => A t * B t * cexp (ν * B t))
    (bound := fun _ => MA * MB * Real.exp ((‖ν₀‖ + 1) * MB))
    (Metric.ball_mem_nhds ν₀ one_pos)
    (Eventually.of_forall fun ν => ((hcont ν).mono hsub).aestronglyMeasurable measurableSet_uIoc)
    ((hcont ν₀).intervalIntegrable)
    ((hcont'.mono hsub).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun t ht ν hν => by
      have h1 := hMA t (hsub ht)
      have h2 := hMB t (hsub ht)
      have hν' : ‖ν‖ ≤ ‖ν₀‖ + 1 := by
        have := norm_sub_norm_le ν ν₀
        rw [Metric.mem_ball, dist_eq_norm] at hν; linarith
      rw [norm_mul, norm_mul]
      have h3 : ‖cexp (ν * B t)‖ ≤ Real.exp ((‖ν₀‖ + 1) * MB) := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.2 ((re_le_norm _).trans ?_)
        rw [norm_mul]
        exact mul_le_mul hν' h2 (norm_nonneg _) (by positivity)
      have hMB0 : 0 ≤ MB := (norm_nonneg _).trans h2
      have hMA0 : 0 ≤ MA := (norm_nonneg _).trans h1
      calc ‖A t‖ * ‖B t‖ * ‖cexp (ν * B t)‖ ≤ MA * MB * Real.exp ((‖ν₀‖ + 1) * MB) := by
            gcongr)
    intervalIntegrable_const
    (Eventually.of_forall fun t _ ν _ => by
      have := (((hasDerivAt_id ν).mul_const (B t)).cexp).const_mul (A t)
      exact this.congr_deriv (by simp only [id]; ring))
  exact hd.2.differentiableAt

theorem poissonH_eq_exp (ν z : ℂ) {t : ℝ} (ht : 0 < 1 - t ^ 2) :
    poissonH ν z t = (cexp (-(1 / 2) * Real.log (1 - t ^ 2)) * cos (z * t)) *
      cexp (ν * Real.log (1 - t ^ 2)) := by
  rw [poissonH, cpow_def_of_ne_zero (ofReal_ne_zero.2 ht.ne'), ← ofReal_log ht.le,
    show cexp (((Real.log (1 - t ^ 2) : ℝ) : ℂ) * (ν - 1 / 2)) =
      cexp (-(1 / 2) * ((Real.log (1 - t ^ 2) : ℝ) : ℂ)) * cexp (ν * ((Real.log (1 - t ^ 2) : ℝ) : ℂ))
      by rw [← Complex.exp_add]; ring_nf]
  ring

theorem differentiable_poissonSeg (z : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    Differentiable ℂ fun ν => ∫ t in (0 : ℝ)..(1 - δ), poissonH ν z t := by
  have hpos : ∀ t ∈ [[(0 : ℝ), 1 - δ]], 0 < 1 - t ^ 2 := fun t ht => by
    rw [uIcc_of_le (by linarith)] at ht
    nlinarith [ht.1, ht.2]
  have hL : ContinuousOn (fun t : ℝ => ((Real.log (1 - t ^ 2) : ℝ) : ℂ)) [[(0 : ℝ), 1 - δ]] :=
    continuous_ofReal.comp_continuousOn
      ((continuousOn_const.sub (continuousOn_id.pow 2)).log fun t ht => (hpos t ht).ne')
  have h := differentiable_intervalIntegral_mul_cexp
    (A := fun t : ℝ => cexp (-(1 / 2) * Real.log (1 - t ^ 2)) * cos (z * t))
    (B := fun t : ℝ => ((Real.log (1 - t ^ 2) : ℝ) : ℂ))
    ((continuousOn_const.mul hL).cexp.mul
      (by fun_prop : Continuous fun t : ℝ => cos (z * t)).continuousOn) hL
  convert h using 2 with ν
  exact intervalIntegral.integral_congr fun t ht => poissonH_eq_exp ν z (hpos t ht)

theorem keyG_eq_exp (ν z : ℂ) {w : ℂ} (hw : w.re < 0) :
    keyG ν z w = (cos (z * (1 + cexp w)) * cexp (-(1 / 2) * (w + log (2 + cexp w))) *
      (I * cexp w)) * cexp (ν * (w + log (2 + cexp w))) := by
  have h0 : (2 : ℂ) + cexp w ≠ 0 := slitPlane_ne_zero (two_add_cexp_mem_slitPlane hw)
  rw [keyG, cpow_def_of_ne_zero h0]
  have e : cexp ((ν - 1 / 2) * w) * cexp (log (2 + cexp w) * (ν - 1 / 2)) =
      cexp (-(1 / 2) * (w + log (2 + cexp w))) * cexp (ν * (w + log (2 + cexp w))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  linear_combination (cos (z * (1 + cexp w)) * (I * cexp w)) * e

theorem differentiable_keyCircle (z : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    Differentiable ℂ fun ν => ∫ φ in (-π)..π, keyG ν z (Real.log δ + φ * I) := by
  have hlog : Real.log δ < 0 := Real.log_neg hδ hδ1
  have hre : ∀ φ : ℝ, ((Real.log δ : ℂ) + φ * I).re < 0 := fun φ => by simpa using hlog
  have hw : Continuous fun φ : ℝ => ((Real.log δ : ℂ) + φ * I) := by fun_prop
  have hL : ContinuousOn (fun φ : ℝ => ((Real.log δ : ℂ) + φ * I) +
      log (2 + cexp ((Real.log δ : ℂ) + φ * I))) [[-π, π]] := by
    refine (hw.continuousOn).add (ContinuousOn.clog (by fun_prop) fun φ _ =>
      two_add_cexp_mem_slitPlane (hre φ))
  have h := differentiable_intervalIntegral_mul_cexp
    (A := fun φ : ℝ => cos (z * (1 + cexp ((Real.log δ : ℂ) + φ * I))) *
      cexp (-(1 / 2) * (((Real.log δ : ℂ) + φ * I) + log (2 + cexp ((Real.log δ : ℂ) + φ * I)))) *
      (I * cexp ((Real.log δ : ℂ) + φ * I)))
    (B := fun φ : ℝ => ((Real.log δ : ℂ) + φ * I) + log (2 + cexp ((Real.log δ : ℂ) + φ * I)))
    (((by fun_prop : Continuous fun φ : ℝ => cos (z * (1 + cexp ((Real.log δ : ℂ) + φ * I)))).continuousOn.mul
      (continuousOn_const.mul hL).cexp).mul
      (by fun_prop : Continuous fun φ : ℝ => I * cexp ((Real.log δ : ℂ) + φ * I)).continuousOn) hL
  convert h using 2 with ν
  exact intervalIntegral.integral_congr fun φ _ => keyG_eq_exp ν z (hre φ)

theorem differentiable_hankelLoop20 (z : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    Differentiable ℂ fun ν => hankelLoop20 ν z δ := by
  have hS := differentiable_poissonSeg z hδ hδ1
  have hC := differentiable_keyCircle z hδ hδ1
  unfold hankelLoop20
  exact (((by fun_prop : Differentiable ℂ fun ν : ℂ => cexp (-(π * I * (ν - 1 / 2))))).mul hS |>.add
    hC).sub ((by fun_prop : Differentiable ℂ fun ν : ℂ => cexp (π * I * (ν - 1 / 2))).mul hS)


/-- `π Γ(½ − ν)⁻¹ Γ(ν + ½)⁻¹ = cos νπ` (reflection; both sides vanish at the half-integers). -/
theorem pi_mul_inv_Gamma_half (ν : ℂ) :
    π * (Gamma (1 / 2 - ν))⁻¹ * (Gamma (ν + 1 / 2))⁻¹ = cos (ν * π) := by
  have h := Complex.Gamma_mul_Gamma_one_sub (ν + 1 / 2)
  rw [show 1 - (ν + 1 / 2) = 1 / 2 - ν by ring, show (π : ℂ) * (ν + 1 / 2) = ν * π + π / 2 by ring,
    sin_add_pi_div_two] at h
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  by_cases hc : cos (ν * π) = 0
  · rw [hc, div_zero, mul_eq_zero] at h
    rw [hc]
    rcases h with h | h <;> rw [h] <;> simp
  · rw [mul_assoc, ← mul_inv, mul_comm (Gamma (1 / 2 - ν)), h]
    field_simp

/-- **DLMF 10.9.20** (Hankel): for `ν ≠ ½, 3/2, …` and `z ≠ 0`,
`J_ν(z) = Γ(½ − ν)(½z)^ν/(π^{3/2} i) ∫_0^{(1+)} cos(zt)(t² − 1)^{ν−½} dt`, the loop around `t = 1`
(not enclosing `−1`) being the keyhole `hankelLoop20` of any radius `δ ∈ (0, 1)`. -/
theorem dlmf_10_9_20 {ν : ℂ} (hν : ∀ n : ℕ, ν ≠ n + 1 / 2) {z : ℂ} (hz : z ≠ 0) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    besselJ ν z = Gamma (1 / 2 - ν) * (1 / 2 * z) ^ ν / (((π * √π : ℝ) : ℂ) * I) *
      hankelLoop20 ν z δ := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hsπ : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hz2 : (1 / 2 * z) ≠ 0 := mul_ne_zero (by norm_num) hz
  set F : ℂ → ℂ := fun μ => ((π * √π : ℝ) : ℂ) * I * (Gamma (1 / 2 - μ))⁻¹ * besselJ μ z -
    (1 / 2 * z) ^ μ * hankelLoop20 μ z δ
  have hF : Differentiable ℂ F := by
    have hG : Differentiable ℂ fun μ : ℂ => (Gamma (1 / 2 - μ))⁻¹ := by
      intro μ
      have := (Complex.differentiable_one_div_Gamma (1 / 2 - μ)).comp μ
        ((differentiableAt_const (1 / 2 : ℂ)).sub differentiableAt_id)
      exact this
    exact ((differentiable_const _).mul hG |>.mul (dlmf_10_2_2_entire_nu hz)).sub
      ((differentiable_id.const_cpow (Or.inl hz2)).mul (differentiable_hankelLoop20 z hδ hδ1))
  have hF0 : ∀ μ : ℂ, -1 / 2 < μ.re → F μ = 0 := by
    intro μ hμ
    simp only [F]
    rw [hankelLoop20_eq hμ z hδ hδ1, dlmf_10_9_4_t hμ z]
    have hr := pi_mul_inv_Gamma_half μ
    have hsq : ((π * √π : ℝ) : ℂ) = π * ((√π : ℝ) : ℂ) := by push_cast; ring
    rw [hsq, ← hr]
    simp only [poissonH]
    field_simp
    ring
  have hFz : F = 0 := by
    have := (hF.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ (1 : ℂ)) (by
        filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
          (show (-1 / 2 : ℝ) < (1 : ℂ).re by norm_num)] with μ hμ
        exact hF0 μ hμ)
    funext μ; exact this (mem_univ μ)
  have hFν := congrFun hFz ν
  simp only [F, Pi.zero_apply] at hFν
  have hG0 : Gamma (1 / 2 - ν) ≠ 0 := Complex.Gamma_ne_zero fun m h => hν m (by linear_combination -h)
  have hpos : ((π * √π : ℝ) : ℂ) * I ≠ 0 :=
    mul_ne_zero (by push_cast; exact mul_ne_zero hπ hsπ) I_ne_zero
  rw [sub_eq_zero] at hFν
  have hGG : Gamma (1 / 2 - ν) * (Gamma (1 / 2 - ν))⁻¹ = 1 := mul_inv_cancel₀ hG0
  rw [div_mul_eq_mul_div, eq_div_iff hpos]
  linear_combination Gamma (1 / 2 - ν) * hFν - (((π * √π : ℝ) : ℂ) * I * besselJ ν z) * hGG

end Azurite.DLMF
