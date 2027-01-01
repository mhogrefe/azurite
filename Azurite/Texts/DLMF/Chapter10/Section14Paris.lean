/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section14Watson

@[expose] public section

/-!
# DLMF 10.14.7 (Paris 1984)

`1 ≤ J_ν(νx)/(x^ν J_ν(ν)) ≤ e^{ν(1−x)}`, `ν ≥ 0`, `0 < x ≤ 1`.

Paris's paper was not available; this is an elementary argument with the same content. On
`(0, ν]` both `J_ν` and `J_{ν+1}` are positive (Watson's representation, `besselJ_mul_pos`).
* `z^{−ν}J_ν(z)` decreases (`(z^{−ν}J_ν)′ = −z^{−ν}J_{ν+1}`): the lower bound.
* `r = J_{ν+1}/J_ν` solves `r′ = 1 − (2ν+1)r/z + r²`, so `r′ < 0` wherever `r = 1`, `z ≤ ν`; with
  `r → 0` at `0⁺` the barrier lemma `image_le_of_deriv_right_lt_deriv_boundary'` gives `r ≤ 1`.
  Hence `z^{−ν}e^{z}J_ν(z)` increases (derivative `z^{−ν}e^{z}(J_ν − J_{ν+1})`): the upper bound.
-/

open Complex Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-- `J_μ(z)` on the positive axis, as a real function. -/
noncomputable def besselJR (μ z : ℝ) : ℝ := (besselJ μ (z : ℂ)).re

theorem besselJR_eq {μ z : ℝ} (hz : 0 < z) : (besselJR μ z : ℂ) = besselJ μ (z : ℂ) :=
  Complex.ext (by simp [besselJR]) (by simp [besselJ_ofReal_im μ hz])

theorem hasDerivAt_besselJR (μ : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (besselJR μ) (μ / z * besselJR μ z - besselJR (μ + 1) z) z := by
  have hw : (z : ℂ) ∈ slitPlane := by rw [mem_slitPlane_iff]; left; simpa using hz
  have h := hasDerivAt_cylinderC 1 0 (μ : ℂ) hw
  rw [show cylinderC 1 0 (μ : ℂ) = besselJ (μ : ℂ) from funext fun w => (cylinderC_besselJ _ _).symm]
    at h
  simp only [← cylinderC_besselJ] at h
  have e : (μ : ℂ) / z * besselJ (μ : ℂ) z - besselJ ((μ : ℂ) + 1) z =
      ((μ / z * besselJR μ z - besselJR (μ + 1) z : ℝ) : ℂ) := by
    rw [show (μ : ℂ) + 1 = ((μ + 1 : ℝ) : ℂ) by push_cast; rfl, ← besselJR_eq hz, ← besselJR_eq hz]
    push_cast; ring
  rw [e] at h
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt z h.comp_ofReal
  refine h2.congr_deriv ?_
  simp

theorem besselJR_rec (μ : ℝ) {z : ℝ} (hz : 0 < z) :
    besselJR μ z + besselJR (μ + 2) z = 2 * (μ + 1) / z * besselJR (μ + 1) z := by
  have h := cylinderC_rec 1 0 ((μ + 1 : ℝ) : ℂ) (ofReal_ne_zero.2 hz.ne')
  simp only [← cylinderC_besselJ] at h
  rw [show ((μ + 1 : ℝ) : ℂ) - 1 = (μ : ℂ) by push_cast; ring,
    show ((μ + 1 : ℝ) : ℂ) + 1 = ((μ + 2 : ℝ) : ℂ) by push_cast; ring,
    ← besselJR_eq hz, ← besselJR_eq hz, ← besselJR_eq hz] at h
  exact_mod_cast h

theorem hasDerivAt_besselJR_succ (μ : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (besselJR (μ + 1)) (besselJR μ z - (μ + 1) / z * besselJR (μ + 1) z) z := by
  refine (hasDerivAt_besselJR (μ + 1) hz).congr_deriv ?_
  have h := besselJR_rec μ hz
  rw [show μ + 1 + 1 = μ + 2 by ring]
  field_simp
  field_simp at h
  linarith

theorem besselJR_pos {μ z : ℝ} (hμ : 0 < μ) (hz : 0 < z) (hzμ : z ≤ μ) : 0 < besselJR μ z := by
  have h := (besselJ_mul_pos hμ.le (x := z / μ) (by positivity) ((div_le_one hμ).2 hzμ)).1
  rwa [show μ * (z / μ) = z by field_simp] at h


theorem besselE_zero' (μ : ℂ) : besselE μ 0 = 1 / Gamma (μ + 1) := by
  unfold besselE
  rw [tsum_eq_single 0 (fun k hk => by simp [zero_pow hk])]
  simp [besselC]

/-- `r = J_{ν+1}/J_ν → 0` as `z → 0⁺`. -/
theorem tendsto_besselJR_ratio {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun t => besselJR (ν + 1) t / besselJR ν t) (𝓝[>] 0) (𝓝 0) := by
  have hE0 : besselE (ν : ℂ) 0 ≠ 0 := by
    rw [besselE_zero']
    exact one_div_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))
  have hc : ContinuousAt (fun t : ℝ => (1 / 2 * (t : ℂ)) * besselE ((ν + 1 : ℝ) : ℂ) t /
      besselE (ν : ℂ) t) 0 := by
    have h1 := (differentiable_besselE_z ((ν + 1 : ℝ) : ℂ)).continuous
    have h2 := (differentiable_besselE_z (ν : ℂ)).continuous
    refine ContinuousAt.div (by fun_prop) (h2.continuousAt.comp continuous_ofReal.continuousAt) ?_
    simpa using hE0
  have ht := (Complex.continuous_re.tendsto _).comp (hc.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
  simp only [ofReal_zero, mul_zero, zero_mul, zero_div, zero_re] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (htp : 0 < t)
  simp only [Function.comp_apply]
  have hJ : ((besselJR (ν + 1) t / besselJR ν t : ℝ) : ℂ) =
      (1 / 2 * (t : ℂ)) * besselE ((ν + 1 : ℝ) : ℂ) t / besselE (ν : ℂ) t := by
    have hh : (1 / 2 * (t : ℂ)) ≠ 0 := by simp [htp.ne']
    have hp : (1 / 2 * (t : ℂ)) ^ (ν : ℂ) ≠ 0 := cpow_ne_zero_iff.2 (Or.inl hh)
    rw [ofReal_div, besselJR_eq htp, besselJR_eq htp, besselJ_eq_mul_besselE,
      besselJ_eq_mul_besselE, show ((ν + 1 : ℝ) : ℂ) = (ν : ℂ) + 1 by push_cast; rfl,
      cpow_add _ _ hh, cpow_one, mul_assoc, mul_div_mul_left _ _ hp, mul_div_assoc]
  rw [← hJ, ofReal_re]

/-- The Riccati equation for `r = J_{ν+1}/J_ν`. -/
theorem hasDerivAt_besselJR_ratio {ν z : ℝ} (hν : 0 < ν) (hz : 0 < z) (hzν : z ≤ ν) :
    HasDerivAt (fun t => besselJR (ν + 1) t / besselJR ν t)
      (1 - (2 * ν + 1) / z * (besselJR (ν + 1) z / besselJR ν z) +
        (besselJR (ν + 1) z / besselJR ν z) ^ 2) z := by
  have ha := besselJR_pos hν hz hzν
  refine ((hasDerivAt_besselJR_succ ν hz).div (hasDerivAt_besselJR ν hz) ha.ne').congr_deriv ?_
  field_simp
  ring

/-- `J_{ν+1}(z) ≤ J_ν(z)` for `0 < z ≤ ν`. -/
theorem besselJR_succ_le {ν z : ℝ} (hν : 0 < ν) (hz : 0 < z) (hzν : z ≤ ν) :
    besselJR (ν + 1) z ≤ besselJR ν z := by
  set r := fun t => besselJR (ν + 1) t / besselJR ν t with hr
  -- a starting point `a₀ ∈ (0, z)` with `r(a₀) ≤ 1`
  obtain ⟨a₀, ha₀r, ha₀⟩ : ∃ a₀, r a₀ < 1 ∧ a₀ ∈ Ioo 0 z :=
    ((tendsto_besselJR_ratio hν).eventually (Iio_mem_nhds one_pos)).and
      (Ioo_mem_nhdsGT hz) |>.exists
  have hd : ∀ t ∈ Icc a₀ ν, HasDerivAt r
      (1 - (2 * ν + 1) / t * r t + r t ^ 2) t := fun t ht =>
    hasDerivAt_besselJR_ratio hν (ha₀.1.trans_le ht.1) ht.2
  have hle := image_le_of_deriv_right_lt_deriv_boundary' (a := a₀) (b := ν) (f := r)
    (f' := fun t => 1 - (2 * ν + 1) / t * r t + r t ^ 2) (B := fun _ => 1) (B' := fun _ => 0)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) ha₀r.le continuousOn_const
    (fun t _ => hasDerivWithinAt_const _ _ _)
    (fun t ht hrt => by
      rw [hrt]
      have ht0 : 0 < t := ha₀.1.trans_le ht.1
      have : 2 < (2 * ν + 1) / t := by
        rw [lt_div_iff₀ ht0]; linarith [ht.2]
      nlinarith)
    ⟨ha₀.2.le, hzν⟩
  have ha := besselJR_pos hν hz hzν
  simp only [hr] at hle
  rwa [div_le_one ha] at hle


theorem hasDerivAt_rpow_neg_mul_besselJR {ν z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t => t ^ (-ν) * besselJR ν t) (-(z ^ (-ν) * besselJR (ν + 1) z)) z := by
  refine ((Real.hasDerivAt_rpow_const (Or.inl hz.ne')).mul (hasDerivAt_besselJR ν hz)).congr_deriv ?_
  rw [Real.rpow_sub_one hz.ne']
  field_simp
  ring

theorem hasDerivAt_rpow_neg_mul_exp_mul_besselJR {ν z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t => t ^ (-ν) * Real.exp t * besselJR ν t)
      (z ^ (-ν) * Real.exp z * (besselJR ν z - besselJR (ν + 1) z)) z := by
  refine (((Real.hasDerivAt_rpow_const (Or.inl hz.ne')).mul (Real.hasDerivAt_exp z)).mul
    (hasDerivAt_besselJR ν hz)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [Real.rpow_sub_one hz.ne']
  field_simp
  ring

/-- `z^{−ν}J_ν(z)` decreases on `(0, ν]`. -/
theorem rpow_neg_mul_besselJR_anti {ν z₁ z₂ : ℝ} (hν : 0 < ν) (hz₁ : 0 < z₁) (h12 : z₁ ≤ z₂)
    (hz₂ : z₂ ≤ ν) : z₂ ^ (-ν) * besselJR ν z₂ ≤ z₁ ^ (-ν) * besselJR ν z₁ := by
  have hd : ∀ t ∈ Icc z₁ z₂, HasDerivAt (fun t => t ^ (-ν) * besselJR ν t)
      (-(t ^ (-ν) * besselJR (ν + 1) t)) t := fun t ht =>
    hasDerivAt_rpow_neg_mul_besselJR (hz₁.trans_le ht.1)
  refine antitoneOn_of_deriv_nonpos (convex_Icc z₁ z₂)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => ?_) ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12
  rw [interior_Icc] at ht
  rw [(hd t (Ioo_subset_Icc_self ht)).deriv]
  have ht0 : 0 < t := hz₁.trans ht.1
  have := besselJR_pos (by linarith : 0 < ν + 1) ht0 (by linarith [ht.2])
  have := Real.rpow_pos_of_pos ht0 (-ν)
  nlinarith

/-- `z^{−ν}e^{z}J_ν(z)` increases on `(0, ν]`. -/
theorem rpow_neg_mul_exp_mul_besselJR_mono {ν z₁ z₂ : ℝ} (hν : 0 < ν) (hz₁ : 0 < z₁) (h12 : z₁ ≤ z₂)
    (hz₂ : z₂ ≤ ν) :
    z₁ ^ (-ν) * Real.exp z₁ * besselJR ν z₁ ≤ z₂ ^ (-ν) * Real.exp z₂ * besselJR ν z₂ := by
  have hd : ∀ t ∈ Icc z₁ z₂, HasDerivAt (fun t => t ^ (-ν) * Real.exp t * besselJR ν t)
      (t ^ (-ν) * Real.exp t * (besselJR ν t - besselJR (ν + 1) t)) t := fun t ht =>
    hasDerivAt_rpow_neg_mul_exp_mul_besselJR (hz₁.trans_le ht.1)
  refine monotoneOn_of_deriv_nonneg (convex_Icc z₁ z₂)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => ?_) ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12
  rw [interior_Icc] at ht
  rw [(hd t (Ioo_subset_Icc_self ht)).deriv]
  have ht0 : 0 < t := hz₁.trans ht.1
  have := besselJR_succ_le hν ht0 (by linarith [ht.2])
  have := Real.rpow_pos_of_pos ht0 (-ν)
  have := Real.exp_pos t
  have : 0 ≤ besselJR ν t - besselJR (ν + 1) t := by linarith
  positivity

/-- **DLMF 10.14.7**: `1 ≤ J_ν(νx)/(x^ν J_ν(ν)) ≤ e^{ν(1−x)}`, `ν ≥ 0`, `0 < x ≤ 1`. -/
theorem dlmf_10_14_7 {ν x : ℝ} (hν : 0 ≤ ν) (hx : 0 < x) (hx1 : x ≤ 1) :
    ∃ q : ℝ, besselJ ν ((ν * x : ℝ) : ℂ) / (((x ^ ν : ℝ) : ℂ) * besselJ ν (ν : ℂ)) = q ∧
      1 ≤ q ∧ q ≤ Real.exp (ν * (1 - x)) := by
  rcases hν.lt_or_eq with hν | rfl
  swap
  · refine ⟨1, ?_, le_rfl, by simp⟩
    simp [besselJ_eq_complexBesselJ, Complex.besselJ_zero]
  have hνx : 0 < ν * x := by positivity
  have hνx1 : ν * x ≤ ν := by nlinarith
  have hJ1 := besselJR_pos hν hν le_rfl
  have hJx := besselJR_pos hν hνx hνx1
  have hxν : 0 < x ^ ν := Real.rpow_pos_of_pos hx ν
  have hP := Real.rpow_pos_of_pos hν (-ν)
  refine ⟨besselJR ν (ν * x) / (x ^ ν * besselJR ν ν), ?_, ?_, ?_⟩
  · rw [← besselJR_eq hνx, ← besselJR_eq hν]; push_cast; rfl
  · rw [le_div_iff₀ (by positivity), one_mul]
    have h := rpow_neg_mul_besselJR_anti hν hνx hνx1 le_rfl
    rw [Real.mul_rpow hν.le hx.le, Real.rpow_neg hx.le, mul_assoc] at h
    have h' := le_of_mul_le_mul_left h hP
    exact (le_inv_mul_iff₀ hxν).1 h'
  · rw [div_le_iff₀ (by positivity)]
    have h := rpow_neg_mul_exp_mul_besselJR_mono hν hνx hνx1 le_rfl
    rw [Real.mul_rpow hν.le hx.le, Real.rpow_neg hx.le, mul_assoc, mul_assoc, mul_assoc] at h
    have h' := le_of_mul_le_mul_left h hP
    have he : Real.exp (ν * (1 - x)) = Real.exp ν * Real.exp (-(ν * x)) := by
      rw [← Real.exp_add]; ring_nf
    have hex : Real.exp (-(ν * x)) * Real.exp (ν * x) = 1 := by rw [← Real.exp_add]; simp
    calc besselJR ν (ν * x)
        = x ^ ν * Real.exp (-(ν * x)) * ((x ^ ν)⁻¹ * (Real.exp (ν * x) * besselJR ν (ν * x))) := by
          field_simp
          rw [← Real.exp_add]; simp
      _ ≤ x ^ ν * Real.exp (-(ν * x)) * (Real.exp ν * besselJR ν ν) := by gcongr
      _ = Real.exp (ν * (1 - x)) * (x ^ ν * besselJR ν ν) := by rw [he]; ring

end Azurite.DLMF
