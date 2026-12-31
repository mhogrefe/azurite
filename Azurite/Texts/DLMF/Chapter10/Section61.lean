/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section23Neumann
public import Azurite.Texts.DLMF.Chapter10.Section27
public import Azurite.Texts.DLMF.Chapter10.Section39
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

@[expose] public section

/-!
# DLMF §10.61: Kelvin functions, definitions and basic properties

For real `ν` and `x` (DLMF: `x ≥ 0`):

* `kelvinBer`, `kelvinBei`: the real and imaginary parts of `kelvinJ ν x = J_ν(xe^{3πi/4})` (10.61.1);
* `kelvinKer`, `kelvinKei`: the real and imaginary parts of `kelvinK ν x = e^{−νπi/2}K_ν(xe^{πi/4})` (10.61.2).

The other forms in 10.61.1 hold for `x ≥ 0`, those in 10.61.2 for `x > 0` (the functions are infinite or undefined at `0`).
The powers have their principal values, so that at `x < 0` the functions are not meant, except for `ber_n` and `bei_n` with
an integer `n` (10.61.5).
-/

open Complex Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-! ### (i) Definitions -/

/-- `ber_ν x + i bei_ν x = J_ν(xe^{3πi/4})` (10.61.1). -/
noncomputable def kelvinJ (ν x : ℝ) : ℂ := besselJ ν (x * cexp (3 * π / 4 * I))

/-- `ker_ν x + i kei_ν x = e^{−νπi/2}K_ν(xe^{πi/4})` (10.61.2). -/
noncomputable def kelvinK (ν x : ℝ) : ℂ := cexp (-(ν * π * I / 2)) * besselK ν (x * cexp (π / 4 * I))

/-- `ber_ν x`. -/
noncomputable def kelvinBer (ν x : ℝ) : ℝ := (kelvinJ ν x).re

/-- `bei_ν x`. -/
noncomputable def kelvinBei (ν x : ℝ) : ℝ := (kelvinJ ν x).im

/-- `ker_ν x`. -/
noncomputable def kelvinKer (ν x : ℝ) : ℝ := (kelvinK ν x).re

/-- `kei_ν x`. -/
noncomputable def kelvinKei (ν x : ℝ) : ℝ := (kelvinK ν x).im

theorem kelvinBer_add_bei (ν x : ℝ) : (kelvinBer ν x : ℂ) + I * kelvinBei ν x = kelvinJ ν x := by
  rw [mul_comm I]; exact re_add_im _

theorem kelvinKer_add_kei (ν x : ℝ) : (kelvinKer ν x : ℂ) + I * kelvinKei ν x = kelvinK ν x := by
  rw [mul_comm I]; exact re_add_im _

/-- `x e^{iθ}` with its logarithm, `x > 0`, `−π < θ ≤ π`. -/
theorem kelvin_ray {x : ℝ} (hx : 0 < x) {θ : ℝ} (h1 : -π < θ) (h2 : θ ≤ π) :
    (x : ℂ) * cexp (θ * I) ≠ 0 ∧ log (x * cexp (θ * I)) = Real.log x + θ * I := by
  refine ⟨mul_ne_zero (ofReal_ne_zero.2 hx.ne') (Complex.exp_ne_zero _), ?_⟩
  rw [log_ofReal_mul hx (Complex.exp_ne_zero _), Complex.log_exp (by simpa using h1) (by simpa using h2)]

theorem ray_mem_slitPlane {x : ℝ} (hx : 0 < x) : (x : ℂ) * cexp (π / 4 * I) ∈ slitPlane := by
  have h := kelvin_ray hx (θ := π / 4) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  push_cast at h
  refine mem_slitPlane_iff_arg.2 ⟨?_, h.1⟩
  rw [← log_im, h.2]
  simp only [add_im, ofReal_im, zero_add, mul_I_im]
  rw [show (π / 4 : ℂ) = ((π / 4 : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
  linarith [Real.pi_pos]

/-- The values on the logarithmic surface, `x > 0`. -/
theorem kelvin_L (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    besselJ ν (x * cexp (3 * π / 4 * I)) = besselJL ν (Real.log x + 3 * π / 4 * I) ∧
    besselJ ν (x * cexp (-π / 4 * I)) = besselJL ν (Real.log x - π / 4 * I) ∧
    besselI ν (x * cexp (π / 4 * I)) = besselIL ν (Real.log x + π / 4 * I) ∧
    besselI ν (x * cexp (-3 * π / 4 * I)) = besselIL ν (Real.log x - 3 * π / 4 * I) ∧
    besselK ν (x * cexp (π / 4 * I)) = besselKL ν (Real.log x + π / 4 * I) ∧
    hankelH1 ν (x * cexp (3 * π / 4 * I)) = hankelH1L ν (Real.log x + 3 * π / 4 * I) ∧
    hankelH2 ν (x * cexp (-π / 4 * I)) = hankelH2L ν (Real.log x - π / 4 * I) := by
  have hp := Real.pi_pos
  have a := kelvin_ray hx (θ := 3 * π / 4) (by linarith) (by linarith)
  have b := kelvin_ray hx (θ := -π / 4) (by linarith) (by linarith)
  have c := kelvin_ray hx (θ := π / 4) (by linarith) (by linarith)
  have d := kelvin_ray hx (θ := -3 * π / 4) (by linarith) (by linarith)
  push_cast at a b c d
  have b2 : (Real.log x : ℂ) + -π / 4 * I = Real.log x - π / 4 * I := by ring
  have d2 : (Real.log x : ℂ) + -3 * π / 4 * I = Real.log x - 3 * π / 4 * I := by ring
  rw [b2] at b
  rw [d2] at d
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← besselJL_log _ a.1, a.2]
  · rw [← besselJL_log _ b.1, b.2]
  · rw [← besselIL_log _ c.1, c.2]
  · rw [← besselIL_log _ d.1, d.2]
  · rw [← besselKL_log _ c.1, c.2]
  · rw [← hankelH1L_log _ a.1, a.2]
  · rw [← hankelH2L_log _ b.1, b.2]

/-- **DLMF 10.61.1**, `x ≥ 0`. -/
theorem dlmf_10_61_1 (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (kelvinBer ν x : ℂ) + I * kelvinBei ν x = besselJ ν (x * cexp (3 * π / 4 * I)) ∧
    (kelvinBer ν x : ℂ) + I * kelvinBei ν x = cexp (ν * π * I) * besselJ ν (x * cexp (-π / 4 * I)) ∧
    (kelvinBer ν x : ℂ) + I * kelvinBei ν x = cexp (ν * π * I / 2) * besselI ν (x * cexp (π / 4 * I)) ∧
    (kelvinBer ν x : ℂ) + I * kelvinBei ν x =
      cexp (3 * ν * π * I / 2) * besselI ν (x * cexp (-3 * π / 4 * I)) := by
  rw [kelvinBer_add_bei]
  refine ⟨rfl, ?_⟩
  rw [kelvinJ]
  rcases hx.eq_or_lt with rfl | hx
  · simp only [ofReal_zero, zero_mul]
    rcases eq_or_ne ν 0 with rfl | hν
    · simp [besselJ_eq_mul_besselE, besselI_eq_mul_besselE]
    · have h : (ν : ℂ) ≠ 0 := ofReal_ne_zero.2 hν
      simp [besselJ_eq_mul_besselE, besselI_eq_mul_besselE, zero_cpow h]
  · obtain ⟨a, b, c, d, -⟩ := kelvin_L ν hx
    rw [a, b, c, d]
    have e1 := dlmf_10_11_1 ν (Real.log x - π / 4 * I) 1
    have e2 := besselJL_shift_half ν (Real.log x + π / 4 * I)
    have e3 := besselIL_shift ν (Real.log x - 3 * π / 4 * I) 1
    push_cast at e1 e3
    rw [show (Real.log x : ℂ) - π / 4 * I + 1 * π * I = Real.log x + 3 * π / 4 * I by ring, one_mul] at e1
    rw [show (Real.log x : ℂ) + π / 4 * I + π / 2 * I = Real.log x + 3 * π / 4 * I by ring] at e2
    rw [show (Real.log x : ℂ) - 3 * π / 4 * I + 1 * π * I = Real.log x + π / 4 * I by ring, one_mul] at e3
    refine ⟨e1, e2, ?_⟩
    rw [e2, e3, ← mul_assoc, ← Complex.exp_add]
    congr 2; ring

/-- **DLMF 10.61.2**, `x > 0`. -/
theorem dlmf_10_61_2 (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    (kelvinKer ν x : ℂ) + I * kelvinKei ν x = cexp (-(ν * π * I / 2)) * besselK ν (x * cexp (π / 4 * I)) ∧
    (kelvinKer ν x : ℂ) + I * kelvinKei ν x = 1 / 2 * π * I * hankelH1 ν (x * cexp (3 * π / 4 * I)) ∧
    (kelvinKer ν x : ℂ) + I * kelvinKei ν x =
      -(1 / 2 * π * I * cexp (-(ν * π * I)) * hankelH2 ν (x * cexp (-π / 4 * I))) := by
  rw [kelvinKer_add_kei]
  refine ⟨rfl, ?_⟩
  obtain ⟨-, -, -, -, k, a, b⟩ := kelvin_L ν hx
  rw [kelvinK, k, a, b]
  have e1 := (besselKL_half_shift ν (Real.log x + 3 * π / 4 * I)).1
  have e2 := (besselKL_half_shift ν (Real.log x - π / 4 * I)).2
  rw [show (Real.log x : ℂ) + 3 * π / 4 * I - π / 2 * I = Real.log x + π / 4 * I by ring] at e1
  rw [show (Real.log x : ℂ) - π / 4 * I + π / 2 * I = Real.log x + π / 4 * I by ring] at e2
  refine ⟨by rw [e1]; ring, ?_⟩
  have e3 : cexp (-(ν * π * I)) * cexp (ν * π * I / 2) = cexp (-(ν * π * I / 2)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [← e3, mul_assoc, e2]; ring

/-! ### (iv) Reflection formulas for orders -/

/-- `ber_{−ν} + i bei_{−ν} = e^{−νπi}(ber_ν + i bei_ν) + (2/π)sin(νπ)(ker_ν + i kei_ν)`. -/
theorem kelvinJ_neg (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    kelvinJ (-ν) x = cexp (-(ν * π * I)) * kelvinJ ν x + 2 / π * sin (ν * π) * kelvinK ν x := by
  have h (μ : ℝ) := (dlmf_10_61_1 μ hx.le).2.2.1
  simp only [kelvinBer_add_bei] at h
  have hz := slitPlane_ne_zero (ray_mem_slitPlane hx)
  have e1 : cexp (-(ν * π * I)) * cexp (ν * π * I / 2) = cexp (-(ν * π * I / 2)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [h, h, kelvinK, ofReal_neg, dlmf_10_27_2 _ hz, ← mul_assoc, e1,
    show -(ν : ℂ) * π * I / 2 = -(ν * π * I / 2) by ring]
  ring

/-- `ker_{−ν} + i kei_{−ν} = e^{νπi}(ker_ν + i kei_ν)`. -/
theorem kelvinK_neg (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    kelvinK (-ν) x = cexp (ν * π * I) * kelvinK ν x := by
  have hz := slitPlane_ne_zero (ray_mem_slitPlane hx)
  rw [kelvinK, kelvinK, ofReal_neg, dlmf_10_27_3 _ hz, ← mul_assoc, ← Complex.exp_add]
  congr 2; ring

theorem cexp_real_mul_pi_I (ν : ℝ) : cexp (ν * π * I) = (Real.cos (ν * π) : ℂ) + Real.sin (ν * π) * I := by
  rw [show (ν : ℂ) * π * I = ((ν * π : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I, ofReal_cos, ofReal_sin]

theorem cexp_neg_real_mul_pi_I (ν : ℝ) :
    cexp (-(ν * π * I)) = (Real.cos (ν * π) : ℂ) - Real.sin (ν * π) * I := by
  have h := cexp_real_mul_pi_I (-ν)
  rw [neg_mul, Real.cos_neg, Real.sin_neg] at h
  push_cast at h
  rw [show -((ν : ℂ) * π * I) = -ν * π * I by ring, h]; push_cast; ring

/-- **DLMF 10.61.6**, `x > 0`. -/
theorem dlmf_10_61_6 (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    kelvinBer (-ν) x = Real.cos (ν * π) * kelvinBer ν x + Real.sin (ν * π) * kelvinBei ν x +
      2 / π * Real.sin (ν * π) * kelvinKer ν x ∧
    kelvinBei (-ν) x = -Real.sin (ν * π) * kelvinBer ν x + Real.cos (ν * π) * kelvinBei ν x +
      2 / π * Real.sin (ν * π) * kelvinKei ν x := by
  have h := kelvinJ_neg ν hx
  rw [cexp_neg_real_mul_pi_I, show (2 / π * sin (ν * π) : ℂ) = ((2 / π * Real.sin (ν * π) : ℝ) : ℂ) by
    push_cast; ring] at h
  constructor
  · rw [kelvinBer, h, add_re, re_ofReal_mul, mul_re]
    simp only [sub_re, sub_im, re_ofReal_mul, im_ofReal_mul, ofReal_re, ofReal_im, I_re, I_im]
    rw [← kelvinBer, ← kelvinBei, ← kelvinKer]; ring
  · rw [kelvinBei, h, add_im, im_ofReal_mul, mul_im]
    simp only [sub_re, sub_im, re_ofReal_mul, im_ofReal_mul, ofReal_re, ofReal_im, I_re, I_im]
    rw [← kelvinBer, ← kelvinBei, ← kelvinKei]; ring

/-- **DLMF 10.61.7**, `x > 0`. -/
theorem dlmf_10_61_7 (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    kelvinKer (-ν) x = Real.cos (ν * π) * kelvinKer ν x - Real.sin (ν * π) * kelvinKei ν x ∧
    kelvinKei (-ν) x = Real.sin (ν * π) * kelvinKer ν x + Real.cos (ν * π) * kelvinKei ν x := by
  have h := kelvinK_neg ν hx
  rw [cexp_real_mul_pi_I] at h
  constructor
  · rw [kelvinKer, h, mul_re]
    simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul, ofReal_re, ofReal_im, I_re, I_im]
    rw [← kelvinKer, ← kelvinKei]; ring
  · rw [kelvinKei, h, mul_im]
    simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul, ofReal_re, ofReal_im, I_re, I_im]
    rw [← kelvinKer, ← kelvinKei]; ring

/-- **DLMF 10.61.8**; the first two for every real `x`, the last two for `x > 0`. -/
theorem dlmf_10_61_8 (n : ℕ) (x : ℝ) :
    kelvinBer (-n) x = (-1) ^ n * kelvinBer n x ∧ kelvinBei (-n) x = (-1) ^ n * kelvinBei n x ∧
    (0 < x → kelvinKer (-n) x = (-1) ^ n * kelvinKer n x ∧ kelvinKei (-n) x = (-1) ^ n * kelvinKei n x) := by
  have h : kelvinJ (-n) x = (((-1) ^ n : ℝ) : ℂ) * kelvinJ n x := by
    have h1 := dlmf_10_4_1_J n (x * cexp (3 * π / 4 * I))
    rw [kelvinJ, kelvinJ]; push_cast at h1 ⊢
    rw [h1, zpow_natCast]
  refine ⟨?_, ?_, fun hx => ?_⟩
  · rw [kelvinBer, h, re_ofReal_mul, kelvinBer]
  · rw [kelvinBei, h, im_ofReal_mul, kelvinBei]
  · have h7 := dlmf_10_61_7 n hx
    rw [Real.cos_nat_mul_pi, Real.sin_nat_mul_pi] at h7
    exact ⟨by rw [h7.1]; ring, by rw [h7.2]; ring⟩

/-! ### (iii) Reflection formulas for arguments -/

/-- **DLMF 10.61.5**, every real `x`. -/
theorem dlmf_10_61_5 (n : ℕ) (x : ℝ) :
    kelvinBer n (-x) = (-1) ^ n * kelvinBer n x ∧ kelvinBei n (-x) = (-1) ^ n * kelvinBei n x := by
  have h : kelvinJ n (-x) = (((-1) ^ n : ℝ) : ℂ) * kelvinJ n x := by
    have h1 := besselJ_int_neg n (x * cexp (3 * π / 4 * I))
    rw [kelvinJ, kelvinJ, ofReal_neg, neg_mul]; push_cast at h1 ⊢
    rw [h1, zpow_natCast]
  exact ⟨by rw [kelvinBer, h, re_ofReal_mul, kelvinBer], by rw [kelvinBei, h, im_ofReal_mul, kelvinBei]⟩

/-! ### (ii) Differential equations -/

/-- `w` solves 10.61.3 on `(0, ∞)`, with `w′ = w1`. -/
def KelvinJet (ν : ℝ) (w w1 : ℝ → ℂ) : Prop := ∀ t : ℝ, 0 < t →
  HasDerivAt w (w1 t) t ∧ HasDerivAt w1 (-(w1 t) / t + (I + ν ^ 2 / t ^ 2) * w t) t

/-- `cf(xe^{πi/4})` solves 10.61.3 when `f` solves the modified Bessel equation. -/
theorem kelvinJet_of_modBessel {ν : ℝ} {f : ℂ → ℂ} (hf : IsModBesselSol ν slitPlane f) (c : ℂ) :
    KelvinJet ν (fun t => c * f (t * cexp (π / 4 * I)))
      (fun t => c * (deriv f (t * cexp (π / 4 * I)) * cexp (π / 4 * I))) := by
  intro t ht
  set b := cexp (π / 4 * I) with hb
  have hb2 : b ^ 2 = I := by
    rw [hb, sq, ← Complex.exp_add, show (π : ℂ) / 4 * I + π / 4 * I = π / 2 * I by ring,
      Complex.exp_pi_div_two_mul_I]
  have hz : (t : ℂ) * b ∈ slitPlane := ray_mem_slitPlane ht
  have hz0 : (t : ℂ) * b ≠ 0 := slitPlane_ne_zero hz
  have ht0 : (t : ℂ) ≠ 0 := left_ne_zero_of_mul hz0
  have hl : HasDerivAt (fun s : ℝ => (s : ℂ) * b) b t := by
    simpa using (hasDerivAt_id t).ofReal_comp.mul_const b
  have h1 : HasDerivAt f (deriv f (t * b)) (t * b) :=
    (hf.1.differentiableAt (isOpen_slitPlane.mem_nhds hz)).hasDerivAt
  have h2 : HasDerivAt (deriv f) (deriv (deriv f) (t * b)) (t * b) :=
    ((hf.1.deriv isOpen_slitPlane).differentiableAt (isOpen_slitPlane.mem_nhds hz)).hasDerivAt
  refine ⟨(h1.comp t hl).const_mul c, ?_⟩
  refine (((h2.comp t hl).mul_const b).const_mul c).congr_deriv ?_
  have e := hf.eq hz hz0
  have e2 : (t : ℂ) ^ 2 * (deriv (deriv f) (t * b) * b * b) =
      -(t * (deriv f (t * b) * b)) + (I * t ^ 2 + ν ^ 2) * f (t * b) := by
    linear_combination e + t ^ 2 * f (t * b) * hb2
  field_simp
  linear_combination c * e2

theorem kelvinJet_kelvinJ (ν : ℝ) : ∃ w1, KelvinJet ν (kelvinJ ν) w1 := by
  refine ⟨fun t => cexp (ν * π * I / 2) * (deriv (besselI ν) (t * cexp (π / 4 * I)) * cexp (π / 4 * I)), fun t ht => ?_⟩
  have h := kelvinJet_of_modBessel (isModBesselSol_besselI ν) (cexp (ν * π * I / 2)) t ht
  have e : (fun s : ℝ => cexp (ν * π * I / 2) * besselI ν (s * cexp (π / 4 * I))) =ᶠ[𝓝 t] kelvinJ ν := by
    filter_upwards [lt_mem_nhds ht] with s hs
    rw [← (dlmf_10_61_1 ν hs.le).2.2.1, kelvinBer_add_bei]
  rw [← e.eq_of_nhds]
  exact ⟨h.1.congr_of_eventuallyEq e.symm, h.2⟩

theorem kelvinJet_kelvinK (ν : ℝ) : ∃ w1, KelvinJet ν (kelvinK ν) w1 :=
  ⟨_, kelvinJet_of_modBessel (isModBesselSol_besselK ν) (cexp (-(ν * π * I / 2)))⟩

theorem KelvinJet.neg {ν : ℝ} {w w1 : ℝ → ℂ} (h : KelvinJet (-ν) w w1) : KelvinJet ν w w1 := by
  intro t ht
  have h1 := h t ht
  rw [ofReal_neg, neg_sq] at h1
  exact h1

/-- 10.61.3 for a jet. -/
theorem KelvinJet.ode {ν : ℝ} {w w1 : ℝ → ℂ} (h : KelvinJet ν w w1) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ 2 * deriv (deriv w) x + x * deriv w x - (I * x ^ 2 + ν ^ 2) * w x = 0 := by
  have h1 : deriv w =ᶠ[𝓝 x] w1 := by
    filter_upwards [lt_mem_nhds hx] with t ht using (h t ht).1.deriv
  rw [h1.deriv_eq, h1.eq_of_nhds, (h x hx).2.deriv]
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  field_simp
  ring

/-- **DLMF 10.61.3**, for the four functions, `x > 0`. -/
theorem dlmf_10_61_3 (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    ∀ w ∈ ({fun t => (kelvinBer ν t : ℂ) + I * kelvinBei ν t, fun t => (kelvinBer (-ν) t : ℂ) + I * kelvinBei (-ν) t,
        fun t => (kelvinKer ν t : ℂ) + I * kelvinKei ν t,
        fun t => (kelvinKer (-ν) t : ℂ) + I * kelvinKei (-ν) t} : Set (ℝ → ℂ)),
      (x : ℂ) ^ 2 * deriv (deriv w) x + x * deriv w x - (I * x ^ 2 + ν ^ 2) * w x = 0 := by
  simp only [kelvinBer_add_bei, kelvinKer_add_kei]
  rintro w (rfl | rfl | rfl | rfl)
  · exact (kelvinJet_kelvinJ ν).choose_spec.ode hx
  · exact (kelvinJet_kelvinJ (-ν)).choose_spec.neg.ode hx
  · exact (kelvinJet_kelvinK ν).choose_spec.ode hx
  · exact (kelvinJet_kelvinK (-ν)).choose_spec.neg.ode hx

/-- Derivatives up to the fourth from a chain on `(0, ∞)`. -/
theorem iteratedDeriv_chain {f f1 f2 f3 f4 : ℝ → ℝ} (h1 : ∀ t, 0 < t → HasDerivAt f (f1 t) t)
    (h2 : ∀ t, 0 < t → HasDerivAt f1 (f2 t) t) (h3 : ∀ t, 0 < t → HasDerivAt f2 (f3 t) t)
    (h4 : ∀ t, 0 < t → HasDerivAt f3 (f4 t) t) {x : ℝ} (hx : 0 < x) :
    deriv f x = f1 x ∧ iteratedDeriv 2 f x = f2 x ∧ iteratedDeriv 3 f x = f3 x ∧ iteratedDeriv 4 f x = f4 x := by
  have step {g g' G : ℝ → ℝ} (hg : ∀ t, 0 < t → G t = g t) (hd : ∀ t, 0 < t → HasDerivAt g (g' t) t) :
      ∀ t, 0 < t → deriv G t = g' t := fun t ht => by
    have e : G =ᶠ[𝓝 t] g := by filter_upwards [lt_mem_nhds ht] with s hs using hg s hs
    rw [e.deriv_eq, (hd t ht).deriv]
  have a1 := step (fun _ _ => rfl) h1
  have a2 := step a1 h2
  have a3 := step a2 h3
  have a4 := step a3 h4
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  exact ⟨a1 x hx, a2 x hx, a3 x hx, a4 x hx⟩

/-- 10.61.4 for the real and the imaginary part of a jet. -/
theorem KelvinJet.ode4 {ν : ℝ} {w w1 : ℝ → ℂ} (h : KelvinJet ν w w1) {x : ℝ} (hx : 0 < x) :
    ∀ u ∈ ({fun t => (w t).re, fun t => (w t).im} : Set (ℝ → ℝ)),
      x ^ 4 * iteratedDeriv 4 u x + 2 * x ^ 3 * iteratedDeriv 3 u x -
        (1 + 2 * ν ^ 2) * (x ^ 2 * iteratedDeriv 2 u x - x * deriv u x) +
        (ν ^ 4 - 4 * ν ^ 2 + x ^ 4) * u x = 0 := by
  set w2 : ℝ → ℂ := fun t => -(w1 t) / t + (I + ν ^ 2 / t ^ 2) * w t with hw2
  set w3 : ℝ → ℂ := fun t => -(w2 t) / t + w1 t / t ^ 2 + (I + ν ^ 2 / t ^ 2) * w1 t - 2 * ν ^ 2 / t ^ 3 * w t with hw3
  set w4 : ℝ → ℂ := fun t => -(w3 t) / t + 2 * w2 t / t ^ 2 - 2 * w1 t / t ^ 3 + (I + ν ^ 2 / t ^ 2) * w2 t -
    4 * ν ^ 2 / t ^ 3 * w1 t + 6 * ν ^ 2 / t ^ 4 * w t with hw4
  have hi (t : ℝ) (ht : 0 < t) (k : ℕ) : HasDerivAt (fun s : ℝ => ((s : ℂ) ^ k)⁻¹) (-(k / t ^ (k + 1))) t := by
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    have h0 := ((hasDerivAt_pow k (t : ℂ)).inv (pow_ne_zero k ht0)).comp_ofReal
    refine h0.congr_deriv ?_
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]; field_simp; ring
  have d1 (t : ℝ) (ht : 0 < t) : HasDerivAt w (w1 t) t := (h t ht).1
  have d2 (t : ℝ) (ht : 0 < t) : HasDerivAt w1 (w2 t) t := (h t ht).2
  have d3 (t : ℝ) (ht : 0 < t) : HasDerivAt w2 (w3 t) t := by
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    have a := ((d2 t ht).neg.mul (hi t ht 1)).add
      (((hi t ht 2).const_mul ((ν : ℂ) ^ 2) |>.const_add I).mul (d1 t ht))
    refine (a.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · simp only [hw3, Pi.neg_apply]; push_cast; field_simp; ring
    · simp only [hw2, Pi.add_apply, Pi.mul_apply, Pi.neg_apply]; ring
  have d4 (t : ℝ) (ht : 0 < t) : HasDerivAt w3 (w4 t) t := by
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    have a := ((((d3 t ht).neg.mul (hi t ht 1)).add ((d2 t ht).mul (hi t ht 2))).add
      (((hi t ht 2).const_mul ((ν : ℂ) ^ 2) |>.const_add I).mul (d2 t ht))).sub
      (((hi t ht 3).const_mul (2 * (ν : ℂ) ^ 2)).mul (d1 t ht))
    refine (a.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · simp only [hw4, Pi.neg_apply]; push_cast; field_simp; ring
    · simp only [hw3, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]; ring
  have key : (x : ℂ) ^ 4 * w4 x + 2 * x ^ 3 * w3 x - (1 + 2 * ν ^ 2) * (x ^ 2 * w2 x - x * w1 x) +
      (ν ^ 4 - 4 * ν ^ 2 + x ^ 4) * w x = 0 := by
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
    simp only [hw4, hw3, hw2]
    field_simp
    linear_combination (x : ℂ) ^ 4 * w x * I_sq
  have key' : ((x ^ 4 : ℝ) : ℂ) * w4 x + ((2 * x ^ 3 : ℝ) : ℂ) * w3 x -
      ((1 + 2 * ν ^ 2 : ℝ) : ℂ) * (((x ^ 2 : ℝ) : ℂ) * w2 x - (x : ℂ) * w1 x) +
      ((ν ^ 4 - 4 * ν ^ 2 + x ^ 4 : ℝ) : ℂ) * w x = 0 := by
    push_cast; exact key
  rintro u (rfl | rfl)
  · have r {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (hg : HasDerivAt g g' t) : HasDerivAt (fun s => (g s).re) g'.re t :=
      reCLM.hasFDerivAt.comp_hasDerivAt t hg
    obtain ⟨i1, i2, i3, i4⟩ := iteratedDeriv_chain (fun t ht => r (d1 t ht)) (fun t ht => r (d2 t ht))
      (fun t ht => r (d3 t ht)) (fun t ht => r (d4 t ht)) hx
    rw [i1, i2, i3, i4]
    have h0 := congrArg re key'
    simp only [add_re, sub_re, re_ofReal_mul, zero_re] at h0
    exact h0
  · have r {g : ℝ → ℂ} {g' : ℂ} {t : ℝ} (hg : HasDerivAt g g' t) : HasDerivAt (fun s => (g s).im) g'.im t :=
      imCLM.hasFDerivAt.comp_hasDerivAt t hg
    obtain ⟨i1, i2, i3, i4⟩ := iteratedDeriv_chain (fun t ht => r (d1 t ht)) (fun t ht => r (d2 t ht))
      (fun t ht => r (d3 t ht)) (fun t ht => r (d4 t ht)) hx
    rw [i1, i2, i3, i4]
    have h0 := congrArg im key'
    simp only [add_im, sub_im, im_ofReal_mul, zero_im] at h0
    exact h0

/-- **DLMF 10.61.4**, for the eight functions, `x > 0`. -/
theorem dlmf_10_61_4 (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    ∀ w ∈ ({kelvinBer ν, kelvinBer (-ν), kelvinBei ν, kelvinBei (-ν),
        kelvinKer ν, kelvinKer (-ν), kelvinKei ν, kelvinKei (-ν)} : Set (ℝ → ℝ)),
      x ^ 4 * iteratedDeriv 4 w x + 2 * x ^ 3 * iteratedDeriv 3 w x -
        (1 + 2 * ν ^ 2) * (x ^ 2 * iteratedDeriv 2 w x - x * deriv w x) +
        (ν ^ 4 - 4 * ν ^ 2 + x ^ 4) * w x = 0 := by
  have a := (kelvinJet_kelvinJ ν).choose_spec.ode4 hx
  have b := (kelvinJet_kelvinJ (-ν)).choose_spec.neg.ode4 hx
  have c := (kelvinJet_kelvinK ν).choose_spec.ode4 hx
  have d := (kelvinJet_kelvinK (-ν)).choose_spec.neg.ode4 hx
  rintro w (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact a _ (.inl rfl)
  · exact b _ (.inl rfl)
  · exact a _ (.inr rfl)
  · exact b _ (.inr rfl)
  · exact c _ (.inl rfl)
  · exact d _ (.inl rfl)
  · exact c _ (.inr rfl)
  · exact d _ (.inr rfl)

/-! ### (v) Orders `±½` -/

/-- `(re^{−πi/4})^{1/2} = √r e^{−πi/8}`. -/
theorem cpow_half_ray {r : ℝ} (hr : 0 ≤ r) :
    ((r : ℂ) * cexp (-(π / 4 * I))) ^ (1 / 2 : ℂ) = √r * cexp (-(π / 8 * I)) := by
  have hp := Real.pi_pos
  rw [Complex.ofReal_mul_cpow hr, cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    show -((π : ℂ) / 4 * I) = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.log_exp (by simp; linarith) (by simp; linarith), Real.sqrt_eq_rpow, ofReal_cpow hr]
  congr 2 <;> push_cast <;> ring

theorem kelvin_ray_sqrt_two (x : ℝ) : ((x * √2 : ℝ) : ℂ) * cexp (π / 4 * I) = x + x * I := by
  have h2 : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [show (π / 4 * I : ℂ) = ((π / 4 : ℝ) : ℂ) * I by push_cast; rfl, exp_mul_I, ← ofReal_cos, ← ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  linear_combination ((x : ℂ) / 2 + x / 2 * I) * h2

theorem two_rpow_sq : ((2 : ℝ) ^ (-(3 / 4) : ℝ)) ^ 2 * √2 = 1 / 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num),
    show -(3 / 4 : ℝ) * (2 : ℕ) + 1 / 2 = -1 by push_cast; norm_num, Real.rpow_neg_one]
  norm_num

/-- `J_{1/2}`-type constant: `√(2/(πx√2)) = 2·2^{−3/4}/√(πx)`; `K_{1/2}`-type: `√(π/(2x√2)) = 2^{−3/4}√(π/x)`. -/
theorem kelvin_sqrt_consts {x : ℝ} (hx : 0 < x) :
    √(2 / (π * (x * √2))) = 2 * ((2 : ℝ) ^ (-(3 / 4) : ℝ) / √(π * x)) ∧
    √(π / (2 * (x * √2))) = (2 : ℝ) ^ (-(3 / 4) : ℝ) * √(π / x) := by
  have hp := Real.pi_pos
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have h := two_rpow_sq
  have hq : (0 : ℝ) < (2 : ℝ) ^ (-(3 / 4) : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  generalize (2 : ℝ) ^ (-(3 / 4) : ℝ) = q at h hq ⊢
  have hq2 : q ^ 2 = 1 / (2 * √2) := by field_simp; linarith
  constructor
  · rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity),
      show 2 * (q / √(π * x)) * (2 * (q / √(π * x))) = 4 * q ^ 2 / √(π * x) ^ 2 by ring,
      Real.sq_sqrt (by positivity), hq2]
    field_simp; norm_num
  · rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity),
      show q * √(π / x) * (q * √(π / x)) = q ^ 2 * √(π / x) ^ 2 by ring,
      Real.sq_sqrt (by positivity), hq2]
    field_simp

/-- `ker_{1/2}(x√2) + i kei_{1/2}(x√2) = 2^{−3/4}√(π/x) e^{−x}e^{−i(x+3π/8)}`. -/
theorem kelvinK_half {x : ℝ} (hx : 0 < x) :
    kelvinK (1 / 2) (x * √2) = (((2 : ℝ) ^ (-(3 / 4) : ℝ) * √(π / x) * Real.exp (-x) : ℝ) : ℂ) *
      cexp ((-(x + 3 * π / 8) : ℝ) * I) := by
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have hy : 0 < x * √2 := mul_pos hx h2
  have hz := ray_mem_slitPlane hy
  have e : (π : ℂ) / (2 * (((x * √2 : ℝ) : ℂ) * cexp (π / 4 * I))) =
      ((π / (2 * (x * √2)) : ℝ) : ℂ) * cexp (-(π / 4 * I)) := by
    rw [Complex.exp_neg]; push_cast; field_simp
  have hK := dlmf_10_39_2 hz
  rw [kelvinK, show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; rfl, hK.1, hK.2, e,
    cpow_half_ray (by have := Real.pi_pos; positivity), (kelvin_sqrt_consts hx).2, kelvin_ray_sqrt_two,
    ofReal_mul _ (Real.exp (-x)), ofReal_exp]
  have e2 : cexp (-(1 / 2 * π * I / 2)) * (cexp (-(π / 8 * I)) * cexp (-(x + x * I))) =
      cexp ((-x : ℝ) : ℂ) * cexp ((-(x + 3 * π / 8) : ℝ) * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  linear_combination (((2 : ℝ) ^ (-(3 / 4) : ℝ) * √(π / x) : ℝ) : ℂ) * e2

/-- `ber_{1/2}(x√2) + i bei_{1/2}(x√2) = 2^{−3/4}(πx)^{−1/2}(e^x e^{i(x+π/8)} − e^{−x}e^{−i(x−π/8)})`. -/
theorem kelvinJ_half {x : ℝ} (hx : 0 < x) :
    kelvinJ (1 / 2) (x * √2) = (((2 : ℝ) ^ (-(3 / 4) : ℝ) / √(π * x) : ℝ) : ℂ) *
      ((Real.exp x : ℂ) * cexp ((x + π / 8 : ℝ) * I) - (Real.exp (-x) : ℂ) * cexp ((-(x - π / 8) : ℝ) * I)) := by
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have hy : 0 < x * √2 := mul_pos hx h2
  have hz := ray_mem_slitPlane hy
  have hp := Real.pi_pos
  have e : (2 : ℂ) / (π * (((x * √2 : ℝ) : ℂ) * cexp (π / 4 * I))) =
      ((2 / (π * (x * √2)) : ℝ) : ℂ) * cexp (-(π / 4 * I)) := by
    rw [Complex.exp_neg]; push_cast; field_simp
  have h := (dlmf_10_61_1 (1 / 2) hy.le).2.2.1
  rw [kelvinBer_add_bei, show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; rfl, (dlmf_10_39_1 hz).1, e,
    cpow_half_ray (by positivity), (kelvin_sqrt_consts hx).1, kelvin_ray_sqrt_two, Complex.sinh] at h
  rw [h, ofReal_exp, ofReal_exp, ofReal_mul]
  have e1 : cexp (1 / 2 * π * I / 2) * cexp (-(π / 8 * I)) * cexp (x + x * I) =
      cexp (x : ℂ) * cexp ((x + π / 8 : ℝ) * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : cexp (1 / 2 * π * I / 2) * cexp (-(π / 8 * I)) * cexp (-(x + x * I)) =
      cexp ((-x : ℝ) : ℂ) * cexp ((-(x - π / 8) : ℝ) * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [ofReal_ofNat]
  linear_combination (((2 : ℝ) ^ (-(3 / 4) : ℝ) / √(π * x) : ℝ) : ℂ) * (e1 - e2)

/-- **DLMF 10.61.9**, `x > 0`. -/
theorem dlmf_10_61_9 {x : ℝ} (hx : 0 < x) :
    kelvinBer (1 / 2) (x * √2) = (2 : ℝ) ^ (-(3 / 4) : ℝ) / √(π * x) *
      (Real.exp x * Real.cos (x + π / 8) - Real.exp (-x) * Real.cos (x - π / 8)) ∧
    kelvinBei (1 / 2) (x * √2) = (2 : ℝ) ^ (-(3 / 4) : ℝ) / √(π * x) *
      (Real.exp x * Real.sin (x + π / 8) + Real.exp (-x) * Real.sin (x - π / 8)) := by
  constructor
  · rw [kelvinBer, kelvinJ_half hx, re_ofReal_mul, sub_re, re_ofReal_mul, re_ofReal_mul, exp_ofReal_mul_I_re,
      exp_ofReal_mul_I_re, Real.cos_neg]
  · rw [kelvinBei, kelvinJ_half hx, im_ofReal_mul, sub_im, im_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_im,
      exp_ofReal_mul_I_im, Real.sin_neg]; ring

theorem kelvinK_half_parts {x : ℝ} (hx : 0 < x) :
    kelvinKer (1 / 2) (x * √2) = -(2 : ℝ) ^ (-(3 / 4) : ℝ) * √(π / x) * Real.exp (-x) * Real.sin (x - π / 8) ∧
    kelvinKei (1 / 2) (x * √2) = -(2 : ℝ) ^ (-(3 / 4) : ℝ) * √(π / x) * Real.exp (-x) * Real.cos (x - π / 8) := by
  have e : x + 3 * π / 8 = x - π / 8 + π / 2 := by ring
  constructor
  · rw [kelvinKer, kelvinK_half hx, re_ofReal_mul, exp_ofReal_mul_I_re, Real.cos_neg, e, Real.cos_add_pi_div_two]
    ring
  · rw [kelvinKei, kelvinK_half hx, im_ofReal_mul, exp_ofReal_mul_I_im, Real.sin_neg, e, Real.sin_add_pi_div_two]
    ring

theorem cos_sin_half : Real.cos (1 / 2 * π) = 0 ∧ Real.sin (1 / 2 * π) = 1 := by
  rw [show 1 / 2 * π = π / 2 by ring]; exact ⟨Real.cos_pi_div_two, Real.sin_pi_div_two⟩

/-- **DLMF 10.61.11**, `x > 0`. -/
theorem dlmf_10_61_11 {x : ℝ} (hx : 0 < x) :
    kelvinKer (1 / 2) (x * √2) = kelvinKei (-(1 / 2)) (x * √2) ∧
    kelvinKei (-(1 / 2)) (x * √2) =
      -(2 : ℝ) ^ (-(3 / 4) : ℝ) * √(π / x) * Real.exp (-x) * Real.sin (x - π / 8) := by
  have h := (dlmf_10_61_7 (1 / 2) (mul_pos hx (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)))).2
  rw [cos_sin_half.1, cos_sin_half.2, one_mul, zero_mul, add_zero] at h
  exact ⟨h.symm, h.trans (kelvinK_half_parts hx).1⟩

/-- **DLMF 10.61.12**, `x > 0`. -/
theorem dlmf_10_61_12 {x : ℝ} (hx : 0 < x) :
    kelvinKei (1 / 2) (x * √2) = -kelvinKer (-(1 / 2)) (x * √2) ∧
    -kelvinKer (-(1 / 2)) (x * √2) =
      -(2 : ℝ) ^ (-(3 / 4) : ℝ) * √(π / x) * Real.exp (-x) * Real.cos (x - π / 8) := by
  have h := (dlmf_10_61_7 (1 / 2) (mul_pos hx (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)))).1
  rw [cos_sin_half.1, cos_sin_half.2, one_mul, zero_mul, zero_sub] at h
  rw [h, neg_neg]
  exact ⟨rfl, (kelvinK_half_parts hx).2⟩

/-- **DLMF 10.61.10**, `x > 0`. -/
theorem dlmf_10_61_10 {x : ℝ} (hx : 0 < x) :
    kelvinBer (-(1 / 2)) (x * √2) = (2 : ℝ) ^ (-(3 / 4) : ℝ) / √(π * x) *
      (Real.exp x * Real.sin (x + π / 8) - Real.exp (-x) * Real.sin (x - π / 8)) ∧
    kelvinBei (-(1 / 2)) (x * √2) = -((2 : ℝ) ^ (-(3 / 4) : ℝ) / √(π * x)) *
      (Real.exp x * Real.cos (x + π / 8) + Real.exp (-x) * Real.cos (x - π / 8)) := by
  have hp := Real.pi_pos
  have h := dlmf_10_61_6 (1 / 2) (mul_pos hx (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)))
  have k := kelvinK_half_parts hx
  have b := dlmf_10_61_9 hx
  have e : √(π / x) = π / √(π * x) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), div_mul_div_comm,
      Real.mul_self_sqrt (by positivity)]
    field_simp
  rw [cos_sin_half.1, cos_sin_half.2, b.1, b.2, k.1, k.2, e] at h
  have hs : √(π * x) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  constructor
  · rw [h.1]; field_simp; ring
  · rw [h.2]; field_simp; ring

end Azurite.DLMF
