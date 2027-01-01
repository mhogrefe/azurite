/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section41Large
public import Azurite.Texts.DLMF.Chapter10.Section67

@[expose] public section

/-!
# DLMF §10.69: Uniform asymptotic expansions of the Kelvin functions for large order

10.69.2–10.69.5 are 10.41.3–10.41.6 at `z = xe^{πi/4}`, with 10.61.1, 10.61.2; `ξ = (1 + ix²)^{½}` is `kelvinXi x`, the polynomials
`U_k(ξ^{−1})`, `V_k(ξ^{−1})` are `debyeUC k ξ⁻¹`, `debyeVC k ξ⁻¹`. All powers are principal values.

* `dlmf_10_69_2` … `dlmf_10_69_5`: `ν → ∞`, uniformly for `0 < x < ∞`.
* `dlmf_10_69_2_large` … `dlmf_10_69_5_large`: the double asymptotic property; the same expansions, with `ν > 0` fixed, for
  `x → ∞`.
* The terms in `ker_ν`, `kei_ν` of 10.67.3, 10.67.4, 10.67.7, 10.67.8, at `νx`, have relative size `e^{−2νℜη}`, where
  `ℜη = ℜξ + ln(x/|1 + ξ|)` (`kelvinReEta`). For `x ≥ 1` this is at most `e^{−νx/5}` (`kelvin_small_uniform`), and what remains
  after their removal has the same expansions (`kelvinPhi_uniform`). For `0 < x ≤ ½` they are not small but exponentially large,
  at least `¼e^{ν/2}` (`kelvin_not_small`), so there they must not be included. DLMF says without a condition on `x` that including
  them increases the accuracy; numerically this is the case only for `x > 1.97392…`, where `ℑη > ½π` (`docs/dlmf_errata.md`).
-/

open Complex Filter Topology Set
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### `ξ` -/

/-- **DLMF 10.69.1**: `ξ = (1 + ix²)^{½}`. -/
noncomputable def kelvinXi (x : ℝ) : ℂ := (1 + I * x ^ 2) ^ (1 / 2 : ℂ)

/-- `ℜη` at `z = xe^{πi/4}`, `η` as in 10.41.7. -/
noncomputable def kelvinReEta (x : ℝ) : ℝ := (kelvinXi x).re + Real.log x - Real.log ‖1 + kelvinXi x‖

theorem kelvinXi_sq (x : ℝ) : kelvinXi x ^ 2 = 1 + I * x ^ 2 := by
  rw [kelvinXi, ← Complex.cpow_nat_mul]; norm_num

theorem kelvinXi_facts (x : ℝ) : 1 ≤ (kelvinXi x).re ∧ 0 ≤ (kelvinXi x).im ∧ 2 * (kelvinXi x).re ^ 2 = 1 + ‖kelvinXi x‖ ^ 2 ∧
    ‖kelvinXi x‖ ^ 4 = 1 + x ^ 4 := by
  have h := kelvinXi_sq x
  have h0 : 0 < (kelvinXi x).re := re_cpow_half_pos (by
    rw [add_re, one_re, ← ofReal_pow, I_mul_re, ofReal_im]; norm_num)
  have h1 := congrArg re h
  have h2 := congrArg im h
  rw [pow_two, mul_re, add_re, one_re, ← ofReal_pow, I_mul_re, ofReal_im] at h1
  rw [pow_two, mul_im, add_im, one_im, ← ofReal_pow, I_mul_im, ofReal_re] at h2
  have hn : ‖kelvinXi x‖ ^ 2 = (kelvinXi x).re ^ 2 + (kelvinXi x).im ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]; ring
  set a := (kelvinXi x).re
  set b := (kelvinXi x).im
  refine ⟨by nlinarith [sq_nonneg b], ?_, by rw [hn]; linarith, ?_⟩
  · by_contra hb
    have := mul_neg_of_pos_of_neg h0 (not_le.1 hb)
    nlinarith [sq_nonneg x]
  · have e1 : a ^ 2 - b ^ 2 = 1 := by linarith
    have e2 : 2 * (a * b) = x ^ 2 := by linarith
    rw [show ‖kelvinXi x‖ ^ 4 = (‖kelvinXi x‖ ^ 2) ^ 2 by ring, hn]
    calc (a ^ 2 + b ^ 2) ^ 2 = (a ^ 2 - b ^ 2) ^ 2 + (2 * (a * b)) ^ 2 := by ring
      _ = 1 + x ^ 4 := by rw [e1, e2]; ring

theorem kelvinXi_ne_zero (x : ℝ) : kelvinXi x ≠ 0 := fun h => by
  have := (kelvinXi_facts x).1
  rw [h, zero_re] at this; linarith

theorem one_add_kelvinXi_ne_zero (x : ℝ) : 1 + kelvinXi x ≠ 0 := fun h => by
  have := (kelvinXi_facts x).1
  have := congrArg re h
  rw [add_re, one_re, zero_re] at this; linarith

/-- `z = xe^{πi/4}`: the quantities of 10.41.7, 10.41.8. -/
theorem kelvin_z_facts (x : ℝ) : 1 + ((x : ℂ) * cexp (π / 4 * I)) ^ 2 = 1 + I * x ^ 2 ∧
    (1 + ((x : ℂ) * cexp (π / 4 * I)) ^ 2) ^ (1 / 4 : ℂ) = kelvinXi x ^ (1 / 2 : ℂ) ∧
    (1 + ((x : ℂ) * cexp (π / 4 * I)) ^ 2) ^ (-1 / 2 : ℂ) = (kelvinXi x)⁻¹ := by
  have e : 1 + ((x : ℂ) * cexp (π / 4 * I)) ^ 2 = 1 + I * x ^ 2 := by
    rw [mul_pow, ← Complex.exp_natCast_mul, show ((2 : ℕ) : ℂ) * (π / 4 * I) = π / 2 * I by push_cast; ring,
      Complex.exp_pi_div_two_mul_I]; ring
  have hre : (1 + I * (x : ℂ) ^ 2) ≠ 0 := fun h => by
    have := congrArg re h
    rw [add_re, one_re, ← ofReal_pow, I_mul_re, ofReal_im, zero_re] at this; norm_num at this
  refine ⟨e, ?_, ?_⟩
  · have hb : 0 < (1 + I * (x : ℂ) ^ 2).re := by rw [add_re, one_re, ← ofReal_pow, I_mul_re, ofReal_im]; norm_num
    have ha := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hb))
    have him : (log (1 + I * (x : ℂ) ^ 2) * (1 / 2)).im = arg (1 + I * (x : ℂ) ^ 2) / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, im_mul_ofReal, log_im]; ring
    have hp := Real.pi_pos
    rw [e, kelvinXi, ← Complex.cpow_mul _ (by rw [him]; linarith) (by rw [him]; linarith)]
    norm_num
  · rw [e, show (-1 / 2 : ℂ) = -(1 / 2) by ring, Complex.cpow_neg]; rfl

theorem kelvin_log_facts {x : ℝ} (hx : 0 < x) :
    log ((x : ℂ) * cexp (π / 4 * I) / (1 + kelvinXi x)) = Real.log x + π / 4 * I - log (1 + kelvinXi x) ∧
    log ((x : ℂ) * cexp (3 * π / 4 * I) / (1 + kelvinXi x)) = Real.log x + π / 4 * I - log (1 + kelvinXi x) + π / 2 * I := by
  have hp := Real.pi_pos
  obtain ⟨h1, h2, -⟩ := kelvinXi_facts x
  have h0 := one_add_kelvinXi_ne_zero x
  have hx0 : (x : ℂ) = cexp (Real.log x) := by rw [← ofReal_exp, Real.exp_log hx]
  have a1 : 0 ≤ arg (1 + kelvinXi x) := arg_nonneg_iff.2 (by rw [add_im, one_im, zero_add]; exact h2)
  have a2 := (abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < (1 + kelvinXi x).re by rw [add_re, one_re]; linarith)))).2
  have key (c : ℝ) (hc : π / 4 ≤ c) (hc' : c ≤ 3 * π / 4) : log ((x : ℂ) * cexp (c * I) / (1 + kelvinXi x)) =
      Real.log x + c * I - log (1 + kelvinXi x) := by
    have e : (x : ℂ) * cexp (c * I) / (1 + kelvinXi x) = cexp (Real.log x + c * I - log (1 + kelvinXi x)) := by
      rw [Complex.exp_sub, Complex.exp_add, ← hx0, Complex.exp_log h0]
    have him : (Real.log x + c * I - log (1 + kelvinXi x)).im = c - arg (1 + kelvinXi x) := by
      rw [sub_im, add_im, ofReal_im, im_ofReal_mul, I_im, log_im]; ring
    rw [e, Complex.log_exp (by rw [him]; linarith) (by rw [him]; linarith)]
  have k1 := key (π / 4) le_rfl (by linarith)
  have k2 := key (3 * π / 4) (by linarith) le_rfl
  push_cast at k1 k2
  exact ⟨k1, by rw [k2]; ring⟩

/-- `η` at `z = xe^{πi/4}`. -/
theorem kelvin_eta_facts {x : ℝ} (hx : 0 < x) (ν : ℝ) :
    cexp (ν * π * I / 2) * cexp (ν * besselEta (x * cexp (π / 4 * I))) =
      cexp (ν * kelvinXi x) * (x * cexp (3 * π / 4 * I) / (1 + kelvinXi x)) ^ (ν : ℂ) ∧
    cexp (-(ν * π * I / 2)) * cexp (-(ν * besselEta (x * cexp (π / 4 * I)))) =
      cexp (-(ν * kelvinXi x)) * (x * cexp (3 * π / 4 * I) / (1 + kelvinXi x)) ^ (-(ν : ℂ)) ∧
    (besselEta (x * cexp (π / 4 * I))).re = kelvinReEta x := by
  obtain ⟨l1, l2⟩ := kelvin_log_facts hx
  have h0 : (x : ℂ) * cexp (3 * π / 4 * I) / (1 + kelvinXi x) ≠ 0 :=
    div_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hx.ne') (Complex.exp_ne_zero _)) (one_add_kelvinXi_ne_zero x)
  have he : besselEta (x * cexp (π / 4 * I)) = kelvinXi x + (Real.log x + π / 4 * I - log (1 + kelvinXi x)) := by
    rw [← l1, besselEta, (kelvin_z_facts x).1]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [cpow_def_of_ne_zero h0, l2, he, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  · rw [cpow_def_of_ne_zero h0, l2, he, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  · rw [he, kelvinReEta, add_re, sub_re, add_re, ofReal_re, log_re,
      show (π / 4 * I : ℂ) = ((π / 4 : ℝ) : ℂ) * I by push_cast; rfl, re_ofReal_mul, I_re]; ring

/-- The square roots in 10.69.2–10.69.5. -/
theorem kelvin_sqrt_facts {ν : ℝ} (hν : 0 < ν) (x : ℝ) :
    (2 * π * ν * kelvinXi x) ^ (1 / 2 : ℂ) = (√(2 * π * ν) : ℝ) * kelvinXi x ^ (1 / 2 : ℂ) ∧
    (π / (2 * ν * kelvinXi x)) ^ (1 / 2 : ℂ) = (√(π / (2 * ν)) : ℝ) / kelvinXi x ^ (1 / 2 : ℂ) ∧
    (kelvinXi x / (2 * π * ν)) ^ (1 / 2 : ℂ) = kelvinXi x ^ (1 / 2 : ℂ) / (√(2 * π * ν) : ℝ) ∧
    (π * kelvinXi x / (2 * ν)) ^ (1 / 2 : ℂ) = (√(π / (2 * ν)) : ℝ) * kelvinXi x ^ (1 / 2 : ℂ) := by
  have hp := Real.pi_pos
  have h0 := (kelvinXi_facts x).1
  have harg : arg (kelvinXi x) ≠ π := fun h => by
    have := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < (kelvinXi x).re by linarith)))
    rw [h] at this; linarith
  have hξ := kelvinXi_ne_zero x
  have key (r : ℝ) (hr : 0 < r) (w : ℂ) (hw : w ≠ 0) : ((r : ℂ) * w) ^ (1 / 2 : ℂ) = (√r : ℝ) * w ^ (1 / 2 : ℂ) := by
    rw [cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hr.ne') hw), cpow_def_of_ne_zero hw, log_ofReal_mul hr hw,
      Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr, ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← key _ (by positivity) _ hξ]; push_cast; rfl
  · have h := key (π / (2 * ν)) (by positivity) _ (inv_ne_zero hξ)
    refine ((congrArg (· ^ (1 / 2 : ℂ)) ?_).trans h).trans ?_
    · push_cast; field_simp
    · rw [Complex.inv_cpow _ _ harg]; exact (div_eq_mul_inv _ _).symm
  · have h := key (2 * π * ν)⁻¹ (by positivity) _ hξ
    refine ((congrArg (· ^ (1 / 2 : ℂ)) ?_).trans h).trans ?_
    · push_cast; field_simp
    · rw [Real.sqrt_inv, ofReal_inv]; exact (div_eq_inv_mul _ _).symm
  · rw [← key _ (by positivity) _ hξ]; congr 1; push_cast; ring

/-! ### Reduction to `I_ν`, `K_ν` at `νxe^{πi/4}` -/

theorem kelvin_ray_arg {x : ℝ} (hx : 0 < x) : (x : ℂ) * cexp (π / 4 * I) ≠ 0 ∧ |arg ((x : ℂ) * cexp (π / 4 * I))| ≤ π / 2 - π / 4 ∧
    ‖(x : ℂ) * cexp (π / 4 * I)‖ = x := by
  have hp := Real.pi_pos
  have h := kelvin_ray hx (θ := π / 4) (by linarith) (by linarith)
  push_cast at h
  refine ⟨h.1, ?_, ?_⟩
  · rw [← log_im, h.2, add_im, ofReal_im, show (π / 4 * I : ℂ) = ((π / 4 : ℝ) : ℂ) * I by push_cast; rfl, im_ofReal_mul, I_im,
      abs_of_nonneg (by linarith)]; linarith
  · rw [show (π / 4 * I : ℂ) = ((π / 4 : ℝ) : ℂ) * I by push_cast; rfl, norm_mul, norm_exp_ofReal_mul_I, norm_real, mul_one,
      Real.norm_of_nonneg hx.le]

theorem kelvinJ_eq_besselI (ν : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    kelvinJ ν y = cexp (ν * π * I / 2) * besselI ν (y * cexp (π / 4 * I)) := by
  rw [← kelvinBer_add_bei]; exact (dlmf_10_61_1 ν hy).2.2.1

theorem kelvinJD_eq_besselI (ν : ℝ) {y : ℝ} (hy : 0 < y) :
    kelvinJD ν y = cexp (ν * π * I / 2) * (deriv (besselI ν) (y * cexp (π / 4 * I)) * cexp (π / 4 * I)) := by
  have hl : HasDerivAt (fun s : ℝ => (s : ℂ) * cexp (π / 4 * I)) (cexp (π / 4 * I)) y := by
    simpa using (hasDerivAt_id y).ofReal_comp.mul_const (cexp (π / 4 * I))
  have hre : 0 < ((y : ℂ) * cexp (π / 4 * I)).re := by
    rw [show (π / 4 * I : ℂ) = ((π / 4 : ℝ) : ℂ) * I by push_cast; rfl, re_ofReal_mul, exp_ofReal_mul_I_re, Real.cos_pi_div_four]
    positivity
  have h := ((hasDerivAt_besselI ν hre).1.differentiableAt.hasDerivAt.comp y hl).const_mul (cexp (ν * π * I / 2))
  refine (hasDerivAt_kelvinJ ν hy).unique (h.congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds hy] with s hs using kelvinJ_eq_besselI ν hs.le

/-- `ber_ν′ + i bei_ν′`, `ker_ν′ + i kei_ν′`. -/
theorem kelvin_deriv_parts (ν : ℝ) {y : ℝ} (hy : 0 < y) :
    ((deriv (kelvinBer ν) y : ℝ) : ℂ) + I * (deriv (kelvinBei ν) y : ℝ) = kelvinJD ν y ∧
    ((deriv (kelvinKer ν) y : ℝ) : ℂ) + I * (deriv (kelvinKei ν) y : ℝ) = kelvinKD ν y := by
  have key {F : ℝ → ℂ} {D : ℂ} (h : HasDerivAt F D y) :
      ((deriv (fun s => (F s).re) y : ℝ) : ℂ) + I * (deriv (fun s => (F s).im) y : ℝ) = D := by
    have h1 : HasDerivAt (fun s => (F s).re) D.re y := reCLM.hasFDerivAt.comp_hasDerivAt y h
    have h2 : HasDerivAt (fun s => (F s).im) D.im y := imCLM.hasFDerivAt.comp_hasDerivAt y h
    rw [h1.deriv, h2.deriv, mul_comm I]; exact re_add_im _
  exact ⟨key (hasDerivAt_kelvinJ ν hy), key (kelvinJet_K ν y hy).1⟩

/-- The four values at `νx` from `I_ν(νz)`, `K_ν(νz)`, `I_ν′(νz)`, `K_ν′(νz)`, `z = xe^{πi/4}`. -/
theorem kelvin_transfer {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) (X : ℂ) :
    (besselI ν (ν * (x * cexp (π / 4 * I))) = cexp (ν * besselEta (x * cexp (π / 4 * I))) /
        ((√(2 * π * ν) : ℝ) * (1 + ((x : ℂ) * cexp (π / 4 * I)) ^ 2) ^ (1 / 4 : ℂ)) * X →
      kelvinJ ν (ν * x) = (cexp (ν * kelvinXi x) / (2 * π * ν * kelvinXi x) ^ (1 / 2 : ℂ) *
        (x * cexp (3 * π / 4 * I) / (1 + kelvinXi x)) ^ (ν : ℂ)) * X) ∧
    (besselK ν (ν * (x * cexp (π / 4 * I))) = (√(π / (2 * ν)) : ℝ) * cexp (-(ν * besselEta (x * cexp (π / 4 * I)))) /
        (1 + ((x : ℂ) * cexp (π / 4 * I)) ^ 2) ^ (1 / 4 : ℂ) * X →
      kelvinK ν (ν * x) = (cexp (-(ν * kelvinXi x)) * (π / (2 * ν * kelvinXi x)) ^ (1 / 2 : ℂ) *
        (x * cexp (3 * π / 4 * I) / (1 + kelvinXi x)) ^ (-(ν : ℂ))) * X) ∧
    (deriv (besselI ν) (ν * (x * cexp (π / 4 * I))) = (1 + ((x : ℂ) * cexp (π / 4 * I)) ^ 2) ^ (1 / 4 : ℂ) *
        cexp (ν * besselEta (x * cexp (π / 4 * I))) / ((√(2 * π * ν) : ℝ) * (x * cexp (π / 4 * I))) * X →
      kelvinJD ν (ν * x) = (cexp (ν * kelvinXi x) / x * (kelvinXi x / (2 * π * ν)) ^ (1 / 2 : ℂ) *
        (x * cexp (3 * π / 4 * I) / (1 + kelvinXi x)) ^ (ν : ℂ)) * X) ∧
    (deriv (besselK ν) (ν * (x * cexp (π / 4 * I))) = -((√(π / (2 * ν)) : ℝ) *
        (1 + ((x : ℂ) * cexp (π / 4 * I)) ^ 2) ^ (1 / 4 : ℂ) * cexp (-(ν * besselEta (x * cexp (π / 4 * I)))) /
        (x * cexp (π / 4 * I)) * X) →
      kelvinKD ν (ν * x) = (-(cexp (-(ν * kelvinXi x)) / x) * (π * kelvinXi x / (2 * ν)) ^ (1 / 2 : ℂ) *
        (x * cexp (3 * π / 4 * I) / (1 + kelvinXi x)) ^ (-(ν : ℂ))) * X) := by
  have hy : 0 < ν * x := mul_pos hν hx
  obtain ⟨s1, s2, s3, s4⟩ := kelvin_sqrt_facts hν x
  obtain ⟨e1, e2, -⟩ := kelvin_eta_facts hx ν
  have em : (((ν * x : ℝ)) : ℂ) * cexp (π / 4 * I) = ν * (x * cexp (π / 4 * I)) := by push_cast; ring
  have hE := Complex.exp_ne_zero (π / 4 * I)
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  rw [(kelvin_z_facts x).2.1, s1, s2, s3, s4]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [kelvinJ_eq_besselI ν hy.le, em, h]
    linear_combination (((√(2 * π * ν) : ℝ) : ℂ) * kelvinXi x ^ (1 / 2 : ℂ))⁻¹ * X * e1
  · rw [kelvinK, em, h]
    linear_combination ((√(π / (2 * ν)) : ℝ) : ℂ) / kelvinXi x ^ (1 / 2 : ℂ) * X * e2
  · have hu : cexp (π / 4 * I) * (cexp (π / 4 * I))⁻¹ = 1 := mul_inv_cancel₀ hE
    rw [kelvinJD_eq_besselI ν hy, em, h]
    linear_combination kelvinXi x ^ (1 / 2 : ℂ) / ((√(2 * π * ν) : ℝ) * x) * X * e1 + cexp (ν * π * I / 2) *
      cexp (ν * besselEta (x * cexp (π / 4 * I))) * (kelvinXi x ^ (1 / 2 : ℂ) / ((√(2 * π * ν) : ℝ) * x) * X) * hu
  · have hu : cexp (π / 4 * I) * (cexp (π / 4 * I))⁻¹ = 1 := mul_inv_cancel₀ hE
    rw [kelvinKD, em, h]
    linear_combination -(((√(π / (2 * ν)) : ℝ) : ℂ) * kelvinXi x ^ (1 / 2 : ℂ) / x * X) * e2 - cexp (-(ν * π * I / 2)) *
      cexp (-(ν * besselEta (x * cexp (π / 4 * I)))) * (((√(π / (2 * ν)) : ℝ) : ℂ) * kelvinXi x ^ (1 / 2 : ℂ) / x * X) * hu

/-! ### 10.69.2–10.69.5: large order, uniformly in `x` -/

/-- **DLMF 10.69.2**: `ber_ν(νx) + i bei_ν(νx)` as `ν → ∞`, uniformly for `0 < x < ∞`. -/
theorem dlmf_10_69_2 (N : ℕ) : ∃ K ν₀ : ℝ, 1 ≤ ν₀ ∧ ∀ ν x : ℝ, ν₀ ≤ ν → 0 < x → ∃ ρ : ℂ, ‖ρ‖ ≤ K / ν ^ (N + 1) ∧
    (kelvinBer ν (ν * x) : ℂ) + I * kelvinBei ν (ν * x) = cexp (ν * kelvinXi x) / (2 * π * ν * kelvinXi x) ^ (1 / 2 : ℂ) *
        (x * cexp (3 * π / 4 * I) / (1 + kelvinXi x)) ^ (ν : ℂ) *
      (∑ k ∈ Finset.range (N + 1), debyeUC k (kelvinXi x)⁻¹ / (ν : ℂ) ^ k + ρ) := by
  have hp := Real.pi_pos
  obtain ⟨K, ν₀, h⟩ := dlmf_10_41_3 (δ := π / 4) (by positivity) (by linarith) N
  refine ⟨K, max 1 ν₀, le_max_left _ _, fun ν x hν hx => ?_⟩
  have hν0 : 0 < ν := one_pos.trans_le ((le_max_left _ _).trans hν)
  obtain ⟨z0, za, -⟩ := kelvin_ray_arg hx
  obtain ⟨ρ, h1, h2⟩ := h ν _ ((le_max_right _ _).trans hν) z0 za
  rw [(kelvin_z_facts x).2.2] at h2
  exact ⟨ρ, h1, by rw [kelvinBer_add_bei]; exact (kelvin_transfer hν0 hx _).1 h2⟩

/-- **DLMF 10.69.3**: `ker_ν(νx) + i kei_ν(νx)` as `ν → ∞`, uniformly for `0 < x < ∞`. -/
theorem dlmf_10_69_3 (N : ℕ) : ∃ K ν₀ : ℝ, 1 ≤ ν₀ ∧ ∀ ν x : ℝ, ν₀ ≤ ν → 0 < x → ∃ ρ : ℂ, ‖ρ‖ ≤ K / ν ^ (N + 1) ∧
    (kelvinKer ν (ν * x) : ℂ) + I * kelvinKei ν (ν * x) = cexp (-(ν * kelvinXi x)) * (π / (2 * ν * kelvinXi x)) ^ (1 / 2 : ℂ) *
        (x * cexp (3 * π / 4 * I) / (1 + kelvinXi x)) ^ (-(ν : ℂ)) *
      (∑ k ∈ Finset.range (N + 1), (-1) ^ k * debyeUC k (kelvinXi x)⁻¹ / (ν : ℂ) ^ k + ρ) := by
  have hp := Real.pi_pos
  obtain ⟨K, h⟩ := dlmf_10_41_4 (δ := π / 4) (by positivity) N
  refine ⟨K, 1, le_rfl, fun ν x hν hx => ?_⟩
  have hν0 : 0 < ν := one_pos.trans_le hν
  obtain ⟨z0, za, -⟩ := kelvin_ray_arg hx
  obtain ⟨ρ, h1, h2⟩ := h ν _ hν z0 za
  rw [(kelvin_z_facts x).2.2] at h2
  exact ⟨ρ, h1, by rw [kelvinKer_add_kei]; exact (kelvin_transfer hν0 hx _).2.1 h2⟩

/-- **DLMF 10.69.4**: `ber_ν′(νx) + i bei_ν′(νx)` as `ν → ∞`, uniformly for `0 < x < ∞`. -/
theorem dlmf_10_69_4 (N : ℕ) : ∃ K ν₀ : ℝ, 1 ≤ ν₀ ∧ ∀ ν x : ℝ, ν₀ ≤ ν → 0 < x → ∃ ρ : ℂ, ‖ρ‖ ≤ K / ν ^ (N + 1) ∧
    ((deriv (kelvinBer ν) (ν * x) : ℝ) : ℂ) + I * (deriv (kelvinBei ν) (ν * x) : ℝ) = cexp (ν * kelvinXi x) / x * (kelvinXi x / (2 * π * ν)) ^ (1 / 2 : ℂ) *
        (x * cexp (3 * π / 4 * I) / (1 + kelvinXi x)) ^ (ν : ℂ) *
      (∑ k ∈ Finset.range (N + 1), debyeVC k (kelvinXi x)⁻¹ / (ν : ℂ) ^ k + ρ) := by
  have hp := Real.pi_pos
  obtain ⟨K, ν₀, h⟩ := dlmf_10_41_5 (δ := π / 4) (by positivity) (by linarith) N
  refine ⟨K, max 1 ν₀, le_max_left _ _, fun ν x hν hx => ?_⟩
  have hν0 : 0 < ν := one_pos.trans_le ((le_max_left _ _).trans hν)
  obtain ⟨z0, za, -⟩ := kelvin_ray_arg hx
  obtain ⟨ρ, h1, h2⟩ := h ν _ ((le_max_right _ _).trans hν) z0 za
  rw [(kelvin_z_facts x).2.2] at h2
  exact ⟨ρ, h1, by rw [(kelvin_deriv_parts ν (mul_pos hν0 hx)).1]; exact (kelvin_transfer hν0 hx _).2.2.1 h2⟩

/-- **DLMF 10.69.5**: `ker_ν′(νx) + i kei_ν′(νx)` as `ν → ∞`, uniformly for `0 < x < ∞`. -/
theorem dlmf_10_69_5 (N : ℕ) : ∃ K ν₀ : ℝ, 1 ≤ ν₀ ∧ ∀ ν x : ℝ, ν₀ ≤ ν → 0 < x → ∃ ρ : ℂ, ‖ρ‖ ≤ K / ν ^ (N + 1) ∧
    ((deriv (kelvinKer ν) (ν * x) : ℝ) : ℂ) + I * (deriv (kelvinKei ν) (ν * x) : ℝ) = -(cexp (-(ν * kelvinXi x)) / x) * (π * kelvinXi x / (2 * ν)) ^ (1 / 2 : ℂ) *
        (x * cexp (3 * π / 4 * I) / (1 + kelvinXi x)) ^ (-(ν : ℂ)) *
      (∑ k ∈ Finset.range (N + 1), (-1) ^ k * debyeVC k (kelvinXi x)⁻¹ / (ν : ℂ) ^ k + ρ) := by
  have hp := Real.pi_pos
  obtain ⟨K, h⟩ := dlmf_10_41_6 (δ := π / 4) (by positivity) N
  refine ⟨K, 1, le_rfl, fun ν x hν hx => ?_⟩
  have hν0 : 0 < ν := one_pos.trans_le hν
  obtain ⟨z0, za, -⟩ := kelvin_ray_arg hx
  obtain ⟨ρ, h1, h2⟩ := h ν _ hν z0 za
  rw [(kelvin_z_facts x).2.2] at h2
  exact ⟨ρ, h1, by rw [(kelvin_deriv_parts ν (mul_pos hν0 hx)).2]; exact (kelvin_transfer hν0 hx _).2.2.2 h2⟩

/-! ### The double asymptotic property: `ν` fixed, `x → ∞` -/

/-- 10.41.13 for the derivative in the sector `|ph z| ≤ ½π − δ`, principal values. -/
theorem kelvin_K_deriv_large {ν : ℝ} (hν : 0 < ν) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ C R : ℝ, ∀ z : ℂ, |arg z| ≤ π / 2 - δ → R ≤ ‖z‖ → ∃ ρ : ℂ, ‖ρ‖ ≤ C / ‖z‖ ^ ℓ ∧
      deriv (besselK ν) (ν * z) = -((√(π / (2 * ν)) : ℝ) * (1 + z ^ 2) ^ (1 / 4 : ℂ) * cexp (-(ν * besselEta z)) / z *
        (∑ k ∈ Finset.range ℓ, (-1) ^ k * debyeVC k ((1 + z ^ 2) ^ (-1 / 2 : ℂ)) / (ν : ℂ) ^ k + ρ)) := by
  have hπ := Real.pi_pos
  obtain ⟨C, R, h⟩ := dlmf_10_41_13_deriv hν hδ hδ' hℓ
  refine ⟨C, max (Real.exp R) 2, fun z ha hR => ?_⟩
  obtain ⟨hz0, hRe⟩ := log_re_ge ((le_max_left _ _).trans hR)
  have hz1 : 1 < ‖z‖ := lt_of_lt_of_le one_lt_two ((le_max_right _ _).trans hR)
  have ha' : |arg z| < π / 2 := by linarith
  obtain ⟨_, m, η, p⟩ := debyeS_at_log hz1 ha'
  have hw' : |(log z).im| < π / 2 := by rwa [Complex.log_im]
  obtain ⟨ρ, h1, h2⟩ := h (log z) (by rw [Complex.log_im]; linarith) hRe
  rw [(log_facts hz0 0).2 ℓ, ← div_eq_mul_inv] at h1
  refine ⟨ρ, h1, ?_⟩
  have hl := log_mul_exp hν hw'
  rw [Complex.exp_log hz0] at hl
  have hmem : (ν : ℂ) * z ∈ slitPlane := by
    rw [mem_slitPlane_iff]; left
    rw [re_ofReal_mul]
    exact mul_pos hν ((abs_arg_lt_pi_div_two_iff.1 ha').resolve_right hz0)
  rw [deriv_besselK_eq_KDL _ hmem, hl, h2, m, η, show debyeSP (log z) = _ from p, Complex.exp_log hz0]

/-- The expansion 10.69.2 with `ν > 0` fixed, `x → ∞`. -/
theorem dlmf_10_69_2_large {ν : ℝ} (hν0 : 0 < ν) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : ∃ C X : ℝ, 0 < X ∧ ∀ x : ℝ, X ≤ x → ∃ ρ : ℂ,
    ‖ρ‖ ≤ C / x ^ ℓ ∧ (kelvinBer ν (ν * x) : ℂ) + I * kelvinBei ν (ν * x) =
      cexp (ν * kelvinXi x) / (2 * π * ν * kelvinXi x) ^ (1 / 2 : ℂ) *
        (x * cexp (3 * π / 4 * I) / (1 + kelvinXi x)) ^ (ν : ℂ) *
      (∑ k ∈ Finset.range ℓ, debyeUC k (kelvinXi x)⁻¹ / (ν : ℂ) ^ k + ρ) := by
  have hp := Real.pi_pos
  obtain ⟨C, R, h⟩ := dlmf_10_41_12 hν0 (δ := π / 4) (by positivity) (by linarith) hℓ
  refine ⟨C, max 1 R, by positivity, fun x hx' => ?_⟩
  have hx : 0 < x := one_pos.trans_le ((le_max_left _ _).trans hx')
  obtain ⟨-, za, zn⟩ := kelvin_ray_arg hx
  obtain ⟨ρ, h1, h2⟩ := h _ za (by rw [zn]; exact (le_max_right _ _).trans hx')
  rw [zn] at h1
  rw [(kelvin_z_facts x).2.2] at h2
  exact ⟨ρ, h1, by rw [kelvinBer_add_bei]; exact (kelvin_transfer hν0 hx _).1 h2⟩

/-- The expansion 10.69.3 with `ν > 0` fixed, `x → ∞`. -/
theorem dlmf_10_69_3_large {ν : ℝ} (hν0 : 0 < ν) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : ∃ C X : ℝ, 0 < X ∧ ∀ x : ℝ, X ≤ x → ∃ ρ : ℂ,
    ‖ρ‖ ≤ C / x ^ ℓ ∧ (kelvinKer ν (ν * x) : ℂ) + I * kelvinKei ν (ν * x) =
      cexp (-(ν * kelvinXi x)) * (π / (2 * ν * kelvinXi x)) ^ (1 / 2 : ℂ) *
        (x * cexp (3 * π / 4 * I) / (1 + kelvinXi x)) ^ (-(ν : ℂ)) *
      (∑ k ∈ Finset.range ℓ, (-1) ^ k * debyeUC k (kelvinXi x)⁻¹ / (ν : ℂ) ^ k + ρ) := by
  have hp := Real.pi_pos
  obtain ⟨C, R, h⟩ := dlmf_10_41_13_principal hν0 (δ := π / 4) (by positivity) (by linarith) hℓ
  refine ⟨C, max 1 R, by positivity, fun x hx' => ?_⟩
  have hx : 0 < x := one_pos.trans_le ((le_max_left _ _).trans hx')
  obtain ⟨-, za, zn⟩ := kelvin_ray_arg hx
  obtain ⟨ρ, h1, h2⟩ := h _ za (by rw [zn]; exact (le_max_right _ _).trans hx')
  rw [zn] at h1
  rw [(kelvin_z_facts x).2.2] at h2
  exact ⟨ρ, h1, by rw [kelvinKer_add_kei]; exact (kelvin_transfer hν0 hx _).2.1 h2⟩

/-- The expansion 10.69.4 with `ν > 0` fixed, `x → ∞`. -/
theorem dlmf_10_69_4_large {ν : ℝ} (hν0 : 0 < ν) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : ∃ C X : ℝ, 0 < X ∧ ∀ x : ℝ, X ≤ x → ∃ ρ : ℂ,
    ‖ρ‖ ≤ C / x ^ ℓ ∧ ((deriv (kelvinBer ν) (ν * x) : ℝ) : ℂ) + I * (deriv (kelvinBei ν) (ν * x) : ℝ) =
      cexp (ν * kelvinXi x) / x * (kelvinXi x / (2 * π * ν)) ^ (1 / 2 : ℂ) *
        (x * cexp (3 * π / 4 * I) / (1 + kelvinXi x)) ^ (ν : ℂ) *
      (∑ k ∈ Finset.range ℓ, debyeVC k (kelvinXi x)⁻¹ / (ν : ℂ) ^ k + ρ) := by
  have hp := Real.pi_pos
  obtain ⟨C, R, h⟩ := dlmf_10_41_12_deriv hν0 (δ := π / 4) (by positivity) (by linarith) hℓ
  refine ⟨C, max 1 R, by positivity, fun x hx' => ?_⟩
  have hx : 0 < x := one_pos.trans_le ((le_max_left _ _).trans hx')
  obtain ⟨-, za, zn⟩ := kelvin_ray_arg hx
  obtain ⟨ρ, h1, h2⟩ := h _ za (by rw [zn]; exact (le_max_right _ _).trans hx')
  rw [zn] at h1
  rw [(kelvin_z_facts x).2.2] at h2
  exact ⟨ρ, h1, by rw [(kelvin_deriv_parts ν (mul_pos hν0 hx)).1]; exact (kelvin_transfer hν0 hx _).2.2.1 h2⟩

/-- The expansion 10.69.5 with `ν > 0` fixed, `x → ∞`. -/
theorem dlmf_10_69_5_large {ν : ℝ} (hν0 : 0 < ν) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : ∃ C X : ℝ, 0 < X ∧ ∀ x : ℝ, X ≤ x → ∃ ρ : ℂ,
    ‖ρ‖ ≤ C / x ^ ℓ ∧ ((deriv (kelvinKer ν) (ν * x) : ℝ) : ℂ) + I * (deriv (kelvinKei ν) (ν * x) : ℝ) =
      -(cexp (-(ν * kelvinXi x)) / x) * (π * kelvinXi x / (2 * ν)) ^ (1 / 2 : ℂ) *
        (x * cexp (3 * π / 4 * I) / (1 + kelvinXi x)) ^ (-(ν : ℂ)) *
      (∑ k ∈ Finset.range ℓ, (-1) ^ k * debyeVC k (kelvinXi x)⁻¹ / (ν : ℂ) ^ k + ρ) := by
  have hp := Real.pi_pos
  obtain ⟨C, R, h⟩ := kelvin_K_deriv_large hν0 (δ := π / 4) (by positivity) (by linarith) hℓ
  refine ⟨C, max 1 R, by positivity, fun x hx' => ?_⟩
  have hx : 0 < x := one_pos.trans_le ((le_max_left _ _).trans hx')
  obtain ⟨-, za, zn⟩ := kelvin_ray_arg hx
  obtain ⟨ρ, h1, h2⟩ := h _ za (by rw [zn]; exact (le_max_right _ _).trans hx')
  rw [zn] at h1
  rw [(kelvin_z_facts x).2.2] at h2
  exact ⟨ρ, h1, by rw [(kelvin_deriv_parts ν (mul_pos hν0 hx)).2]; exact (kelvin_transfer hν0 hx _).2.2.2 h2⟩

/-! ### The exponentially small contributions -/

/-- `ℜη ≥ x/10` for `x ≥ 1`; `ℜη ≤ −¼` for `0 < x ≤ ½`. -/
theorem kelvinReEta_bounds {x : ℝ} (hx : 0 < x) : (1 ≤ x → x / 10 ≤ kelvinReEta x) ∧ (x ≤ 1 / 2 → kelvinReEta x ≤ -(1 / 4)) := by
  obtain ⟨h1, h2, h3, h4⟩ := kelvinXi_facts x
  have hn : 0 < ‖1 + kelvinXi x‖ := norm_pos_iff.2 (one_add_kelvinXi_ne_zero x)
  have hs : 0 ≤ ‖kelvinXi x‖ := norm_nonneg _
  constructor
  · intro hx1
    have a1 : ‖kelvinXi x‖ ≤ 6 / 5 * x := by
      refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
      rw [h4, mul_pow]
      have : 1 ≤ x ^ 4 := one_le_pow₀ hx1
      nlinarith
    have a2 : x ≤ ‖kelvinXi x‖ := le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hs (by rw [h4]; linarith)
    have a3 : (1 + x) / 2 ≤ (kelvinXi x).re := by
      refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by linarith) ?_
      have : x ^ 2 ≤ ‖kelvinXi x‖ ^ 2 := by gcongr
      nlinarith [sq_nonneg (x - 1)]
    have a4 : ‖1 + kelvinXi x‖ ≤ 11 / 5 * x := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one]; linarith
    have a5 : Real.log ‖1 + kelvinXi x‖ ≤ 9 / 10 + Real.log x := by
      refine (Real.log_le_log hn a4).trans ?_
      rw [Real.log_mul (by norm_num) hx.ne']
      have : Real.log (11 / 5) ≤ 9 / 10 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have b := Real.add_one_le_exp (1 / 10 : ℝ)
        calc (11 / 5 : ℝ) ≤ (1 / 10 + 1) ^ 9 := by norm_num
          _ ≤ Real.exp (1 / 10) ^ 9 := by gcongr
          _ = Real.exp (9 / 10) := by rw [← Real.exp_natCast_mul]; norm_num
      linarith
    rw [kelvinReEta]; linarith
  · intro hx1
    have a1 : ‖kelvinXi x‖ ^ 2 ≤ 11 / 10 := by
      refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by norm_num) ?_
      rw [← pow_mul, h4]
      have : x ^ 4 ≤ (1 / 2) ^ 4 := by gcongr
      linarith
    have a2 : (kelvinXi x).re ≤ 11 / 10 := by nlinarith
    have a3 : 2 ≤ ‖1 + kelvinXi x‖ := by
      refine le_trans ?_ (re_le_norm _)
      rw [add_re, one_re]; linarith
    have a4 := Real.log_le_log (by norm_num) a3
    have a5 := Real.log_le_log hx hx1
    rw [one_div, Real.log_inv] at a5
    rw [kelvinReEta]
    linarith [Real.log_two_gt_d9]

/-- The ratio of the factors of 10.69.3 and 10.69.2, and of 10.69.5 and 10.69.4. -/
theorem kelvin_factor_ratio {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    ‖cexp (-(ν * kelvinXi x)) * (π / (2 * ν * kelvinXi x)) ^ (1 / 2 : ℂ) *
        (x * cexp (3 * π / 4 * I) / (1 + kelvinXi x)) ^ (-(ν : ℂ))‖ = π * Real.exp (-(2 * ν * kelvinReEta x)) *
      ‖cexp (ν * kelvinXi x) / (2 * π * ν * kelvinXi x) ^ (1 / 2 : ℂ) *
        (x * cexp (3 * π / 4 * I) / (1 + kelvinXi x)) ^ (ν : ℂ)‖ ∧
    ‖-(cexp (-(ν * kelvinXi x)) / x) * (π * kelvinXi x / (2 * ν)) ^ (1 / 2 : ℂ) *
        (x * cexp (3 * π / 4 * I) / (1 + kelvinXi x)) ^ (-(ν : ℂ))‖ = π * Real.exp (-(2 * ν * kelvinReEta x)) *
      ‖cexp (ν * kelvinXi x) / x * (kelvinXi x / (2 * π * ν)) ^ (1 / 2 : ℂ) *
        (x * cexp (3 * π / 4 * I) / (1 + kelvinXi x)) ^ (ν : ℂ)‖ := by
  have hp := Real.pi_pos
  obtain ⟨s1, s2, s3, s4⟩ := kelvin_sqrt_facts hν x
  obtain ⟨e1, e2, e3⟩ := kelvin_eta_facts hx ν
  set η := besselEta (x * cexp (π / 4 * I))
  have hu (r : ℝ) : ‖cexp (r * π * I / 2)‖ = 1 := by
    rw [show (r : ℂ) * π * I / 2 = ((r * π / 2 : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  have n1 := congrArg norm e1
  have n2 := congrArg norm e2
  have hu' : ‖cexp (-((ν : ℂ) * π * I / 2))‖ = 1 := by rw [Complex.exp_neg, norm_inv, hu, inv_one]
  rw [norm_mul, hu, one_mul, norm_mul, Complex.norm_exp (ν * η), re_ofReal_mul, e3] at n1
  rw [norm_mul, hu', one_mul, norm_mul, Complex.norm_exp (-(ν * η)), neg_re, re_ofReal_mul, e3] at n2
  have hr : √(π / (2 * ν)) = π / √(2 * π * ν) := by
    rw [show π / (2 * ν) = π ^ 2 / (2 * π * ν) by field_simp, Real.sqrt_div (by positivity), Real.sqrt_sq hp.le]
  have hE : Real.exp (-(ν * kelvinReEta x)) = Real.exp (-(2 * ν * kelvinReEta x)) * Real.exp (ν * kelvinReEta x) := by
    rw [← Real.exp_add]; congr 1; ring
  have hS : 0 < √(2 * π * ν) := by positivity
  rw [hE, n1] at n2
  rw [s1, s2, s3, s4]
  simp only [norm_mul, norm_div, norm_neg, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hp.le, Real.norm_of_nonneg hx.le, hr]
  constructor
  · linear_combination -(π / √(2 * π * ν) / ‖kelvinXi x ^ (1 / 2 : ℂ)‖) * n2
  · linear_combination -(π / √(2 * π * ν) * ‖kelvinXi x ^ (1 / 2 : ℂ)‖ / x) * n2

/-- For `x ≥ 1` the terms in `ker_ν`, `kei_ν` of 10.67.3, 10.67.4, 10.67.7, 10.67.8 at `νx` are exponentially small as `ν → ∞`,
uniformly in `x`, relative to the leading terms of 10.69.2 and 10.69.4. -/
theorem kelvin_small_uniform : ∃ C ν₀ : ℝ, 1 ≤ ν₀ ∧ 0 ≤ C ∧ ∀ ν x : ℝ, ν₀ ≤ ν → 1 ≤ x →
    ‖I / π * cexp ((2 * ν * π : ℝ) * I) * kelvinK ν (ν * x)‖ ≤ C * Real.exp (-(ν * x / 5)) *
      ‖cexp (ν * kelvinXi x) / (2 * π * ν * kelvinXi x) ^ (1 / 2 : ℂ) *
        (x * cexp (3 * π / 4 * I) / (1 + kelvinXi x)) ^ (ν : ℂ)‖ ∧
    ‖I / π * cexp ((2 * ν * π : ℝ) * I) * kelvinKD ν (ν * x)‖ ≤ C * Real.exp (-(ν * x / 5)) *
      ‖cexp (ν * kelvinXi x) / x * (kelvinXi x / (2 * π * ν)) ^ (1 / 2 : ℂ) *
        (x * cexp (3 * π / 4 * I) / (1 + kelvinXi x)) ^ (ν : ℂ)‖ := by
  have hp := Real.pi_pos
  obtain ⟨A, a, ha, h1⟩ := dlmf_10_69_3 0
  obtain ⟨B, b, hb, h2⟩ := dlmf_10_69_5 0
  refine ⟨1 + (|A| + |B|), max a b, le_max_of_le_left ha, by positivity, fun ν x hν hx => ?_⟩
  have hν1 : 1 ≤ ν := ha.trans ((le_max_left _ _).trans hν)
  have hν0 : 0 < ν := one_pos.trans_le hν1
  have hx0 : 0 < x := one_pos.trans_le hx
  obtain ⟨ρ, r1, r2⟩ := h1 ν x ((le_max_left _ _).trans hν) hx0
  obtain ⟨σ, t1, t2⟩ := h2 ν x ((le_max_right _ _).trans hν) hx0
  rw [kelvinKer_add_kei] at r2
  rw [(kelvin_deriv_parts ν (mul_pos hν0 hx0)).2] at t2
  simp only [zero_add, Finset.sum_range_one, pow_zero, debyeUC_zero, debyeVC_zero, mul_one, div_one, pow_one] at r1 r2 t1 t2
  obtain ⟨q1, q2⟩ := kelvin_factor_ratio hν0 hx0
  have hc : ‖I / π * cexp ((2 * ν * π : ℝ) * I)‖ = 1 / π := by
    rw [norm_mul, norm_exp_ofReal_mul_I, norm_div, norm_I, norm_real, Real.norm_of_nonneg hp.le, mul_one]
  have hE : Real.exp (-(2 * ν * kelvinReEta x)) ≤ Real.exp (-(ν * x / 5)) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left ((kelvinReEta_bounds hx0).1 hx) hν0.le
    linarith
  have hb' (D : ℝ) (τ : ℂ) (hτ : ‖τ‖ ≤ D / ν) (hD : |D| ≤ |A| + |B|) : ‖1 + τ‖ ≤ 1 + (|A| + |B|) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    have : D / ν ≤ |D| := (div_le_div_of_nonneg_right (le_abs_self D) hν0.le).trans (div_le_self (abs_nonneg _) hν1)
    linarith
  have hfin (Q J : ℝ) (τ : ℂ) (hJ : 0 ≤ J) (hQ : Q = π * Real.exp (-(2 * ν * kelvinReEta x)) * J)
      (hτ : ‖1 + τ‖ ≤ 1 + (|A| + |B|)) : 1 / π * (Q * ‖1 + τ‖) ≤ (1 + (|A| + |B|)) * Real.exp (-(ν * x / 5)) * J := by
    calc _ = Real.exp (-(2 * ν * kelvinReEta x)) * ‖1 + τ‖ * J := by rw [hQ]; field_simp
      _ ≤ Real.exp (-(ν * x / 5)) * (1 + (|A| + |B|)) * J := by gcongr
      _ = _ := by ring
  constructor
  · rw [norm_mul _ (kelvinK ν (ν * x)), hc, r2, norm_mul _ (1 + ρ)]
    exact hfin _ _ ρ (norm_nonneg _) q1 (hb' A ρ r1 (le_add_of_nonneg_right (abs_nonneg _)))
  · rw [norm_mul _ (kelvinKD ν (ν * x)), hc, t2, norm_mul _ (1 + σ)]
    exact hfin _ _ σ (norm_nonneg _) q2 (hb' B σ t1 (le_add_of_nonneg_left (abs_nonneg _)))

/-- For `0 < x ≤ ½` the same terms are exponentially large relative to the leading terms of 10.69.2 and 10.69.4. -/
theorem kelvin_not_small : ∃ ν₀ : ℝ, 1 ≤ ν₀ ∧ ∀ ν x : ℝ, ν₀ ≤ ν → 0 < x → x ≤ 1 / 2 →
    1 / 4 * Real.exp (ν / 2) * ‖cexp (ν * kelvinXi x) / (2 * π * ν * kelvinXi x) ^ (1 / 2 : ℂ) *
        (x * cexp (3 * π / 4 * I) / (1 + kelvinXi x)) ^ (ν : ℂ)‖ ≤
      ‖I / π * cexp ((2 * ν * π : ℝ) * I) * kelvinK ν (ν * x)‖ ∧
    1 / 4 * Real.exp (ν / 2) * ‖cexp (ν * kelvinXi x) / x * (kelvinXi x / (2 * π * ν)) ^ (1 / 2 : ℂ) *
        (x * cexp (3 * π / 4 * I) / (1 + kelvinXi x)) ^ (ν : ℂ)‖ ≤
      ‖I / π * cexp ((2 * ν * π : ℝ) * I) * kelvinKD ν (ν * x)‖ := by
  have hp := Real.pi_pos
  obtain ⟨A, a, ha, h1⟩ := dlmf_10_69_3 0
  obtain ⟨B, b, hb, h2⟩ := dlmf_10_69_5 0
  refine ⟨max (max a b) (2 * (|A| + |B|)), le_max_of_le_left (le_max_of_le_left ha), fun ν x hν hx0 hx => ?_⟩
  have hν1 : 1 ≤ ν := ha.trans (((le_max_left _ _).trans (le_max_left _ _)).trans hν)
  have hν0 : 0 < ν := one_pos.trans_le hν1
  have hνA : 2 * (|A| + |B|) ≤ ν := (le_max_right _ _).trans hν
  obtain ⟨ρ, r1, r2⟩ := h1 ν x (((le_max_left _ _).trans (le_max_left _ _)).trans hν) hx0
  obtain ⟨σ, t1, t2⟩ := h2 ν x (((le_max_right _ _).trans (le_max_left _ _)).trans hν) hx0
  rw [kelvinKer_add_kei] at r2
  rw [(kelvin_deriv_parts ν (mul_pos hν0 hx0)).2] at t2
  simp only [zero_add, Finset.sum_range_one, pow_zero, debyeUC_zero, debyeVC_zero, mul_one, div_one, pow_one] at r1 r2 t1 t2
  obtain ⟨q1, q2⟩ := kelvin_factor_ratio hν0 hx0
  have hc : ‖I / π * cexp ((2 * ν * π : ℝ) * I)‖ = 1 / π := by
    rw [norm_mul, norm_exp_ofReal_mul_I, norm_div, norm_I, norm_real, Real.norm_of_nonneg hp.le, mul_one]
  have hE : Real.exp (ν / 2) ≤ Real.exp (-(2 * ν * kelvinReEta x)) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left ((kelvinReEta_bounds hx0).2 hx) hν0.le
    linarith
  have hb' (D : ℝ) (τ : ℂ) (hτ : ‖τ‖ ≤ D / ν) (hD : |D| ≤ |A| + |B|) : 1 / 4 ≤ ‖1 + τ‖ := by
    have h3 : D / ν ≤ 1 / 2 := by rw [div_le_iff₀ hν0]; linarith [le_abs_self D]
    have h4 := norm_sub_norm_le (1 : ℂ) (-τ)
    rw [norm_one, norm_neg, sub_neg_eq_add] at h4
    linarith
  have hfin (Q J : ℝ) (τ : ℂ) (hJ : 0 ≤ J) (hQ : Q = π * Real.exp (-(2 * ν * kelvinReEta x)) * J) (hτ : 1 / 4 ≤ ‖1 + τ‖) :
      1 / 4 * Real.exp (ν / 2) * J ≤ 1 / π * (Q * ‖1 + τ‖) := by
    calc _ ≤ ‖1 + τ‖ * Real.exp (-(2 * ν * kelvinReEta x)) * J := by gcongr
      _ = _ := by rw [hQ]; field_simp
  constructor
  · rw [norm_mul _ (kelvinK ν (ν * x)), hc, r2, norm_mul _ (1 + ρ)]
    exact hfin _ _ ρ (norm_nonneg _) q1 (hb' A ρ r1 (le_add_of_nonneg_right (abs_nonneg _)))
  · rw [norm_mul _ (kelvinKD ν (ν * x)), hc, t2, norm_mul _ (1 + σ)]
    exact hfin _ _ σ (norm_nonneg _) q2 (hb' B σ t1 (le_add_of_nonneg_left (abs_nonneg _)))

/-- 10.69.2 and 10.69.4 with the exponentially small contributions taken out: `ber_ν + i bei_ν − (i/π)e^{2νπi}(ker_ν + i kei_ν)`
at `νx` and its derivative have the same expansions, uniformly for `x ≥ 1`. -/
theorem kelvinPhi_uniform (N : ℕ) : ∃ K ν₀ : ℝ, 1 ≤ ν₀ ∧ ∀ ν x : ℝ, ν₀ ≤ ν → 1 ≤ x → ∃ ρ σ : ℂ, ‖ρ‖ ≤ K / ν ^ (N + 1) ∧
    ‖σ‖ ≤ K / ν ^ (N + 1) ∧
    kelvinPhi ν (ν * x) = cexp (ν * kelvinXi x) / (2 * π * ν * kelvinXi x) ^ (1 / 2 : ℂ) *
        (x * cexp (3 * π / 4 * I) / (1 + kelvinXi x)) ^ (ν : ℂ) *
      (∑ k ∈ Finset.range (N + 1), debyeUC k (kelvinXi x)⁻¹ / (ν : ℂ) ^ k + ρ) ∧
    kelvinPhiD ν (ν * x) = cexp (ν * kelvinXi x) / x * (kelvinXi x / (2 * π * ν)) ^ (1 / 2 : ℂ) *
        (x * cexp (3 * π / 4 * I) / (1 + kelvinXi x)) ^ (ν : ℂ) *
      (∑ k ∈ Finset.range (N + 1), debyeVC k (kelvinXi x)⁻¹ / (ν : ℂ) ^ k + σ) := by
  obtain ⟨A, a, ha, h1⟩ := dlmf_10_69_2 N
  obtain ⟨B, b, hb, h2⟩ := dlmf_10_69_4 N
  obtain ⟨C, c, hc, hC, h3⟩ := kelvin_small_uniform
  set D := C * ((N + 1).factorial * 5 ^ (N + 1) : ℝ)
  refine ⟨|A| + |B| + D, max a (max b c), le_max_of_le_left ha, fun ν x hν hx => ?_⟩
  have hν1 : 1 ≤ ν := ha.trans ((le_max_left _ _).trans hν)
  have hν0 : 0 < ν := one_pos.trans_le hν1
  have hx0 : 0 < x := one_pos.trans_le hx
  obtain ⟨ρ, r1, r2⟩ := h1 ν x ((le_max_left _ _).trans hν) hx0
  obtain ⟨σ, t1, t2⟩ := h2 ν x (((le_max_left _ _).trans (le_max_right _ _)).trans hν) hx0
  obtain ⟨q1, q2⟩ := h3 ν x (((le_max_right _ _).trans (le_max_right _ _)).trans hν) hx
  rw [kelvinBer_add_bei] at r2
  rw [(kelvin_deriv_parts ν (mul_pos hν0 hx0)).1] at t2
  have hexp : C * Real.exp (-(ν * x / 5)) ≤ D / ν ^ (N + 1) := by
    have h4 := Real.pow_div_factorial_le_exp (ν / 5) (by positivity) (N + 1)
    have h5 : Real.exp (-(ν * x / 5)) ≤ Real.exp (-(ν / 5)) := Real.exp_le_exp.2 (by nlinarith)
    have h6 : Real.exp (-(ν / 5)) ≤ (N + 1).factorial * 5 ^ (N + 1) / ν ^ (N + 1) := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
      refine le_trans (le_of_eq ?_) h4
      rw [div_pow]; field_simp
    calc _ ≤ C * ((N + 1).factorial * 5 ^ (N + 1) / ν ^ (N + 1)) := by gcongr; exact h5.trans h6
      _ = _ := by simp only [D]; ring
  -- `W = P(S + ρ)`, `|T| ≤ e|P|` give `W − T = P(S + ρ′)`
  have key (W T P S τ : ℂ) (E : ℝ) (hE : |E| ≤ |A| + |B|) (hP : P ≠ 0) (hW : W = P * (S + τ)) (hτ : ‖τ‖ ≤ E / ν ^ (N + 1))
      (hT : ‖T‖ ≤ C * Real.exp (-(ν * x / 5)) * ‖P‖) :
      ∃ τ' : ℂ, ‖τ'‖ ≤ (|A| + |B| + D) / ν ^ (N + 1) ∧ W - T = P * (S + τ') := by
    refine ⟨τ - T / P, ?_, by rw [hW]; field_simp; ring⟩
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, add_div _ D]
    refine add_le_add (hτ.trans (by gcongr; exact (le_abs_self E).trans hE)) ?_
    rw [div_le_iff₀ (norm_pos_iff.2 hP)]
    exact hT.trans (by gcongr)
  have hξ := kelvinXi_ne_zero x
  have hνc : (ν : ℂ) ≠ 0 := ofReal_ne_zero.2 hν0.ne'
  have hπc : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx0.ne'
  have hcp (w s : ℂ) (hw : w ≠ 0) : w ^ s ≠ 0 := by rw [cpow_def_of_ne_zero hw]; exact Complex.exp_ne_zero _
  have hW0 := hcp _ (ν : ℂ) (div_ne_zero (mul_ne_zero hxc (Complex.exp_ne_zero (3 * π / 4 * I))) (one_add_kelvinXi_ne_zero x))
  obtain ⟨ρ', a1, a2⟩ := key _ _ _ _ ρ A (le_add_of_nonneg_right (abs_nonneg _)) (mul_ne_zero (div_ne_zero (Complex.exp_ne_zero _)
    (hcp _ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hπc) hνc) hξ))) hW0) r2 r1 q1
  obtain ⟨σ', b1, b2⟩ := key _ _ _ _ σ B (le_add_of_nonneg_left (abs_nonneg _)) (mul_ne_zero (mul_ne_zero (div_ne_zero
    (Complex.exp_ne_zero _) hxc) (hcp _ _ (div_ne_zero hξ (mul_ne_zero (mul_ne_zero two_ne_zero hπc) hνc)))) hW0) t2 t1 q2
  exact ⟨ρ', σ', a1, b1, a2, b2⟩

end Azurite.DLMF
