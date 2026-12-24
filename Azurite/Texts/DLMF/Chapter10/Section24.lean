/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22TripY
public import Azurite.Texts.DLMF.Chapter10.Section17Derivs
public import Azurite.Texts.DLMF.Chapter10.Section8
public import Azurite.Texts.DLMF.Chapter5.Section17Log
public import Azurite.Texts.DLMF.Chapter5.Section4

@[expose] public section

/-!
# DLMF §10.24: Functions of Imaginary Order

`J̃_ν(x) = sech(½πν)ℜJ_{iν}(x)`, `Ỹ_ν(x) = sech(½πν)ℜY_{iν}(x)`, `ν` real, `x > 0` (`besselJt`, `besselYt`).
Since `J_{−iν}(x)` is the conjugate of `J_{iν}(x)`, `ℜY_{iν}(x) = coth(½πν)ℑJ_{iν}(x)` for `ν ≠ 0`
(`besselY_imag_re`), which gives the Wronskian (from 10.5.1) and the behavior at `0`. The phase
`γ_ν = ℑ ln Γ(1 + iν)` (`gammaPhase`) is the only continuous solution of 10.24.3 with `γ_0 = 0`.
-/

open Complex Filter Topology Asymptotics Set
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-- **DLMF 10.24.2** (first): `J̃_ν(x) = sech(½πν)ℜ(J_{iν}(x))`. -/
noncomputable def besselJt (ν x : ℝ) : ℝ := (Real.cosh (π * ν / 2))⁻¹ * (besselJ (I * ν) x).re

/-- **DLMF 10.24.2** (second): `Ỹ_ν(x) = sech(½πν)ℜ(Y_{iν}(x))`. -/
noncomputable def besselYt (ν x : ℝ) : ℝ := (Real.cosh (π * ν / 2))⁻¹ * (besselY (I * ν) x).re

/-! ### Conjugation -/

theorem conj_I_mul_real (ν : ℝ) : conj (I * (ν : ℂ)) = -(I * ν) := by
  rw [map_mul, conj_I, conj_ofReal, neg_mul]

theorem besselJ_neg_I_mul (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    besselJ (-(I * ν)) x = conj (besselJ (I * ν) x) := by
  have h := conj_besselJ_ofReal hx (-(I * ν))
  rw [map_neg, conj_I_mul_real, neg_neg] at h
  exact h.symm

theorem besselY_neg_I_mul (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    besselY (-(I * ν)) x = conj (besselY (I * ν) x) := by
  have h := besselY_conj_general (I * ν) (z := (x : ℂ)) (by
    rw [arg_ofReal_of_nonneg hx.le]; exact Real.pi_pos.ne) (ofReal_ne_zero.2 hx.ne')
  rwa [conj_I_mul_real, conj_ofReal] at h

/-- **DLMF 10.24.4**: `J̃_{−ν}(x) = J̃_ν(x)`, `Ỹ_{−ν}(x) = Ỹ_ν(x)`. -/
theorem dlmf_10_24_4 (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    besselJt (-ν) x = besselJt ν x ∧ besselYt (-ν) x = besselYt ν x := by
  have e : I * ((-ν : ℝ) : ℂ) = -(I * ν) := by push_cast; ring
  have e2 : Real.cosh (π * -ν / 2) = Real.cosh (π * ν / 2) := by
    rw [show π * -ν / 2 = -(π * ν / 2) by ring, Real.cosh_neg]
  constructor
  · rw [besselJt, besselJt, e, e2, besselJ_neg_I_mul ν hx, conj_re]
  · rw [besselYt, besselYt, e, e2, besselY_neg_I_mul ν hx, conj_re]

theorem I_mul_ne_int {ν : ℝ} (hν : ν ≠ 0) (n : ℤ) : I * (ν : ℂ) ≠ n := fun h => by
  have := congrArg im h
  simp at this
  exact hν this

/-- `ℜY_{iν}(x) = coth(½πν)ℑJ_{iν}(x)`, `ν ≠ 0`. -/
theorem besselY_imag_re {ν : ℝ} (hν : ν ≠ 0) {x : ℝ} (hx : 0 < x) :
    (besselY (I * ν) x).re =
      Real.cosh (π * ν / 2) / Real.sinh (π * ν / 2) * (besselJ (I * ν) x).im := by
  have hs : Real.sinh (π * ν / 2) ≠ 0 := by
    rw [Ne, Real.sinh_eq_zero]; exact div_ne_zero (mul_ne_zero Real.pi_pos.ne' hν) two_ne_zero
  have hc := (Real.cosh_pos (π * ν / 2)).ne'
  have e : I * (ν : ℂ) * π = ((π * ν : ℝ) : ℂ) * I := by push_cast; ring
  rw [dlmf_10_2_3 (I_mul_ne_int hν), besselJ_neg_I_mul ν hx, e, cos_mul_I, sin_mul_I, ← ofReal_cosh,
    ← ofReal_sinh]
  set J := besselJ (I * ν) x
  have h1 : Real.cosh (π * ν) = 2 * Real.cosh (π * ν / 2) ^ 2 - 1 := by
    have := Real.cosh_two_mul (π * ν / 2)
    have h2 := Real.cosh_sq (π * ν / 2)
    rw [show 2 * (π * ν / 2) = π * ν by ring] at this; linarith
  have h2 : Real.sinh (π * ν) = 2 * Real.sinh (π * ν / 2) * Real.cosh (π * ν / 2) := by
    rw [← Real.sinh_two_mul]; congr 1; ring
  have hs2 : Real.sinh (π * ν) ≠ 0 := by rw [h2]; positivity
  have h3 : ∀ (s : ℝ) (w : ℂ), w / ((s : ℂ) * I) = ((1 / s : ℝ) : ℂ) * (-I * w) := fun s w => by
    rw [div_mul_eq_div_div, div_I]; push_cast; ring
  have h4 : ∀ C : ℝ, (-I * (J * (C : ℂ) - conj J)).re = (C + 1) * J.im := fun C => by
    simp [mul_re, mul_im]; ring
  rw [h3, re_ofReal_mul, h4, h1, h2]
  field_simp
  ring

/-! ### The differential equation -/

/-- **DLMF 10.24.1**, complex form: `z²w″ + zw′ + (z² + ν²)w = 0` for every cylinder function
`w = 𝒞_{iν}`, `ν` complex. -/
theorem dlmf_10_24_1_cylinderC (A B ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv (deriv (cylinderC A B (I * ν))) z + z * deriv (cylinderC A B (I * ν)) z +
      (z ^ 2 + ν ^ 2) * cylinderC A B (I * ν) z = 0 := by
  have h := bessel_eq_of_isODESolution (isODESolution_cylinderC A B (I * ν)) hz
  rw [mul_pow, I_sq] at h
  linear_combination h

theorem hasDerivAt_re_ofReal {f : ℂ → ℂ} {x : ℝ} {f' : ℂ} (h : HasDerivAt f f' x) (c : ℝ) :
    HasDerivAt (fun x : ℝ => c * (f x).re) (c * f'.re) x :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h.comp_ofReal).const_mul c

theorem hasDerivAt_im_ofReal {f : ℂ → ℂ} {x : ℝ} {f' : ℂ} (h : HasDerivAt f f' x) (c : ℝ) :
    HasDerivAt (fun x : ℝ => c * (f x).im) (c * f'.im) x :=
  (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h.comp_ofReal).const_mul c

theorem ofReal_slit {x : ℝ} (hx : 0 < x) : (x : ℂ) ∈ slitPlane := Complex.ofReal_mem_slitPlane.2 hx

/-- Real parts of solutions of order `iν`. -/
theorem re_solution {ν : ℝ} {w : ℂ → ℂ} (hw : IsODESolution slitPlane (fun z => 1 / z)
    (fun z => 1 - (I * ν) ^ 2 / z ^ 2) w) (c : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ 2 * deriv (deriv fun x : ℝ => c * (w x).re) x + x * deriv (fun x : ℝ => c * (w x).re) x +
      (x ^ 2 + ν ^ 2) * (c * (w x).re) = 0 := by
  have hs := ofReal_slit hx
  have h1 : ∀ y : ℝ, 0 < y → deriv (fun x : ℝ => c * (w x).re) y = c * (deriv w y).re := fun y hy =>
    (hasDerivAt_re_ofReal (hw.hasDerivAt isOpen_slitPlane (ofReal_slit hy)).1 c).deriv
  have h2 : deriv (deriv fun x : ℝ => c * (w x).re) x = c * (deriv (deriv w) x).re := by
    have e : deriv (fun x : ℝ => c * (w x).re) =ᶠ[𝓝 x] fun y : ℝ => c * (deriv w y).re := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using h1 y hy
    have h3 := (hw.hasDerivAt isOpen_slitPlane hs).2
    rw [e.deriv_eq, (hasDerivAt_re_ofReal h3 c).deriv, h3.deriv]
  have h3 := bessel_eq_of_isODESolution hw hs
  rw [mul_pow, I_sq] at h3
  have h4 := congrArg re h3
  have e : ((x : ℂ) ^ 2 * deriv (deriv w) x + x * deriv w x + ((x : ℂ) ^ 2 - -1 * (ν : ℂ) ^ 2) * w x) =
      ((x ^ 2 : ℝ) : ℂ) * deriv (deriv w) x + (x : ℂ) * deriv w x + ((x ^ 2 + ν ^ 2 : ℝ) : ℂ) * w x := by
    push_cast; ring
  rw [e, add_re, add_re, re_ofReal_mul, re_ofReal_mul, re_ofReal_mul, zero_re] at h4
  rw [h1 x hx, h2]
  linear_combination c * h4

/-- **DLMF 10.24.1**: `x²w″ + xw′ + (x² + ν²)w = 0` for `w = J̃_ν`, `Ỹ_ν`, `x > 0`. -/
theorem dlmf_10_24_1 (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ 2 * deriv (deriv (besselJt ν)) x + x * deriv (besselJt ν) x + (x ^ 2 + ν ^ 2) * besselJt ν x = 0 ∧
    x ^ 2 * deriv (deriv (besselYt ν)) x + x * deriv (besselYt ν) x + (x ^ 2 + ν ^ 2) * besselYt ν x = 0 :=
  ⟨re_solution (isODESolution_besselJ (I * ν)) _ hx, re_solution (isODESolution_besselY (I * ν)) _ hx⟩

/-! ### The Wronskian -/

theorem deriv_conj_ofReal {f g : ℂ → ℂ} {x : ℝ} (hx : 0 < x) (hf : DifferentiableAt ℂ f x)
    (hg : DifferentiableAt ℂ g x) (h : ∀ y : ℝ, 0 < y → g y = conj (f y)) :
    deriv g x = conj (deriv f x) := by
  have h1 := hg.hasDerivAt.comp_ofReal
  have h2 := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt.comp_ofReal
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact h y hy

/-- **DLMF 10.24.5**: `𝒲{J̃_ν(x), Ỹ_ν(x)} = 2/(πx)`. -/
theorem dlmf_10_24_5 (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    besselJt ν x * deriv (besselYt ν) x - besselYt ν x * deriv (besselJt ν) x = 2 / (π * x) := by
  have hs := ofReal_slit hx
  have hdJ : ∀ μ, DifferentiableAt ℂ (besselJ μ) x := fun μ => (hasDerivAt_besselJ μ hs).differentiableAt
  have hdY : DifferentiableAt ℂ (besselY (I * ν)) x :=
    ((isODESolution_besselY (I * ν)).hasDerivAt isOpen_slitPlane hs).1.differentiableAt
  have hJt : deriv (besselJt ν) x = (Real.cosh (π * ν / 2))⁻¹ * (deriv (besselJ (I * ν)) x).re :=
    (hasDerivAt_re_ofReal (hdJ _).hasDerivAt _).deriv
  have hYt : deriv (besselYt ν) x = (Real.cosh (π * ν / 2))⁻¹ * (deriv (besselY (I * ν)) x).re :=
    (hasDerivAt_re_ofReal hdY.hasDerivAt _).deriv
  rcases eq_or_ne ν 0 with rfl | hν
  · have h1 := (dlmf_10_5_2 (I * (0 : ℝ)) hs).2
    have e0 : -(I * ((0 : ℝ) : ℂ)) = I * ((0 : ℝ) : ℂ) := by simp
    have c1 := besselJ_neg_I_mul 0 hx
    have c2 := besselY_neg_I_mul 0 hx
    have c3 := deriv_conj_ofReal hx (hdJ (I * (0 : ℝ))) (hdJ (-(I * (0 : ℝ)))) fun y hy =>
      besselJ_neg_I_mul 0 hy
    rw [e0] at c1 c2 c3
    have i1 := conj_eq_iff_im.1 c1.symm
    have i2 := conj_eq_iff_im.1 c2.symm
    have i3 := conj_eq_iff_im.1 c3.symm
    have h2 := congrArg re h1
    rw [wronskian, sub_re, mul_re, mul_re, i1, i2, zero_mul, zero_mul, sub_zero, sub_zero,
      show (2 : ℂ) / (π * x) = ((2 / (π * x) : ℝ) : ℂ) by push_cast; ring, ofReal_re] at h2
    rw [hJt, hYt, besselJt, besselYt, mul_zero, zero_div, Real.cosh_zero, inv_one, one_mul, one_mul,
      one_mul, one_mul]
    exact h2
  · set k := (Real.cosh (π * ν / 2))⁻¹ * (Real.cosh (π * ν / 2) / Real.sinh (π * ν / 2)) with hk
    have e1 : ∀ y : ℝ, 0 < y → besselYt ν y = k * (besselJ (I * ν) y).im := fun y hy => by
      rw [besselYt, besselY_imag_re hν hy, hk, mul_assoc]
    have e2 : deriv (besselYt ν) x = k * (deriv (besselJ (I * ν)) x).im := by
      have : besselYt ν =ᶠ[𝓝 x] fun y : ℝ => k * (besselJ (I * ν) y).im := by
        filter_upwards [Ioi_mem_nhds hx] with y hy using e1 y hy
      rw [this.deriv_eq, (hasDerivAt_im_ofReal (hdJ _).hasDerivAt _).deriv]
    have h1 := (dlmf_10_5_1 (I * ν) hs).2
    rw [wronskian, besselJ_neg_I_mul ν hx, deriv_conj_ofReal hx (hdJ (I * ν)) (hdJ (-(I * ν)))
      fun y hy => besselJ_neg_I_mul ν hy, show I * (ν : ℂ) * π = ((π * ν : ℝ) : ℂ) * I by push_cast; ring,
      sin_mul_I, ← ofReal_sinh] at h1
    have h2 := congrArg im h1
    have hr : (-2 * ((Real.sinh (π * ν) : ℂ) * I) / (π * x)) =
        ((-2 * Real.sinh (π * ν) / (π * x) : ℝ) : ℂ) * I := by push_cast; ring
    rw [hr, im_ofReal_mul, I_im, mul_one] at h2
    simp only [sub_im, mul_im, conj_re, conj_im] at h2
    have h3 : (besselJ (I * ν) x).re * (deriv (besselJ (I * ν)) x).im -
        (besselJ (I * ν) x).im * (deriv (besselJ (I * ν)) x).re = Real.sinh (π * ν) / (π * x) := by
      have : -2 * Real.sinh (π * ν) / (π * x) = -2 * (Real.sinh (π * ν) / (π * x)) := by ring
      rw [this] at h2; linarith
    have hsn : Real.sinh (π * ν / 2) ≠ 0 := by
      rw [Ne, Real.sinh_eq_zero]; exact div_ne_zero (mul_ne_zero Real.pi_pos.ne' hν) two_ne_zero
    have hc := (Real.cosh_pos (π * ν / 2)).ne'
    have h4 : Real.sinh (π * ν) = 2 * Real.sinh (π * ν / 2) * Real.cosh (π * ν / 2) := by
      rw [← Real.sinh_two_mul]; congr 1; ring
    rw [e2, hJt, e1 x hx, besselJt]
    have h5 : (Real.cosh (π * ν / 2))⁻¹ * k * Real.sinh (π * ν) = 2 := by
      rw [hk, h4]; field_simp
    calc _ = (Real.cosh (π * ν / 2))⁻¹ * k * ((besselJ (I * ν) x).re * (deriv (besselJ (I * ν)) x).im -
          (besselJ (I * ν) x).im * (deriv (besselJ (I * ν)) x).re) := by ring
      _ = (Real.cosh (π * ν / 2))⁻¹ * k * Real.sinh (π * ν) / (π * x) := by rw [h3]; ring
      _ = _ := by rw [h5]

/-- `J̃_ν`, `Ỹ_ν` are linearly independent on `(0, ∞)`. -/
theorem besselJt_besselYt_linearIndependent (ν : ℝ) {a b : ℝ}
    (h : ∀ x : ℝ, 0 < x → a * besselJt ν x + b * besselYt ν x = 0) : a = 0 ∧ b = 0 := by
  have hs := ofReal_slit one_pos
  have hJ : DifferentiableAt ℝ (besselJt ν) 1 :=
    (hasDerivAt_re_ofReal (hasDerivAt_besselJ (I * ν) hs) _).differentiableAt
  have hY : DifferentiableAt ℝ (besselYt ν) 1 :=
    (hasDerivAt_re_ofReal ((isODESolution_besselY (I * ν)).hasDerivAt isOpen_slitPlane hs).1 _).differentiableAt
  have h1 := h 1 one_pos
  have h2 : a * deriv (besselJt ν) 1 + b * deriv (besselYt ν) 1 = 0 := by
    have h3 := (hJ.hasDerivAt.const_mul a).add (hY.hasDerivAt.const_mul b)
    refine h3.unique ((hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [Ioi_mem_nhds (zero_lt_one' ℝ)] with y hy
    exact h y hy
  have hW := dlmf_10_24_5 ν one_pos
  have hW0 : (2 : ℝ) / (π * 1) ≠ 0 := by positivity
  constructor
  · refine (mul_eq_zero.1 (?_ : a * (2 / (π * 1)) = 0)).resolve_right hW0
    rw [← hW]; linear_combination deriv (besselYt ν) 1 * h1 - besselYt ν 1 * h2
  · refine (mul_eq_zero.1 (?_ : b * (2 / (π * 1)) = 0)).resolve_right hW0
    rw [← hW]; linear_combination besselJt ν 1 * h2 - deriv (besselJt ν) 1 * h1

/-! ### The phase `γ_ν` -/

/-- `γ_ν = ℑ ln Γ(1 + iν)` (principal `ln Γ`). -/
noncomputable def gammaPhase (ν : ℝ) : ℝ := (lnGamma (1 + I * ν)).im

theorem one_add_I_mul_slit (ν : ℝ) : 1 + I * (ν : ℂ) ∈ slitPlane := by
  rw [mem_slitPlane_iff]; left; simp

theorem continuous_gammaPhase : Continuous gammaPhase := by
  refine Complex.continuous_im.comp (continuous_iff_continuousAt.2 fun ν => ?_)
  exact ContinuousAt.comp (g := lnGamma) (f := fun ν : ℝ => 1 + I * (ν : ℂ))
    (differentiableAt_lnGamma (one_add_I_mul_slit ν)).continuousAt (by fun_prop)

theorem gammaPhase_zero : gammaPhase 0 = 0 := by
  have h := lnGamma_ofReal one_pos
  rw [gammaPhase, ofReal_zero, mul_zero, add_zero, ← ofReal_one, h, ofReal_im]

theorem Gamma_one_add_I_mul (ν : ℝ) :
    Gamma (1 + I * ν) = (‖Gamma (1 + I * ν)‖ : ℂ) * cexp (I * gammaPhase ν) := by
  have h := exp_lnGamma (one_add_I_mul_slit ν)
  rw [← h, norm_exp, gammaPhase, mul_comm I ((lnGamma (1 + I * ν)).im : ℂ), ofReal_exp,
    ← Complex.exp_add, re_add_im]

/-- **DLMF 10.24.3**: `Γ(1 + iν) = (πν/sinh(πν))^{1/2}e^{iγ_ν}`, `ν ≠ 0` (for `ν = 0` the first factor is
the limiting value `1`, and `Γ(1) = 1 = e^{iγ_0}`). -/
theorem dlmf_10_24_3 {ν : ℝ} (hν : ν ≠ 0) :
    Gamma (1 + I * ν) = ((√(π * ν / Real.sinh (π * ν)) : ℝ) : ℂ) * cexp (I * gammaPhase ν) := by
  rw [Gamma_one_add_I_mul ν]
  congr 2
  have hs : Real.sinh (π * ν) ≠ 0 := by
    rw [Ne, Real.sinh_eq_zero]; exact mul_ne_zero Real.pi_pos.ne' hν
  rw [add_comm, Complex.Gamma_add_one _ (mul_ne_zero I_ne_zero (ofReal_ne_zero.2 hν)), norm_mul, norm_mul,
    norm_I, one_mul, dlmf_5_4_3, norm_real, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs,
    ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  field_simp

/-- `γ_ν` is the only continuous solution of 10.24.3 with `γ_0 = 0`. -/
theorem gammaPhase_unique {g : ℝ → ℝ} (hg : Continuous g) (h0 : g 0 = 0) (h : ∀ ν : ℝ, ν ≠ 0 →
    Gamma (1 + I * ν) = ((√(π * ν / Real.sinh (π * ν)) : ℝ) : ℂ) * cexp (I * g ν)) :
    g = gammaPhase := by
  have hπ := Real.pi_pos
  set d : ℝ → ℝ := fun ν => (g ν - gammaPhase ν) / (2 * π) with hd
  have hdc : Continuous d := (hg.sub continuous_gammaPhase).div_const _
  have hint : ∀ ν, ∃ n : ℤ, d ν = n := fun ν => by
    rcases eq_or_ne ν 0 with rfl | hν
    · exact ⟨0, by simp [hd, h0, gammaPhase_zero]⟩
    · have h1 := (h ν hν).symm.trans (dlmf_10_24_3 hν)
      have hG : Gamma (1 + I * ν) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp)
      have hf : ((√(π * ν / Real.sinh (π * ν)) : ℝ) : ℂ) ≠ 0 := fun h2 => hG (by rw [h ν hν, h2, zero_mul])
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ hf h1)
      refine ⟨n, ?_⟩
      have h3 : (g ν : ℂ) = ((gammaPhase ν + n * (2 * π) : ℝ) : ℂ) := by
        refine mul_left_cancel₀ I_ne_zero ?_
        rw [hn]; push_cast; ring
      have h4 := ofReal_inj.1 h3
      simp only [hd]; rw [h4]; field_simp; ring
  have hd0 : d 0 = 0 := by simp [hd, h0, gammaPhase_zero]
  have hhalf : ∀ c : ℝ, (∀ n : ℤ, c ≠ n) → c ∉ range d := fun c hc => by
    rintro ⟨ν, hν⟩
    obtain ⟨n, hn⟩ := hint ν
    exact hc n (by rw [← hν, hn])
  funext ν
  obtain ⟨n, hn⟩ := hint ν
  have hn0 : n = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · refine hhalf (-(1 / 2)) (fun m hm => ?_) (mem_range_of_exists_le_of_exists_ge hdc
        ⟨ν, ?_⟩ ⟨0, by rw [hd0]; norm_num⟩)
      · have : (2 * m : ℤ) = -1 := by exact_mod_cast (by linarith : (2 * m : ℝ) = -1)
        omega
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
        rw [hn]; linarith
    · refine hhalf (1 / 2) (fun m hm => ?_) (mem_range_of_exists_le_of_exists_ge hdc
        ⟨0, by rw [hd0]; norm_num⟩ ⟨ν, ?_⟩)
      · have : (2 * m : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * m : ℝ) = 1)
        omega
      · have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        rw [hn]; linarith
  rw [hn0, Int.cast_zero] at hn
  simp only [hd] at hn
  have := (div_eq_zero_iff.1 hn).resolve_right (by positivity)
  linarith

/-! ### Large `x` -/

theorem imag_large_aux {W A B : ℂ} {x C K T c : ℝ} (hx : 1 ≤ x) (hc : 1 ≤ c)
    (h : ‖((√(π / 2) : ℝ) : ℂ) * (x : ℂ) ^ (1 / 2 : ℂ) * W - (A + B / x)‖ ≤ C * x⁻¹) (hB : ‖B‖ ≤ K)
    (hA : A.re = c * T) : |c⁻¹ * W.re - √(2 / (π * x)) * T| ≤ (C + K) * x ^ (-(3 / 2) : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hπ := Real.pi_pos
  have hsx : 0 < √x := Real.sqrt_pos.2 hx0
  have hp : 0 < √(π / 2) := Real.sqrt_pos.2 (by positivity)
  have e1 : (x : ℂ) ^ (1 / 2 : ℂ) = ((√x : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow hx0.le]; push_cast; rfl
  have h1 : |√(π / 2) * √x * W.re - c * T| ≤ (C + K) * x⁻¹ := by
    have h2 : √(π / 2) * √x * W.re - c * T =
        (((√(π / 2) : ℝ) : ℂ) * (x : ℂ) ^ (1 / 2 : ℂ) * W - (A + B / x)).re + (B / x).re := by
      rw [e1, sub_re, add_re, ← ofReal_mul, re_ofReal_mul, hA]; ring
    rw [h2]
    refine (abs_add_le _ _).trans ?_
    have h3 := (abs_re_le_norm _).trans h
    have h4 : |(B / (x : ℂ)).re| ≤ ‖B‖ * x⁻¹ := (abs_re_le_norm _).trans (le_of_eq (by
      rw [norm_div, norm_real, Real.norm_of_nonneg hx0.le, div_eq_mul_inv]))
    have h5 : ‖B‖ * x⁻¹ ≤ K * x⁻¹ := by gcongr
    linarith
  have e2 : √(2 / (π * x)) = (√(π / 2) * √x)⁻¹ := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_inv]; congr 1; field_simp
  have e3 : c⁻¹ * W.re - √(2 / (π * x)) * T =
      c⁻¹ * (√(π / 2) * √x)⁻¹ * (√(π / 2) * √x * W.re - c * T) := by
    have : c ≠ 0 := by linarith
    rw [e2]; field_simp
  have hp1 : 1 ≤ √(π / 2) := Real.one_le_sqrt.2 (by linarith [Real.pi_gt_three])
  have h0 : 0 ≤ (C + K) * x⁻¹ := (abs_nonneg _).trans h1
  have e4 : x ^ (-(3 / 2) : ℝ) = x⁻¹ * (√x)⁻¹ := by
    rw [show (-(3 / 2) : ℝ) = -1 + -(1 / 2) by norm_num, Real.rpow_add hx0, Real.rpow_neg_one,
      Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow]
  rw [e3, abs_mul, abs_of_nonneg (by positivity), e4]
  have h6 : c⁻¹ * (√(π / 2) * √x)⁻¹ ≤ (√x)⁻¹ := by
    have a1 : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc
    have a2 : (√(π / 2) * √x)⁻¹ ≤ (√x)⁻¹ := by
      gcongr; exact le_mul_of_one_le_left hsx.le hp1
    calc _ ≤ 1 * (√x)⁻¹ := by gcongr
      _ = _ := one_mul _
  calc _ ≤ (√x)⁻¹ * ((C + K) * x⁻¹) := by gcongr
    _ = _ := by ring

theorem omega_imag (ν x : ℝ) :
    Complex.cos (hankelOmega (I * ν) x) = ((Real.cos (x - π / 4) * Real.cosh (π * ν / 2) : ℝ) : ℂ) +
      ((Real.sin (x - π / 4) * Real.sinh (π * ν / 2) : ℝ) : ℂ) * I ∧
    Complex.sin (hankelOmega (I * ν) x) = ((Real.sin (x - π / 4) * Real.cosh (π * ν / 2) : ℝ) : ℂ) -
      ((Real.cos (x - π / 4) * Real.sinh (π * ν / 2) : ℝ) : ℂ) * I := by
  have e : hankelOmega (I * ν) x = ((x - π / 4 : ℝ) : ℂ) + ((-(π * ν / 2) : ℝ) : ℂ) * I := by
    rw [hankelOmega]; push_cast; ring
  rw [e, cos_add_mul_I, sin_add_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_cosh, ← ofReal_sinh,
    Real.cosh_neg, Real.sinh_neg]
  constructor <;> (push_cast; ring)

theorem omega_imag_norm_le (ν x : ℝ) :
    ‖Complex.cos (hankelOmega (I * ν) x)‖ ≤ Real.cosh (π * ν / 2) + |Real.sinh (π * ν / 2)| ∧
    ‖Complex.sin (hankelOmega (I * ν) x)‖ ≤ Real.cosh (π * ν / 2) + |Real.sinh (π * ν / 2)| := by
  have hc := Real.cosh_pos (π * ν / 2)
  have h1 := Real.abs_cos_le_one (x - π / 4)
  have h2 := Real.abs_sin_le_one (x - π / 4)
  constructor
  · rw [(omega_imag ν x).1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_mul, abs_of_pos hc]
    exact add_le_add (mul_le_of_le_one_left hc.le h1) (mul_le_of_le_one_left (abs_nonneg _) h2)
  · rw [(omega_imag ν x).2]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_mul, abs_of_pos hc]
    exact add_le_add (mul_le_of_le_one_left hc.le h2) (mul_le_of_le_one_left (abs_nonneg _) h1)

/-- **DLMF 10.24.6**, `x → ∞`: `J̃_ν(x) = √(2/(πx)) cos(x − ¼π) + O(x^{−3/2})`,
`Ỹ_ν(x) = √(2/(πx)) sin(x − ¼π) + O(x^{−3/2})`. -/
theorem dlmf_10_24_6 (ν : ℝ) :
    (fun x : ℝ => besselJt ν x - √(2 / (π * x)) * Real.cos (x - π / 4)) =O[atTop]
      (fun x : ℝ => x ^ (-(3 / 2) : ℝ)) ∧
    (fun x : ℝ => besselYt ν x - √(2 / (π * x)) * Real.sin (x - π / 4)) =O[atTop]
      (fun x : ℝ => x ^ (-(3 / 2) : ℝ)) := by
  have hπ := Real.pi_pos
  set K := (Real.cosh (π * ν / 2) + |Real.sinh (π * ν / 2)|) * ‖hankelA (I * ν) 1‖ with hK
  have hp2 : ∀ {C x : ℝ}, 1 ≤ x → C * Real.exp |((x : ℂ)).im| * ‖(x : ℂ)‖ ^ (-((2 * 1 : ℕ) : ℤ)) ≤
      |C| * x⁻¹ := fun {C x} hx => by
    have hx0 : 0 < x := by linarith
    rw [ofReal_im, abs_zero, Real.exp_zero, mul_one, norm_real, Real.norm_of_nonneg hx0.le, zpow_neg,
      zpow_natCast]
    have h1 : (x ^ (2 * 1))⁻¹ ≤ x⁻¹ := by
      gcongr; exact le_self_pow₀ hx (by norm_num)
    calc _ ≤ |C| * (x ^ (2 * 1))⁻¹ := by gcongr; exact le_abs_self C
      _ ≤ _ := by gcongr
  have harg : ∀ x : ℝ, 1 ≤ x → |arg (x : ℂ)| ≤ π - π / 2 := fun x hx => by
    rw [arg_ofReal_of_nonneg (by linarith), abs_zero]; linarith
  have hn : ∀ x : ℝ, 1 ≤ x → ‖(x : ℂ)‖ = x := fun x hx => by
    rw [norm_real, Real.norm_of_nonneg (by linarith)]
  constructor
  · obtain ⟨C, R, h⟩ := dlmf_10_17_3 (I * ν) (δ := π / 2) (by positivity) le_rfl 1
    refine IsBigO.of_bound (|C| + K) ?_
    filter_upwards [eventually_ge_atTop (max 1 R)] with x hx
    have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
    have h1 := (h x (harg x hx1) (by rw [hn x hx1]; exact (le_max_right _ _).trans hx)).trans (hp2 hx1)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    refine imag_large_aux (A := Complex.cos (hankelOmega (I * ν) x))
      (B := -(Complex.sin (hankelOmega (I * ν) x) * hankelA (I * ν) 1)) hx1 (Real.one_le_cosh _) ?_ ?_ ?_
    · refine le_trans (le_of_eq ?_) h1
      congr 1
      simp only [evenSum, oddSum, Finset.sum_range_one, pow_zero, mul_zero, zero_add, hankelA_zero,
        pow_one, one_mul, div_one, mul_one]
      ring
    · rw [norm_neg, norm_mul, hK]
      gcongr
      exact (omega_imag_norm_le ν x).2
    · rw [(omega_imag ν x).1, add_re, ofReal_re, re_ofReal_mul, I_re]; ring
  · obtain ⟨C, R, h⟩ := dlmf_10_17_4 (I * ν) (δ := π / 2) (by positivity) le_rfl 1
    refine IsBigO.of_bound (|C| + K) ?_
    filter_upwards [eventually_ge_atTop (max 1 R)] with x hx
    have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
    have h1 := (h x (harg x hx1) (by rw [hn x hx1]; exact (le_max_right _ _).trans hx)).trans (hp2 hx1)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    refine imag_large_aux (A := Complex.sin (hankelOmega (I * ν) x))
      (B := Complex.cos (hankelOmega (I * ν) x) * hankelA (I * ν) 1) hx1 (Real.one_le_cosh _) ?_ ?_ ?_
    · refine le_trans (le_of_eq ?_) h1
      congr 1
      simp only [evenSum, oddSum, Finset.sum_range_one, pow_zero, mul_zero, zero_add, hankelA_zero,
        pow_one, one_mul, div_one, mul_one]
      ring
    · rw [norm_mul, hK]
      gcongr
      exact (omega_imag_norm_le ν x).1
    · rw [(omega_imag ν x).2, sub_re, ofReal_re, re_ofReal_mul, I_re]; ring

/-! ### Small `x` -/

/-- `∑ a_k(¼x²)^k = a_0 + O(x²)`. -/
theorem qser_sub_isBigO {a : ℕ → ℂ} (ha : IsEntireCoeff a) :
    (fun x : ℝ => qser a x - a 0) =O[𝓝[>] 0] (fun x : ℝ => x ^ 2) := by
  have h1 := (ha.hasDerivAt 0).differentiableAt.isBigO_sub
  have h0 : pseries a 0 = a 0 := by
    rw [pseries, tsum_eq_single 0 fun k hk => by rw [zero_pow hk, mul_zero], pow_zero, mul_one]
  have h2 : Tendsto (fun x : ℝ => 1 / 4 * (x : ℂ) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun x : ℝ => 1 / 4 * (x : ℂ) ^ 2 := by fun_prop
    have h3 := this.tendsto 0
    simp only [ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  have h3 := h1.comp_tendsto h2
  rw [h0] at h3
  refine h3.trans (IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_))
  simp only [Function.comp_apply, sub_zero]
  rw [norm_mul, norm_pow, norm_real, norm_pow, one_mul]
  have : ‖(1 / 4 : ℂ)‖ ≤ 1 := by norm_num
  exact mul_le_of_le_one_left (by positivity) this

/-- `J_{iν}(x) = (sinh(πν)/(πν))^{1/2}e^{i(ν ln(½x) − γ_ν)} + O(x²)`. -/
theorem besselJ_imag_small {ν : ℝ} (hν : ν ≠ 0) :
    (fun x : ℝ => besselJ (I * ν) x - ((√(Real.sinh (π * ν) / (π * ν)) : ℝ) : ℂ) *
      cexp (((ν * Real.log (1 / 2 * x) - gammaPhase ν : ℝ) : ℂ) * I)) =O[𝓝[>] 0]
      (fun x : ℝ => x ^ 2) := by
  have h1 := qser_sub_isBigO (besselC_entire (I * ν))
  refine IsBigO.trans (IsBigO.of_bound 1 ?_) h1
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : (0 : ℝ) < x := hx
  have hh : (0 : ℝ) < 1 / 2 * x := by positivity
  have e1 : (1 / 2 * (x : ℂ)) ^ (I * (ν : ℂ)) = cexp (((ν * Real.log (1 / 2 * x) : ℝ) : ℂ) * I) := by
    rw [show 1 / 2 * (x : ℂ) = ((1 / 2 * x : ℝ) : ℂ) by push_cast; ring,
      cpow_def_of_ne_zero (ofReal_ne_zero.2 hh.ne'), ← ofReal_log hh.le]
    congr 1; push_cast; ring
  have e2 : besselC (I * ν) 0 = ((√(Real.sinh (π * ν) / (π * ν)) : ℝ) : ℂ) *
      cexp (((-gammaPhase ν : ℝ) : ℂ) * I) := by
    rw [besselC_zero_eq, add_comm, dlmf_10_24_3 hν, mul_inv, ← ofReal_inv, ← Real.sqrt_inv, inv_div,
      ← Complex.exp_neg]
    congr 2; push_cast; ring
  have e3 : besselJ (I * ν) x - ((√(Real.sinh (π * ν) / (π * ν)) : ℝ) : ℂ) *
      cexp (((ν * Real.log (1 / 2 * x) - gammaPhase ν : ℝ) : ℂ) * I) =
      cexp (((ν * Real.log (1 / 2 * x) : ℝ) : ℂ) * I) * (qser (besselC (I * ν)) x - besselC (I * ν) 0) := by
    rw [besselJ_eq_mul_besselE, besselE_eq_qser, e1, e2, mul_sub,
      show (((ν * Real.log (1 / 2 * x) - gammaPhase ν : ℝ) : ℂ) * I) =
        ((ν * Real.log (1 / 2 * x) : ℝ) : ℂ) * I + ((-gammaPhase ν : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_add]
    ring
  rw [e3, norm_mul, norm_exp_ofReal_mul_I]

theorem sinh_half {ν : ℝ} : Real.sinh (π * ν) = 2 * Real.sinh (π * ν / 2) * Real.cosh (π * ν / 2) := by
  rw [← Real.sinh_two_mul]; congr 1; ring

/-- **DLMF 10.24.7**, `x → 0+`, `ν ≠ 0`:
`J̃_ν(x) = (2 tanh(½πν)/(πν))^{1/2} cos(ν ln(½x) − γ_ν) + O(x²)`. -/
theorem dlmf_10_24_7 {ν : ℝ} (hν : ν ≠ 0) :
    (fun x : ℝ => besselJt ν x - √(2 * Real.tanh (π * ν / 2) / (π * ν)) *
      Real.cos (ν * Real.log (1 / 2 * x) - gammaPhase ν)) =O[𝓝[>] 0] (fun x : ℝ => x ^ 2) := by
  have hc := Real.cosh_pos (π * ν / 2)
  have hM : √(2 * Real.tanh (π * ν / 2) / (π * ν)) =
      (Real.cosh (π * ν / 2))⁻¹ * √(Real.sinh (π * ν) / (π * ν)) := by
    rw [← Real.sqrt_sq (inv_pos.2 hc).le, ← Real.sqrt_mul (sq_nonneg _), sinh_half, Real.tanh_eq_sinh_div_cosh]
    congr 1; field_simp
  refine IsBigO.trans (IsBigO.of_bound (Real.cosh (π * ν / 2))⁻¹ (Eventually.of_forall fun x => ?_))
    (besselJ_imag_small hν)
  have e : besselJt ν x - √(2 * Real.tanh (π * ν / 2) / (π * ν)) *
      Real.cos (ν * Real.log (1 / 2 * x) - gammaPhase ν) = (Real.cosh (π * ν / 2))⁻¹ *
      (besselJ (I * ν) x - ((√(Real.sinh (π * ν) / (π * ν)) : ℝ) : ℂ) *
        cexp (((ν * Real.log (1 / 2 * x) - gammaPhase ν : ℝ) : ℂ) * I)).re := by
    rw [sub_re, re_ofReal_mul, exp_ofReal_mul_I_re, hM, besselJt]; ring
  rw [e, norm_mul, Real.norm_of_nonneg (inv_pos.2 hc).le]
  gcongr
  exact abs_re_le_norm _

/-- 10.24.7 at `ν = 0`, where the right side is read as its limit `1`: `J̃_0(x) = J_0(x) = 1 + O(x²)`. -/
theorem dlmf_10_24_7_zero :
    (∀ x : ℝ, 0 < x → (besselJt 0 x : ℂ) = besselJ 0 x) ∧
      (fun x : ℝ => besselJt 0 x - 1) =O[𝓝[>] 0] (fun x : ℝ => x ^ 2) := by
  have h0 : ∀ x : ℝ, besselJt 0 x = (besselJ 0 x).re := fun x => by simp [besselJt]
  have h1 : ∀ x : ℝ, besselJ 0 (x : ℂ) = qser (besselC 0) x := fun x => by
    rw [besselJ_eq_mul_besselE, cpow_zero, one_mul, besselE_eq_qser]
  refine ⟨fun x hx => ?_, ?_⟩
  · have := besselJ_neg_I_mul 0 hx
    simp only [ofReal_zero, mul_zero, neg_zero] at this
    rw [h0]; exact conj_eq_iff_re.1 this.symm
  · refine IsBigO.trans (IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_))
      (qser_sub_isBigO (besselC_entire 0))
    have e : besselC 0 0 = 1 := by rw [besselC_zero_eq, zero_add, Complex.Gamma_one, inv_one]
    rw [h0, h1, e, one_mul, show (qser (besselC 0) (x : ℂ)).re - 1 = (qser (besselC 0) (x : ℂ) - 1).re by
      rw [sub_re, one_re]]
    exact abs_re_le_norm _

/-- **DLMF 10.24.8**, `x → 0+`, `ν > 0`:
`Ỹ_ν(x) = (2 coth(½πν)/(πν))^{1/2} sin(ν ln(½x) − γ_ν) + O(x²)`. -/
theorem dlmf_10_24_8 {ν : ℝ} (hν : 0 < ν) :
    (fun x : ℝ => besselYt ν x - √(2 * (Real.cosh (π * ν / 2) / Real.sinh (π * ν / 2)) / (π * ν)) *
      Real.sin (ν * Real.log (1 / 2 * x) - gammaPhase ν)) =O[𝓝[>] 0] (fun x : ℝ => x ^ 2) := by
  have hc := Real.cosh_pos (π * ν / 2)
  have hs : 0 < Real.sinh (π * ν / 2) := Real.sinh_pos_iff.2 (by positivity)
  have hM : √(2 * (Real.cosh (π * ν / 2) / Real.sinh (π * ν / 2)) / (π * ν)) =
      (Real.sinh (π * ν / 2))⁻¹ * √(Real.sinh (π * ν) / (π * ν)) := by
    rw [← Real.sqrt_sq (inv_pos.2 hs).le, ← Real.sqrt_mul (sq_nonneg _), sinh_half]
    congr 1; field_simp
  refine IsBigO.trans (IsBigO.of_bound (Real.sinh (π * ν / 2))⁻¹ ?_) (besselJ_imag_small hν.ne')
  filter_upwards [self_mem_nhdsWithin] with x hx
  have e : besselYt ν x - √(2 * (Real.cosh (π * ν / 2) / Real.sinh (π * ν / 2)) / (π * ν)) *
      Real.sin (ν * Real.log (1 / 2 * x) - gammaPhase ν) = (Real.sinh (π * ν / 2))⁻¹ *
      (besselJ (I * ν) x - ((√(Real.sinh (π * ν) / (π * ν)) : ℝ) : ℂ) *
        cexp (((ν * Real.log (1 / 2 * x) - gammaPhase ν : ℝ) : ℂ) * I)).im := by
    rw [sub_im, im_ofReal_mul, exp_ofReal_mul_I_im, hM, besselYt, besselY_imag_re hν.ne' hx]
    field_simp
  rw [e, norm_mul, Real.norm_of_nonneg (inv_pos.2 hs).le]
  gcongr
  exact abs_im_le_norm _

/-- §10.24, the pair for small `x`, `ν ≠ 0`: `tanh(½πν)Ỹ_ν(x)` has the amplitude of `J̃_ν(x)` (10.24.7) and
differs in phase by `½π`. -/
theorem tanh_mul_besselYt_small {ν : ℝ} (hν : ν ≠ 0) :
    (fun x : ℝ => Real.tanh (π * ν / 2) * besselYt ν x - √(2 * Real.tanh (π * ν / 2) / (π * ν)) *
      Real.sin (ν * Real.log (1 / 2 * x) - gammaPhase ν)) =O[𝓝[>] 0] (fun x : ℝ => x ^ 2) := by
  have hc := Real.cosh_pos (π * ν / 2)
  have hs : Real.sinh (π * ν / 2) ≠ 0 := by
    rw [Ne, Real.sinh_eq_zero]; exact div_ne_zero (mul_ne_zero Real.pi_pos.ne' hν) two_ne_zero
  have hM : √(2 * Real.tanh (π * ν / 2) / (π * ν)) =
      (Real.cosh (π * ν / 2))⁻¹ * √(Real.sinh (π * ν) / (π * ν)) := by
    rw [← Real.sqrt_sq (inv_pos.2 hc).le, ← Real.sqrt_mul (sq_nonneg _), sinh_half, Real.tanh_eq_sinh_div_cosh]
    congr 1; field_simp
  refine IsBigO.trans (IsBigO.of_bound (Real.cosh (π * ν / 2))⁻¹ ?_) (besselJ_imag_small hν)
  filter_upwards [self_mem_nhdsWithin] with x hx
  have e : Real.tanh (π * ν / 2) * besselYt ν x - √(2 * Real.tanh (π * ν / 2) / (π * ν)) *
      Real.sin (ν * Real.log (1 / 2 * x) - gammaPhase ν) = (Real.cosh (π * ν / 2))⁻¹ *
      (besselJ (I * ν) x - ((√(Real.sinh (π * ν) / (π * ν)) : ℝ) : ℂ) *
        cexp (((ν * Real.log (1 / 2 * x) - gammaPhase ν : ℝ) : ℂ) * I)).im := by
    rw [sub_im, im_ofReal_mul, exp_ofReal_mul_I_im, hM, besselYt, besselY_imag_re hν hx,
      Real.tanh_eq_sinh_div_cosh]
    field_simp
  rw [e, norm_mul, Real.norm_of_nonneg (inv_pos.2 hc).le]
  gcongr
  exact abs_im_le_norm _

/-- **DLMF 10.24.9**: `Ỹ_0(x) = Y_0(x) = (2/π)(ln(½x) + γ) + O(x² ln x)`, `x → 0+`. -/
theorem dlmf_10_24_9 :
    (∀ x : ℝ, 0 < x → (besselYt 0 x : ℂ) = besselY 0 x) ∧
      (fun x : ℝ => besselYt 0 x - 2 / π * (Real.log (1 / 2 * x) + Real.eulerMascheroniConstant))
        =O[𝓝[>] 0] (fun x : ℝ => x ^ 2 * Real.log x) := by
  have h0 : ∀ x : ℝ, besselYt 0 x = (besselY 0 x).re := fun x => by simp [besselYt]
  refine ⟨fun x hx => ?_, ?_⟩
  · have := besselY_neg_I_mul 0 hx
    simp only [ofReal_zero, mul_zero, neg_zero] at this
    rw [h0]; exact conj_eq_iff_re.1 this.symm
  have hCD : besselCD 0 0 = Real.eulerMascheroniConstant := by
    have := besselCD_nat 0 0
    simp [Complex.digamma_one] at this
    exact this
  have hC : besselC 0 0 = 1 := by rw [besselC_zero_eq, zero_add, Complex.Gamma_one, inv_one]
  have b1 := qser_sub_isBigO (besselC_entire 0)
  have b2 := qser_sub_isBigO (besselCD_entire 0)
  rw [hC] at b1
  rw [hCD] at b2
  -- logarithms
  have l1 : (fun _ : ℝ => (1 : ℝ)) =O[𝓝[>] 0] Real.log := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with x hx
    rw [one_mul, norm_one, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith
  have l2 : (fun x : ℝ => ((Real.log (1 / 2 * x) : ℝ) : ℂ)) =O[𝓝[>] 0] Real.log := by
    have h1 : (fun x : ℝ => Real.log (1 / 2) * 1 + Real.log x) =O[𝓝[>] 0] Real.log :=
      (l1.const_mul_left _).add (isBigO_refl _ _)
    refine IsBigO.trans (IsBigO.of_bound 1 ?_) h1
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Real.log_mul (by norm_num) (ne_of_gt hx), norm_real, mul_one, one_mul]
  have t1 : (fun x : ℝ => ((Real.log (1 / 2 * x) : ℝ) : ℂ) * (qser (besselC 0) x - 1)) =O[𝓝[>] 0]
      fun x : ℝ => x ^ 2 * Real.log x := by
    simpa only [mul_comm] using l2.mul b1
  have t2 : (fun x : ℝ => qser (besselCD 0) x - Real.eulerMascheroniConstant) =O[𝓝[>] 0]
      fun x : ℝ => x ^ 2 * Real.log x :=
    b2.trans (((isBigO_refl (fun x : ℝ => x ^ 2) (𝓝[>] 0)).mul l1).congr_left fun x => mul_one _)
  refine IsBigO.trans (IsBigO.of_bound (2 / π) ?_) (t1.add t2)
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : (0 : ℝ) < x := hx
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx0.ne'
  have hl : log (1 / 2 * (x : ℂ)) = ((Real.log (1 / 2 * x) : ℝ) : ℂ) := by
    rw [ofReal_log (by positivity)]; push_cast; rfl
  have hY : besselY 0 (x : ℂ) = ((2 / π : ℝ) : ℂ) *
      (((Real.log (1 / 2 * x) : ℝ) : ℂ) * qser (besselC 0) x + qser (besselCD 0) x) := by
    rw [besselY_zero_eq hxc, besselJ_eq_mul_besselE, cpow_zero, one_mul, besselE_eq_qser, hl]
    push_cast; ring
  have e : besselYt 0 x - 2 / π * (Real.log (1 / 2 * x) + Real.eulerMascheroniConstant) =
      2 / π * (((Real.log (1 / 2 * x) : ℝ) : ℂ) * (qser (besselC 0) x - 1) +
        (qser (besselCD 0) x - Real.eulerMascheroniConstant)).re := by
    rw [h0, hY, re_ofReal_mul]
    simp only [add_re, sub_re, re_ofReal_mul, one_re, ofReal_re]
    ring
  rw [e, norm_mul, Real.norm_of_nonneg (by positivity)]
  gcongr
  exact abs_re_le_norm _

end Azurite.DLMF
