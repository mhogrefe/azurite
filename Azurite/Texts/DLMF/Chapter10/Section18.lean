/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section18Lift
public import Azurite.Texts.DLMF.Chapter10.Section5

@[expose] public section

/-!
# DLMF §10.18: the Hankel curve on the positive axis

For real `ν` and `x > 0`, `H⁽¹⁾_ν(x) = J_ν(x) + iY_ν(x)` with `J_ν(x)`, `Y_ν(x)` real. The Wronskian
10.5.2 reads `ℑ(H̄ H′) = 2/(πx)` (`im_conj_hankelH1_mul_deriv`), so `H` and `H′` never vanish. The
moduli `M_ν = |H⁽¹⁾_ν|`, `N_ν = |H⁽¹⁾_ν′|` (`besselM_eq_norm`, `besselN_eq_norm`) are positive.
The angular speeds are `2/(πxM²)` and `2(x² − ν²)/(πx³N²)`, the second from Bessel's equation.
-/

open Complex Filter Topology Set MeasureTheory ComplexConjugate
open scoped Real

namespace Azurite.DLMF

theorem ofReal_mem_slitPlane_pos {x : ℝ} (hx : 0 < x) : (x : ℂ) ∈ slitPlane :=
  Complex.ofReal_mem_slitPlane.mpr hx

/-- A function real on `(0, ∞)` has a real derivative there. -/
theorem im_deriv_eq_zero_of_real_pos {f : ℂ → ℂ} (hf : ∀ t : ℝ, 0 < t → (f t).im = 0) {f' : ℂ}
    {t₀ : ℝ} (ht₀ : 0 < t₀) (h : HasDerivAt f f' t₀) : f'.im = 0 := by
  have h2 : HasDerivAt (fun y : ℝ => (f y).im) f'.im t₀ :=
    imCLM.hasFDerivAt.comp_hasDerivAt t₀ h.comp_ofReal
  have h3 : (fun y : ℝ => (f y).im) =ᶠ[𝓝 t₀] fun _ => 0 :=
    Filter.mem_of_superset (isOpen_Ioi.mem_nhds (show t₀ ∈ Ioi (0 : ℝ) from ht₀))
      fun y (hy : 0 < y) => hf y hy
  exact (h2.congr_of_eventuallyEq h3.symm).unique (hasDerivAt_const _ _)

section real

variable (ν : ℝ) {x : ℝ}

theorem hasDerivAt_besselJ_ofReal (hx : 0 < x) :
    HasDerivAt (besselJ ν) (deriv (besselJ ν) x) x :=
  ((isODESolution_besselJ ν).hasDerivAt isOpen_slitPlane (ofReal_mem_slitPlane_pos hx)).1

theorem hasDerivAt_besselY_ofReal (hx : 0 < x) :
    HasDerivAt (besselY ν) (deriv (besselY ν) x) x :=
  ((isODESolution_besselY ν).hasDerivAt isOpen_slitPlane (ofReal_mem_slitPlane_pos hx)).1

theorem deriv_besselJ_ofReal_im (hx : 0 < x) : (deriv (besselJ ν) x).im = 0 :=
  im_deriv_eq_zero_of_real_pos (fun _ ht => besselJ_ofReal_im ν ht) hx
    (hasDerivAt_besselJ_ofReal ν hx)

theorem deriv_besselY_ofReal_im (hx : 0 < x) : (deriv (besselY ν) x).im = 0 :=
  im_deriv_eq_zero_of_real_pos (fun _ ht => besselY_ofReal_im ν ht) hx
    (hasDerivAt_besselY_ofReal ν hx)

theorem hankelH1_ofReal_re (hx : 0 < x) : (hankelH1 ν x).re = (besselJ ν x).re := by
  simp [hankelH1, besselY_ofReal_im ν hx]

theorem hankelH1_ofReal_im (hx : 0 < x) : (hankelH1 ν x).im = (besselY ν x).re := by
  simp [hankelH1, besselJ_ofReal_im ν hx]

theorem deriv_hankelH1_ofReal_split (hx : 0 < x) :
    deriv (hankelH1 ν) x = deriv (besselJ ν) x + I * deriv (besselY ν) x := by
  have h := (hasDerivAt_besselJ_ofReal ν hx).add ((hasDerivAt_besselY_ofReal ν hx).const_mul I)
  exact h.deriv

theorem deriv_hankelH1_ofReal_re (hx : 0 < x) :
    (deriv (hankelH1 ν) x).re = (deriv (besselJ ν) x).re := by
  simp [deriv_hankelH1_ofReal_split ν hx, deriv_besselY_ofReal_im ν hx]

theorem deriv_hankelH1_ofReal_im (hx : 0 < x) :
    (deriv (hankelH1 ν) x).im = (deriv (besselY ν) x).re := by
  simp [deriv_hankelH1_ofReal_split ν hx, deriv_besselJ_ofReal_im ν hx]

theorem besselM_eq_norm (hx : 0 < x) : besselM ν x = ‖hankelH1 ν x‖ := by
  rw [besselM, Complex.norm_eq_sqrt_sq_add_sq, hankelH1_ofReal_re ν hx, hankelH1_ofReal_im ν hx]

theorem besselN_eq_norm (hx : 0 < x) : besselN ν x = ‖deriv (hankelH1 ν) x‖ := by
  rw [besselN, Complex.norm_eq_sqrt_sq_add_sq, deriv_hankelH1_ofReal_re ν hx,
    deriv_hankelH1_ofReal_im ν hx]

/-- The Wronskian 10.5.2 on the positive axis: `ℑ(H̄ H′) = J Y′ − Y J′ = 2/(πx)`. -/
theorem im_conj_hankelH1_mul_deriv (hx : 0 < x) :
    (conj (hankelH1 ν x) * deriv (hankelH1 ν) x).im = 2 / (π * x) := by
  have hW := (dlmf_10_5_2 ν (ofReal_mem_slitPlane_pos hx)).2
  have hre := congrArg Complex.re hW
  rw [wronskian] at hre
  have e : (2 / ((π : ℂ) * (x : ℂ))) = ((2 / (π * x) : ℝ) : ℂ) := by push_cast; rfl
  rw [e, ofReal_re] at hre
  rw [← hre]
  simp only [mul_im, conj_re, conj_im, mul_re, hankelH1_ofReal_re ν hx, hankelH1_ofReal_im ν hx,
    deriv_hankelH1_ofReal_re ν hx, deriv_hankelH1_ofReal_im ν hx, besselJ_ofReal_im ν hx,
    besselY_ofReal_im ν hx, deriv_besselJ_ofReal_im ν hx, deriv_besselY_ofReal_im ν hx, sub_re]
  ring

theorem hankelH1_ofReal_ne_zero (hx : 0 < x) : hankelH1 ν x ≠ 0 := by
  intro h
  have := im_conj_hankelH1_mul_deriv ν hx
  rw [h] at this
  simp at this
  exact absurd this (by positivity)

theorem deriv_hankelH1_ofReal_ne_zero (hx : 0 < x) : deriv (hankelH1 ν) x ≠ 0 := by
  intro h
  have := im_conj_hankelH1_mul_deriv ν hx
  rw [h] at this
  simp at this
  exact absurd this (by positivity)

/-- `M_ν(x) > 0`. -/
theorem besselM_pos (hx : 0 < x) : 0 < besselM ν x := by
  rw [besselM_eq_norm ν hx]; exact norm_pos_iff.mpr (hankelH1_ofReal_ne_zero ν hx)

/-- `N_ν(x) > 0`. -/
theorem besselN_pos (hx : 0 < x) : 0 < besselN ν x := by
  rw [besselN_eq_norm ν hx]; exact norm_pos_iff.mpr (deriv_hankelH1_ofReal_ne_zero ν hx)

theorem hasDerivAt_hankelH1_ofReal (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => hankelH1 ν t) (deriv (hankelH1 ν) x) x :=
  ((isODESolution_hankelH1 ν).hasDerivAt isOpen_slitPlane
    (ofReal_mem_slitPlane_pos hx)).1.comp_ofReal

/-- Bessel's equation: `H″ = −(H′/x + (1 − ν²/x²)H)`. -/
theorem hasDerivAt_deriv_hankelH1_ofReal (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => deriv (hankelH1 ν) t)
      (-(1 / (x : ℂ) * deriv (hankelH1 ν) x + (1 - (ν : ℂ) ^ 2 / (x : ℂ) ^ 2) * hankelH1 ν x)) x :=
  ((isODESolution_hankelH1 ν).hasDerivAt isOpen_slitPlane
    (ofReal_mem_slitPlane_pos hx)).2.comp_ofReal

/-- The angular speed of `H′`: `ℑ(\overline{H′} H″) = 2(x² − ν²)/(πx³)`. -/
theorem im_conj_deriv_mul_deriv2 (hx : 0 < x) :
    (conj (deriv (hankelH1 ν) x) *
      -(1 / (x : ℂ) * deriv (hankelH1 ν) x + (1 - (ν : ℂ) ^ 2 / (x : ℂ) ^ 2) * hankelH1 ν x)).im =
      2 * (x ^ 2 - ν ^ 2) / (π * x ^ 3) := by
  have hW := im_conj_hankelH1_mul_deriv ν hx
  set H := hankelH1 ν x
  set D := deriv (hankelH1 ν) x
  have e1 : (1 / (x : ℂ)) = ((1 / x : ℝ) : ℂ) := by push_cast; rfl
  have e2 : (1 - (ν : ℂ) ^ 2 / (x : ℂ) ^ 2) = ((1 - ν ^ 2 / x ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have hself : (conj D * D).im = 0 := by simp [mul_im]; ring
  have hswap : (conj D * H).im = -(conj H * D).im := by simp [mul_im]; ring
  rw [e1, e2, mul_neg, neg_im, mul_add, add_im, ← mul_assoc, mul_comm (conj D) ((1 / x : ℝ) : ℂ),
    mul_assoc, Complex.im_ofReal_mul, hself, ← mul_assoc, mul_comm (conj D) ((1 - ν ^ 2 / x ^ 2 : ℝ) : ℂ),
    mul_assoc, Complex.im_ofReal_mul, hswap, hW]
  have hx0 : x ≠ 0 := hx.ne'
  field_simp
  ring

end real

end Azurite.DLMF
