/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxArg
public import Azurite.Texts.DLMF.Chapter10.Section20Coord

@[expose] public section

/-!
# `q(z) = (ζ/(1 − z²))^{1/2}` on the cut plane

`q = −1/(zζ′(z))` (`qCut`) is holomorphic and zero-free on `ℂ \ (−∞, 0]`: `ζ′` vanishes nowhere there
(`ζ′²ζz² = 1 − z²` forces `z = 1`, where `ζ′(1) = −2^{1/3}`). It satisfies `q²(1 − z²) = ζ`
(`qCut_sq`) and agrees with the real `q` of `Section20Coord` on `(0, ∞)` (`qCut_ofReal`).
-/

open Filter Topology Set Complex
open scoped Real

namespace Azurite.DLMF

/-- `q(z) = −1/(zζ′(z))` on the cut plane. -/
noncomputable def qCut (z : ℂ) : ℂ := -(z * deriv zetaCut z)⁻¹

theorem hasDerivAt_zetaCut {z : ℂ} (hz : z ∈ slitPlane) : HasDerivAt zetaCut (deriv zetaCut z) z :=
  (differentiableOn_zetaCut.differentiableAt (isOpen_slitPlane.mem_nhds hz)).hasDerivAt

theorem uc_ofReal_mem_slitPlane {x : ℝ} (hx : 0 < x) : (x : ℂ) ∈ slitPlane := Or.inl (by simpa using hx)

/-- On `(0, ∞)` the complex derivative of `ζ` is the real one. -/
theorem deriv_zetaCut_ofReal {x : ℝ} (hx : 0 < x) :
    deriv zetaCut x = ((deriv unifZeta x : ℝ) : ℂ) := by
  have h := (hasDerivAt_zetaCut (uc_ofReal_mem_slitPlane hx)).comp_ofReal
  have hd : DifferentiableAt ℝ unifZeta x :=
    ((contDiffOn_unifZeta (n := 1)).differentiableOn (by norm_num)).differentiableAt
      (Ioi_mem_nhds hx)
  have h2 : HasDerivAt (fun y : ℝ => (unifZeta y : ℂ)) ((deriv unifZeta x : ℝ) : ℂ) x :=
    hd.hasDerivAt.ofReal_comp
  have hev : (fun y : ℝ => zetaCut y) =ᶠ[𝓝 x] fun y : ℝ => (unifZeta y : ℂ) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using zetaCut_ofReal hy
  exact h.unique (h2.congr_of_eventuallyEq hev)

theorem deriv_zetaCut_ne_zero {z : ℂ} (hz : z ∈ slitPlane) : deriv zetaCut z ≠ 0 := by
  intro h
  have hsq := zetaCut_deriv_sq hz
  rw [h] at hsq
  have hz2 : (z - 1) * (z + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.1 hz2 with h1 | h1
  · have hz1 : z = 1 := sub_eq_zero.1 h1
    subst hz1
    have := deriv_zetaCut_ofReal (x := 1) one_pos
    rw [ofReal_one] at this
    rw [this, hasDerivAt_unifZeta_one.deriv] at h
    have h' : -(2 : ℝ) ^ (1 / 3 : ℝ) = 0 := by exact_mod_cast h
    have : (2 : ℝ) ^ (1 / 3 : ℝ) = 0 := neg_eq_zero.1 h'
    exact absurd this (by positivity)
  · have hz1 : z = -1 := eq_neg_of_add_eq_zero_left h1
    subst hz1
    exact absurd hz (by rw [mem_slitPlane_iff]; norm_num)

theorem qCut_ne_zero {z : ℂ} (hz : z ∈ slitPlane) : qCut z ≠ 0 := by
  rw [qCut, neg_ne_zero]
  exact inv_ne_zero <| mul_ne_zero (slitPlane_ne_zero hz) (deriv_zetaCut_ne_zero hz)

/-- **`q²(1 − z²) = ζ`**. -/
theorem qCut_sq {z : ℂ} (hz : z ∈ slitPlane) : qCut z ^ 2 * (1 - z ^ 2) = zetaCut z := by
  have hsq := zetaCut_deriv_sq hz
  have h0 := slitPlane_ne_zero hz
  have h1 := deriv_zetaCut_ne_zero hz
  rw [qCut, neg_sq, inv_pow, ← hsq]
  field_simp

theorem differentiableOn_qCut : DifferentiableOn ℂ qCut slitPlane := by
  have hd := differentiableOn_zetaCut.deriv isOpen_slitPlane
  refine ((differentiableOn_id.mul hd).inv fun z hz => ?_).neg
  exact mul_ne_zero (slitPlane_ne_zero hz) (deriv_zetaCut_ne_zero hz)

/-- **`q` on `(0, ∞)`** is the real `q` of `Section20Coord`. -/
theorem qCut_ofReal {x : ℝ} (hx : 0 < x) : qCut x = (unifQ (unifZeta x) : ℂ) := by
  rw [qCut, deriv_zetaCut_ofReal hx, unifQ, unifZOf_unifZeta hx]
  push_cast; ring

end Azurite.DLMF
