/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20JWr
public import Azurite.Texts.DLMF.Chapter10.Section18Identities

@[expose] public section

/-!
# `Y_ν(νz)` in the variable `ζ`

`W_Y = q^{−1/2}Y_ν(νz(ζ))` solves `W″ = (ν²ζ + ψ)W` on `ℝ`, and the Liouville transformation turns
the Wronskian `J Y′ − J′Y = 2/(πx)` into `W_J W_Y′ − W_J′ W_Y = −2/π`.
-/

open Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-- The Wronskian of two Liouville transforms: `−z(uv′ − u′v)`. -/
theorem liouville_wronskian (u u' v v' : ℝ → ℝ) (ζ : ℝ) :
    liouvilleW u ζ * liouvilleWd v v' ζ - liouvilleWd u u' ζ * liouvilleW v ζ =
      -(unifZOf ζ * (u (unifZOf ζ) * v' (unifZOf ζ) - u' (unifZOf ζ) * v (unifZOf ζ))) := by
  have hq := unifQ_pos ζ
  have h : unifQ ζ ^ (-(1 / 2 : ℝ)) * unifQ ζ ^ (-(1 / 2 : ℝ)) * unifQ ζ = 1 := by
    rw [← Real.rpow_add hq, ← Real.rpow_add_one hq.ne']; norm_num
  simp only [liouvilleW, liouvilleWd]
  linear_combination (-(unifZOf ζ * (u (unifZOf ζ) * v' (unifZOf ζ) -
    u' (unifZOf ζ) * v (unifZOf ζ)))) * h

/-- `v(x) = Y_ν(νx)`. -/
noncomputable def besselYs (ν : ℝ) (x : ℝ) : ℝ := besselYr ν (ν * x)

/-- `v′(x) = νY_ν′(νx)`. -/
noncomputable def besselYsd (ν : ℝ) (x : ℝ) : ℝ := ν * besselYrD ν (ν * x)

theorem besselYs_hasDerivAt {ν : ℝ} (hν : 0 < ν) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselYs ν) (besselYsd ν x) x := by
  have h := (hasDerivAt_besselYr ν (mul_pos hν hx)).comp x ((hasDerivAt_id x).const_mul ν)
  refine h.congr_deriv ?_
  simp only [besselYsd, mul_one]; ring

theorem besselYsd_hasDerivAt {ν : ℝ} (hν : 0 < ν) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselYsd ν)
      (-(x * besselYsd ν x + ν ^ 2 * (x ^ 2 - 1) * besselYs ν x) / x ^ 2) x := by
  have hz : 0 < ν * x := mul_pos hν hx
  have hl : HasDerivAt (fun x : ℝ => ν * x) ν x := by
    simpa using (hasDerivAt_id x).const_mul ν
  have h := ((hasDerivAt_besselYrD ν hz).comp x hl).const_mul ν
  refine h.congr_deriv ?_
  simp only [besselYsd, besselYs]
  field_simp

/-- `W_Y = q^{−1/2}Y_ν(νz(ζ))`. -/
noncomputable def besselWY (ν : ℝ) : ℝ → ℝ := liouvilleW (besselYs ν)

/-- `W_Y′`. -/
noncomputable def besselWYd (ν : ℝ) : ℝ → ℝ := liouvilleWd (besselYs ν) (besselYsd ν)

theorem besselWY_ode {ν : ℝ} (hν : 0 < ν) (ζ : ℝ) :
    HasDerivAt (besselWY ν) (besselWYd ν ζ) ζ ∧
      HasDerivAt (besselWYd ν) ((ν ^ 2 * ζ + unifPsiL ζ) * besselWY ν ζ) ζ :=
  liouville_bessel (fun _ hx => besselYs_hasDerivAt hν hx) (fun _ hx => besselYsd_hasDerivAt hν hx) ζ

theorem besselJsd_eq {ν : ℝ} (hν : 0 < ν) {x : ℝ} (hx : 0 < x) :
    besselJsd ν x = ν * besselJrD ν (ν * x) := by
  have h := (hasDerivAt_besselJr ν (mul_pos hν hx)).comp x ((hasDerivAt_id x).const_mul ν)
  refine (besselJs_hasDerivAt hν hx).unique (h.congr_deriv ?_)
  simp only [mul_one]; ring

/-- **`W_J W_Y′ − W_J′ W_Y = −2/π`.** -/
theorem besselWJ_WY_wronskian {ν : ℝ} (hν : 0 < ν) (ζ : ℝ) :
    besselWJ ν ζ * besselWYd ν ζ - besselWJd ν ζ * besselWY ν ζ = -(2 / π) := by
  have hz := unifZOf_pos ζ
  have hνz : 0 < ν * unifZOf ζ := mul_pos hν hz
  rw [besselWJ, besselWYd, besselWJd, besselWY, liouville_wronskian, besselJsd_eq hν hz,
    besselJs, besselYs, besselYsd]
  have hW := besselJr_wronskian ν hνz
  have e : besselJR ν (ν * unifZOf ζ) = besselJr ν (ν * unifZOf ζ) := rfl
  rw [e, show -(unifZOf ζ * (besselJr ν (ν * unifZOf ζ) * (ν * besselYrD ν (ν * unifZOf ζ)) -
      ν * besselJrD ν (ν * unifZOf ζ) * besselYr ν (ν * unifZOf ζ))) =
      -(unifZOf ζ * ν) * (besselJr ν (ν * unifZOf ζ) * besselYrD ν (ν * unifZOf ζ) -
        besselYr ν (ν * unifZOf ζ) * besselJrD ν (ν * unifZOf ζ)) by ring, hW]
  field_simp

end Azurite.DLMF
