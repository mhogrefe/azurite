/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section18Phase

@[expose] public section

/-!
# DLMF §10.18(ii): basic properties of the modulus and phase functions

On `x > 0` the real functions `j = J_ν`, `y = Y_ν`, `j′`, `y′` satisfy Bessel's equation
(`hasDerivAt_besselJr_d`, `hasDerivAt_besselYr_d`) and the Wronskian `jy′ − yj′ = 2/(πx)`. With
`P = M² = j² + y²`, `R = MM′ = jj′ + yy′`, `N² = j′² + y′²`, the identities 10.18.9–10.18.16 reduce
to Lagrange's identity `PN² = R² + (2/(πx))²` and Bessel's equation.
-/

open Complex Filter Topology Set MeasureTheory ComplexConjugate
open scoped Real

namespace Azurite.DLMF

/-- `J_ν(x)` on the positive axis, as a real function. -/
noncomputable def besselJr (ν x : ℝ) : ℝ := (besselJ ν x).re
/-- `Y_ν(x)` on the positive axis. -/
noncomputable def besselYr (ν x : ℝ) : ℝ := (besselY ν x).re
/-- `J_ν′(x)` on the positive axis. -/
noncomputable def besselJrD (ν x : ℝ) : ℝ := (deriv (besselJ ν) x).re
/-- `Y_ν′(x)` on the positive axis. -/
noncomputable def besselYrD (ν x : ℝ) : ℝ := (deriv (besselY ν) x).re

theorem hasDerivAt_re_comp {f : ℂ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ => (f t).re) f'.re x :=
  reCLM.hasFDerivAt.comp_hasDerivAt x h.comp_ofReal

theorem re_bessel_rhs (ν x : ℝ) {a b : ℂ} :
    (-(1 / (x : ℂ) * a + (1 - (ν : ℂ) ^ 2 / (x : ℂ) ^ 2) * b)).re =
      -(a.re / x + (1 - ν ^ 2 / x ^ 2) * b.re) := by
  rw [show (1 / (x : ℂ)) = ((1 / x : ℝ) : ℂ) by push_cast; rfl,
    show (1 - (ν : ℂ) ^ 2 / (x : ℂ) ^ 2) = ((1 - ν ^ 2 / x ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    neg_re, add_re, re_ofReal_mul, re_ofReal_mul]
  ring

section real

variable (ν : ℝ) {x : ℝ}

theorem hasDerivAt_besselJr (hx : 0 < x) : HasDerivAt (besselJr ν) (besselJrD ν x) x :=
  hasDerivAt_re_comp (hasDerivAt_besselJ_ofReal ν hx)

theorem hasDerivAt_besselYr (hx : 0 < x) : HasDerivAt (besselYr ν) (besselYrD ν x) x :=
  hasDerivAt_re_comp (hasDerivAt_besselY_ofReal ν hx)

theorem hasDerivAt_besselJrD (hx : 0 < x) :
    HasDerivAt (besselJrD ν)
      (-(besselJrD ν x / x + (1 - ν ^ 2 / x ^ 2) * besselJr ν x)) x := by
  have h := hasDerivAt_re_comp ((isODESolution_besselJ ν).hasDerivAt isOpen_slitPlane
    (ofReal_mem_slitPlane_pos hx)).2
  rw [re_bessel_rhs ν x] at h
  exact h

theorem hasDerivAt_besselYrD (hx : 0 < x) :
    HasDerivAt (besselYrD ν)
      (-(besselYrD ν x / x + (1 - ν ^ 2 / x ^ 2) * besselYr ν x)) x := by
  have h := hasDerivAt_re_comp ((isODESolution_besselY ν).hasDerivAt isOpen_slitPlane
    (ofReal_mem_slitPlane_pos hx)).2
  rw [re_bessel_rhs ν x] at h
  exact h

/-- The Wronskian on the positive axis: `J Y′ − Y J′ = 2/(πx)`. -/
theorem besselJr_wronskian (hx : 0 < x) :
    besselJr ν x * besselYrD ν x - besselYr ν x * besselJrD ν x = 2 / (π * x) := by
  have h := im_conj_hankelH1_mul_deriv ν hx
  simp only [mul_im, conj_re, conj_im, hankelH1_ofReal_re ν hx, hankelH1_ofReal_im ν hx,
    deriv_hankelH1_ofReal_re ν hx, deriv_hankelH1_ofReal_im ν hx] at h
  rw [← h, besselJr, besselYr, besselJrD, besselYrD]
  ring

theorem besselM_sq (x : ℝ) : besselM ν x ^ 2 = besselJr ν x ^ 2 + besselYr ν x ^ 2 := by
  rw [besselM, Real.sq_sqrt (by positivity)]; rfl

theorem besselN_sq (x : ℝ) : besselN ν x ^ 2 = besselJrD ν x ^ 2 + besselYrD ν x ^ 2 := by
  rw [besselN, Real.sq_sqrt (by positivity)]; rfl

/-- `R = MM′ = JJ′ + YY′`. -/
noncomputable def besselR (x : ℝ) : ℝ := besselJr ν x * besselJrD ν x + besselYr ν x * besselYrD ν x

/-- Lagrange's identity: `M²N² = R² + (2/(πx))²`. -/
theorem besselM_sq_mul_besselN_sq (hx : 0 < x) :
    besselM ν x ^ 2 * besselN ν x ^ 2 = besselR ν x ^ 2 + (2 / (π * x)) ^ 2 := by
  rw [besselM_sq, besselN_sq, besselR, ← besselJr_wronskian ν hx]
  ring

/-- `M′ = R/M`. -/
theorem hasDerivAt_besselM (hx : 0 < x) :
    HasDerivAt (besselM ν) (besselR ν x / besselM ν x) x := by
  have hP := ((hasDerivAt_besselJr ν hx).fun_pow 2).fun_add ((hasDerivAt_besselYr ν hx).fun_pow 2)
  have hpos : besselJr ν x ^ 2 + besselYr ν x ^ 2 ≠ 0 := by
    rw [← besselM_sq]; exact pow_ne_zero 2 (besselM_pos ν hx).ne'
  have h := hP.sqrt hpos
  convert h using 1
  · funext y; rfl
  have hM : Real.sqrt (besselJr ν x ^ 2 + besselYr ν x ^ 2) = besselM ν x := rfl
  rw [hM, besselR]
  simp only [Nat.cast_ofNat]
  have := (besselM_pos ν hx).ne'
  field_simp
  ring

/-- `N′ = (−N²/x − (1 − ν²/x²)R)/N`. -/
theorem hasDerivAt_besselN (hx : 0 < x) :
    HasDerivAt (besselN ν)
      ((-(besselN ν x ^ 2) / x - (1 - ν ^ 2 / x ^ 2) * besselR ν x) / besselN ν x) x := by
  have hP := ((hasDerivAt_besselJrD ν hx).fun_pow 2).fun_add ((hasDerivAt_besselYrD ν hx).fun_pow 2)
  have hpos : besselJrD ν x ^ 2 + besselYrD ν x ^ 2 ≠ 0 := by
    rw [← besselN_sq]; exact pow_ne_zero 2 (besselN_pos ν hx).ne'
  have h := hP.sqrt hpos
  convert h using 1
  · funext y; rfl
  have hN : Real.sqrt (besselJrD ν x ^ 2 + besselYrD ν x ^ 2) = besselN ν x := rfl
  rw [hN, besselR, besselN_sq]
  simp only [Nat.cast_ofNat]
  have := (besselN_pos ν hx).ne'
  have := hx.ne'
  field_simp
  ring

/-- `R′ = N² − R/x − (1 − ν²/x²)M²`. -/
theorem hasDerivAt_besselR (hx : 0 < x) :
    HasDerivAt (besselR ν)
      (besselN ν x ^ 2 - besselR ν x / x - (1 - ν ^ 2 / x ^ 2) * besselM ν x ^ 2) x := by
  have h := ((hasDerivAt_besselJr ν hx).fun_mul (hasDerivAt_besselJrD ν hx)).fun_add
    ((hasDerivAt_besselYr ν hx).fun_mul (hasDerivAt_besselYrD ν hx))
  convert h using 1
  · funext y; rfl
  rw [besselN_sq, besselM_sq, besselR]
  have := hx.ne'
  field_simp
  ring

theorem deriv_besselM_eventually (hx : 0 < x) :
    deriv (besselM ν) =ᶠ[𝓝 x] fun t => besselR ν t / besselM ν t :=
  Filter.mem_of_superset (isOpen_Ioi.mem_nhds (show x ∈ Ioi (0 : ℝ) from hx))
    fun t (ht : 0 < t) => (hasDerivAt_besselM ν ht).deriv

theorem deriv_besselM (hx : 0 < x) : deriv (besselM ν) x = besselR ν x / besselM ν x :=
  (hasDerivAt_besselM ν hx).deriv

theorem deriv_besselN (hx : 0 < x) : deriv (besselN ν) x =
    (-(besselN ν x ^ 2) / x - (1 - ν ^ 2 / x ^ 2) * besselR ν x) / besselN ν x :=
  (hasDerivAt_besselN ν hx).deriv

/-- `M″ = (R′M − RM′)/M²`. -/
theorem deriv_deriv_besselM (hx : 0 < x) : deriv (deriv (besselM ν)) x =
    ((besselN ν x ^ 2 - besselR ν x / x - (1 - ν ^ 2 / x ^ 2) * besselM ν x ^ 2) * besselM ν x -
      besselR ν x * (besselR ν x / besselM ν x)) / besselM ν x ^ 2 := by
  rw [(deriv_besselM_eventually ν hx).deriv_eq]
  exact ((hasDerivAt_besselR ν hx).div (hasDerivAt_besselM ν hx) (besselM_pos ν hx).ne').deriv

end real

section ident

variable {ν : ℝ} (hν : 0 ≤ ν) {x : ℝ} (hx : 0 < x)
include hν hx

theorem besselJr_eq_cos : besselJr ν x = besselM ν x * Real.cos (besselTheta ν x) := by
  rw [besselJr, (dlmf_10_18_4 hν hx).1, ofReal_re]

theorem besselYr_eq_sin : besselYr ν x = besselM ν x * Real.sin (besselTheta ν x) := by
  rw [besselYr, (dlmf_10_18_4 hν hx).2, ofReal_re]

theorem besselJrD_eq_cos : besselJrD ν x = besselN ν x * Real.cos (besselPhiD ν x) := by
  rw [besselJrD, (dlmf_10_18_5 hν hx).1, ofReal_re]

theorem besselYrD_eq_sin : besselYrD ν x = besselN ν x * Real.sin (besselPhiD ν x) := by
  rw [besselYrD, (dlmf_10_18_5 hν hx).2, ofReal_re]

theorem deriv_besselTheta : deriv (besselTheta ν) x = 2 / (π * x * besselM ν x ^ 2) :=
  (hasDerivAt_besselTheta hν hx).deriv

/-- **DLMF 10.18.9**: `N² = M′² + M²θ′² = M′² + 4/(πxM)²`. -/
theorem dlmf_10_18_9 :
    besselN ν x ^ 2 = deriv (besselM ν) x ^ 2 + besselM ν x ^ 2 * deriv (besselTheta ν) x ^ 2 ∧
      besselN ν x ^ 2 = deriv (besselM ν) x ^ 2 + 4 / (π * x * besselM ν x) ^ 2 := by
  have hM := (besselM_pos ν hx).ne'
  have hL := besselM_sq_mul_besselN_sq ν hx
  have hπ := Real.pi_pos.ne'
  have hx0 := hx.ne'
  rw [deriv_besselM ν hx, deriv_besselTheta hν hx]
  constructor
  · field_simp
    linear_combination (norm := (field_simp; ring)) (π ^ 2 * x ^ 2) * hL
  · field_simp
    linear_combination (norm := (field_simp; ring)) (π ^ 2 * x ^ 2) * hL

omit hν in
/-- **DLMF 10.18.10**: `(x² − ν²)MM′ + x²NN′ + xN² = 0`. -/
theorem dlmf_10_18_10 :
    (x ^ 2 - ν ^ 2) * besselM ν x * deriv (besselM ν) x +
      x ^ 2 * besselN ν x * deriv (besselN ν) x + x * besselN ν x ^ 2 = 0 := by
  have hM := (besselM_pos ν hx).ne'
  have hN := (besselN_pos ν hx).ne'
  have hx0 := hx.ne'
  rw [deriv_besselM ν hx, deriv_besselN ν hx]
  field_simp
  ring

/-- `sin(φ − θ) = (2/(πx))/(MN)`, `cos(φ − θ) = R/(MN)`. -/
theorem sin_cos_phi_sub_theta :
    besselM ν x * besselN ν x * Real.sin (besselPhiD ν x - besselTheta ν x) = 2 / (π * x) ∧
      besselM ν x * besselN ν x * Real.cos (besselPhiD ν x - besselTheta ν x) = besselR ν x := by
  have hW := besselJr_wronskian ν hx
  rw [besselJr_eq_cos hν hx, besselYr_eq_sin hν hx, besselJrD_eq_cos hν hx,
    besselYrD_eq_sin hν hx] at hW
  constructor
  · rw [Real.sin_sub, ← hW]; ring
  · rw [Real.cos_sub, besselR, besselJr_eq_cos hν hx, besselYr_eq_sin hν hx,
      besselJrD_eq_cos hν hx, besselYrD_eq_sin hν hx]; ring

/-- **DLMF 10.18.12**: `MN sin(φ − θ) = 2/(πx)`. -/
theorem dlmf_10_18_12 :
    besselM ν x * besselN ν x * Real.sin (besselPhiD ν x - besselTheta ν x) = 2 / (π * x) :=
  (sin_cos_phi_sub_theta hν hx).1

/-- **DLMF 10.18.11**: `tan(φ − θ) = Mθ′/M′ = 2/(πxMM′)` (where `M′ ≠ 0`). -/
theorem dlmf_10_18_11 (hM' : deriv (besselM ν) x ≠ 0) :
    Real.tan (besselPhiD ν x - besselTheta ν x) =
        besselM ν x * deriv (besselTheta ν) x / deriv (besselM ν) x ∧
      Real.tan (besselPhiD ν x - besselTheta ν x) =
        2 / (π * x * besselM ν x * deriv (besselM ν) x) := by
  have hM := (besselM_pos ν hx).ne'
  have hN := (besselN_pos ν hx).ne'
  have hπ := Real.pi_pos.ne'
  have hx0 := hx.ne'
  obtain ⟨hs, hc⟩ := sin_cos_phi_sub_theta hν hx
  rw [deriv_besselM ν hx] at hM' ⊢
  have hR : besselR ν x ≠ 0 := fun h => hM' (by rw [h, zero_div])
  have hcos : Real.cos (besselPhiD ν x - besselTheta ν x) ≠ 0 := by
    intro h; rw [h, mul_zero] at hc; exact hR hc.symm
  rw [Real.tan_eq_sin_div_cos, deriv_besselTheta hν hx]
  have es : Real.sin (besselPhiD ν x - besselTheta ν x) =
      2 / (π * x) / (besselM ν x * besselN ν x) := by
    rw [← hs]; field_simp
  have ec : Real.cos (besselPhiD ν x - besselTheta ν x) =
      besselR ν x / (besselM ν x * besselN ν x) := by
    rw [← hc]; field_simp
  rw [es, ec]
  constructor <;> field_simp

omit hν in
/-- **DLMF 10.18.13**: `x²M″ + xM′ + (x² − ν²)M = 4/(π²M³)`. -/
theorem dlmf_10_18_13 :
    x ^ 2 * deriv (deriv (besselM ν)) x + x * deriv (besselM ν) x +
      (x ^ 2 - ν ^ 2) * besselM ν x = 4 / (π ^ 2 * besselM ν x ^ 3) := by
  have hM := (besselM_pos ν hx).ne'
  have hL := besselM_sq_mul_besselN_sq ν hx
  have hπ := Real.pi_pos.ne'
  have hx0 := hx.ne'
  rw [deriv_deriv_besselM ν hx, deriv_besselM ν hx]
  field_simp
  linear_combination (norm := (field_simp; ring)) (π ^ 2 * x ^ 2) * hL

end ident

/-! ### 10.18.14–10.18.16 -/

theorem deriv_eventually_of_hasDerivAt {f g : ℝ → ℝ} (h : ∀ y, 0 < y → HasDerivAt f (g y) y)
    {x : ℝ} (hx : 0 < x) : deriv f =ᶠ[𝓝 x] g :=
  Filter.mem_of_superset (isOpen_Ioi.mem_nhds (show x ∈ Ioi (0 : ℝ) from hx))
    fun y (hy : 0 < y) => (h y hy).deriv

section ode

variable (ν : ℝ)

/-- `P = M² = J² + Y²` (as a polynomial in `J`, `Y`). -/
noncomputable def besselP (x : ℝ) : ℝ := besselJr ν x ^ 2 + besselYr ν x ^ 2
/-- `N² = J′² + Y′²`. -/
noncomputable def besselQ (x : ℝ) : ℝ := besselJrD ν x ^ 2 + besselYrD ν x ^ 2

theorem hasDerivAt_besselP {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselP ν) (2 * besselR ν x) x := by
  have h := ((hasDerivAt_besselJr ν hx).fun_pow 2).fun_add ((hasDerivAt_besselYr ν hx).fun_pow 2)
  convert h using 1
  · funext y; rfl
  simp only [besselR, Nat.cast_ofNat]; ring

theorem hasDerivAt_besselR' {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselR ν)
      (besselQ ν x - besselR ν x / x - (1 - ν ^ 2 / x ^ 2) * besselP ν x) x := by
  have h := hasDerivAt_besselR ν hx
  rwa [besselN_sq, besselM_sq] at h

theorem hasDerivAt_besselQ {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselQ ν)
      (-2 * besselQ ν x / x - 2 * (1 - ν ^ 2 / x ^ 2) * besselR ν x) x := by
  have h := ((hasDerivAt_besselJrD ν hx).fun_pow 2).fun_add
    ((hasDerivAt_besselYrD ν hx).fun_pow 2)
  convert h using 1
  · funext y; rfl
  simp only [besselQ, besselR, Nat.cast_ofNat]
  have := hx.ne'
  field_simp
  ring

/-- Lagrange's identity in `P`, `Q`, `R`. -/
theorem besselP_mul_besselQ {x : ℝ} (hx : 0 < x) :
    besselP ν x * besselQ ν x = besselR ν x ^ 2 + (2 / (π * x)) ^ 2 := by
  rw [besselP, besselQ, besselR, ← besselJr_wronskian ν hx]; ring

theorem besselP_pos {x : ℝ} (hx : 0 < x) : 0 < besselP ν x := by
  rw [besselP, ← besselM_sq]; exact pow_pos (besselM_pos ν hx) 2

/-- `w = xM²` and its first two derivatives. -/
noncomputable def besselW0 (ν x : ℝ) : ℝ := x * besselP ν x
noncomputable def besselW1 (ν x : ℝ) : ℝ := besselP ν x + 2 * x * besselR ν x
noncomputable def besselW2 (ν x : ℝ) : ℝ :=
  2 * besselR ν x + 2 * x * besselQ ν x - 2 * (x - ν ^ 2 / x) * besselP ν x

theorem hasDerivAt_besselW0 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselW0 ν) (besselW1 ν x) x := by
  have h := (hasDerivAt_id x).fun_mul (hasDerivAt_besselP ν hx)
  convert h using 1
  · funext y; rfl
  · simp only [besselW1, id]; ring

theorem hasDerivAt_besselW1 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselW1 ν) (besselW2 ν x) x := by
  have h := (hasDerivAt_besselP ν hx).fun_add
    (((hasDerivAt_id x).const_mul 2).fun_mul (hasDerivAt_besselR' ν hx))
  convert h using 1
  · funext y; simp only [besselW1, id]
  · simp only [besselW2, id]
    have := hx.ne'
    field_simp
    ring

theorem besselW0_eq (x : ℝ) : besselW0 ν x = x * besselM ν x ^ 2 := by
  rw [besselW0, besselP, besselM_sq]

/-- **DLMF 10.18.15**: `w = xM_ν²` satisfies `x³w‴ + x(4x² + 1 − 4ν²)w′ + (4ν² − 1)w = 0`. -/
theorem dlmf_10_18_15 {x : ℝ} (hx : 0 < x) :
    let w := fun t : ℝ => t * besselM ν t ^ 2
    x ^ 3 * deriv (deriv (deriv w)) x + x * (4 * x ^ 2 + 1 - 4 * ν ^ 2) * deriv w x +
      (4 * ν ^ 2 - 1) * w x = 0 := by
  intro w
  have hw : w = besselW0 ν := funext fun t => (besselW0_eq ν t).symm
  rw [hw]
  have d1 := deriv_eventually_of_hasDerivAt (fun y hy => hasDerivAt_besselW0 ν hy) hx
  have d2 : deriv (deriv (besselW0 ν)) =ᶠ[𝓝 x] besselW2 ν := by
    have h1 := deriv_eventually_of_hasDerivAt (fun y hy => hasDerivAt_besselW0 ν hy) hx
    have h2 := deriv_eventually_of_hasDerivAt (fun y hy => hasDerivAt_besselW1 ν hy) hx
    filter_upwards [h1.eventuallyEq_nhds, h2, isOpen_Ioi.mem_nhds (show x ∈ Ioi (0 : ℝ) from hx)]
      with y hy1 hy2 (hy : 0 < y)
    rw [hy1.deriv_eq, hy2]
  have h3 := ((((hasDerivAt_besselR' ν hx).const_mul 2).fun_add
    ((((hasDerivAt_id x).const_mul 2).fun_mul (hasDerivAt_besselQ ν hx)))).fun_sub
    ((((hasDerivAt_id x).fun_sub ((hasDerivAt_id x).inv hx.ne' |>.const_mul (ν ^ 2))).const_mul
      2).fun_mul (hasDerivAt_besselP ν hx)))
  have hW2 : besselW2 ν = fun i => 2 * besselR ν i + 2 * id i * besselQ ν i -
      2 * (id i - ν ^ 2 * id⁻¹ i) * besselP ν i := by
    funext y; simp only [besselW2, id, Pi.inv_apply, div_eq_mul_inv]
  rw [d2.deriv_eq, d1.self_of_nhds, hW2, h3.deriv]
  simp only [besselW0, besselW1, id, Pi.inv_apply]
  have := hx.ne'
  field_simp
  ring

theorem besselW0_pos {x : ℝ} (hx : 0 < x) : 0 < besselW0 ν x :=
  mul_pos hx (besselP_pos ν hx)

/-- **DLMF 10.18.16**: `θ′² + ½θ‴/θ′ − ¾(θ″/θ′)² = 1 − (ν² − ¼)/x²`. -/
theorem dlmf_10_18_16 (hν : 0 ≤ ν) {x : ℝ} (hx : 0 < x) :
    deriv (besselTheta ν) x ^ 2 +
        1 / 2 * (deriv (deriv (deriv (besselTheta ν))) x / deriv (besselTheta ν) x) -
        3 / 4 * (deriv (deriv (besselTheta ν)) x / deriv (besselTheta ν) x) ^ 2 =
      1 - (ν ^ 2 - 1 / 4) / x ^ 2 := by
  set c : ℝ := 2 / π
  -- `θ′ = c/w`
  have hT1 : ∀ y, 0 < y → HasDerivAt (besselTheta ν) (c / besselW0 ν y) y := fun y hy => by
    have h := hasDerivAt_besselTheta hν hy
    convert h using 1
    rw [besselW0, besselP, ← besselM_sq]
    have := (besselM_pos ν hy).ne'
    have := hy.ne'
    have := Real.pi_pos.ne'
    simp only [c]; field_simp
  have hT2 : ∀ y, 0 < y → HasDerivAt (fun t => c / besselW0 ν t)
      (-(c * besselW1 ν y) / besselW0 ν y ^ 2) y := fun y hy => by
    have h := (hasDerivAt_besselW0 ν hy).inv (besselW0_pos ν hy).ne' |>.const_mul c
    convert h using 1
    · funext t; simp only [div_eq_mul_inv, Pi.inv_apply]
    · field_simp
  have h3 := (((hasDerivAt_besselW1 ν hx).const_mul c).neg).div
    ((hasDerivAt_besselW0 ν hx).pow 2) (pow_ne_zero 2 (besselW0_pos ν hx).ne')
  have d1 := deriv_eventually_of_hasDerivAt hT1 hx
  have d2 : deriv (deriv (besselTheta ν)) =ᶠ[𝓝 x]
      fun y => -(c * besselW1 ν y) / besselW0 ν y ^ 2 := by
    filter_upwards [d1.eventuallyEq_nhds, deriv_eventually_of_hasDerivAt hT2 hx]
      with y hy1 hy2
    rw [hy1.deriv_eq, hy2]
  have e3 : deriv (deriv (deriv (besselTheta ν))) x =
      deriv ((-fun y => c * besselW1 ν y) / besselW0 ν ^ 2) x := by
    rw [d2.deriv_eq]
    congr 1
  rw [e3, h3.deriv, d2.self_of_nhds, d1.self_of_nhds]
  simp only [Pi.neg_apply, Pi.pow_apply]
  have hL := besselP_mul_besselQ ν hx
  have hL' : besselP ν x * besselQ ν x * π ^ 2 * x ^ 2 = besselR ν x ^ 2 * π ^ 2 * x ^ 2 + 4 := by
    rw [hL]; field_simp; ring
  have hW0 := (besselW0_pos ν hx).ne'
  have hP := (besselP_pos ν hx).ne'
  have hx0 := hx.ne'
  have hπ := Real.pi_pos.ne'
  simp only [besselW0, besselW1, besselW2, c, Nat.cast_ofNat] at hW0 ⊢
  field_simp
  linear_combination (-4 * x * besselP ν x) * hL'

theorem hasDerivAt_deriv_besselM {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (besselM ν)) (deriv (deriv (besselM ν)) x) x := by
  have hd : DifferentiableAt ℝ (fun t => besselR ν t / besselM ν t) x :=
    ((hasDerivAt_besselR ν hx).div (hasDerivAt_besselM ν hx) (besselM_pos ν hx).ne').differentiableAt
  exact (hd.congr_of_eventuallyEq (deriv_besselM_eventually ν hx)).hasDerivAt

/-- **DLMF 10.18.14**: `w = x^{1/2}M_ν(x)` satisfies `w″ + (1 + (¼ − ν²)/x²)w = 4/(π²w³)`. -/
theorem dlmf_10_18_14 {x : ℝ} (hx : 0 < x) :
    let w := fun t : ℝ => Real.sqrt t * besselM ν t
    deriv (deriv w) x + (1 + (1 / 4 - ν ^ 2) / x ^ 2) * w x = 4 / (π ^ 2 * w x ^ 3) := by
  intro w
  have hW1 : ∀ y, 0 < y → HasDerivAt w
      (1 / (2 * Real.sqrt y) * besselM ν y + Real.sqrt y * deriv (besselM ν) y) y := fun y hy =>
    (Real.hasDerivAt_sqrt hy.ne').mul (hasDerivAt_besselM ν hy).differentiableAt.hasDerivAt
  have d1 := deriv_eventually_of_hasDerivAt hW1 hx
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h2 := (((Real.hasDerivAt_sqrt hx.ne').const_mul 2).inv (by positivity)).mul
    (hasDerivAt_besselM ν hx).differentiableAt.hasDerivAt |>.add
    ((Real.hasDerivAt_sqrt hx.ne').mul (hasDerivAt_deriv_besselM ν hx))
  have e2 : deriv (deriv w) x = deriv ((fun y => 2 * Real.sqrt y)⁻¹ * besselM ν +
      (fun x => Real.sqrt x) * deriv (besselM ν)) x := by
    rw [d1.deriv_eq]
    congr 1
    funext y
    simp only [Pi.add_apply, Pi.mul_apply, Pi.inv_apply, one_div]
  have h13 := dlmf_10_18_13 (ν := ν) hx
  rw [e2, h2.deriv]
  simp only [w, Pi.inv_apply]
  have hM := besselM_pos ν hx
  have hsx : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  generalize besselM ν x = m at hM h13 ⊢
  generalize deriv (besselM ν) x = m1 at h13 ⊢
  generalize deriv (deriv (besselM ν)) x = m2 at h13 ⊢
  generalize Real.sqrt x = s at hs hsx ⊢
  subst hsx
  have hπ := Real.pi_pos.ne'
  have hm := hM.ne'
  have hs0 := hs.ne'
  field_simp at h13 ⊢
  linear_combination (16 : ℝ) * h13

end ode

end Azurite.DLMF
