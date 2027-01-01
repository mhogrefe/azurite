/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section24
public import Azurite.Texts.DLMF.Chapter10.Section31
public import Azurite.Texts.DLMF.Chapter10.Section34
public import Azurite.Texts.DLMF.Chapter10.Section40

@[expose] public section

/-!
# DLMF §10.45: Functions of Imaginary Order (modified)

`Ĩ_ν(x) = ℜI_{iν}(x)`, `K̃_ν(x) = K_{iν}(x)`, `ν` real, `x > 0` (`besselIt`, `besselKt`). `K_{iν}(x)` is
real and equals `−(π/sinh πν)ℑI_{iν}(x)` for `ν ≠ 0` (`besselKt_eq_im`), which gives the behavior at `0`;
the Wronskian is the real part of 10.28.2, and the behavior at `∞` that of 10.40.1, 10.40.2.

Figures 10.26.7–10.26.10 show both functions oscillating infinitely often as `x → 0+`
(`besselIt_besselKt_zeros`), and `K̃_ν` positive and decreasing afterwards (`besselKt_pos`, for `x ≥ |ν|`).
-/

open Complex Filter Topology Asymptotics Set
open scoped Real ComplexConjugate Nat

namespace Azurite.DLMF

/-- **DLMF 10.45.2** (first): `Ĩ_ν(x) = ℜ(I_{iν}(x))`. -/
noncomputable def besselIt (ν x : ℝ) : ℝ := (besselI (I * ν) x).re

/-- **DLMF 10.45.2** (second): `K̃_ν(x) = K_{iν}(x)`, which is real: `besselKt_eq`. -/
noncomputable def besselKt (ν x : ℝ) : ℝ := (besselK (I * ν) x).re

/-! ### Conjugation -/

theorem conj_log_ofReal {x : ℝ} (hx : 0 < x) : conj (log (x : ℂ)) = log x := by
  rw [← ofReal_log hx.le, conj_ofReal]

theorem besselI_neg_I_mul (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    besselI (-(I * ν)) x = conj (besselI (I * ν) x) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have h := besselIL_conj (-(I * ν)) (log x)
  rwa [conj_log_ofReal hx, map_neg, conj_I_mul_real, neg_neg, besselIL_log _ hx0, besselIL_log _ hx0] at h

/-- **DLMF 10.45.2** (second): `K_{iν}(x)` is real. -/
theorem besselKt_eq (ν : ℝ) {x : ℝ} (hx : 0 < x) : (besselKt ν x : ℂ) = besselK (I * ν) x := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have h := besselKL_conj (I * ν) (log x)
  rw [conj_log_ofReal hx, conj_I_mul_real, dlmf_10_27_3_L, besselKL_log _ hx0] at h
  exact conj_eq_iff_re.1 h.symm

/-- **DLMF 10.45.3**: `Ĩ_{−ν}(x) = Ĩ_ν(x)`, `K̃_{−ν}(x) = K̃_ν(x)`. -/
theorem dlmf_10_45_3 (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    besselIt (-ν) x = besselIt ν x ∧ besselKt (-ν) x = besselKt ν x := by
  have e : I * ((-ν : ℝ) : ℂ) = -(I * ν) := by push_cast; ring
  constructor
  · rw [besselIt, besselIt, e, besselI_neg_I_mul ν hx, conj_re]
  · rw [besselKt, besselKt, e, dlmf_10_27_3 _ (ofReal_ne_zero.2 hx.ne')]

/-- `K̃_ν(x) = −(π/sinh πν)ℑI_{iν}(x)`, `ν ≠ 0`. -/
theorem besselKt_eq_im {ν : ℝ} (hν : ν ≠ 0) {x : ℝ} (hx : 0 < x) :
    besselKt ν x = -(π / Real.sinh (π * ν)) * (besselI (I * ν) x).im := by
  have hs : Real.sinh (π * ν) ≠ 0 := by
    rw [Ne, Real.sinh_eq_zero]; exact mul_ne_zero Real.pi_pos.ne' hν
  have hs' : ((Real.sinh (π * ν) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs
  have h : besselK (I * ν) x = ((-(π / Real.sinh (π * ν)) * (besselI (I * ν) x).im : ℝ) : ℂ) := by
    rw [dlmf_10_27_4 (I_mul_ne_int hν), besselI_neg_I_mul ν hx,
      show I * (ν : ℂ) * π = ((π * ν : ℝ) : ℂ) * I by push_cast; ring, sin_mul_I, ← ofReal_sinh]
    have h1 := Complex.sub_conj (besselI (I * ν) x)
    rw [div_eq_iff (mul_ne_zero hs' I_ne_zero)]
    push_cast at h1 ⊢
    have h2 : (Complex.sinh (π * ν)) ≠ 0 := by simpa using hs'
    field_simp
    linear_combination (-1 : ℂ) * h1
  rw [besselKt, h, ofReal_re]

/-! ### The differential equation -/

/-- **DLMF 10.45.1**, complex form: `z²w″ + zw′ + (ν² − z²)w = 0` for every `w = 𝒵_{iν}`, `ν` complex. -/
theorem dlmf_10_45_1_complex (A B ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv (deriv (modBesselZ A B (I * ν))) z + z * deriv (modBesselZ A B (I * ν)) z +
      (ν ^ 2 - z ^ 2) * modBesselZ A B (I * ν) z = 0 := by
  have h := (isModBesselSol_modBesselZ A B (I * ν)).eq hz (slitPlane_ne_zero hz)
  rw [mul_pow, I_sq] at h
  linear_combination h

/-- Real parts of solutions of order `iν`. -/
theorem re_modSolution {ν : ℝ} {w : ℂ → ℂ} (hw : IsModBesselSol (I * ν) slitPlane w) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => (w x).re) (deriv w x).re x ∧
    HasDerivAt (fun x : ℝ => (deriv w x).re)
      (-(1 / x * (deriv w x).re) + (1 - ν ^ 2 / x ^ 2) * (w x).re) x := by
  obtain ⟨h1, h2⟩ := IsODESolution.hasDerivAt isOpen_slitPlane hw (ofReal_slit hx)
  have a1 := hasDerivAt_re_ofReal h1 1
  have a2 := hasDerivAt_re_ofReal h2 1
  simp only [one_mul] at a1 a2
  refine ⟨a1, a2.congr_deriv ?_⟩
  have e : -(1 / (x : ℂ) * deriv w x + -(1 + (I * ν) ^ 2 / (x : ℂ) ^ 2) * w x) =
      ((-(1 / x) : ℝ) : ℂ) * deriv w x + ((1 - ν ^ 2 / x ^ 2 : ℝ) : ℂ) * w x := by
    rw [mul_pow, I_sq]; push_cast; ring
  rw [e, add_re, re_ofReal_mul, re_ofReal_mul]; ring

theorem hasDerivAt_besselIt (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselIt ν) (deriv (besselI (I * ν)) x).re x :=
  (re_modSolution (isModBesselSol_besselI (I * ν)) hx).1

theorem hasDerivAt_besselKt (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (besselKt ν) (deriv (besselK (I * ν)) x).re x :=
  (re_modSolution (isModBesselSol_besselK (I * ν)) hx).1

theorem hasDerivAt_deriv_besselKt (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (besselKt ν)) (-(1 / x * deriv (besselKt ν) x) + (1 - ν ^ 2 / x ^ 2) * besselKt ν x) x := by
  have h := (re_modSolution (isModBesselSol_besselK (I * ν)) hx).2
  rw [← (hasDerivAt_besselKt ν hx).deriv] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy using (hasDerivAt_besselKt ν hy).deriv

theorem hasDerivAt_deriv_besselIt (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv (besselIt ν)) (-(1 / x * deriv (besselIt ν) x) + (1 - ν ^ 2 / x ^ 2) * besselIt ν x) x := by
  have h := (re_modSolution (isModBesselSol_besselI (I * ν)) hx).2
  rw [← (hasDerivAt_besselIt ν hx).deriv] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy using (hasDerivAt_besselIt ν hy).deriv

/-- **DLMF 10.45.1**: `x²w″ + xw′ + (ν² − x²)w = 0` for `w = Ĩ_ν`, `K̃_ν`, `x > 0`. -/
theorem dlmf_10_45_1 (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ 2 * deriv (deriv (besselIt ν)) x + x * deriv (besselIt ν) x + (ν ^ 2 - x ^ 2) * besselIt ν x = 0 ∧
    x ^ 2 * deriv (deriv (besselKt ν)) x + x * deriv (besselKt ν) x + (ν ^ 2 - x ^ 2) * besselKt ν x = 0 := by
  rw [(hasDerivAt_deriv_besselIt ν hx).deriv, (hasDerivAt_deriv_besselKt ν hx).deriv]
  constructor <;> (field_simp; ring)

/-! ### The Wronskian -/

/-- **DLMF 10.45.4**: `𝒲{K̃_ν(x), Ĩ_ν(x)} = 1/x`. -/
theorem dlmf_10_45_4 (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    besselKt ν x * deriv (besselIt ν) x - besselIt ν x * deriv (besselKt ν) x = 1 / x := by
  have hs := ofReal_slit hx
  have hKd : deriv (besselK (I * ν)) x = ((deriv (besselKt ν) x : ℝ) : ℂ) := by
    have h1 := ((isModBesselSol_besselK (I * ν)).1.differentiableAt
      (isOpen_slitPlane.mem_nhds hs)).hasDerivAt.comp_ofReal
    refine h1.unique (((hasDerivAt_besselKt ν hx).differentiableAt.hasDerivAt.ofReal_comp).congr_of_eventuallyEq ?_)
    filter_upwards [Ioi_mem_nhds hx] with y hy using (besselKt_eq ν hy).symm
  have h := congrArg re (dlmf_10_28_2 (I * ν) hs).2
  rw [wronskian, hKd, ← besselKt_eq ν hx, sub_re, re_ofReal_mul, mul_comm (besselI (I * ν) x), re_ofReal_mul,
    show (1 : ℂ) / x = ((1 / x : ℝ) : ℂ) by push_cast; rfl, ofReal_re, ← (hasDerivAt_besselIt ν hx).deriv] at h
  rw [← h, besselIt]; ring

/-- `Ĩ_ν`, `K̃_ν` are linearly independent on `(0, ∞)`. -/
theorem besselIt_besselKt_linearIndependent (ν : ℝ) {a b : ℝ}
    (h : ∀ x : ℝ, 0 < x → a * besselIt ν x + b * besselKt ν x = 0) : a = 0 ∧ b = 0 := by
  have hI := (hasDerivAt_besselIt ν one_pos).differentiableAt.hasDerivAt
  have hK := (hasDerivAt_besselKt ν one_pos).differentiableAt.hasDerivAt
  have h1 := h 1 one_pos
  have h2 : a * deriv (besselIt ν) 1 + b * deriv (besselKt ν) 1 = 0 := by
    refine ((hI.const_mul a).add (hK.const_mul b)).unique
      ((hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [Ioi_mem_nhds (zero_lt_one' ℝ)] with y hy
    exact h y hy
  have hW := dlmf_10_45_4 ν one_pos
  rw [div_one] at hW
  constructor
  · linear_combination (-a) * hW + besselKt ν 1 * h2 - deriv (besselKt ν) 1 * h1
  · linear_combination (-b) * hW - besselIt ν 1 * h2 + deriv (besselIt ν) 1 * h1

/-! ### Large `x` -/

theorem ofReal_cpow_half_rpow {y : ℝ} (hy : 0 ≤ y) : (y : ℂ) ^ (1 / 2 : ℂ) = ((y ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
  rw [ofReal_cpow hy]; push_cast; rfl

theorem large_re_aux {f P : ℝ → ℝ} {W : ℝ → ℂ} {C R : ℝ} (hP : ∀ x, 0 < x → 0 < P x)
    (hf : ∀ x, f x = (W x).re)
    (h : ∀ x : ℝ, 0 < x → R ≤ x → ∃ ρ : ℂ, ‖ρ‖ ≤ C / x ∧ W x = ((P x : ℝ) : ℂ) * (1 + ρ)) :
    ∃ ρ : ℝ → ℝ, ρ =O[atTop] (fun x : ℝ => x⁻¹) ∧ ∀ x : ℝ, 0 < x → f x = P x * (1 + ρ x) := by
  refine ⟨fun x => f x / P x - 1, IsBigO.of_bound C ?_, fun x hx => ?_⟩
  · filter_upwards [eventually_ge_atTop (max 1 R)] with x hx
    have hx0 : 0 < x := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hx)
    obtain ⟨ρ, h1, h2⟩ := h x hx0 ((le_max_right _ _).trans hx)
    have h3 : f x / P x - 1 = ρ.re := by
      rw [hf, h2, re_ofReal_mul, mul_div_cancel_left₀ _ (hP x hx0).ne', add_re, one_re]; ring
    rw [h3, Real.norm_of_nonneg (inv_nonneg.2 hx0.le), ← div_eq_mul_inv]
    exact (abs_re_le_norm ρ).trans h1
  · have := (hP x hx).ne'
    field_simp; ring

/-- **DLMF 10.45.5**, `x → +∞`: `Ĩ_ν(x) = (2πx)^{−1/2}e^x(1 + O(x^{−1}))`,
`K̃_ν(x) = (π/(2x))^{1/2}e^{−x}(1 + O(x^{−1}))`. -/
theorem dlmf_10_45_5 (ν : ℝ) :
    (∃ ρ : ℝ → ℝ, ρ =O[atTop] (fun x : ℝ => x⁻¹) ∧ ∀ x : ℝ, 0 < x →
      besselIt ν x = (2 * π * x) ^ (-(1 / 2) : ℝ) * Real.exp x * (1 + ρ x)) ∧
    ∃ ρ : ℝ → ℝ, ρ =O[atTop] (fun x : ℝ => x⁻¹) ∧ ∀ x : ℝ, 0 < x →
      besselKt ν x = (π / (2 * x)) ^ (1 / 2 : ℝ) * Real.exp (-x) * (1 + ρ x) := by
  have hπ := Real.pi_pos
  constructor
  · obtain ⟨C, R, h⟩ := dlmf_10_40_1 (I * ν) (δ := π / 2) (by positivity) le_rfl 1
    refine large_re_aux (W := fun x => besselI (I * ν) x) (C := C) (R := R)
      (P := fun x => (2 * π * x) ^ (-(1 / 2) : ℝ) * Real.exp x) (fun x hx => by positivity) (fun _ => rfl)
      fun x hx hR => ?_
    have hn : ‖(x : ℂ)‖ = x := by rw [norm_real, Real.norm_of_nonneg hx.le]
    obtain ⟨ρ, h1, h2⟩ := h x (by rw [arg_ofReal_of_nonneg hx.le, abs_zero, sub_self]) (by rwa [hn])
    refine ⟨ρ, by rwa [hn, pow_one] at h1, ?_⟩
    simp only [Finset.sum_range_one, pow_zero, one_mul, hankelA_zero, div_one] at h2
    rw [h2, show 2 * (π : ℂ) * x = ((2 * π * x : ℝ) : ℂ) by push_cast; ring,
      ofReal_cpow_half_rpow (by positivity), ← ofReal_exp, Real.rpow_neg (by positivity)]
    push_cast; ring
  · obtain ⟨C, R, h⟩ := dlmf_10_40_2_principal (I * ν) 1
    refine large_re_aux (W := fun x => besselK (I * ν) x) (C := C) (R := R)
      (P := fun x => (π / (2 * x)) ^ (1 / 2 : ℝ) * Real.exp (-x)) (fun x hx => by positivity) (fun _ => rfl)
      fun x hx hR => ?_
    have hn : ‖(x : ℂ)‖ = x := by rw [norm_real, Real.norm_of_nonneg hx.le]
    obtain ⟨ρ, h1, h2⟩ := h x (by rw [arg_ofReal_of_nonneg hx.le]; exact hπ.ne) (by rwa [hn])
    refine ⟨ρ, by rwa [hn, pow_one] at h1, ?_⟩
    simp only [Finset.sum_range_one, pow_zero, hankelA_zero, div_one] at h2
    rw [h2, show (π : ℂ) / (2 * x) = ((π / (2 * x) : ℝ) : ℂ) by push_cast; ring,
      ofReal_cpow_half_rpow (by positivity), ← ofReal_neg, ← ofReal_exp, ofReal_mul]

/-! ### Small `x` -/

theorem besselI_eq_qser (ν z : ℂ) : besselI ν z = (1 / 2 * z) ^ ν * qser (besselIC ν) z :=
  besselI_eq_pseries ν z

theorem besselIC_zero_eq_besselC (ν : ℂ) : besselIC ν 0 = besselC ν 0 := by simp [besselIC]

/-- `I_{iν}(x) = (sinh(πν)/(πν))^{1/2}e^{i(ν ln(½x) − γ_ν)} + O(x²)`. -/
theorem besselI_imag_small {ν : ℝ} (hν : ν ≠ 0) :
    (fun x : ℝ => besselI (I * ν) x - ((√(Real.sinh (π * ν) / (π * ν)) : ℝ) : ℂ) *
      cexp (((ν * Real.log (1 / 2 * x) - gammaPhase ν : ℝ) : ℂ) * I)) =O[𝓝[>] 0]
      (fun x : ℝ => x ^ 2) := by
  have h1 := qser_sub_isBigO (besselIC_entire (I * ν))
  refine IsBigO.trans (IsBigO.of_bound 1 ?_) h1
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : (0 : ℝ) < x := hx
  have hh : (0 : ℝ) < 1 / 2 * x := by positivity
  have e1 : (1 / 2 * (x : ℂ)) ^ (I * (ν : ℂ)) = cexp (((ν * Real.log (1 / 2 * x) : ℝ) : ℂ) * I) := by
    rw [show 1 / 2 * (x : ℂ) = ((1 / 2 * x : ℝ) : ℂ) by push_cast; ring,
      cpow_def_of_ne_zero (ofReal_ne_zero.2 hh.ne'), ← ofReal_log hh.le]
    congr 1; push_cast; ring
  have e2 : besselIC (I * ν) 0 = ((√(Real.sinh (π * ν) / (π * ν)) : ℝ) : ℂ) *
      cexp (((-gammaPhase ν : ℝ) : ℂ) * I) := by
    rw [besselIC_zero_eq_besselC, besselC_zero_eq, add_comm, dlmf_10_24_3 hν, mul_inv, ← ofReal_inv, ← Real.sqrt_inv,
      inv_div, ← Complex.exp_neg]
    congr 2; push_cast; ring
  have e3 : besselI (I * ν) x - ((√(Real.sinh (π * ν) / (π * ν)) : ℝ) : ℂ) *
      cexp (((ν * Real.log (1 / 2 * x) - gammaPhase ν : ℝ) : ℂ) * I) =
      cexp (((ν * Real.log (1 / 2 * x) : ℝ) : ℂ) * I) * (qser (besselIC (I * ν)) x - besselIC (I * ν) 0) := by
    rw [besselI_eq_qser, e1, e2, mul_sub,
      show (((ν * Real.log (1 / 2 * x) - gammaPhase ν : ℝ) : ℂ) * I) =
        ((ν * Real.log (1 / 2 * x) : ℝ) : ℂ) * I + ((-gammaPhase ν : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_add]
    ring
  rw [e3, norm_mul, norm_exp_ofReal_mul_I]

/-- **DLMF 10.45.6**, `x → 0+`, `ν ≠ 0`:
`Ĩ_ν(x) = (sinh(πν)/(πν))^{1/2} cos(ν ln(½x) − γ_ν) + O(x²)`. -/
theorem dlmf_10_45_6 {ν : ℝ} (hν : ν ≠ 0) :
    (fun x : ℝ => besselIt ν x - √(Real.sinh (π * ν) / (π * ν)) *
      Real.cos (ν * Real.log (1 / 2 * x) - gammaPhase ν)) =O[𝓝[>] 0] (fun x : ℝ => x ^ 2) := by
  refine IsBigO.trans (IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)) (besselI_imag_small hν)
  have e : besselIt ν x - √(Real.sinh (π * ν) / (π * ν)) *
      Real.cos (ν * Real.log (1 / 2 * x) - gammaPhase ν) =
      (besselI (I * ν) x - ((√(Real.sinh (π * ν) / (π * ν)) : ℝ) : ℂ) *
        cexp (((ν * Real.log (1 / 2 * x) - gammaPhase ν : ℝ) : ℂ) * I)).re := by
    rw [sub_re, re_ofReal_mul, exp_ofReal_mul_I_re, besselIt]
  rw [e, one_mul]
  exact abs_re_le_norm _

theorem besselI_zero_sub_isBigO :
    (fun x : ℝ => besselI 0 x - 1) =O[𝓝[>] 0] (fun x : ℝ => x ^ 2) := by
  have h := qser_sub_isBigO (besselIC_entire 0)
  have e : besselIC 0 0 = 1 := by rw [besselIC_zero_eq_besselC, besselC_zero_eq, zero_add, Complex.Gamma_one, inv_one]
  rw [e] at h
  exact h.congr_left fun x => by rw [besselI_eq_qser, cpow_zero, one_mul]

/-- 10.45.6 at `ν = 0`, where the right side is read as its limit `1`: `Ĩ_0(x) = I_0(x) = 1 + O(x²)`. -/
theorem dlmf_10_45_6_zero :
    (∀ x : ℝ, 0 < x → (besselIt 0 x : ℂ) = besselI 0 x) ∧
      (fun x : ℝ => besselIt 0 x - 1) =O[𝓝[>] 0] (fun x : ℝ => x ^ 2) := by
  have h0 : ∀ x : ℝ, besselIt 0 x = (besselI 0 x).re := fun x => by simp [besselIt]
  refine ⟨fun x hx => ?_, ?_⟩
  · have := besselI_neg_I_mul 0 hx
    simp only [ofReal_zero, mul_zero, neg_zero] at this
    rw [h0]; exact conj_eq_iff_re.1 this.symm
  · refine IsBigO.trans (IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)) besselI_zero_sub_isBigO
    rw [h0, one_mul, show (besselI 0 (x : ℂ)).re - 1 = (besselI 0 (x : ℂ) - 1).re by rw [sub_re, one_re]]
    exact abs_re_le_norm _

/-- §10.45, the pair for small `x`, `ν ≠ 0`: `π^{−1}sinh(πν)K̃_ν(x)` has the amplitude of `Ĩ_ν(x)` (10.45.6)
and differs in phase by `½π`. -/
theorem sinh_mul_besselKt_small {ν : ℝ} (hν : ν ≠ 0) :
    (fun x : ℝ => 1 / π * Real.sinh (π * ν) * besselKt ν x - -(√(Real.sinh (π * ν) / (π * ν)) *
      Real.sin (ν * Real.log (1 / 2 * x) - gammaPhase ν))) =O[𝓝[>] 0] (fun x : ℝ => x ^ 2) := by
  have hs : Real.sinh (π * ν) ≠ 0 := by
    rw [Ne, Real.sinh_eq_zero]; exact mul_ne_zero Real.pi_pos.ne' hν
  refine IsBigO.trans (IsBigO.of_bound 1 ?_) (besselI_imag_small hν)
  filter_upwards [self_mem_nhdsWithin] with x hx
  have e : 1 / π * Real.sinh (π * ν) * besselKt ν x - -(√(Real.sinh (π * ν) / (π * ν)) *
      Real.sin (ν * Real.log (1 / 2 * x) - gammaPhase ν)) =
      -(besselI (I * ν) x - ((√(Real.sinh (π * ν) / (π * ν)) : ℝ) : ℂ) *
        cexp (((ν * Real.log (1 / 2 * x) - gammaPhase ν : ℝ) : ℂ) * I)).im := by
    have := Real.pi_pos.ne'
    rw [sub_im, im_ofReal_mul, exp_ofReal_mul_I_im, besselKt_eq_im hν hx]
    field_simp; ring
  rw [e, norm_neg, one_mul]
  exact abs_im_le_norm _

/-- **DLMF 10.45.7**, `x → 0+`, `ν > 0`:
`K̃_ν(x) = −(π/(ν sinh(πν)))^{1/2} sin(ν ln(½x) − γ_ν) + O(x²)`. -/
theorem dlmf_10_45_7 {ν : ℝ} (hν : 0 < ν) :
    (fun x : ℝ => besselKt ν x - -(√(π / (ν * Real.sinh (π * ν))) *
      Real.sin (ν * Real.log (1 / 2 * x) - gammaPhase ν))) =O[𝓝[>] 0] (fun x : ℝ => x ^ 2) := by
  have hπ := Real.pi_pos
  have hs : 0 < Real.sinh (π * ν) := Real.sinh_pos_iff.2 (by positivity)
  have hM : √(π / (ν * Real.sinh (π * ν))) = π / Real.sinh (π * ν) * √(Real.sinh (π * ν) / (π * ν)) := by
    rw [← Real.sqrt_sq (div_pos hπ hs).le, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1; field_simp
  refine ((sinh_mul_besselKt_small hν.ne').const_mul_left (π / Real.sinh (π * ν))).congr_left fun x => ?_
  rw [hM]; field_simp

theorem harmonic_coeff_entire : IsEntireCoeff fun k => (harmonic k : ℂ) / (k ! : ℂ) ^ 2 := fun R hR => by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (Real.summable_pow_div_factorial R)
  have hk : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have h1 : ∀ k : ℕ, 0 ≤ harmonic k ∧ harmonic k ≤ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have h2 : (((k + 1 : ℕ) : ℚ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos k)
      have h3 : (0 : ℚ) ≤ (((k + 1 : ℕ) : ℚ))⁻¹ := by positivity
      rw [harmonic_succ]; push_cast at h2 h3 ⊢
      exact ⟨by linarith [ih.1], by linarith [ih.2]⟩
  have h2 : ‖(harmonic k : ℂ)‖ ≤ k ! := by
    have a1 : ‖(harmonic k : ℂ)‖ = ((harmonic k : ℚ) : ℝ) := by
      rw [show ((harmonic k : ℚ) : ℂ) = (((harmonic k : ℚ) : ℝ) : ℂ) by push_cast; rfl, norm_real,
        Real.norm_of_nonneg (by exact_mod_cast (h1 k).1)]
    rw [a1]
    have a2 : ((harmonic k : ℚ) : ℝ) ≤ k := by exact_mod_cast (h1 k).2
    exact a2.trans (by exact_mod_cast Nat.self_le_factorial k)
  rw [norm_div, norm_pow, Complex.norm_natCast]
  calc _ ≤ (k ! : ℝ) / (k ! : ℝ) ^ 2 * R ^ k := by gcongr
    _ = _ := by field_simp

/-- **DLMF 10.45.8**: `K̃_0(x) = K_0(x) = −ln(½x) − γ + O(x² ln x)`, `x → 0+`. -/
theorem dlmf_10_45_8 :
    (∀ x : ℝ, 0 < x → (besselKt 0 x : ℂ) = besselK 0 x) ∧
      (fun x : ℝ => besselKt 0 x - (-Real.log (1 / 2 * x) - Real.eulerMascheroniConstant))
        =O[𝓝[>] 0] (fun x : ℝ => x ^ 2 * Real.log x) := by
  refine ⟨fun x hx => by simpa using besselKt_eq 0 hx, ?_⟩
  have h0 : ∀ x : ℝ, besselKt 0 x = (besselK 0 x).re := fun x => by simp [besselKt]
  have b1 := besselI_zero_sub_isBigO
  have b2 := qser_sub_isBigO harmonic_coeff_entire
  simp only [harmonic_zero, Rat.cast_zero, zero_div, sub_zero] at b2
  have l1 : (fun _ : ℝ => (1 : ℝ)) =O[𝓝[>] 0] Real.log := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (-1)] with x hx
    rw [one_mul, norm_one, Real.norm_eq_abs, abs_of_neg (by linarith)]; linarith
  have l2 : (fun x : ℝ => ((Real.log (1 / 2 * x) + Real.eulerMascheroniConstant : ℝ) : ℂ))
      =O[𝓝[>] 0] Real.log := by
    have h1 : (fun x : ℝ => (Real.log (1 / 2) + Real.eulerMascheroniConstant) * 1 + Real.log x)
        =O[𝓝[>] 0] Real.log := (l1.const_mul_left _).add (isBigO_refl _ _)
    refine IsBigO.trans (IsBigO.of_bound 1 ?_) h1
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Real.log_mul (by norm_num) (ne_of_gt hx), norm_real, mul_one, one_mul]
    exact le_of_eq (congrArg _ (by ring))
  have t1 : (fun x : ℝ => ((Real.log (1 / 2 * x) + Real.eulerMascheroniConstant : ℝ) : ℂ) *
      (besselI 0 x - 1)) =O[𝓝[>] 0] fun x : ℝ => x ^ 2 * Real.log x := by
    simpa only [mul_comm] using l2.mul b1
  have t2 : (fun x : ℝ => qser (fun k => (harmonic k : ℂ) / (k ! : ℂ) ^ 2) x) =O[𝓝[>] 0]
      fun x : ℝ => x ^ 2 * Real.log x :=
    b2.trans (((isBigO_refl (fun x : ℝ => x ^ 2) (𝓝[>] 0)).mul l1).congr_left fun x => mul_one _)
  refine IsBigO.trans (IsBigO.of_bound 1 ?_) (t2.sub t1)
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : (0 : ℝ) < x := hx
  have hl : log (1 / 2 * (x : ℂ)) = ((Real.log (1 / 2 * x) : ℝ) : ℂ) := by
    rw [ofReal_log (by positivity)]; push_cast; rfl
  have hK : besselK 0 (x : ℂ) = -((Real.log (1 / 2 * x) + Real.eulerMascheroniConstant : ℝ) : ℂ) *
      besselI 0 x + qser (fun k => (harmonic k : ℂ) / (k ! : ℂ) ^ 2) x := by
    rw [dlmf_10_31_2 (ofReal_ne_zero.2 hx0.ne'), hl, qser, pseries]
    push_cast
    congr 1
    exact tsum_congr fun k => by ring
  have e : besselKt 0 x - (-Real.log (1 / 2 * x) - Real.eulerMascheroniConstant) =
      (qser (fun k => (harmonic k : ℂ) / (k ! : ℂ) ^ 2) x -
        ((Real.log (1 / 2 * x) + Real.eulerMascheroniConstant : ℝ) : ℂ) * (besselI 0 x - 1)).re := by
    rw [h0, hK, add_re, sub_re, neg_mul, neg_re, re_ofReal_mul, re_ofReal_mul, sub_re, one_re]; ring
  rw [e, one_mul]
  exact abs_re_le_norm _

/-! ### Zeros (Figures 10.26.7–10.26.10) -/

/-- `f(x) = M cos(ν ln(½x) − δ) + O(x²)`, `ν > 0`, `M ≠ 0`, has zeros arbitrarily near `0`. -/
theorem exists_zero_of_log_osc {f : ℝ → ℝ} {M ν δ : ℝ} (hν : 0 < ν) (hM : M ≠ 0)
    (hc : ContinuousOn f (Ioi 0))
    (h : (fun x : ℝ => f x - M * Real.cos (ν * Real.log (1 / 2 * x) - δ)) =O[𝓝[>] 0] (fun x : ℝ => x ^ 2))
    {ε : ℝ} (hε : 0 < ε) : ∃ x ∈ Ioo 0 ε, f x = 0 := by
  have hsq : Tendsto (fun x : ℝ => x ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h3 := (continuous_pow 2 (M := ℝ)).tendsto 0
    rw [zero_pow two_ne_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  have ht := (h.trans_tendsto hsq).norm
  rw [norm_zero] at ht
  -- points where the phase is `−nπ`
  set p : ℕ → ℝ := fun n => 2 * Real.exp ((δ - n * π) / ν) with hp
  have hp0 : ∀ n, 0 < p n := fun n => by positivity
  have hphase : ∀ n, ν * Real.log (1 / 2 * p n) - δ = -(n * π) := fun n => by
    rw [hp, show 1 / 2 * (2 * Real.exp ((δ - n * π) / ν)) = Real.exp ((δ - n * π) / ν) by ring, Real.log_exp]
    field_simp; ring
  have hplim : Tendsto p atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hp0⟩
    have h1 : Tendsto (fun n : ℕ => (δ - n * π) / ν) atTop atBot :=
      (tendsto_atBot_add_const_left _ δ (tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const Real.pi_pos))).atBot_div_const hν
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul 2
  have hev := hplim.eventually ((ht.eventually (gt_mem_nhds (abs_pos.2 hM))).and
    (mem_of_superset (Ioo_mem_nhdsGT hε) fun x hx => hx))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hsign : ∀ n, N ≤ n → 0 < (-1) ^ n * (M * f (p n)) := fun n hn => by
    have h1 := (hN n hn).1
    rw [hphase, Real.cos_neg, Real.cos_nat_mul_pi, Real.norm_eq_abs] at h1
    have h2 : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    have h3 : |(-1) ^ n * (M * (f (p n) - M * (-1) ^ n))| < M * M := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul]
      calc _ < |M| * |M| := by gcongr
        _ = _ := abs_mul_abs_self M
    have h4 := (abs_lt.1 h3).1
    have h5 : (-1 : ℝ) ^ n * (M * (f (p n) - M * (-1) ^ n)) = (-1) ^ n * (M * f (p n)) - M * M := by
      linear_combination (-(M * M)) * h2
    linarith
  have hsub : uIcc (p N) (p (N + 1)) ⊆ Ioo 0 ε := by
    refine fun x hx => ?_
    have a1 := (hN N le_rfl).2
    have a2 := (hN (N + 1) (Nat.le_succ N)).2
    rw [mem_uIcc] at hx
    rcases hx with hx | hx
    · exact ⟨a1.1.trans_le hx.1, hx.2.trans_lt a2.2⟩
    · exact ⟨a2.1.trans_le hx.1, hx.2.trans_lt a1.2⟩
  have hcu : ContinuousOn (fun x => (-1) ^ N * (M * f x)) (uIcc (p N) (p (N + 1))) :=
    ((hc.mono fun x hx => (hsub hx).1).const_mul M).const_mul _
  have b1 := hsign N le_rfl
  have b2 := hsign (N + 1) (Nat.le_succ N)
  have b3 : (-1) ^ N * (M * f (p (N + 1))) < 0 := by rw [pow_succ] at b2; linarith
  obtain ⟨x, hx, hx2⟩ := intermediate_value_uIcc hcu
    (mem_uIcc.2 (Or.inr ⟨b3.le, b1.le⟩) : (0 : ℝ) ∈ _)
  refine ⟨x, hsub hx, ?_⟩
  have hn : ((-1 : ℝ) ^ N) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (mul_eq_zero.1 ((mul_eq_zero.1 hx2).resolve_left hn)).resolve_left hM

theorem continuousOn_besselIt_besselKt (ν : ℝ) :
    ContinuousOn (besselIt ν) (Ioi 0) ∧ ContinuousOn (besselKt ν) (Ioi 0) :=
  ⟨fun _ hx => (hasDerivAt_besselIt ν hx).continuousAt.continuousWithinAt,
    fun _ hx => (hasDerivAt_besselKt ν hx).continuousAt.continuousWithinAt⟩

/-- **Figures 10.26.7–10.26.10**: for `ν ≠ 0`, `Ĩ_ν` and `K̃_ν` have infinitely many zeros, accumulating
at `x = 0`. -/
theorem besselIt_besselKt_zeros {ν : ℝ} (hν : ν ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    (∃ x ∈ Ioo 0 ε, besselIt ν x = 0) ∧ ∃ x ∈ Ioo 0 ε, besselKt ν x = 0 := by
  have hπ := Real.pi_pos
  have key : ∀ {μ : ℝ}, 0 < μ → (∃ x ∈ Ioo 0 ε, besselIt μ x = 0) ∧ ∃ x ∈ Ioo 0 ε, besselKt μ x = 0 :=
    fun {μ} hμ => by
      have hs : 0 < Real.sinh (π * μ) := Real.sinh_pos_iff.2 (by positivity)
      refine ⟨exists_zero_of_log_osc hμ (Real.sqrt_pos.2 (by positivity)).ne'
        (continuousOn_besselIt_besselKt μ).1 (dlmf_10_45_6 hμ.ne') hε, ?_⟩
      refine exists_zero_of_log_osc (M := √(π / (μ * Real.sinh (π * μ)))) (δ := gammaPhase μ - π / 2) hμ
        (Real.sqrt_pos.2 (by positivity)).ne' (continuousOn_besselIt_besselKt μ).2 ?_ hε
      refine (dlmf_10_45_7 hμ).congr_left fun x => ?_
      rw [show μ * Real.log (1 / 2 * x) - (gammaPhase μ - π / 2) =
        μ * Real.log (1 / 2 * x) - gammaPhase μ + π / 2 by ring, Real.cos_add_pi_div_two]; ring
  rcases lt_or_gt_of_ne hν with h | h
  · obtain ⟨⟨x, hx, h1⟩, y, hy, h2⟩ := key (neg_pos.2 h)
    exact ⟨⟨x, hx, by rw [← (dlmf_10_45_3 ν hx.1).1, h1]⟩, y, hy, by rw [← (dlmf_10_45_3 ν hy.1).2, h2]⟩
  · exact key h

/-- `Ĩ_ν(x) → ∞`, `K̃_ν(x) → 0` as `x → ∞`; `K̃_ν(x) > 0` for large `x`. -/
theorem besselKt_atTop (ν : ℝ) :
    Tendsto (besselKt ν) atTop (𝓝 0) ∧ ∀ᶠ x in atTop, 0 < besselKt ν x := by
  obtain ⟨ρ, h1, h2⟩ := (dlmf_10_45_5 ν).2
  have hρ : Tendsto ρ atTop (𝓝 0) := h1.trans_tendsto tendsto_inv_atTop_zero
  have hπ := Real.pi_pos
  constructor
  · have a1 : Tendsto (fun x : ℝ => (π / (2 * x)) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have : Tendsto (fun x : ℝ => π / (2 * x)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop two_pos)
      have h3 := this.rpow_const (p := 1 / 2) (Or.inr (by norm_num))
      rwa [Real.zero_rpow (by norm_num)] at h3
    have a2 : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
    have a3 := (a1.mul a2).mul (hρ.const_add 1)
    simp only [mul_zero, zero_mul] at a3
    refine a3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx using (h2 x hx).symm
  · filter_upwards [eventually_gt_atTop 0, hρ.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with x hx h3
    rw [h2 x hx]
    have : 0 < 1 + ρ x := by linarith
    positivity

/-- `K̃_νK̃_ν′ ≤ 0` for `x ≥ |ν|`: otherwise `K̃_ν²` increases from there on, but `K̃_ν → 0`. -/
theorem besselKt_mul_deriv_nonpos (ν : ℝ) {x : ℝ} (hx : 0 < x) (hν : |ν| ≤ x) :
    besselKt ν x * deriv (besselKt ν) x ≤ 0 := by
  by_contra hcon
  push Not at hcon
  set w := besselKt ν with hw
  have hd : ∀ y, 0 < y → HasDerivAt w (deriv w y) y := fun y hy =>
    (hasDerivAt_besselKt ν hy).differentiableAt.hasDerivAt
  have hpos : ∀ y ∈ Ici x, 0 < y := fun y hy => hx.trans_le hy
  have hsub : interior (Ici x) ⊆ Ici x := interior_subset
  -- `y w w′` is nondecreasing
  have hD : ∀ y ∈ Ici x, HasDerivAt (fun y => y * (w y * deriv w y))
      (y * deriv w y ^ 2 + (y ^ 2 - ν ^ 2) / y * w y ^ 2) y := fun y hy => by
    have hy0 := hpos y hy
    refine ((hasDerivAt_id y).mul ((hd y hy0).mul (hasDerivAt_deriv_besselKt ν hy0))).congr_deriv ?_
    simp only [id, Pi.mul_apply, ← hw]
    field_simp; ring
  have m1 : MonotoneOn (fun y => y * (w y * deriv w y)) (Ici x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici x) (fun y hy => (hD y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hD y (hsub hy)).differentiableAt.differentiableWithinAt) fun y hy => ?_
    have hy' := hsub hy
    have hy0 := hpos y hy'
    rw [(hD y hy').deriv]
    have h1 : 0 ≤ y ^ 2 - ν ^ 2 := by
      rw [sub_nonneg, ← sq_abs ν]; exact pow_le_pow_left₀ (abs_nonneg _) (hν.trans hy') 2
    positivity
  have hD2 : ∀ y ∈ Ici x, HasDerivAt (fun y => w y ^ 2) (2 * (w y * deriv w y)) y := fun y hy => by
    refine ((hd y (hpos y hy)).pow 2).congr_deriv ?_
    simp; ring
  have m2 : MonotoneOn (fun y => w y ^ 2) (Ici x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici x) (fun y hy => (hD2 y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hD2 y (hsub hy)).differentiableAt.differentiableWithinAt) fun y hy => ?_
    have hy' := hsub hy
    rw [(hD2 y hy').deriv]
    have h1 := m1 self_mem_Ici hy' hy'
    have h2 : 0 < y * (w y * deriv w y) := lt_of_lt_of_le (mul_pos hx hcon) h1
    have := (pos_iff_pos_of_mul_pos h2).1 (hpos y hy')
    linarith
  have hlim : Tendsto (fun y => w y ^ 2) atTop (𝓝 0) := by
    simpa using (besselKt_atTop ν).1.pow 2
  have h3 : w x ^ 2 ≤ 0 := ge_of_tendsto hlim (by
    filter_upwards [eventually_ge_atTop x] with y hy using m2 self_mem_Ici hy hy)
  have h4 : w x = 0 := by nlinarith [sq_nonneg (w x)]
  rw [h4, zero_mul] at hcon
  exact lt_irrefl _ hcon

/-- `K̃_ν(x) > 0` for `x ≥ |ν|`, `x > 0`: the zeros of `K̃_ν` lie in `(0, |ν|)`. -/
theorem besselKt_pos (ν : ℝ) {x : ℝ} (hx : 0 < x) (hν : |ν| ≤ x) : 0 < besselKt ν x := by
  have hsub : interior (Ici x) ⊆ Ici x := interior_subset
  have hD2 : ∀ y ∈ Ici x, HasDerivAt (fun y => besselKt ν y ^ 2)
      (2 * (besselKt ν y * deriv (besselKt ν) y)) y := fun y hy => by
    refine ((hasDerivAt_besselKt ν (hx.trans_le hy)).differentiableAt.hasDerivAt.pow 2).congr_deriv ?_
    simp; ring
  have m2 : AntitoneOn (fun y => besselKt ν y ^ 2) (Ici x) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici x) (fun y hy => (hD2 y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hD2 y (hsub hy)).differentiableAt.differentiableWithinAt) fun y hy => ?_
    have hy' := hsub hy
    rw [(hD2 y hy').deriv]
    linarith [besselKt_mul_deriv_nonpos ν (hx.trans_le hy') (hν.trans hy')]
  obtain ⟨X, hX⟩ := eventually_atTop.1 (besselKt_atTop ν).2
  set Y := max x X with hY
  have hYx : x ≤ Y := le_max_left _ _
  have hYp := hX Y (le_max_right _ _)
  have hne : ∀ y ∈ Icc x Y, besselKt ν y ≠ 0 := fun y hy h0 => by
    have h1 := m2 hy.1 hYx hy.2
    simp only [h0] at h1
    have : 0 < besselKt ν Y ^ 2 := by positivity
    linarith
  by_contra hcon
  push Not at hcon
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hYx
    ((continuousOn_besselIt_besselKt ν).2.mono fun y hy => hx.trans_le hy.1) ⟨hcon, hYp.le⟩
  exact hne y hy hy0

/-- `K̃_ν` is nonincreasing for `x ≥ |ν|`, `x > 0`. -/
theorem besselKt_antitoneOn (ν : ℝ) : AntitoneOn (besselKt ν) (Ici |ν| ∩ Ioi 0) := by
  have hsub : interior (Ici |ν| ∩ Ioi 0) ⊆ Ici |ν| ∩ Ioi 0 := interior_subset
  refine antitoneOn_of_deriv_nonpos ((convex_Ici _).inter (convex_Ioi _))
    ((continuousOn_besselIt_besselKt ν).2.mono inter_subset_right)
    (fun y hy => (hasDerivAt_besselKt ν (hsub hy).2).differentiableAt.differentiableWithinAt) fun y hy => ?_
  obtain ⟨h1, h2⟩ := hsub hy
  have h3 := besselKt_mul_deriv_nonpos ν h2 h1
  exact nonpos_of_mul_nonpos_right h3 (besselKt_pos ν h2 h1)

end Azurite.DLMF
