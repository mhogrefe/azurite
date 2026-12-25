/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22WSK
public import Azurite.Texts.DLMF.Chapter10.Section17Hankel
public import Azurite.Texts.DLMF.Chapter10.Section2Sing
public import Azurite.Texts.DLMF.Chapter10.Section21Lommel
public import Azurite.Texts.DLMF.Chapter10.Section5
public import Azurite.Texts.DLMF.Chapter3.Section7

@[expose] public section

/-!
# DLMF §10.25: Modified Bessel functions — definitions

* (i) 10.25.1 is 10.2.1 with `z` replaced by `±iz` (`dlmf_10_25_1_of_bessel`); singularities as for 10.2.1.
* (ii) `I_ν` (10.25.2) and `K_ν` on the logarithmic surface: `besselIL`, `besselKL`,
  `K_ν(z) = ½πi e^{½νπi}H^{(1)}_ν(ze^{½πi})` (`besselKL_eq_hankel`). This gives **10.25.3** in the full sector
  `|ph z| ≤ 3π/2 − δ`, analyticity in `z` and `ν`, and the jump across the cut
  `K_ν(xe^{πi}) − K_ν(xe^{−πi}) = −πi(I_ν(x) + I_{−ν}(x))`, not identically `0` near `0` for any `ν`:
  `z = 0` is always a branch point (`besselK_branch_point`).
* `K_ν` is here defined by 10.27.4; DLMF defines it by 10.25.3, and `dlmf_10_25_3_unique` shows that this
  condition (already along the positive axis) determines the solution.
-/

open Complex Filter Topology Set Metric
open scoped Real Nat

namespace Azurite.DLMF

/-! ### (i) The differential equation -/

/-- `w″ + w′/z − (1 + ν²/z²)w = 0` on `D` (10.25.1 divided by `z²`). -/
def IsModBesselSol (ν : ℂ) (D : Set ℂ) (w : ℂ → ℂ) : Prop :=
  IsODESolution D (fun z => 1 / z) (fun z => -(1 + ν ^ 2 / z ^ 2)) w

theorem IsModBesselSol.eq {ν : ℂ} {D : Set ℂ} {w : ℂ → ℂ} (h : IsModBesselSol ν D w) {z : ℂ}
    (hz : z ∈ D) (hz0 : z ≠ 0) :
    z ^ 2 * deriv (deriv w) z + z * deriv w z - (z ^ 2 + ν ^ 2) * w z = 0 := by
  have h1 := h.2 z hz
  field_simp at h1
  linear_combination h1

theorem IsModBesselSol.mono {ν : ℂ} {D D' : Set ℂ} {w : ℂ → ℂ} (h : IsModBesselSol ν D w) (hs : D' ⊆ D) :
    IsModBesselSol ν D' w := ⟨h.1.mono hs, fun z hz => h.2 z (hs hz)⟩

/-- **DLMF 10.25.1** arises from 10.2.1 "on replacing `z` by `±iz`": if `f` solves Bessel's equation then
`f(cz)`, `c² = −1`, solves the modified equation. -/
theorem dlmf_10_25_1_of_bessel {ν : ℂ} {f : ℂ → ℂ} (hf : IsODESolution slitPlane (fun z => 1 / z)
    (fun z => 1 - ν ^ 2 / z ^ 2) f) {c : ℂ} (hc : c ^ 2 = -1) :
    IsModBesselSol ν {z | c * z ∈ slitPlane} fun z => f (c * z) := by
  have hc0 : c ≠ 0 := fun h => by rw [h] at hc; norm_num at hc
  have hD : IsOpen {z : ℂ | c * z ∈ slitPlane} := isOpen_slitPlane.preimage (by fun_prop)
  refine isODESolution_of_hasDerivAt hD (w' := fun z => c * deriv f (c * z)) fun z hz => ?_
  have hz0 : z ≠ 0 := fun h => slitPlane_ne_zero hz (by rw [h, mul_zero])
  obtain ⟨h1, h2⟩ := hf.hasDerivAt isOpen_slitPlane hz
  have h3 : HasDerivAt (fun z : ℂ => c * z) c z := by simpa using (hasDerivAt_id z).const_mul c
  refine ⟨(h1.comp z h3).congr_deriv (mul_comm _ _), ((h2.comp z h3).const_mul c).congr_deriv ?_⟩
  have e : ν ^ 2 / (c * z) ^ 2 = -(ν ^ 2 / z ^ 2) := by rw [mul_pow, hc]; field_simp
  rw [e]
  have e2 : c * (-(1 / (c * z) * deriv f (c * z) + (1 - -(ν ^ 2 / z ^ 2)) * f (c * z)) * c) =
      -(c * (1 / z * deriv f (c * z))) + -(c ^ 2 * ((1 + ν ^ 2 / z ^ 2) * f (c * z))) := by
    field_simp; ring
  rw [e2, hc]; ring

theorem isPreconnected_slitPlane' : IsPreconnected slitPlane :=
  (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected

/-- An analytic function on the cut plane that solves 10.25.1 for `ℜz > 0` solves it everywhere. -/
theorem isModBesselSol_ext {ν : ℂ} {w W : ℂ → ℂ} (hw : DifferentiableOn ℂ w slitPlane)
    (hW : IsModBesselSol ν {z | 0 < z.re} W) (h : ∀ z : ℂ, 0 < z.re → w z = W z) :
    IsModBesselSol ν slitPlane w := by
  refine ⟨hw, ?_⟩
  have ha := hw.analyticOnNhd isOpen_slitPlane
  have hz : AnalyticOnNhd ℂ (fun z : ℂ => 1 / z) slitPlane := fun z hz =>
    analyticAt_const.div analyticAt_id (slitPlane_ne_zero hz)
  have hz2 : AnalyticOnNhd ℂ (fun z : ℂ => -(1 + ν ^ 2 / z ^ 2)) slitPlane := fun z hz =>
    (analyticAt_const.add (analyticAt_const.div (analyticAt_id.pow 2)
      (pow_ne_zero 2 (slitPlane_ne_zero hz)))).neg
  have hF : AnalyticOnNhd ℂ (fun z => deriv (deriv w) z + 1 / z * deriv w z + -(1 + ν ^ 2 / z ^ 2) * w z)
      slitPlane := (ha.deriv.deriv.add (hz.mul ha.deriv)).add (hz2.mul ha)
  have h0 : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  refine hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_slitPlane' one_mem_slitPlane ?_
  filter_upwards [h0.mem_nhds (by simp : (1 : ℂ) ∈ {z : ℂ | 0 < z.re})] with z hz
  have e1 : w =ᶠ[𝓝 z] W := by filter_upwards [h0.mem_nhds hz] with y hy using h y hy
  have := hW.2 z hz
  simp only [Pi.zero_apply]
  rw [e1.deriv.deriv_eq, e1.deriv_eq, h z hz]
  exact this

theorem I_mul_mem_slit {z : ℂ} (hz : 0 < z.re) : I * z ∈ slitPlane := by
  rw [mem_slitPlane_iff]; right; rw [I_mul_im]; exact hz.ne'

theorem differentiableOn_besselI (ν : ℂ) : DifferentiableOn ℂ (besselI ν) slitPlane := fun z hz => by
  have hz0 : 1 / 2 * z ∈ slitPlane := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl]
    rw [mem_slitPlane_iff] at hz ⊢
    rw [re_ofReal_mul, im_ofReal_mul]
    exact hz.imp (fun h => by positivity) fun h => mul_ne_zero (by norm_num) h
  have e : besselI ν = fun z => (1 / 2 * z) ^ ν * besselE ν (I * z) :=
    funext fun z => besselI_eq_mul_besselE ν z
  rw [e]
  refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.mul ?_ ?_)
  · exact DifferentiableAt.cpow_const (by fun_prop) hz0
  · exact ((differentiable_besselE_z ν).comp (by fun_prop : Differentiable ℂ fun z : ℂ => I * z)) z

/-- **§10.25(ii)**: `I_ν` is analytic in the cut plane. -/
theorem besselI_analytic (ν : ℂ) : AnalyticOnNhd ℂ (besselI ν) slitPlane :=
  (differentiableOn_besselI ν).analyticOnNhd isOpen_slitPlane

/-- `I_n`, `n ∈ ℤ`, is entire. -/
theorem besselI_entire_int (n : ℤ) : Differentiable ℂ (besselI n) := by
  have e : besselI (n : ℂ) = fun z => (I ^ n)⁻¹ * besselJ n (I * z) := funext fun z => besselI_int_eq n z
  rw [e]
  exact ((dlmf_10_2_2_entire_int n).comp (by fun_prop : Differentiable ℂ fun z : ℂ => I * z)).const_mul _

/-- **DLMF 10.25.1** for `I_ν`. -/
theorem isModBesselSol_besselI (ν : ℂ) : IsModBesselSol ν slitPlane (besselI ν) := by
  have h1 := dlmf_10_25_1_of_bessel ((isODESolution_besselJ ν).linearCombo isOpen_slitPlane
    (isODESolution_besselJ ν) (cexp (-(ν * π * I / 2))) 0) I_sq
  refine isModBesselSol_ext (differentiableOn_besselI ν) (h1.mono fun z hz => I_mul_mem_slit hz) fun z hz => ?_
  rw [zero_mul, add_zero, besselJ_I_mul hz, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
    one_mul]

/-! ### The logarithmic surface -/

/-- `I_ν` on the logarithmic surface, `z = e^w`. -/
noncomputable def besselIL (ν w : ℂ) : ℂ := cexp (ν * (w - Real.log 2)) * besselE ν (I * cexp w)

theorem exp_add_half_pi_I (w : ℂ) : cexp (w + π / 2 * I) = I * cexp w := by
  rw [Complex.exp_add, exp_pi_div_two_mul_I']; ring
where exp_pi_div_two_mul_I' : cexp (π / 2 * I) = I := Complex.exp_pi_div_two_mul_I

theorem besselIL_eq_JL (ν w : ℂ) :
    besselIL ν w = cexp (-(ν * π * I / 2)) * besselJL ν (w + π / 2 * I) := by
  rw [besselIL, besselJL, exp_add_half_pi_I, ← mul_assoc, ← Complex.exp_add]
  congr 2; ring

theorem besselJL_shift_half (ν w : ℂ) :
    besselJL ν (w + π / 2 * I) = cexp (ν * π * I / 2) * besselIL ν w := by
  rw [besselIL_eq_JL, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

theorem besselIL_log (ν : ℂ) {z : ℂ} (hz : z ≠ 0) : besselIL ν (log z) = besselI ν z := by
  rw [besselIL, Complex.exp_log hz, besselI_eq_mul_besselE,
    show (1 / 2 : ℂ) * z = ((1 / 2 : ℝ) : ℂ) * z by push_cast; ring,
    cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 (by norm_num)) hz),
    log_ofReal_mul (by norm_num) hz, Real.log_div (by norm_num) (by norm_num), Real.log_one]
  congr 1; push_cast; ring_nf

theorem differentiable_besselIL (ν : ℂ) : Differentiable ℂ (besselIL ν) := by
  have e : besselIL ν = fun w => cexp (-(ν * π * I / 2)) * besselJL ν (w + π / 2 * I) :=
    funext (besselIL_eq_JL ν)
  rw [e]
  exact ((differentiable_besselJL ν).comp (by fun_prop : Differentiable ℂ fun w : ℂ => w + π / 2 * I)).const_mul _

/-- **§10.25(ii)**: each branch of `I_ν(z)` is entire in `ν`. -/
theorem besselIL_entire_nu (w : ℂ) : Differentiable ℂ fun ν => besselIL ν w := by
  have e : (fun ν => besselIL ν w) = fun ν => cexp (-(ν * π * I / 2)) * besselJL ν (w + π / 2 * I) :=
    funext fun ν => besselIL_eq_JL ν w
  rw [e]
  exact (by fun_prop : Differentiable ℂ fun ν : ℂ => cexp (-(ν * π * I / 2))).mul (differentiable_besselJL_nu _)

/-- `I_ν(ze^{mπi}) = e^{mνπi}I_ν(z)`. -/
theorem besselIL_shift (ν w : ℂ) (m : ℤ) :
    besselIL ν (w + m * π * I) = cexp (m * ν * π * I) * besselIL ν w := by
  rw [besselIL_eq_JL, besselIL_eq_JL, show w + m * π * I + π / 2 * I = w + π / 2 * I + m * π * I by ring,
    dlmf_10_11_1]
  ring

theorem cexp_int_half (n : ℤ) : cexp (-((n : ℂ) * π * I / 2)) = (-1) ^ n * cexp (n * π * I / 2) := by
  rw [← neg_one_zpow_neg', ← cexp_int_mul_pi_I, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem besselIL_neg_int (n : ℤ) (w : ℂ) : besselIL (-(n : ℂ)) w = besselIL n w := by
  rw [besselIL_eq_JL, besselIL_eq_JL, besselJL_neg_int, cexp_int_half,
    show -(-(n : ℂ) * π * I / 2) = n * π * I / 2 by ring]
  ring

open Classical in
/-- `K_ν` on the logarithmic surface (10.27.4 and its limit at integers). -/
noncomputable def besselKL (ν w : ℂ) : ℂ :=
  if ∃ n : ℤ, ν = n then 1 / 2 * deriv (fun μ => besselIL (-μ) w - besselIL μ w) ν / cos (ν * π)
  else π / 2 * (besselIL (-ν) w - besselIL ν w) / sin (ν * π)

theorem besselKL_of_not_int {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) (w : ℂ) :
    besselKL ν w = π / 2 * (besselIL (-ν) w - besselIL ν w) / sin (ν * π) := by
  have hc : ¬ ∃ n : ℤ, ν = n := by rintro ⟨n, rfl⟩; exact hν n rfl
  simp only [besselKL, hc, ↓reduceIte]

theorem besselKL_int (n : ℤ) (w : ℂ) :
    besselKL n w = 1 / 2 * deriv (fun μ => besselIL (-μ) w - besselIL μ w) n / cos (n * π) := by
  have hc : ∃ k : ℤ, (n : ℂ) = k := ⟨n, rfl⟩
  simp only [besselKL, hc, ↓reduceIte]

theorem besselKL_log (ν : ℂ) {z : ℂ} (hz : z ≠ 0) : besselKL ν (log z) = besselK ν z := by
  unfold besselKL besselK
  simp only [besselIL_log _ hz]

/-- `d/dν I_ν` on the surface. -/
theorem hasDerivAt_besselIL_nu (ν w : ℂ) : HasDerivAt (fun μ => besselIL μ w)
    (cexp (-(ν * π * I / 2)) * (-(π * I / 2) * besselJL ν (w + π / 2 * I) + besselJLD ν (w + π / 2 * I))) ν := by
  have e : (fun μ => besselIL μ w) = fun μ => cexp (-(μ * π * I / 2)) * besselJL μ (w + π / 2 * I) :=
    funext fun μ => besselIL_eq_JL μ w
  rw [e]
  have h1 : HasDerivAt (fun μ : ℂ => -(μ * π * I / 2)) (-(π * I / 2)) ν := by
    refine (((hasDerivAt_id' ν).const_mul (-(π * I / 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun μ => ?_)).congr_deriv (mul_one _)
    beta_reduce; ring
  exact (h1.cexp.mul (differentiable_besselJL_nu _ ν).hasDerivAt).congr_deriv (by rw [besselJLD]; ring)

/-- **DLMF 10.27.8** on the surface: `K_ν(z) = ½πi e^{½νπi}H^{(1)}_ν(ze^{½πi})`. -/
theorem besselKL_eq_hankel (ν w : ℂ) :
    besselKL ν w = π * I / 2 * cexp (ν * π * I / 2) * hankelH1L ν (w + π / 2 * I) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  by_cases hν : ∃ n : ℤ, ν = n
  · obtain ⟨n, rfl⟩ := hν
    have h1 := hasDerivAt_besselIL_nu (n : ℂ) w
    have h2 := (hasDerivAt_besselIL_nu (-(n : ℂ)) w).comp (n : ℂ) (hasDerivAt_neg (n : ℂ))
    have h3 : HasDerivAt (fun μ => besselIL (-μ) w - besselIL μ w) _ (n : ℂ) := h2.sub h1
    rw [besselKL_int, h3.deriv, cos_int_mul_pi_complex, besselJL_neg_int, cexp_int_half, hankelH1L, besselYL_int,
      show -(-(n : ℂ) * π * I / 2) = n * π * I / 2 by ring]
    have hs := neg_one_zpow_sq n
    have hs0 : (-1 : ℂ) ^ n ≠ 0 := zpow_ne_zero _ (by norm_num)
    generalize cexp ((n : ℂ) * π * I / 2) = E
    generalize besselJL (n : ℂ) (w + π / 2 * I) = J
    generalize besselJLD (n : ℂ) (w + π / 2 * I) = J1
    generalize besselJLD (-(n : ℂ)) (w + π / 2 * I) = J2
    generalize (-1 : ℂ) ^ n = s at hs hs0 ⊢
    have hsi : s⁻¹ = s := inv_eq_of_mul_eq_one_left hs
    have hp : (π : ℂ) * (1 / π * J1 + s / π * J2) = J1 + s * J2 := by field_simp
    rw [div_eq_mul_inv, hsi]
    linear_combination (E / 2 * (π * I * J - J1)) * hs - (E / 2 * (J1 + s * J2)) * I_sq -
      (I ^ 2 * E / 2) * hp
  · push Not at hν
    have hs := (sin_mul_pi_ne_zero_iff ν).2 hν
    rw [besselKL_of_not_int hν, hankelH1L, besselYL_of_not_int hν, besselJL_shift_half, besselJL_shift_half]
    have hE := Complex.exp_ne_zero (ν * π * I / 2)
    have key : cexp (ν * π * I / 2) * cexp (ν * π * I / 2) * (cos (ν * π) - I * sin (ν * π)) = 1 := by
      rw [← Complex.exp_add, show ν * π * I / 2 + ν * π * I / 2 = ν * π * I by ring, exp_mul_I]
      linear_combination sin_sq_add_cos_sq (ν * π) - sin (ν * π) ^ 2 * I_sq
    rw [show -ν * π * I / 2 = -(ν * π * I / 2) by ring, Complex.exp_neg]
    generalize cexp (ν * π * I / 2) = E at hE key ⊢
    generalize sin (ν * π) = s at hs key ⊢
    generalize cos (ν * π) = c at key ⊢
    field_simp
    linear_combination besselIL ν w * key + (besselIL (-ν) w - E * E * besselIL ν w * c) * I_sq

theorem differentiable_besselKL (ν : ℂ) : Differentiable ℂ (besselKL ν) := by
  have e : besselKL ν = fun w => π * I / 2 * cexp (ν * π * I / 2) * hankelH1L ν (w + π / 2 * I) :=
    funext (besselKL_eq_hankel ν)
  rw [e]
  have h : Differentiable ℂ (hankelH1L ν) :=
    (differentiable_besselJL ν).add ((differentiable_besselYL ν).const_mul I)
  exact (h.comp (by fun_prop : Differentiable ℂ fun w : ℂ => w + π / 2 * I)).const_mul _

/-- **§10.25(ii)**: `K_ν` is analytic in the cut plane. -/
theorem besselK_analytic (ν : ℂ) : AnalyticOnNhd ℂ (besselK ν) slitPlane := by
  refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_slitPlane
  have h : DifferentiableAt ℂ (fun z => besselKL ν (log z)) z :=
    DifferentiableAt.comp (g := besselKL ν) z (differentiable_besselKL ν _) (differentiableAt_log hz)
  refine (h.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [isOpen_slitPlane.mem_nhds hz] with y hy
  exact (besselKL_log ν (slitPlane_ne_zero hy)).symm

/-- **DLMF 10.25.1** for `K_ν`. -/
theorem isModBesselSol_besselK (ν : ℂ) : IsModBesselSol ν slitPlane (besselK ν) := by
  have h1 := dlmf_10_25_1_of_bessel ((isODESolution_hankelH1 ν).linearCombo isOpen_slitPlane
    (isODESolution_hankelH1 ν) (π * I / 2 * cexp (ν * π * I / 2)) 0) I_sq
  refine isModBesselSol_ext (besselK_analytic ν).differentiableOn
    (h1.mono fun z hz => I_mul_mem_slit hz) fun z hz => ?_
  rw [zero_mul, add_zero, besselK_eq_hankelH1 ν hz]

/-- **DLMF 10.25.1**: `z²w″ + zw′ − (z² + ν²)w = 0` for `w = I_ν`, `K_ν`, in the cut plane. -/
theorem dlmf_10_25_1 (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ 2 * deriv (deriv (besselI ν)) z + z * deriv (besselI ν) z - (z ^ 2 + ν ^ 2) * besselI ν z = 0 ∧
    z ^ 2 * deriv (deriv (besselK ν)) z + z * deriv (besselK ν) z - (z ^ 2 + ν ^ 2) * besselK ν z = 0 :=
  ⟨(isModBesselSol_besselI ν).eq hz (slitPlane_ne_zero hz),
    (isModBesselSol_besselK ν).eq hz (slitPlane_ne_zero hz)⟩

/-! ### Entire in `ν` -/

/-- `G(ν)/sin νπ` is entire if `G` is entire and vanishes at the integers. -/
theorem entire_div_sin {G F : ℂ → ℂ} (hG : Differentiable ℂ G) (h0 : ∀ n : ℤ, G n = 0)
    (hF : ∀ ν : ℂ, (∀ n : ℤ, ν ≠ n) → F ν = G ν / sin (ν * π))
    (hFn : ∀ n : ℤ, F n = deriv G n / (cos (n * π) * π)) : Differentiable ℂ F := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hsd : Differentiable ℂ fun ν : ℂ => sin (ν * π) := by fun_prop
  intro ν₀
  by_cases hν : ∃ n : ℤ, ν₀ = n
  · obtain ⟨n, rfl⟩ := hν
    have hB : ball (n : ℂ) 1 ∈ 𝓝 (n : ℂ) := ball_mem_nhds _ one_pos
    have hds : deriv (fun ν : ℂ => sin (ν * π)) n = cos (n * π) * π := by
      have : HasDerivAt (fun ν : ℂ => sin (ν * π)) (cos (n * π) * π) n := by
        simpa using ((hasDerivAt_id (n : ℂ)).mul_const (π : ℂ)).csin
      exact this.deriv
    have hs0 : sin ((n : ℂ) * π) = 0 := Complex.sin_int_mul_pi n
    have hc : cos ((n : ℂ) * π) * π ≠ 0 := by
      refine mul_ne_zero (fun h => ?_) hπ
      have := Complex.sin_sq_add_cos_sq ((n : ℂ) * π)
      rw [h, hs0] at this; norm_num at this
    have d1 := ((Complex.differentiableOn_dslope hB).2 hG.differentiableOn).differentiableAt hB
    have d2 := ((Complex.differentiableOn_dslope hB).2 hsd.differentiableOn).differentiableAt hB
    refine (d1.div d2 (by rw [dslope_same, hds]; exact hc)).congr_of_eventuallyEq ?_
    filter_upwards [hB] with ν hb
    simp only [Pi.div_apply]
    by_cases he : ν = n
    · rw [he, dslope_same, dslope_same, hds, hFn]
    · have hni : ∀ m : ℤ, ν ≠ m := fun m e => he (by
        rw [mem_ball_iff_norm, e, ← Int.cast_sub, Complex.norm_intCast] at hb
        have h2 : |m - n| < 1 := by exact_mod_cast hb
        have h3 : m = n := by have := abs_lt.1 h2; omega
        rw [e, h3])
      rw [dslope_of_ne _ he, dslope_of_ne _ he, slope_def_field, slope_def_field, h0, hs0, sub_zero, sub_zero,
        div_div_div_cancel_right₀ (sub_ne_zero.2 he), hF ν hni]
  · push Not at hν
    have hs := (sin_mul_pi_ne_zero_iff ν₀).2 hν
    refine ((hG ν₀).div (hsd ν₀) hs).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ne_fun hsd.continuous continuous_const).mem_nhds hs] with ν h
    exact hF ν ((sin_mul_pi_ne_zero_iff ν).1 h)

/-- **§10.25(ii)**: each branch of `K_ν(z)` is entire in `ν`. -/
theorem besselKL_entire_nu (w : ℂ) : Differentiable ℂ fun ν => besselKL ν w := by
  have hd : Differentiable ℂ fun μ => besselIL (-μ) w - besselIL μ w :=
    ((besselIL_entire_nu w).comp differentiable_neg).sub (besselIL_entire_nu w)
  refine entire_div_sin (G := fun μ => π / 2 * (besselIL (-μ) w - besselIL μ w)) (hd.const_mul _)
    (fun n => by beta_reduce; rw [besselIL_neg_int, sub_self, mul_zero])
    (fun ν hν => besselKL_of_not_int hν w) fun n => ?_
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [besselKL_int, deriv_const_mul _ (hd _)]
  field_simp

/-- `K_ν(z)` is entire in `ν` for fixed `z ≠ 0` (principal branch). -/
theorem besselK_entire_nu {z : ℂ} (hz : z ≠ 0) : Differentiable ℂ fun ν => besselK ν z := by
  have e : (fun ν => besselK ν z) = fun ν => besselKL ν (log z) := funext fun ν => (besselKL_log ν hz).symm
  rw [e]; exact besselKL_entire_nu _

/-! ### The cut -/

theorem besselIL_log_ofReal (ν : ℂ) {x : ℝ} (hx : 0 < x) : besselIL ν (Real.log x) = besselI ν x := by
  rw [ofReal_log hx.le, besselIL_log _ (ofReal_ne_zero.2 hx.ne')]

theorem besselIL_shift_one (ν w : ℂ) :
    besselIL ν (w + π * I) = cexp (ν * π * I) * besselIL ν w ∧
    besselIL ν (w - π * I) = cexp (-(ν * π * I)) * besselIL ν w := by
  have h1 := besselIL_shift ν w 1
  have h2 := besselIL_shift ν w (-1)
  push_cast at h1 h2
  constructor
  · rw [show w + π * I = w + 1 * π * I by ring, h1, one_mul]
  · rw [show w - π * I = w + -1 * π * I by ring, h2]; congr 2; ring

/-- The two values of `I_ν` on the cut: `e^{±νπi}I_ν(x)`. -/
theorem besselI_cut (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    Tendsto (besselI ν) (𝓝[{z | 0 ≤ z.im}] (-(x : ℂ))) (𝓝 (cexp (ν * π * I) * besselI ν x)) ∧
    Tendsto (besselI ν) (𝓝[{z | z.im < 0}] (-(x : ℂ))) (𝓝 (cexp (-(ν * π * I)) * besselI ν x)) := by
  have h := tendsto_cut_of_log (differentiable_besselIL ν).continuous
    (fun z hz => (besselIL_log ν hz).symm) hx
  rwa [(besselIL_shift_one ν _).1, (besselIL_shift_one ν _).2, besselIL_log_ofReal ν hx] at h

/-- `I_ν`, `ν ∉ ℤ`, is discontinuous across the cut where `I_ν(x) ≠ 0`. -/
theorem besselI_not_continuousAt_cut {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) {x : ℝ} (hx : 0 < x)
    (hI : besselI ν x ≠ 0) : ¬ ContinuousAt (besselI ν) (-(x : ℂ)) := by
  refine not_continuousAt_of_cut (a := cexp (ν * π * I) * besselI ν x) ?_ (besselI_cut ν hx).2 fun h => ?_
  · rw [← besselIL_log _ (by simpa using hx.ne'), log_neg_ofReal hx, (besselIL_shift_one ν _).1,
      besselIL_log_ofReal ν hx]
  · have h1 := mul_right_cancel₀ hI h
    refine (sin_mul_pi_ne_zero_iff ν).2 hν ?_
    rw [Complex.sin, neg_mul, h1, sub_self, zero_mul, zero_div]

/-- The jump of `K_ν`: `K_ν(ze^{πi}) − K_ν(ze^{−πi}) = −πi(I_ν(z) + I_{−ν}(z))`. -/
theorem besselKL_jump (ν w : ℂ) : besselKL ν (w + π * I) - besselKL ν (w - π * I) =
    -(π * I) * (besselIL ν w + besselIL (-ν) w) := by
  by_cases hν : ∃ n : ℤ, ν = n
  · obtain ⟨n, rfl⟩ := hν
    have a1 := dlmf_10_11_1 (n : ℂ) (w + π / 2 * I) 1
    have a2 := dlmf_10_11_1 (n : ℂ) (w + π / 2 * I) (-1)
    have b1 := dlmf_10_11_6 n (w + π / 2 * I) 1
    have b2 := dlmf_10_11_6 n (w + π / 2 * I) (-1)
    rw [cexp_int_mul_int_pi_I] at a1 a2
    rw [show (-1 : ℤ) * n = -n by ring, neg_one_zpow_neg'] at a2 b2
    rw [one_mul] at a1 b1
    push_cast at a1 a2 b1 b2
    rw [show w + π / 2 * I + 1 * π * I = w + π * I + π / 2 * I by ring] at a1 b1
    rw [show w + π / 2 * I + -1 * π * I = w - π * I + π / 2 * I by ring] at a2 b2
    rw [besselKL_eq_hankel, besselKL_eq_hankel, hankelH1L, hankelH1L, a1, a2, b1, b2, besselJL_shift_half,
      besselIL_neg_int]
    have hE : cexp ((n : ℂ) * π * I / 2) * cexp ((n : ℂ) * π * I / 2) = (-1) ^ n := by
      rw [← Complex.exp_add, ← cexp_int_mul_pi_I]; congr 1; ring
    have hs := neg_one_zpow_sq n
    linear_combination (2 * π * I ^ 3 * (-1) ^ n * besselIL n w) * hE +
      (2 * π * I ^ 3 * besselIL n w) * hs + (2 * π * I * besselIL n w) * I_sq
  · push Not at hν
    have hs := (sin_mul_pi_ne_zero_iff ν).2 hν
    rw [besselKL_of_not_int hν, besselKL_of_not_int hν, (besselIL_shift_one ν _).1, (besselIL_shift_one ν _).2,
      (besselIL_shift_one (-ν) _).1, (besselIL_shift_one (-ν) _).2,
      show -(-ν * π * I) = ν * π * I by ring, show -ν * π * I = -(ν * π) * I by ring,
      show -(ν * π * I) = -(ν * π) * I by ring, exp_mul_I, exp_mul_I, cos_neg, sin_neg]
    generalize sin (ν * π) = s at hs ⊢
    field_simp
    ring

/-- The two values of `K_ν` on the cut. -/
theorem besselK_cut (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    Tendsto (besselK ν) (𝓝[{z | 0 ≤ z.im}] (-(x : ℂ))) (𝓝 (besselKL ν (Real.log x + π * I))) ∧
    Tendsto (besselK ν) (𝓝[{z | z.im < 0}] (-(x : ℂ))) (𝓝 (besselKL ν (Real.log x - π * I))) :=
  tendsto_cut_of_log (differentiable_besselKL ν).continuous (fun _ hz => (besselKL_log ν hz).symm) hx

theorem besselK_not_continuousAt_cut (ν : ℂ) {x : ℝ} (hx : 0 < x)
    (h : besselI ν x + besselI (-ν) x ≠ 0) : ¬ ContinuousAt (besselK ν) (-(x : ℂ)) := by
  refine not_continuousAt_of_cut (a := besselKL ν (Real.log x + π * I)) ?_ (besselK_cut ν hx).2 fun h1 => ?_
  · rw [← besselKL_log _ (by simpa using hx.ne'), log_neg_ofReal hx]
  · have h2 := besselKL_jump ν (Real.log x)
    rw [h1, sub_self, besselIL_log_ofReal ν hx, besselIL_log_ofReal (-ν) hx] at h2
    exact mul_ne_zero (neg_ne_zero.2 (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero)) h h2.symm

/-- **§10.25(ii)**: "`K_ν(z)` has a branch point at `z = 0` for all `ν`": the principal branch is
discontinuous at points of the cut arbitrarily near `0`. -/
theorem besselK_branch_point (ν : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ Ioo 0 ε, ¬ ContinuousAt (besselK ν) (-(x : ℂ)) := by
  by_contra hcon
  push Not at hcon
  have h0 : ∀ x ∈ Ioo 0 ε, besselI ν x + besselI (-ν) x = 0 := fun x hx => by
    by_contra h; exact besselK_not_continuousAt_cut ν hx.1 h (hcon x hx)
  -- the sum vanishes on the whole surface
  have hd : Differentiable ℂ fun w => besselIL ν w + besselIL (-ν) w :=
    (differentiable_besselIL ν).add (differentiable_besselIL (-ν))
  have h1 : ∀ w, besselIL ν w + besselIL (-ν) w = 0 := by
    set a := Real.log ε with ha
    have hT : Tendsto (fun t : ℝ => ((a - 1 - t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] ((a - 1 : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun t : ℝ => ((a - 1 - t : ℝ) : ℂ) := by fun_prop
        have h2 := this.tendsto 0
        rw [sub_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [mem_compl_iff, mem_singleton_iff, ofReal_inj]
        have : (0 : ℝ) < t := ht
        linarith
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, besselIL ν ((a - 1 - t : ℝ) : ℂ) + besselIL (-ν) ((a - 1 - t : ℝ) : ℂ) = 0 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : (0 : ℝ) < t := ht
      have hp := Real.exp_pos (a - 1 - t)
      have h2 := h0 (Real.exp (a - 1 - t)) ⟨hp, by
        rw [← Real.exp_log hε, ← ha]; exact Real.exp_lt_exp.2 (by linarith)⟩
      rwa [← besselIL_log_ofReal ν hp, ← besselIL_log_ofReal (-ν) hp, Real.log_exp] at h2
    have := (hd.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (mem_univ ((a - 1 : ℝ) : ℂ)) (hT.frequently hev.frequently)
    exact fun w => this (mem_univ w)
  -- hence `I_ν = 0`
  have h2 : ∀ w, besselIL ν w = 0 := fun w => by
    by_cases hν : ∃ n : ℤ, ν = n
    · obtain ⟨n, rfl⟩ := hν
      have := h1 w
      rw [besselIL_neg_int, ← two_mul] at this
      exact (mul_eq_zero.1 this).resolve_left two_ne_zero
    · push Not at hν
      have hs := (sin_mul_pi_ne_zero_iff ν).2 hν
      have a1 := h1 (w + π * I)
      rw [(besselIL_shift_one ν _).1, (besselIL_shift_one (-ν) _).1,
        show -ν * π * I = -(ν * π) * I by ring, exp_mul_I, exp_mul_I, cos_neg, sin_neg] at a1
      have a2 : (2 * I * sin (ν * π)) * besselIL ν w = 0 := by
        linear_combination a1 - (cos (ν * π) - sin (ν * π) * I) * h1 w
      exact (mul_eq_zero.1 a2).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hs)
  have h3 : ∀ z : ℂ, z ≠ 0 → besselJ ν z = 0 := fun z hz => by
    rw [← besselJL_log ν hz, show log z = log z - π / 2 * I + π / 2 * I by ring, besselJL_shift_half, h2,
      mul_zero]
  have h4 := (dlmf_10_5_2 ν one_mem_slitPlane).2
  have h5 : besselJ ν =ᶠ[𝓝 1] fun _ => 0 := by
    filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with z hz using h3 z hz
  rw [wronskian, h5.deriv_eq, h3 1 one_ne_zero, deriv_const, zero_mul, mul_zero, sub_zero, mul_one] at h4
  exact div_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) h4.symm

/-! ### Real values -/

/-- `I_ν(x) = (½x)^ν∑(¼x²)^k/(k!Γ(ν+k+1))` in real terms, `ν` real, `x > 0`. -/
theorem besselI_ofReal (ν : ℝ) {x : ℝ} (hx : 0 < x) : besselI ν x =
    (((1 / 2 * x) ^ ν * ∑' k : ℕ, (x ^ 2 / 4) ^ k / (k ! * Real.Gamma (ν + k + 1)) : ℝ) : ℂ) := by
  have h : (0 : ℝ) ≤ 1 / 2 * x := by positivity
  rw [besselI_eq_mul_besselE, besselE_eq_qser, qser, mul_comm I, besselE_imag_eq, ofReal_mul, ofReal_cpow h]
  push_cast; rfl

/-- **§10.25(ii)**: `I_ν(x)`, `K_ν(x)` are real for real `ν`, `x > 0`. -/
theorem besselI_besselK_ofReal_im (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    (besselI ν x).im = 0 ∧ (besselK ν x).im = 0 := by
  constructor
  · rw [besselI_ofReal ν hx, ofReal_im]
  · rw [norm_besselK_real ν x hx, ofReal_im]

/-- `I_ν(x) > 0` for `ν > −1`, `x > 0`. -/
theorem besselI_pos {ν : ℝ} (hν : -1 < ν) {x : ℝ} (hx : 0 < x) : 0 < (besselI ν x).re := by
  rw [besselI_ofReal ν hx, ofReal_re]
  have := besselE_imag_pos hν x
  positivity

/-! ### 10.25.3 -/

theorem sqrt_two_div_pi_mul : ((√(2 / π) : ℝ) : ℂ) * (π / 2) = ((√(π / 2) : ℝ) : ℂ) := by
  have hπ := Real.pi_pos
  have h : √(2 / π) * (π / 2) = √(π / 2) := by
    rw [show (2 / π : ℝ) = (π / 2)⁻¹ by rw [inv_div], Real.sqrt_inv]
    have h1 := Real.mul_self_sqrt (show (0 : ℝ) ≤ π / 2 by positivity)
    have h2 : √(π / 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    field_simp
    nlinarith
  rw [← h]; push_cast; ring

/-- `K_ν(z)·(2z/π)^{1/2}e^z = ` the normalized `H^{(1)}_ν` at `ze^{½πi}`. -/
theorem besselKL_norm_eq (ν w : ℂ) : ((√(2 / π) : ℝ) : ℂ) * cexp (w / 2) * cexp (cexp w) * besselKL ν w =
    hankNorm1L ν (w + π / 2 * I) := by
  rw [besselKL_eq_hankel, hankNorm1L, exp_add_half_pi_I, hankelOmega, ← sqrt_two_div_pi_mul]
  have e1 : cexp ((w + π / 2 * I) / 2) * cexp (-(I * (I * cexp w - ν * π / 2 - π / 4))) =
      cexp (w / 2) * cexp (cexp w) * (I * cexp (ν * π * I / 2)) := by
    have e2 : cexp ((w + π / 2 * I) / 2) * cexp (-(I * (I * cexp w - ν * π / 2 - π / 4))) =
        cexp (w / 2) * cexp (cexp w) * (cexp (π / 2 * I) * cexp (ν * π * I / 2)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      linear_combination (-cexp w) * I_sq
    rw [e2, Complex.exp_pi_div_two_mul_I]
  linear_combination (-(((√(2 / π) : ℝ) : ℂ) * (π / 2) * hankelH1L ν (w + π / 2 * I))) * e1

/-- **DLMF 10.25.3**: `K_ν(z) ∼ (π/(2z))^{1/2}e^{−z}` as `z → ∞` in `|ph z| ≤ 3π/2 − δ` (`z = e^w` on the
logarithmic surface), with relative error `O(1/z)`. -/
theorem dlmf_10_25_3 (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) :
    ∃ C R : ℝ, ∀ w : ℂ, |w.im| ≤ 3 * π / 2 - δ → R ≤ w.re →
      ‖((√(2 / π) : ℝ) : ℂ) * cexp (w / 2) * cexp (cexp w) * besselKL ν w - 1‖ ≤ C * Real.exp (-w.re) := by
  obtain ⟨C, R, h⟩ := dlmf_10_2_5 ν hδ hδ'
  refine ⟨C, R, fun w h1 h2 => ?_⟩
  have h3 := abs_le.1 h1
  have e1 : (w + π / 2 * I).im = w.im + π / 2 := by simp
  have e2 : (w + π / 2 * I).re = w.re := by simp
  have h4 := h (w + π / 2 * I) (by rw [e1]; linarith) (by rw [e1]; linarith) (by rw [e2]; exact h2)
  rwa [e2, ← besselKL_norm_eq] at h4

/-- 10.25.3 for the principal branch: `K_ν(z)·(2/π)^{1/2}z^{1/2}e^z → 1` as `z → ∞` in any manner. -/
theorem dlmf_10_25_3_principal (ν : ℂ) :
    Tendsto (fun z : ℂ => ((√(2 / π) : ℝ) : ℂ) * z ^ (1 / 2 : ℂ) * cexp z * besselK ν z)
      (Bornology.cobounded ℂ) (𝓝 1) := by
  have hπ := Real.pi_pos
  obtain ⟨C, R, h⟩ := dlmf_10_25_3 ν (δ := π / 2) (by positivity) le_rfl
  have hn : Tendsto (fun z : ℂ => ‖z‖) (Bornology.cobounded ℂ) atTop := tendsto_norm_cobounded_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun z : ℂ => C * ‖z‖⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hn).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [hn.eventually_gt_atTop 0, hn.eventually_ge_atTop (Real.exp R)] with z hz hzR
  have hz0 : z ≠ 0 := norm_pos_iff.1 hz
  have h1 := h (log z) (by rw [log_im]; have := abs_arg_le_pi z; linarith)
    (by rw [log_re, ← Real.log_exp R]; exact Real.log_le_log (Real.exp_pos R) hzR)
  rw [besselKL_log ν hz0, Complex.exp_log hz0, log_re, Real.exp_neg, Real.exp_log hz,
    show log z / 2 = log z * (1 / 2) by ring, ← cpow_def_of_ne_zero hz0] at h1
  exact h1

/-- `H^{(2)}_ν(ix)` grows like `e^x`. -/
theorem tendsto_hankelH2_I_mul (ν : ℂ) : Tendsto (fun x : ℝ =>
    ((√(π / 2) : ℝ) : ℂ) * cexp (-(ν * π * I / 2)) * ((√x : ℝ) : ℂ) * cexp (-(x : ℂ)) *
      hankelH2 ν (I * x)) atTop (𝓝 1) := by
  have hπ := Real.pi_pos
  obtain ⟨C, R, h⟩ := dlmf_10_2_6 ν (δ := π / 2) (by positivity) le_rfl
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun x : ℝ => C * x⁻¹) atTop (𝓝 0) := by simpa using tendsto_inv_atTop_zero.const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (Real.exp R)] with x hx hxR
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hxs : 0 < √x := Real.sqrt_pos.2 hx
  have h1 := h ((Real.log x : ℂ) + π / 2 * I) (by simp; linarith) (by simp; linarith)
    (by simp; rw [← Real.log_exp R]; exact Real.log_le_log (Real.exp_pos R) hxR)
  have ex : cexp (Real.log x : ℂ) = x := by rw [← ofReal_exp, Real.exp_log hx]
  have el : (Real.log x : ℂ) + π / 2 * I = log (I * x) := by
    rw [mul_comm I, log_ofReal_mul hx I_ne_zero, log_I]
  have e2 : cexp ((Real.log x : ℂ) / 2) = ((√x : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, ofReal_exp]; congr 1; push_cast; ring
  have e3 : hankNorm2L ν ((Real.log x : ℂ) + π / 2 * I) = ((√(π / 2) : ℝ) : ℂ) * cexp (-(ν * π * I / 2)) *
      ((√x : ℝ) : ℂ) * cexp (-(x : ℂ)) * hankelH2 ν (I * x) := by
    rw [hankNorm2L, exp_add_half_pi_I, ex]
    rw [el, hankelH2L_log ν (mul_ne_zero I_ne_zero hxc), ← el, hankelOmega, ← e2]
    have e4 : cexp (((Real.log x : ℂ) + π / 2 * I) / 2) * cexp (I * (I * x - ν * π / 2 - π / 4)) =
        cexp (-(ν * π * I / 2)) * cexp ((Real.log x : ℂ) / 2) * cexp (-(x : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      linear_combination (x : ℂ) * I_sq
    linear_combination (((√(π / 2) : ℝ) : ℂ) * hankelH2 ν (I * x)) * e4
  rw [e3] at h1
  refine h1.trans (le_of_eq ?_)
  simp [Real.exp_neg, Real.exp_log hx]

/-- **§10.25(ii)**: 10.25.3 determines `K_ν`: a solution `w` of 10.25.1 in the cut plane with
`w(x) ∼ (π/(2x))^{1/2}e^{−x}` as `x → +∞` equals `K_ν`. -/
theorem dlmf_10_25_3_unique {ν : ℂ} {w : ℂ → ℂ} (hw : IsModBesselSol ν slitPlane w)
    (h : Tendsto (fun x : ℝ => ((√(2 / π) : ℝ) : ℂ) * ((√x : ℝ) : ℂ) * cexp x * w x) atTop (𝓝 1)) :
    EqOn w (besselK ν) slitPlane := by
  have hB : ball (1 : ℂ) 1 ⊆ {z : ℂ | 0 < z.re} := fun z hz => by
    rw [mem_ball_iff_norm] at hz
    have := (abs_le.1 (abs_re_le_norm (z - 1))).1
    rw [sub_re, one_re] at this
    show 0 < z.re
    linarith
  have hslit : {z : ℂ | 0 < z.re} ⊆ slitPlane := fun z hz => mem_slitPlane_iff.2 (Or.inl hz)
  have h1D : (1 : ℂ) ∈ ball (1 : ℂ) 1 := mem_ball_self one_pos
  have s1 : IsModBesselSol ν {z | 0 < z.re} fun z => hankelH1 ν (I * z) :=
    (dlmf_10_25_1_of_bessel (isODESolution_hankelH1 ν) I_sq).mono fun z hz => I_mul_mem_slit hz
  have s2 : IsModBesselSol ν {z | 0 < z.re} fun z => hankelH2 ν (I * z) :=
    (dlmf_10_25_1_of_bessel (isODESolution_hankelH2 ν) I_sq).mono fun z hz => I_mul_mem_slit hz
  have hW : wronskian (fun z => hankelH1 ν (I * z)) (fun z => hankelH2 ν (I * z)) 1 ≠ 0 := by
    have hs : I * 1 ∈ slitPlane := I_mul_mem_slit (by simp)
    have h3 : HasDerivAt (fun z : ℂ => I * z) I 1 := by simpa using (hasDerivAt_id (1 : ℂ)).const_mul I
    have d1 := (((isODESolution_hankelH1 ν).hasDerivAt isOpen_slitPlane hs).1.comp (1 : ℂ) h3).deriv
    have d2 := (((isODESolution_hankelH2 ν).hasDerivAt isOpen_slitPlane hs).1.comp (1 : ℂ) h3).deriv
    simp only [Function.comp_def] at d1 d2
    have h4 := (dlmf_10_5_5 ν hs).2
    rw [wronskian] at h4
    have e : wronskian (fun z => hankelH1 ν (I * z)) (fun z => hankelH2 ν (I * z)) 1 =
        I * (-4 * I / (π * (I * 1))) := by
      rw [wronskian, d1, d2, ← h4]; ring
    rw [e]
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    exact mul_ne_zero I_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) I_ne_zero)
      (mul_ne_zero hπ (mul_ne_zero I_ne_zero one_ne_zero)))
  have hz0 : ∀ z ∈ ball (1 : ℂ) 1, z ≠ 0 := fun z hz => slitPlane_ne_zero (hslit (hB hz))
  have hf : DifferentiableOn ℂ (fun z : ℂ => 1 / z) (ball 1 1) := fun z hz =>
    ((differentiableAt_const _).div differentiableAt_id (hz0 z hz)).differentiableWithinAt
  have hg : DifferentiableOn ℂ (fun z : ℂ => -(1 + ν ^ 2 / z ^ 2)) (ball 1 1) := fun z hz => by
    have hq : DifferentiableAt ℂ (fun z : ℂ => ν ^ 2 / z ^ 2) z :=
      DifferentiableAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 2 (hz0 z hz))
    exact (hq.const_add 1).neg.differentiableWithinAt
  obtain ⟨a, b, hab⟩ := (isFundamentalPair_of_wronskian_ne_zero (isSCDomain_ball 1 one_pos) hf hg h1D
    (s1.mono hB) (s2.mono hB) hW).2.2 w (hw.mono (hB.trans hslit))
  -- on the right half-plane
  have hH : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hHc : IsPreconnected {z : ℂ | 0 < z.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have hcomb : EqOn w (fun z => a * hankelH1 ν (I * z) + b * hankelH2 ν (I * z)) {z | 0 < z.re} := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      ((hw.1.mono hslit).analyticOnNhd hH)
      (((s1.1.const_mul a).add (s2.1.const_mul b)).analyticOnNhd hH) hHc (hB h1D) ?_
    filter_upwards [isOpen_ball.mem_nhds h1D] with z hz using hab z hz
  -- the growing part is absent
  have hcob : Tendsto (fun x : ℝ => (x : ℂ)) atTop (Bornology.cobounded ℂ) :=
    tendsto_norm_atTop_iff_cobounded.1 (tendsto_abs_atTop_atTop.congr fun x => by
      rw [norm_real, Real.norm_eq_abs])
  have hK := (dlmf_10_25_3_principal ν).comp hcob
  have hK' : Tendsto (fun x : ℝ => ((√(2 / π) : ℝ) : ℂ) * ((√x : ℝ) : ℂ) * cexp x * besselK ν x) atTop (𝓝 1) := by
    refine hK.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have : (x : ℂ) ^ (1 / 2 : ℂ) = ((√x : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, ofReal_cpow hx.le]; push_cast; rfl
    simp only [Function.comp_apply, this]
  set c := π * I / 2 * cexp (ν * π * I / 2) with hc
  have hc0 : c ≠ 0 := mul_ne_zero (div_ne_zero (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero)
    two_ne_zero) (Complex.exp_ne_zero _)
  have hcomb2 : ∀ z : ℂ, 0 < z.re → w z = a / c * besselK ν z + b * hankelH2 ν (I * z) := fun z hz => by
    rw [hcomb hz, besselK_eq_hankelH1 ν hz, ← hc]; field_simp
  have hκ2 := tendsto_hankelH2_I_mul ν
  set κ := ((√(π / 2) : ℝ) : ℂ) * cexp (-(ν * π * I / 2)) with hκ
  have hb : b = 0 := by
    have hdec : Tendsto (fun x : ℝ => cexp (-(2 * x : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.exp (-(2 * x))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)
      have := (continuous_ofReal.tendsto 0).comp h1
      rw [ofReal_zero] at this
      exact this.congr fun x => by simp only [Function.comp_apply]; push_cast; rfl
    have h1 := (((h.sub (hK'.const_mul (a / c))).mul hdec).const_mul κ)
    rw [mul_zero, mul_zero] at h1
    have h2 := hκ2.const_mul (((√(2 / π) : ℝ) : ℂ) * b)
    have h3 := tendsto_nhds_unique (h1.congr' ?_) h2
    · rw [mul_one] at h3
      exact (mul_eq_zero.1 h3.symm).resolve_left
        (ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne')
    · filter_upwards [eventually_gt_atTop 0] with x hx
      rw [hcomb2 x (by simpa using hx)]
      have e : cexp (x : ℂ) * cexp (-(2 * x : ℝ)) = cexp (-(x : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination (κ * ((√(2 / π) : ℝ) : ℂ) * ((√x : ℝ) : ℂ) * b * hankelH2 ν (I * x)) * e
  have ha : a / c = 1 := by
    have h1 := hK'.const_mul (a / c)
    rw [mul_one] at h1
    refine tendsto_nhds_unique h1 (h.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [hcomb2 x (by simpa using hx), hb]; ring
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hw.1.analyticOnNhd isOpen_slitPlane)
    (besselK_analytic ν) isPreconnected_slitPlane' one_mem_slitPlane ?_
  filter_upwards [hH.mem_nhds (hB h1D)] with z hz
  rw [hcomb2 z hz, ha, hb]; ring

/-! ### `𝒵_ν` -/

/-- `𝒵_ν = A I_ν + B e^{νπi}K_ν` (§10.25(ii)). -/
noncomputable def modBesselZ (A B ν z : ℂ) : ℂ := A * besselI ν z + B * (cexp (ν * π * I) * besselK ν z)

theorem isModBesselSol_modBesselZ (A B ν : ℂ) : IsModBesselSol ν slitPlane (modBesselZ A B ν) := by
  have h := IsODESolution.linearCombo isOpen_slitPlane (isModBesselSol_besselI ν) (isModBesselSol_besselK ν) A
    (B * cexp (ν * π * I))
  have e : modBesselZ A B ν = fun z => A * besselI ν z + B * cexp (ν * π * I) * besselK ν z :=
    funext fun z => by rw [modBesselZ]; ring
  rw [IsModBesselSol, e]; exact h

/-! ### (i) Singularities -/

/-- `z = 0` is a regular singularity of 10.25.1. -/
theorem dlmf_10_25_1_regular (ν : ℂ) :
    IsRegularSingularity (fun z => 1 / z) (fun z => -(1 + ν ^ 2 / z ^ 2)) 0 := by
  refine ⟨fun h => (dlmf_10_2_1_regular ν).2.1.elim fun _ _ => ?_, (dlmf_10_2_1_regular ν).2.1,
    fun z => -(z ^ 2 + ν ^ 2), by fun_prop, ?_⟩
  · have ht : Tendsto (fun z : ℂ => z * (1 / z)) (𝓝[≠] 0) (𝓝 (0 * (1 / 0))) :=
      (continuousAt_id.mul h.1.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun z : ℂ => z * (1 / z)) (𝓝[≠] 0) (𝓝 1) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z (hz : z ≠ 0) => by field_simp)
    have := tendsto_nhds_unique ht h1
    norm_num at this
  · filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
    field_simp; ring

/-- At `z = 0` the indices are `±ν`. -/
theorem dlmf_10_25_1_indices (ν : ℂ) :
    ∃ fc gc : ℕ → ℂ, FrobeniusData (fun z => 1 / z) (fun z => -(1 + ν ^ 2 / z ^ 2)) 0 1 fc gc ∧
      ∀ α, indicial fc gc α = (α - ν) * (α + ν) := by
  set fc : ℕ → ℂ := fun s => if s = 0 then 1 else 0
  set gc : ℕ → ℂ := fun s => if s = 0 then -ν ^ 2 else if s = 2 then -1 else 0
  have hf : ∀ z : ℂ, ∀ s ∉ ({0} : Finset ℕ), fc s * (z - 0) ^ s = 0 := fun z s hs => by
    simp only [Finset.mem_singleton] at hs; simp [fc, hs]
  have hg : ∀ z : ℂ, ∀ s ∉ ({0, 2} : Finset ℕ), gc s * (z - 0) ^ s = 0 := fun z s hs => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs; simp [gc, hs.1, hs.2]
  refine ⟨fc, gc, ⟨one_pos, fun z _ => ?_, fun z _ => ?_, fun z _ hz => ?_, fun z _ hz => ?_⟩,
    fun α => ?_⟩
  · exact summable_of_ne_finset_zero (s := {0}) fun s hs => by rw [hf z s hs, norm_zero]
  · exact summable_of_ne_finset_zero (s := {0, 2}) fun s hs => by rw [hg z s hs, norm_zero]
  · rw [tsum_eq_sum (s := {0}) (hf z)]
    simp [fc]
  · rw [tsum_eq_sum (s := {0, 2}) (hg z), Finset.sum_pair (by norm_num)]
    simp only [gc, sub_zero, pow_zero, mul_one, ↓reduceIte, OfNat.ofNat_ne_zero]
    field_simp
    ring
  · simp only [indicial, fc, gc, ↓reduceIte]; ring

/-- `z = ∞` is an irregular singularity of rank `1` of 10.25.1. -/
theorem dlmf_10_25_1_infinity (ν : ℂ) :
    HasRank (infinityF fun z => 1 / z) (infinityG fun z => -(1 + ν ^ 2 / z ^ 2)) 0 1 ∧
      IsIrregularSingularity (infinityF fun z => 1 / z)
        (infinityG fun z => -(1 + ν ^ 2 / z ^ 2)) 0 := by
  set fc : ℕ → ℂ := fun s => if s = 1 then 1 else 0
  set gc : ℕ → ℂ := fun s => if s = 0 then -1 else if s = 2 then -ν ^ 2 else 0
  have hf : ∀ s ∉ ({1} : Finset ℕ), fc s = 0 := fun s hs => by
    simp only [Finset.mem_singleton] at hs; simp [fc, hs]
  have hg : ∀ s ∉ ({0, 2} : Finset ℕ), gc s = 0 := fun s hs => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs; simp [gc, hs.1, hs.2]
  have D : RankOneData (fun z => 1 / z) (fun z => -(1 + ν ^ 2 / z ^ 2)) 1 fc gc := by
    refine ⟨one_pos, hasRadiusGE_of_finite _ hf _, hasRadiusGE_of_finite _ hg _,
      fun z _ => ?_, fun z _ => ?_⟩
    · rw [powerSeriesSum, tsum_eq_sum (s := {1}) fun s hs => by rw [hf s hs, zero_mul]]
      simp [fc]
    · rw [powerSeriesSum, tsum_eq_sum (s := {0, 2}) fun s hs => by rw [hg s hs, zero_mul],
        Finset.sum_pair (by norm_num)]
      simp only [gc, sub_zero, pow_zero, mul_one, ↓reduceIte, OfNat.ofNat_ne_zero]
      field_simp
      ring
  have h : fc 0 ≠ 0 ∨ gc 0 ≠ 0 ∨ gc 1 ≠ 0 := Or.inr (Or.inl (by simp [gc]))
  exact ⟨D.hasRank_one_iff.mpr h, D.isIrregularSingularity h⟩

end Azurite.DLMF
