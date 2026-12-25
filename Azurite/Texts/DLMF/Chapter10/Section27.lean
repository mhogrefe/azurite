/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section26

@[expose] public section

/-!
# DLMF §10.27: Connection Formulas (modified Bessel functions)

10.27.1 and 10.27.4 are in `Section25K`. Every other formula is proved on the logarithmic surface
(`z = e^w`; `besselIL`, `besselKL`, `besselJL`, …; suffix `L`), where it holds for all `w`, and then for
principal values. In DLMF's closed sectors the endpoints at which an argument `ze^{±½πi}` has phase `−π` are
boundary values from the other side of the cut; there the surface version applies, and the principal version
excludes them.
-/

open Complex Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-! ### Other solutions -/

/-- `I_{−ν}`, `K_{−ν}` also solve 10.25.1. -/
theorem isModBesselSol_neg (ν : ℂ) :
    IsModBesselSol ν slitPlane (besselI (-ν)) ∧ IsModBesselSol ν slitPlane (besselK (-ν)) := by
  have h1 := isModBesselSol_besselI (-ν)
  have h2 := isModBesselSol_besselK (-ν)
  rw [IsModBesselSol, neg_sq] at h1 h2
  exact ⟨h1, h2⟩

/-- **DLMF 10.27.2** on the surface. -/
theorem dlmf_10_27_2_L (ν w : ℂ) :
    besselIL (-ν) w = besselIL ν w + 2 / π * sin (ν * π) * besselKL ν w := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  by_cases hν : ∃ n : ℤ, ν = n
  · obtain ⟨n, rfl⟩ := hν
    rw [besselIL_neg_int, Complex.sin_int_mul_pi]; ring
  · push Not at hν
    have hs := (sin_mul_pi_ne_zero_iff ν).2 hν
    rw [besselKL_of_not_int hν]
    generalize sin (ν * π) = s at hs ⊢
    field_simp
    ring

/-- **DLMF 10.27.2**: `I_{−ν}(z) = I_ν(z) + (2/π)sin(νπ)K_ν(z)`. -/
theorem dlmf_10_27_2 (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    besselI (-ν) z = besselI ν z + 2 / π * sin (ν * π) * besselK ν z := by
  rw [← besselIL_log _ hz, ← besselIL_log _ hz, ← besselKL_log _ hz, dlmf_10_27_2_L]

/-- **DLMF 10.27.3** on the surface. -/
theorem dlmf_10_27_3_L (ν w : ℂ) : besselKL (-ν) w = besselKL ν w := by
  by_cases hν : ∃ n : ℤ, ν = n
  · obtain ⟨n, rfl⟩ := hν
    set F : ℂ → ℂ := fun μ => besselIL (-μ) w - besselIL μ w with hF
    have h1 : (fun μ => F (-μ)) = fun μ => -F μ := funext fun μ => by simp only [hF, neg_neg]; ring
    have h2 := deriv_comp_neg F (n : ℂ)
    rw [h1, deriv.fun_neg, neg_inj] at h2
    have h3 := besselKL_int (-n) w
    push_cast at h3
    rw [h3, besselKL_int, neg_mul, cos_neg]
    change 1 / 2 * deriv F (-(n : ℂ)) / _ = 1 / 2 * deriv F n / _
    rw [h2]
  · push Not at hν
    have hν' : ∀ n : ℤ, -ν ≠ n := fun n h => hν (-n) (by push_cast; rw [← h, neg_neg])
    rw [besselKL_of_not_int hν, besselKL_of_not_int hν', neg_neg, neg_mul, sin_neg, div_neg, ← neg_div]
    ring

/-- **DLMF 10.27.3**: `K_{−ν}(z) = K_ν(z)`. -/
theorem dlmf_10_27_3 (ν : ℂ) {z : ℂ} (hz : z ≠ 0) : besselK (-ν) z = besselK ν z := by
  rw [← besselKL_log _ hz, ← besselKL_log _ hz, dlmf_10_27_3_L]

/-- **DLMF 10.27.5** on the surface. -/
theorem dlmf_10_27_5_L (n : ℤ) (w : ℂ) : besselKL n w = (-1) ^ (n - 1) / 2 *
    (deriv (fun ν => besselIL ν w) n + deriv (fun ν => besselIL ν w) (-(n : ℂ))) := by
  have hd := besselIL_entire_nu w
  have h1 : deriv (fun μ => besselIL (-μ) w - besselIL μ w) n =
      -deriv (fun ν => besselIL ν w) (-(n : ℂ)) - deriv (fun ν => besselIL ν w) n := by
    have h2 : HasDerivAt (fun μ => besselIL (-μ) w) (deriv (fun ν => besselIL ν w) (-(n : ℂ)) * -1) n :=
      (hd (-(n : ℂ))).hasDerivAt.comp (n : ℂ) (hasDerivAt_neg (n : ℂ))
    have h3 : HasDerivAt (fun μ => besselIL (-μ) w - besselIL μ w) _ (n : ℂ) :=
      h2.sub (hd (n : ℂ)).hasDerivAt
    rw [h3.deriv]; ring
  have hs := neg_one_zpow_sq n
  have hs0 : (-1 : ℂ) ^ n ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hsi : ((-1 : ℂ) ^ n)⁻¹ = (-1) ^ n := inv_eq_of_mul_eq_one_left hs
  rw [besselKL_int, h1, cos_int_mul_pi_complex, div_eq_mul_inv, hsi, zpow_sub_one₀ (by norm_num)]
  ring

/-- **DLMF 10.27.5**, `n ∈ ℤ`:
`K_n(z) = ½(−1)^{n−1}(∂I_ν(z)/∂ν|_{ν=n} + ∂I_ν(z)/∂ν|_{ν=−n})`. -/
theorem dlmf_10_27_5 (n : ℤ) {z : ℂ} (hz : z ≠ 0) : besselK n z = (-1) ^ (n - 1) / 2 *
    (deriv (fun ν => besselI ν z) n + deriv (fun ν => besselI ν z) (-(n : ℂ))) := by
  have e : (fun ν => besselI ν z) = fun ν => besselIL ν (log z) := funext fun ν => (besselIL_log ν hz).symm
  rw [e, ← besselKL_log _ hz, dlmf_10_27_5_L]

/-- 10.27.5 is the limit of 10.27.4 as `ν → n`. -/
theorem dlmf_10_27_5_limit (n : ℤ) {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun ν => π / 2 * (besselI (-ν) z - besselI ν z) / sin (ν * π)) (𝓝[≠] (n : ℂ))
      (𝓝 ((-1) ^ (n - 1) / 2 *
        (deriv (fun ν => besselI ν z) n + deriv (fun ν => besselI ν z) (-(n : ℂ))))) := by
  rw [← dlmf_10_27_5 n hz]; exact tendsto_besselK_int n hz

/-! ### In terms of the solutions of 10.2.1, on the surface -/

/-- **DLMF 10.27.6** on the surface: `I_ν(z) = e^{∓½νπi}J_ν(ze^{±½πi})`. -/
theorem dlmf_10_27_6_L (ν w : ℂ) :
    besselIL ν w = cexp (-(ν * π * I / 2)) * besselJL ν (w + π / 2 * I) ∧
    besselIL ν w = cexp (ν * π * I / 2) * besselJL ν (w - π / 2 * I) := by
  refine ⟨besselIL_eq_JL ν w, ?_⟩
  have h := dlmf_10_11_1 ν (w + π / 2 * I) (-1)
  rw [show w + π / 2 * I + ((-1 : ℤ) : ℂ) * π * I = w - π / 2 * I by push_cast; ring] at h
  rw [h, besselIL_eq_JL, ← mul_assoc, ← Complex.exp_add]
  congr 2; push_cast; ring

theorem besselJL_eq_hankel (ν w : ℂ) : besselJL ν w = 1 / 2 * (hankelH1L ν w + hankelH2L ν w) := by
  rw [hankelH1L, hankelH2L]; ring

/-- **DLMF 10.27.7** on the surface. -/
theorem dlmf_10_27_7_L (ν w : ℂ) :
    besselIL ν w = 1 / 2 * cexp (-(ν * π * I / 2)) *
      (hankelH1L ν (w + π / 2 * I) + hankelH2L ν (w + π / 2 * I)) ∧
    besselIL ν w = 1 / 2 * cexp (ν * π * I / 2) *
      (hankelH1L ν (w - π / 2 * I) + hankelH2L ν (w - π / 2 * I)) := by
  constructor
  · rw [(dlmf_10_27_6_L ν w).1, besselJL_eq_hankel]; ring
  · rw [(dlmf_10_27_6_L ν w).2, besselJL_eq_hankel]; ring

/-- **DLMF 10.27.8** on the surface. -/
theorem dlmf_10_27_8_L (ν w : ℂ) :
    besselKL ν w = π * I / 2 * cexp (ν * π * I / 2) * hankelH1L ν (w + π / 2 * I) ∧
    besselKL ν w = -(π * I / 2 * cexp (-(ν * π * I / 2)) * hankelH2L ν (w - π / 2 * I)) := by
  refine ⟨besselKL_eq_hankel ν w, ?_⟩
  have h := (dlmf_10_11_5 ν (w + π / 2 * I)).2
  rw [show w + π / 2 * I - π * I = w - π / 2 * I by ring] at h
  have e : cexp (-(ν * π * I / 2)) * cexp (ν * π * I) = cexp (ν * π * I / 2) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [h, besselKL_eq_hankel, ← e]; ring

theorem besselKL_half_shift (ν w : ℂ) :
    cexp (-(ν * π * I / 2)) * besselKL ν (w - π / 2 * I) = π * I / 2 * hankelH1L ν w ∧
    cexp (ν * π * I / 2) * besselKL ν (w + π / 2 * I) = -(π * I / 2 * hankelH2L ν w) := by
  have hE : cexp (-(ν * π * I / 2)) * cexp (ν * π * I / 2) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  constructor
  · rw [(dlmf_10_27_8_L ν _).1, sub_add_cancel]
    linear_combination (π * I / 2 * hankelH1L ν w) * hE
  · rw [(dlmf_10_27_8_L ν _).2, add_sub_cancel_right]
    linear_combination (-(π * I / 2 * hankelH2L ν w)) * hE

/-- **DLMF 10.27.9** on the surface. -/
theorem dlmf_10_27_9_L (ν w : ℂ) : π * I * besselJL ν w =
    cexp (-(ν * π * I / 2)) * besselKL ν (w - π / 2 * I) -
      cexp (ν * π * I / 2) * besselKL ν (w + π / 2 * I) := by
  rw [(besselKL_half_shift ν w).1, (besselKL_half_shift ν w).2, besselJL_eq_hankel]; ring

/-- **DLMF 10.27.10** on the surface. -/
theorem dlmf_10_27_10_L (ν w : ℂ) : -(π * besselYL ν w) =
    cexp (-(ν * π * I / 2)) * besselKL ν (w - π / 2 * I) +
      cexp (ν * π * I / 2) * besselKL ν (w + π / 2 * I) := by
  rw [(besselKL_half_shift ν w).1, (besselKL_half_shift ν w).2, hankelH1L, hankelH2L]
  linear_combination (-(π * besselYL ν w)) * I_sq

/-- **DLMF 10.27.11** on the surface. -/
theorem dlmf_10_27_11_L (ν w : ℂ) :
    besselYL ν w = cexp ((ν + 1) * π * I / 2) * besselIL ν (w - π / 2 * I) -
      2 / π * cexp (-(ν * π * I / 2)) * besselKL ν (w - π / 2 * I) ∧
    besselYL ν w = cexp (-((ν + 1) * π * I / 2)) * besselIL ν (w + π / 2 * I) -
      2 / π * cexp (ν * π * I / 2) * besselKL ν (w + π / 2 * I) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hp : 2 / (π : ℂ) * (π * I / 2) = I := by field_simp
  have hE : cexp (-(ν * π * I / 2)) * cexp (ν * π * I / 2) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have e1 : cexp ((ν + 1) * π * I / 2) = I * cexp (ν * π * I / 2) := by
    rw [show (ν + 1) * π * I / 2 = π / 2 * I + ν * π * I / 2 by ring, Complex.exp_add,
      Complex.exp_pi_div_two_mul_I]
  have e2 : cexp (-((ν + 1) * π * I / 2)) = -I * cexp (-(ν * π * I / 2)) := by
    rw [show -((ν + 1) * π * I / 2) = -(π / 2 * I) + -(ν * π * I / 2) by ring, Complex.exp_add,
      Complex.exp_neg (π / 2 * I), Complex.exp_pi_div_two_mul_I, inv_I]
  constructor
  · rw [mul_assoc (2 / (π : ℂ)), (besselKL_half_shift ν w).1, ← mul_assoc (2 / (π : ℂ)), hp,
      (dlmf_10_27_6_L ν (w - π / 2 * I)).1, sub_add_cancel, e1, hankelH1L]
    linear_combination (-(I * besselJL ν w)) * hE + besselYL ν w * I_sq
  · rw [mul_assoc (2 / (π : ℂ)), (besselKL_half_shift ν w).2, mul_neg, ← mul_assoc (2 / (π : ℂ)), hp,
      (dlmf_10_27_6_L ν (w + π / 2 * I)).2, add_sub_cancel_right, e2, hankelH2L]
    linear_combination (I * besselJL ν w) * hE + besselYL ν w * I_sq

/-! ### Principal values -/

/-- `ln(−iz) = ln z − ½πi`, `−½π < ph z`. -/
theorem log_neg_I_mul_of_arg {z : ℂ} (hz : z ≠ 0) (h : -(π / 2) < arg z) :
    log (-I * z) = log z - π / 2 * I := by
  have h1 := arg_le_pi z
  rw [Complex.log_mul (neg_ne_zero.2 I_ne_zero) hz ⟨by rw [arg_neg_I]; linarith, by rw [arg_neg_I]; linarith⟩,
    log_neg_I]
  ring

theorem neg_I_mul_ne {z : ℂ} (hz : z ≠ 0) : -I * z ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hz

/-- **DLMF 10.27.6**, lower signs: `I_ν(z) = e^{½νπi}J_ν(−iz)`, `−½π < ph z ≤ π` (upper signs:
`besselI_eq_besselJ`). -/
theorem dlmf_10_27_6 (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (arg z ≤ π / 2 → besselI ν z = cexp (-(ν * π * I / 2)) * besselJ ν (I * z)) ∧
    (-(π / 2) < arg z → besselI ν z = cexp (ν * π * I / 2) * besselJ ν (-I * z)) :=
  ⟨besselI_eq_besselJ ν hz, fun h => by
    rw [← besselIL_log ν hz, (dlmf_10_27_6_L ν _).2, ← log_neg_I_mul_of_arg hz h,
      besselJL_log ν (neg_I_mul_ne hz)]⟩

/-- **DLMF 10.27.7**: `I_ν(z) = ½e^{∓½νπi}(H^{(1)}_ν + H^{(2)}_ν)(ze^{±½πi})`. -/
theorem dlmf_10_27_7 (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (arg z ≤ π / 2 → besselI ν z =
      1 / 2 * cexp (-(ν * π * I / 2)) * (hankelH1 ν (I * z) + hankelH2 ν (I * z))) ∧
    (-(π / 2) < arg z → besselI ν z =
      1 / 2 * cexp (ν * π * I / 2) * (hankelH1 ν (-I * z) + hankelH2 ν (-I * z))) := by
  constructor <;> intro h
  · rw [(dlmf_10_27_6 ν hz).1 h, dlmf_10_4_4_J]; ring
  · rw [(dlmf_10_27_6 ν hz).2 h, dlmf_10_4_4_J]; ring

/-- **DLMF 10.27.8**: `K_ν(z) = ½πi e^{½νπi}H^{(1)}_ν(iz)`, `−π < ph z ≤ ½π`;
`K_ν(z) = −½πi e^{−½νπi}H^{(2)}_ν(−iz)`, `−½π < ph z ≤ π`. -/
theorem dlmf_10_27_8 (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (arg z ≤ π / 2 → besselK ν z = π * I / 2 * cexp (ν * π * I / 2) * hankelH1 ν (I * z)) ∧
    (-(π / 2) < arg z →
      besselK ν z = -(π * I / 2 * cexp (-(ν * π * I / 2)) * hankelH2 ν (-I * z))) :=
  ⟨besselK_eq_hankelH1_of_arg ν hz, fun h => by
    rw [← besselKL_log ν hz, (dlmf_10_27_8_L ν _).2, ← log_neg_I_mul_of_arg hz h,
      hankelH2L_log ν (neg_I_mul_ne hz)]⟩

/-- **DLMF 10.27.9**: `πiJ_ν(z) = e^{−½νπi}K_ν(−iz) − e^{½νπi}K_ν(iz)`, `−½π < ph z ≤ ½π`. -/
theorem dlmf_10_27_9 (ν : ℂ) {z : ℂ} (hz : z ≠ 0) (h1 : -(π / 2) < arg z) (h2 : arg z ≤ π / 2) :
    π * I * besselJ ν z =
      cexp (-(ν * π * I / 2)) * besselK ν (-I * z) - cexp (ν * π * I / 2) * besselK ν (I * z) := by
  rw [← besselJL_log ν hz, dlmf_10_27_9_L, ← log_neg_I_mul_of_arg hz h1, ← log_I_mul_of_arg hz h2,
    besselKL_log ν (neg_I_mul_ne hz), besselKL_log ν (mul_ne_zero I_ne_zero hz)]

/-- **DLMF 10.27.10**: `−πY_ν(z) = e^{−½νπi}K_ν(−iz) + e^{½νπi}K_ν(iz)`, `−½π < ph z ≤ ½π`. -/
theorem dlmf_10_27_10 (ν : ℂ) {z : ℂ} (hz : z ≠ 0) (h1 : -(π / 2) < arg z) (h2 : arg z ≤ π / 2) :
    -(π * besselY ν z) =
      cexp (-(ν * π * I / 2)) * besselK ν (-I * z) + cexp (ν * π * I / 2) * besselK ν (I * z) := by
  rw [← besselYL_log ν hz, dlmf_10_27_10_L, ← log_neg_I_mul_of_arg hz h1, ← log_I_mul_of_arg hz h2,
    besselKL_log ν (neg_I_mul_ne hz), besselKL_log ν (mul_ne_zero I_ne_zero hz)]

/-- **DLMF 10.27.11**: `Y_ν(z) = e^{±½(ν+1)πi}I_ν(ze^{∓½πi}) − (2/π)e^{∓½νπi}K_ν(ze^{∓½πi})`;
upper signs `−½π < ph z ≤ π`, lower signs `−π < ph z ≤ ½π`. -/
theorem dlmf_10_27_11 (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (-(π / 2) < arg z → besselY ν z = cexp ((ν + 1) * π * I / 2) * besselI ν (-I * z) -
      2 / π * cexp (-(ν * π * I / 2)) * besselK ν (-I * z)) ∧
    (arg z ≤ π / 2 → besselY ν z = cexp (-((ν + 1) * π * I / 2)) * besselI ν (I * z) -
      2 / π * cexp (ν * π * I / 2) * besselK ν (I * z)) := by
  constructor <;> intro h
  · rw [← besselYL_log ν hz, (dlmf_10_27_11_L ν _).1, ← log_neg_I_mul_of_arg hz h,
      besselKL_log ν (neg_I_mul_ne hz), besselIL_log ν (neg_I_mul_ne hz)]
  · rw [← besselYL_log ν hz, (dlmf_10_27_11_L ν _).2, ← log_I_mul_of_arg hz h,
      besselKL_log ν (mul_ne_zero I_ne_zero hz), besselIL_log ν (mul_ne_zero I_ne_zero hz)]

end Azurite.DLMF
