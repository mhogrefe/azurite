/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section10

@[expose] public section

/-!
# DLMF §10.11: Analytic continuation

The functions are continued to the Riemann surface of `ln z`, written in the logarithmic
coordinate `w` (`z = eʷ`, so `z e^{mπi}` is `w + mπi`):
* `J_ν(eʷ) := e^{ν(w − ln 2)} E_ν(eʷ)` (`besselJL`), with `E_ν` entire and even (10.2.2); it is
  entire in `w` and `ν` and agrees with the principal branch at `w = ln z` (`besselJL_log`).
* `Y_ν`, `H^{(1)}_ν`, `H^{(2)}_ν` from it by 10.2.3/10.2.4 and 10.4.3 (`besselYL`, `hankelH1L`,
  `hankelH2L`).

10.11.1 is the evenness of `E_ν`; 10.11.2–10.11.4 follow for `ν ∉ ℤ`, and 10.11.6–10.11.8
("limiting values") at `ν = n` by differentiating 10.11.1 in `ν`. 10.11.9 is conjugation. The
jumps across the cut (deferred from §10.2, §10.3) are 10.11.1 at `m = ±1` (`besselJ_cut_jump`).
-/

open Complex ComplexConjugate Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-- `J_ν` on the Riemann surface of `ln z`, in the coordinate `w = ln z`. -/
noncomputable def besselJL (ν w : ℂ) : ℂ := cexp (ν * (w - Real.log 2)) * besselE ν (cexp w)

theorem besselE_neg_one_zpow (ν u : ℂ) (m : ℤ) : besselE ν ((-1) ^ m * u) = besselE ν u := by
  have h : ((-1 : ℂ) ^ m * u) ^ 2 = u ^ 2 := by
    rw [mul_pow, ← zpow_natCast ((-1 : ℂ) ^ m), ← zpow_mul, mul_comm m, zpow_mul]
    norm_num
  unfold besselE
  rw [h]

theorem cexp_int_mul_pi_I (m : ℤ) : cexp (m * π * I) = (-1) ^ m := by
  rw [show (m : ℂ) * π * I = m * (π * I) by ring, Complex.exp_intCast_mul, exp_pi_mul_I]

/-- On the principal sheet `besselJL ν (ln z) = J_ν(z)`. -/
theorem besselJL_log (ν : ℂ) {z : ℂ} (hz : z ≠ 0) : besselJL ν (log z) = besselJ ν z := by
  rw [besselJL, Complex.exp_log hz, besselJ_eq_mul_besselE,
    show (1 / 2 : ℂ) * z = ((1 / 2 : ℝ) : ℂ) * z by push_cast; ring,
    cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 (by norm_num)) hz),
    log_ofReal_mul (by norm_num) hz, Real.log_div (by norm_num) (by norm_num), Real.log_one]
  congr 1; push_cast; ring_nf

theorem differentiable_besselE_z (ν : ℂ) : Differentiable ℂ (besselE ν) := fun u =>
  (((besselC_entire ν).hasDerivAt _).comp u (((hasDerivAt_id u).pow 2).const_mul _)).differentiableAt

/-- `besselJL` is entire in `w` (the analytic continuation of `J_ν` along every path). -/
theorem differentiable_besselJL (ν : ℂ) : Differentiable ℂ (besselJL ν) := by
  unfold besselJL
  exact (by fun_prop : Differentiable ℂ fun w : ℂ => cexp (ν * (w - Real.log 2))).mul
    ((differentiable_besselE_z ν).comp Complex.differentiable_exp)

theorem differentiable_besselJL_nu (w : ℂ) : Differentiable ℂ fun ν => besselJL ν w := by
  unfold besselJL
  exact (by fun_prop : Differentiable ℂ fun ν : ℂ => cexp (ν * (w - Real.log 2))).mul
    (differentiable_besselE_nu _)

/-- **DLMF 10.11.1**: `J_ν(z e^{mπi}) = e^{mνπi} J_ν(z)`, `m ∈ ℤ`. -/
theorem dlmf_10_11_1 (ν w : ℂ) (m : ℤ) :
    besselJL ν (w + m * π * I) = cexp (m * ν * π * I) * besselJL ν w := by
  rw [besselJL, besselJL, Complex.exp_add, cexp_int_mul_pi_I, mul_comm (cexp w),
    besselE_neg_one_zpow, show ν * (w + m * π * I - Real.log 2) = ν * (w - Real.log 2) + m * ν * π * I
      by ring, Complex.exp_add]
  ring

/-- `J_{−n} = (−1)ⁿ J_n` on every sheet. -/
theorem besselJL_neg_int (n : ℤ) (w : ℂ) :
    besselJL (-(n : ℂ)) w = (-1 : ℂ) ^ n * besselJL n w := by
  -- reduce to the principal sheet: `w = ln eʷ + 2πik`
  have hk : ∃ k : ℤ, w = log (cexp w) + (2 * k : ℤ) * π * I := by
    obtain ⟨k, hk⟩ := (Complex.exp_eq_exp_iff_exists_int).1 (Complex.exp_log (Complex.exp_ne_zero w)).symm
    exact ⟨k, by push_cast; linear_combination hk⟩
  obtain ⟨k, hk⟩ := hk
  rw [hk, dlmf_10_11_1, dlmf_10_11_1, besselJL_log _ (Complex.exp_ne_zero w),
    besselJL_log _ (Complex.exp_ne_zero w), besselJ_neg_int]
  have e1 : cexp (((2 * k : ℤ) : ℂ) * (-(n : ℂ)) * π * I) = 1 := by
    rw [show ((2 * k : ℤ) : ℂ) * (-(n : ℂ)) * π * I = ((-(k * n) : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  have e2 : cexp (((2 * k : ℤ) : ℂ) * (n : ℂ) * π * I) = 1 := by
    rw [show ((2 * k : ℤ) : ℂ) * (n : ℂ) * π * I = ((k * n : ℤ) : ℂ) * (2 * π * I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
  rw [e1, e2]; ring


/-! ### `Y_ν` and the Hankel functions on the surface -/

/-- `∂J_ν/∂ν` on the surface. -/
noncomputable def besselJLD (ν w : ℂ) : ℂ := deriv (fun μ => besselJL μ w) ν

/-- `Y_ν` on the surface (10.2.3, and 10.2.4 at integers). -/
noncomputable def besselYL (ν w : ℂ) : ℂ := by
  classical exact
  if ∃ n : ℤ, ν = n then 1 / π * besselJLD ν w + cos (ν * π) / π * besselJLD (-ν) w
  else (besselJL ν w * cos (ν * π) - besselJL (-ν) w) / sin (ν * π)

noncomputable def hankelH1L (ν w : ℂ) : ℂ := besselJL ν w + I * besselYL ν w
noncomputable def hankelH2L (ν w : ℂ) : ℂ := besselJL ν w - I * besselYL ν w

theorem besselYL_of_not_int {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) (w : ℂ) :
    besselYL ν w = (besselJL ν w * cos (ν * π) - besselJL (-ν) w) / sin (ν * π) := by
  have hc : ¬ ∃ n : ℤ, ν = n := by rintro ⟨n, rfl⟩; exact hν n rfl
  simp only [besselYL, hc, ↓reduceIte]

theorem besselYL_int (n : ℤ) (w : ℂ) :
    besselYL n w = 1 / π * besselJLD n w + (-1) ^ n / π * besselJLD (-(n : ℂ)) w := by
  have hc : ∃ k : ℤ, (n : ℂ) = k := ⟨n, rfl⟩
  simp only [besselYL, hc, ↓reduceIte, cos_int_mul_pi_complex]

theorem besselJLD_log (ν : ℂ) {z : ℂ} (hz : z ≠ 0) : besselJLD ν (log z) = besselJD ν z := by
  unfold besselJLD besselJD
  congr 1; funext μ; exact besselJL_log μ hz

/-- On the principal sheet the continued `Y_ν`, `H^{(1,2)}_ν` are the principal ones. -/
theorem besselYL_log (ν : ℂ) {z : ℂ} (hz : z ≠ 0) : besselYL ν (log z) = besselY ν z := by
  unfold besselYL besselY
  simp only [besselJLD_log _ hz, besselJL_log _ hz]

theorem hankelH1L_log (ν : ℂ) {z : ℂ} (hz : z ≠ 0) : hankelH1L ν (log z) = hankelH1 ν z := by
  rw [hankelH1L, hankelH1, besselJL_log _ hz, besselYL_log _ hz]

theorem hankelH2L_log (ν : ℂ) {z : ℂ} (hz : z ≠ 0) : hankelH2L ν (log z) = hankelH2 ν z := by
  rw [hankelH2L, hankelH2, besselJL_log _ hz, besselYL_log _ hz]

theorem sin_eq_exp (x : ℂ) : sin x = (cexp (x * I) - cexp (-(x * I))) / (2 * I) := by
  rw [Complex.sin]; field_simp; ring_nf; rw [I_sq]; ring

theorem cos_eq_exp (x : ℂ) : cos x = (cexp (x * I) + cexp (-(x * I))) / 2 := by
  rw [Complex.cos]; ring_nf

/-- **DLMF 10.11.2** (`ν ∉ ℤ`): `Y_ν(z e^{mπi}) = e^{−mνπi} Y_ν(z) + 2i sin(mνπ) cot(νπ) J_ν(z)`. -/
theorem dlmf_10_11_2 {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) (w : ℂ) (m : ℤ) :
    besselYL ν (w + m * π * I) =
      cexp (-(m * ν * π * I)) * besselYL ν w + 2 * I * sin (m * ν * π) * cot (ν * π) * besselJL ν w := by
  have hs : sin (ν * π) ≠ 0 := (sin_mul_pi_ne_zero_iff ν).2 hν
  have hν' : ∀ n : ℤ, -ν ≠ n := fun n h => hν (-n) (by push_cast; rw [← h, neg_neg])
  rw [besselYL_of_not_int hν, besselYL_of_not_int hν, dlmf_10_11_1, dlmf_10_11_1,
    Complex.cot_eq_cos_div_sin, sin_eq_exp (m * ν * π)]
  have e : cexp (m * -ν * π * I) = cexp (-(m * ν * π * I)) := by ring_nf
  rw [e]
  field_simp
  ring


/-- Exponential forms of the trigonometric factors in 10.11.3–10.11.4. -/
theorem trig_exp_forms (ν : ℂ) (m : ℤ) :
    sin (ν * π) = (cexp (ν * π * I) - (cexp (ν * π * I))⁻¹) / (2 * I) ∧
    cos (ν * π) = (cexp (ν * π * I) + (cexp (ν * π * I))⁻¹) / 2 ∧
    sin (m * ν * π) = (cexp (m * ν * π * I) - (cexp (m * ν * π * I))⁻¹) / (2 * I) ∧
    sin ((m - 1) * ν * π) = (cexp (m * ν * π * I) * (cexp (ν * π * I))⁻¹ -
      (cexp (m * ν * π * I))⁻¹ * cexp (ν * π * I)) / (2 * I) ∧
    sin ((m + 1) * ν * π) = (cexp (m * ν * π * I) * cexp (ν * π * I) -
      (cexp (m * ν * π * I))⁻¹ * (cexp (ν * π * I))⁻¹) / (2 * I) ∧
    cexp (-(m * ν * π * I)) = (cexp (m * ν * π * I))⁻¹ ∧
    cexp (m * -ν * π * I) = (cexp (m * ν * π * I))⁻¹ := by
  refine ⟨by rw [sin_eq_exp, Complex.exp_neg], by rw [cos_eq_exp, Complex.exp_neg],
    by rw [sin_eq_exp, Complex.exp_neg], ?_, ?_, Complex.exp_neg _, by rw [← Complex.exp_neg]; ring_nf⟩
  · rw [sin_eq_exp, ← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
    ring_nf
  · rw [sin_eq_exp, ← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
    ring_nf

/-- **DLMF 10.11.3** (`ν ∉ ℤ`):
`sin(νπ) H^{(1)}_ν(z e^{mπi}) = −sin((m−1)νπ) H^{(1)}_ν(z) − e^{−νπi} sin(mνπ) H^{(2)}_ν(z)`. -/
theorem dlmf_10_11_3 {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) (w : ℂ) (m : ℤ) :
    sin (ν * π) * hankelH1L ν (w + m * π * I) =
      -(sin ((m - 1) * ν * π) * hankelH1L ν w) - cexp (-(ν * π * I)) * sin (m * ν * π) * hankelH2L ν w := by
  have hs : sin (ν * π) ≠ 0 := (sin_mul_pi_ne_zero_iff ν).2 hν
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := trig_exp_forms ν m
  unfold hankelH1L hankelH2L
  rw [besselYL_of_not_int hν, besselYL_of_not_int hν, dlmf_10_11_1, dlmf_10_11_1, t7,
    Complex.exp_neg (ν * π * I)]
  rw [t1] at hs
  rw [t1, t2, t3, t4]
  have hE : cexp (ν * π * I) ≠ 0 := Complex.exp_ne_zero _
  have hq : cexp (m * ν * π * I) ≠ 0 := Complex.exp_ne_zero _
  generalize cexp (ν * π * I) = E at hE hs ⊢
  generalize cexp (m * ν * π * I) = q at hq ⊢
  generalize besselJL ν w = A
  generalize besselJL (-ν) w = B
  have hE2 : E ^ 2 - 1 ≠ 0 := by
    intro h; apply hs
    rw [show E - E⁻¹ = (E ^ 2 - 1) / E by field_simp, h]; simp
  field_simp
  ring_nf; simp only [I_sq]; ring


/-- **DLMF 10.11.4** (`ν ∉ ℤ`):
`sin(νπ) H^{(2)}_ν(z e^{mπi}) = e^{νπi} sin(mνπ) H^{(1)}_ν(z) + sin((m+1)νπ) H^{(2)}_ν(z)`. -/
theorem dlmf_10_11_4 {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) (w : ℂ) (m : ℤ) :
    sin (ν * π) * hankelH2L ν (w + m * π * I) =
      cexp (ν * π * I) * sin (m * ν * π) * hankelH1L ν w + sin ((m + 1) * ν * π) * hankelH2L ν w := by
  have hs : sin (ν * π) ≠ 0 := (sin_mul_pi_ne_zero_iff ν).2 hν
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := trig_exp_forms ν m
  unfold hankelH1L hankelH2L
  rw [besselYL_of_not_int hν, besselYL_of_not_int hν, dlmf_10_11_1, dlmf_10_11_1, t7]
  rw [t1] at hs
  rw [t1, t2, t3, t5]
  have hE : cexp (ν * π * I) ≠ 0 := Complex.exp_ne_zero _
  have hq : cexp (m * ν * π * I) ≠ 0 := Complex.exp_ne_zero _
  generalize cexp (ν * π * I) = E at hE hs ⊢
  generalize cexp (m * ν * π * I) = q at hq ⊢
  generalize besselJL ν w = A
  generalize besselJL (-ν) w = B
  have hE2 : E ^ 2 - 1 ≠ 0 := by
    intro h; apply hs
    rw [show E - E⁻¹ = (E ^ 2 - 1) / E by field_simp, h]; simp
  field_simp
  ring_nf; simp only [I_sq]; ring

/-! ### Integer order: limiting values -/

/-- `∂J_ν/∂ν` on the surface: `(w − ln 2) J_ν + e^{ν(w − ln 2)} ∂_ν E_ν(eʷ)`. -/
theorem hasDerivAt_besselJL_nu (ν w : ℂ) :
    HasDerivAt (fun μ => besselJL μ w)
      ((w - Real.log 2) * besselJL ν w + cexp (ν * (w - Real.log 2)) * qser (besselCD ν) (cexp w)) ν := by
  have h1 : HasDerivAt (fun μ : ℂ => cexp (μ * (w - Real.log 2)))
      (cexp (ν * (w - Real.log 2)) * (w - Real.log 2)) ν :=
    ((hasDerivAt_id' ν).mul_const _).cexp.congr_deriv (by ring)
  have h2 : HasDerivAt (fun μ => besselE μ (cexp w)) (qser (besselCD ν) (cexp w)) ν :=
    hasDerivAt_besselE_nu ν (1 / 4 * cexp w ^ 2)
  unfold besselJL
  exact (h1.mul h2).congr_deriv (by ring)

theorem besselJLD_eq (ν w : ℂ) : besselJLD ν w =
    (w - Real.log 2) * besselJL ν w + cexp (ν * (w - Real.log 2)) * qser (besselCD ν) (cexp w) :=
  (hasDerivAt_besselJL_nu ν w).deriv

theorem differentiable_besselJLD (ν : ℂ) : Differentiable ℂ (besselJLD ν) := by
  have hq : Differentiable ℂ (qser (besselCD ν)) := fun z =>
    ((besselCD_entire ν).hasDerivAt_qser z).differentiableAt
  have e : besselJLD ν = fun w => (w - Real.log 2) * besselJL ν w +
      cexp (ν * (w - Real.log 2)) * qser (besselCD ν) (cexp w) := funext (besselJLD_eq ν)
  rw [e]
  exact ((differentiable_id.sub_const _).mul (differentiable_besselJL ν)).add
    ((by fun_prop : Differentiable ℂ fun w : ℂ => cexp (ν * (w - Real.log 2))).mul
      (hq.comp Complex.differentiable_exp))

/-- `besselYL ν` is entire in `w`. -/
theorem differentiable_besselYL (ν : ℂ) : Differentiable ℂ (besselYL ν) := by
  by_cases h : ∃ n : ℤ, ν = n
  · obtain ⟨n, rfl⟩ := h
    have e : besselYL n = fun w => 1 / π * besselJLD n w + (-1) ^ n / π * besselJLD (-(n : ℂ)) w :=
      funext (besselYL_int n)
    rw [e]
    exact ((differentiable_besselJLD _).const_mul _).add ((differentiable_besselJLD _).const_mul _)
  · push Not at h
    have e : besselYL ν = fun w => (besselJL ν w * cos (ν * π) - besselJL (-ν) w) / sin (ν * π) :=
      funext (besselYL_of_not_int h)
    rw [e]
    exact (((differentiable_besselJL ν).mul_const _).sub (differentiable_besselJL _)).div_const _

/-- 10.11.1 differentiated in `ν`. -/
theorem besselJLD_shift (ν w : ℂ) (m : ℤ) :
    besselJLD ν (w + m * π * I) =
      m * π * I * cexp (m * ν * π * I) * besselJL ν w + cexp (m * ν * π * I) * besselJLD ν w := by
  have e : (fun μ => besselJL μ (w + m * π * I)) = fun μ => cexp (m * μ * π * I) * besselJL μ w :=
    funext fun μ => dlmf_10_11_1 μ w m
  have h1 : HasDerivAt (fun μ : ℂ => cexp (m * μ * π * I)) (cexp (m * ν * π * I) * (m * π * I)) ν :=
    ((((hasDerivAt_id' ν).const_mul (m : ℂ)).mul_const (π : ℂ)).mul_const I).cexp.congr_deriv
      (by ring)
  have h := h1.mul (differentiable_besselJL_nu w ν).hasDerivAt
  unfold besselJLD
  rw [e]
  refine h.deriv.trans ?_
  ring

theorem neg_one_zpow_neg' (k : ℤ) : (-1 : ℂ) ^ (-k) = (-1) ^ k := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

theorem cexp_int_mul_int_pi_I (m n : ℤ) : cexp (m * n * π * I) = (-1) ^ (m * n) := by
  rw [← cexp_int_mul_pi_I]; push_cast; ring_nf

theorem cexp_int_mul_neg_int_pi_I (m n : ℤ) : cexp (m * -(n : ℂ) * π * I) = (-1) ^ (m * n) := by
  rw [← neg_one_zpow_neg', ← cexp_int_mul_pi_I]; push_cast; ring_nf

theorem neg_one_zpow_sq (n : ℤ) : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by
  rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num

/-- **DLMF 10.11.6**: `Y_n(z e^{mπi}) = (−1)^{mn} (Y_n(z) + 2im J_n(z))`. -/
theorem dlmf_10_11_6 (n : ℤ) (w : ℂ) (m : ℤ) :
    besselYL n (w + m * π * I) = (-1) ^ (m * n) * (besselYL n w + 2 * I * m * besselJL n w) := by
  rw [besselYL_int, besselYL_int, besselJLD_shift, besselJLD_shift, besselJL_neg_int,
    cexp_int_mul_int_pi_I, cexp_int_mul_neg_int_pi_I]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
  linear_combination (π * ↑m * I * besselJL (↑n) w) * neg_one_zpow_sq n

/-- **DLMF 10.11.7**: `H^{(1)}_n(z e^{mπi}) = (−1)^{mn−1} ((m−1) H^{(1)}_n(z) + m H^{(2)}_n(z))`. -/
theorem dlmf_10_11_7 (n : ℤ) (w : ℂ) (m : ℤ) :
    hankelH1L n (w + m * π * I) =
      (-1) ^ (m * n - 1) * ((m - 1) * hankelH1L n w + m * hankelH2L n w) := by
  unfold hankelH1L hankelH2L
  rw [dlmf_10_11_6, dlmf_10_11_1, cexp_int_mul_int_pi_I, zpow_sub_one₀ (by norm_num)]
  ring_nf; simp only [I_sq]; ring

/-- **DLMF 10.11.8**: `H^{(2)}_n(z e^{mπi}) = (−1)^{mn} (m H^{(1)}_n(z) + (m+1) H^{(2)}_n(z))`. -/
theorem dlmf_10_11_8 (n : ℤ) (w : ℂ) (m : ℤ) :
    hankelH2L n (w + m * π * I) =
      (-1) ^ (m * n) * (m * hankelH1L n w + (m + 1) * hankelH2L n w) := by
  unfold hankelH1L hankelH2L
  rw [dlmf_10_11_6, dlmf_10_11_1, cexp_int_mul_int_pi_I]
  ring_nf; simp only [I_sq]; ring

/-- **DLMF 10.11.5**: `H^{(1)}_ν(z e^{πi}) = −e^{−νπi} H^{(2)}_ν(z)`,
`H^{(2)}_ν(z e^{−πi}) = −e^{νπi} H^{(1)}_ν(z)` (all `ν`). -/
theorem dlmf_10_11_5 (ν w : ℂ) :
    hankelH1L ν (w + π * I) = -(cexp (-(ν * π * I)) * hankelH2L ν w) ∧
    hankelH2L ν (w - π * I) = -(cexp (ν * π * I) * hankelH1L ν w) := by
  have p1 : w + π * I = w + ((1 : ℤ) : ℂ) * π * I := by push_cast; ring
  have p2 : w - π * I = w + ((-1 : ℤ) : ℂ) * π * I := by push_cast; ring
  by_cases h : ∃ n : ℤ, ν = n
  · rw [p1, p2]
    obtain ⟨n, rfl⟩ := h
    rw [dlmf_10_11_7, dlmf_10_11_8, show -((n : ℂ) * π * I) = ((-n : ℤ) : ℂ) * π * I by push_cast; ring,
      show (n : ℂ) * π * I = ((n : ℤ) : ℂ) * π * I from rfl, cexp_int_mul_pi_I, cexp_int_mul_pi_I,
      neg_one_zpow_neg', zpow_sub_one₀ (by norm_num), show (-1 : ℤ) * n = -n by ring, neg_one_zpow_neg',
      show (1 : ℤ) * n = n by ring]
    push_cast; constructor <;> ring
  · push Not at h
    have hs : sin (ν * π) ≠ 0 := (sin_mul_pi_ne_zero_iff ν).2 h
    have h3 := dlmf_10_11_3 h w 1
    have h4 := dlmf_10_11_4 h w (-1)
    push_cast at h3 h4
    rw [show w + -1 * (π : ℂ) * I = w - π * I by ring] at h4
    simp only [sub_self, zero_mul, Complex.sin_zero, neg_add_cancel, one_mul,
      neg_mul, Complex.sin_neg] at h3 h4
    constructor
    · apply mul_left_cancel₀ hs; linear_combination h3
    · apply mul_left_cancel₀ hs; linear_combination h4

/-! ### The cut: limiting values from either side -/

theorem log_neg_ofReal {x : ℝ} (hx : 0 < x) : log (-(x : ℂ)) = Real.log x + π * I := by
  apply Complex.ext
  · simp [log_re]
  · simp only [log_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, zero_add]
    rw [show -(x : ℂ) = ((-x : ℝ) : ℂ) by push_cast; ring, arg_ofReal_of_neg (by linarith)]
    simp

/-- If `f(z) = F(ln z)` with `F` continuous on the surface, then at `−x` (`x > 0`) `f` has the
limit `F(ln x + πi)` from above (and on the cut) and `F(ln x − πi)` from below. -/
theorem tendsto_cut_of_log {f F : ℂ → ℂ} (hF : Continuous F) (hf : ∀ z ≠ 0, f z = F (log z))
    {x : ℝ} (hx : 0 < x) :
    Tendsto f (𝓝[{z | 0 ≤ z.im}] (-(x : ℂ))) (𝓝 (F (Real.log x + π * I))) ∧
    Tendsto f (𝓝[{z | z.im < 0}] (-(x : ℂ))) (𝓝 (F (Real.log x - π * I))) := by
  have hre : (-(x : ℂ)).re < 0 := by simp [hx]
  have him : (-(x : ℂ)).im = 0 := by simp
  have hne : ∀ s : Set ℂ, ∀ᶠ z in 𝓝[s] (-(x : ℂ)), f z = F (log z) := fun s =>
    eventually_nhdsWithin_of_eventually_nhds
      ((eventually_ne_nhds (by simpa using hx.ne' : -(x : ℂ) ≠ 0)).mono fun z hz => hf z hz)
  constructor
  · refine Tendsto.congr' (EventuallyEq.symm (hne _)) ?_
    have := (continuousWithinAt_log_of_re_neg_of_im_zero hre him).tendsto
    rw [log_neg_ofReal hx] at this
    exact (hF.tendsto _).comp this
  · refine Tendsto.congr' (EventuallyEq.symm (hne _)) ?_
    have := tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero hre him
    have e : ((Real.log ‖-(x : ℂ)‖ : ℝ) : ℂ) - π * I = Real.log x - π * I := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hx.le]
    rw [e] at this
    exact (hF.tendsto _).comp this

theorem besselJL_log_ofReal (ν : ℂ) {x : ℝ} (hx : 0 < x) : besselJL ν (Real.log x) = besselJ ν x := by
  rw [ofReal_log hx.le, besselJL_log _ (ofReal_ne_zero.2 hx.ne')]

/-- The two values of `J_ν` on the cut (deferred from §10.2): from above (and on the cut)
`e^{νπi} J_ν(x)`, from below `e^{−νπi} J_ν(x)`, `x > 0`. -/
theorem besselJ_cut (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    Tendsto (besselJ ν) (𝓝[{z | 0 ≤ z.im}] (-(x : ℂ))) (𝓝 (cexp (ν * π * I) * besselJ ν x)) ∧
    Tendsto (besselJ ν) (𝓝[{z | z.im < 0}] (-(x : ℂ))) (𝓝 (cexp (-(ν * π * I)) * besselJ ν x)) := by
  obtain ⟨h1, h2⟩ := tendsto_cut_of_log (differentiable_besselJL ν).continuous
    (fun z hz => (besselJL_log ν hz).symm) hx
  have e1 : (Real.log x : ℂ) + π * I = Real.log x + ((1 : ℤ) : ℂ) * π * I := by push_cast; ring
  have e2 : (Real.log x : ℂ) - π * I = Real.log x + ((-1 : ℤ) : ℂ) * π * I := by push_cast; ring
  rw [e1, dlmf_10_11_1, besselJL_log_ofReal _ hx] at h1
  rw [e2, dlmf_10_11_1, besselJL_log_ofReal _ hx] at h2
  push_cast at h1 h2
  refine ⟨by simpa [mul_assoc] using h1, by simpa [mul_assoc] using h2⟩

/-- The two values of `Y_ν` on the cut: `Y_ν` of the surface at `ln x ± πi`
(given explicitly by 10.11.2 and 10.11.6). -/
theorem besselY_cut (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    Tendsto (besselY ν) (𝓝[{z | 0 ≤ z.im}] (-(x : ℂ))) (𝓝 (besselYL ν (Real.log x + π * I))) ∧
    Tendsto (besselY ν) (𝓝[{z | z.im < 0}] (-(x : ℂ))) (𝓝 (besselYL ν (Real.log x - π * I))) :=
  tendsto_cut_of_log (differentiable_besselYL ν).continuous (fun _ hz => (besselYL_log ν hz).symm) hx

/-- Approach to `−x` from below along `−x − it`, `t → 0⁺`. -/
theorem tendsto_below (x : ℝ) :
    Tendsto (fun t : ℝ => -(x : ℂ) - t * I) (𝓝[>] 0) (𝓝[{z | z.im < 0}] (-(x : ℂ))) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Continuous fun t : ℝ => -(x : ℂ) - t * I := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [sub_im, neg_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re,
      mul_zero, add_zero, neg_zero, zero_sub, Left.neg_neg_iff]
    exact ht

theorem not_continuousAt_of_cut {f : ℂ → ℂ} {x : ℝ} {a b : ℂ}
    (ha : f (-(x : ℂ)) = a) (hb : Tendsto f (𝓝[{z | z.im < 0}] (-(x : ℂ))) (𝓝 b)) (hab : a ≠ b) :
    ¬ ContinuousAt f (-(x : ℂ)) := by
  intro hc
  have h1 := (hc.tendsto.mono_left nhdsWithin_le_nhds).comp (tendsto_below x)
  have h2 := hb.comp (tendsto_below x)
  rw [ha] at h1
  exact hab (tendsto_nhds_unique h1 h2)

/-- **§10.2(ii)** (deferred): `J_ν` is discontinuous across the cut where `J_ν(x) ≠ 0`, `ν ∉ ℤ`
(`z = 0` is a branch point). -/
theorem besselJ_not_continuousAt_cut {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) {x : ℝ} (hx : 0 < x)
    (hJ : besselJ ν x ≠ 0) : ¬ ContinuousAt (besselJ ν) (-(x : ℂ)) := by
  obtain ⟨h1, h2⟩ := besselJ_cut ν hx
  refine not_continuousAt_of_cut ?_ h2 ?_ (a := cexp (ν * π * I) * besselJ ν x)
  · rw [← besselJL_log _ (by simpa using hx.ne'), log_neg_ofReal hx,
      show (Real.log x : ℂ) + π * I = Real.log x + ((1 : ℤ) : ℂ) * π * I by push_cast; ring,
      dlmf_10_11_1, besselJL_log_ofReal _ hx]
    push_cast; ring_nf
  · intro h
    have h' := mul_right_cancel₀ hJ h
    have : cexp (2 * ν * π * I) = 1 := by
      rw [show 2 * ν * π * I = ν * π * I - -(ν * π * I) by ring, Complex.exp_sub, h', div_self
        (Complex.exp_ne_zero _)]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 this
    exact hν k (by
      have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hπ) I_ne_zero)
      linear_combination hk)

/-- `Y_n` (integer order) is discontinuous across the cut wherever `J_n(x) ≠ 0`: the jump is
`4i(−1)ⁿ J_n(x)` (10.11.6 at `m = ±1`). -/
theorem besselY_int_not_continuousAt_cut (n : ℤ) {x : ℝ} (hx : 0 < x) (hJ : besselJ n x ≠ 0) :
    ¬ ContinuousAt (besselY n) (-(x : ℂ)) := by
  obtain ⟨_, h2⟩ := besselY_cut n hx
  refine not_continuousAt_of_cut ?_ h2 ?_ (a := besselYL n (Real.log x + π * I))
  · rw [← besselYL_log _ (by simpa using hx.ne'), log_neg_ofReal hx]
  · rw [show (Real.log x : ℂ) + π * I = Real.log x + ((1 : ℤ) : ℂ) * π * I by push_cast; ring,
      show (Real.log x : ℂ) - π * I = Real.log x + ((-1 : ℤ) : ℂ) * π * I by push_cast; ring,
      dlmf_10_11_6, dlmf_10_11_6, besselJL_log_ofReal _ hx, show (-1 : ℤ) * n = -n by ring,
      neg_one_zpow_neg', one_mul]
    intro h
    have hs : (-1 : ℂ) ^ n ≠ 0 := zpow_ne_zero _ (by norm_num)
    apply hJ
    have := mul_left_cancel₀ hs h
    push_cast at this
    have h4 : (4 * I) * besselJ n x = 0 := by linear_combination this
    simpa [I_ne_zero] using h4

/-! ### 10.11.9: reflection -/

theorem besselE_conj (ν u : ℂ) : conj (besselE ν u) = besselE (conj ν) (conj u) := by
  unfold besselE besselC
  rw [conj_tsum]
  refine tsum_congr fun k => ?_
  simp only [map_div₀, map_mul, map_pow, map_neg, map_one, map_natCast, ← Gamma_conj,
    map_add, map_ofNat]

/-- Reflection on the surface: `J_ν(w̄) = conj J_{ν̄}(w)`. -/
theorem besselJL_conj (ν w : ℂ) : besselJL ν (conj w) = conj (besselJL (conj ν) w) := by
  unfold besselJL
  rw [map_mul, besselE_conj, conj_conj, ← Complex.exp_conj, ← Complex.exp_conj]
  congr 2
  simp only [map_mul, map_sub, conj_conj, conj_ofReal]

theorem besselJLD_conj (ν w : ℂ) : besselJLD ν (conj w) = conj (besselJLD (conj ν) w) := by
  have h := (differentiable_besselJL_nu w (conj ν)).hasDerivAt.conj_conj
  have e : (conj ∘ (fun μ => besselJL μ w) ∘ conj) = fun μ => besselJL μ (conj w) := by
    funext μ
    simp only [Function.comp_apply]
    rw [besselJL_conj]
  rw [e, conj_conj] at h
  exact h.deriv

theorem exists_int_conj_iff (ν : ℂ) : (∃ n : ℤ, conj ν = n) ↔ ∃ n : ℤ, ν = n := by
  constructor <;> rintro ⟨n, hn⟩ <;> refine ⟨n, ?_⟩
  · rw [← conj_conj ν, hn, map_intCast]
  · rw [hn, map_intCast]

theorem besselYL_conj (ν w : ℂ) : besselYL ν (conj w) = conj (besselYL (conj ν) w) := by
  have hc : conj (cos (conj ν * π)) = cos (ν * π) := by
    rw [← cos_conj, map_mul, conj_conj, conj_ofReal]
  have hs : conj (sin (conj ν * π)) = sin (ν * π) := by
    rw [← sin_conj, map_mul, conj_conj, conj_ofReal]
  by_cases h : ∃ n : ℤ, ν = n
  · have h' : ∃ n : ℤ, conj ν = n := (exists_int_conj_iff ν).2 h
    simp only [besselYL, h, h', ↓reduceIte, besselJLD_conj, map_neg, map_add, map_mul,
      map_div₀, map_one, conj_ofReal, hc]
  · have h' : ¬ ∃ n : ℤ, conj ν = n := fun h' => h ((exists_int_conj_iff ν).1 h')
    simp only [besselYL, h, h', ↓reduceIte, besselJL_conj, map_neg, map_sub, map_mul,
      map_div₀, hc, hs]

theorem hankelH1L_conj (ν w : ℂ) : hankelH1L ν (conj w) = conj (hankelH2L (conj ν) w) := by
  rw [hankelH1L, hankelH2L, besselJL_conj, besselYL_conj, map_sub, map_mul, conj_I]; ring

theorem hankelH2L_conj (ν w : ℂ) : hankelH2L ν (conj w) = conj (hankelH1L (conj ν) w) := by
  rw [hankelH1L, hankelH2L, besselJL_conj, besselYL_conj, map_add, map_mul, conj_I]; ring

/-- **DLMF 10.11.9**, complex `ν` ("replace `ν` by `ν̄` on the right-hand sides"), principal
branches off the cut. -/
theorem dlmf_10_11_9_complex (ν : ℂ) {z : ℂ} (hz : z.arg ≠ π) (hz0 : z ≠ 0) :
    besselJ ν (conj z) = conj (besselJ (conj ν) z) ∧
    besselY ν (conj z) = conj (besselY (conj ν) z) ∧
    hankelH1 ν (conj z) = conj (hankelH2 (conj ν) z) ∧
    hankelH2 ν (conj z) = conj (hankelH1 (conj ν) z) := by
  have hc0 : conj z ≠ 0 := (map_ne_zero _).2 hz0
  rw [← besselJL_log _ hc0, ← besselYL_log _ hc0, ← hankelH1L_log _ hc0, ← hankelH2L_log _ hc0,
    ← besselJL_log _ hz0, ← besselYL_log _ hz0, ← hankelH1L_log _ hz0, ← hankelH2L_log _ hz0,
    log_conj z hz]
  exact ⟨besselJL_conj _ _, besselYL_conj _ _, hankelH1L_conj _ _, hankelH2L_conj _ _⟩

/-- **DLMF 10.11.9** (real `ν`): `J_ν(z̄) = conj J_ν(z)`, `Y_ν(z̄) = conj Y_ν(z)`,
`H^{(1)}_ν(z̄) = conj H^{(2)}_ν(z)`, `H^{(2)}_ν(z̄) = conj H^{(1)}_ν(z)`. -/
theorem dlmf_10_11_9 (ν : ℝ) {z : ℂ} (hz : z.arg ≠ π) (hz0 : z ≠ 0) :
    besselJ ν (conj z) = conj (besselJ ν z) ∧
    besselY ν (conj z) = conj (besselY ν z) ∧
    hankelH1 ν (conj z) = conj (hankelH2 ν z) ∧
    hankelH2 ν (conj z) = conj (hankelH1 ν z) := by
  simpa only [conj_ofReal] using dlmf_10_11_9_complex (ν : ℂ) hz hz0

/-- **DLMF 10.11.9** on the whole Riemann surface (real `ν`). -/
theorem dlmf_10_11_9_surface (ν : ℝ) (w : ℂ) :
    besselJL ν (conj w) = conj (besselJL ν w) ∧ besselYL ν (conj w) = conj (besselYL ν w) ∧
    hankelH1L ν (conj w) = conj (hankelH2L ν w) ∧ hankelH2L ν (conj w) = conj (hankelH1L ν w) := by
  have h := conj_ofReal ν
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [besselJL_conj, h]
  · rw [besselYL_conj, h]
  · rw [hankelH1L_conj, h]
  · rw [hankelH2L_conj, h]

end Azurite.DLMF
