/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12WGen

@[expose] public section

/-!
# DLMF 8.12.8: the remainder of `T` and its derivative

* `etaTWc_sub`: the two signs of 8.12.5 (original form) differ by `1`,
  `Γ(a+1)e^{πia}/(2πi) Γ(−a, ze^{πi}) − Γ(a+1)e^{−πia}/(2πi) Γ(−a, ze^{−πi}) = −1`, for every
  `a` (the connection formula with the entire constant `2πi e^{pπi}/Γ(p)`, `eiC_eq_connConst`).
* `hasDerivAt_etaTc`: `∂_w T = (a/2)^{1/2} π^{−1/2} e^{aφ} (Γ*(a) − η′)`.
* `etaRT a K` (the remainder of 8.12.8), `tRho` (`Γ*(a) − ∑_{k≤K} g_k a^{−k}`), and
  `hasDerivAt_etaRT`: `∂_w R^T_K = (a/2)^{1/2} π^{−1/2} e^{aφ} (ρ^T_K + (e^w − 1) c_K (−a)^{−K})`.
* `exists_remSys_T`: for `|ph a| ≤ π − δ`, `R^T_K` is a `RemSys` for the parameter `−a`.
-/

open Complex Filter Topology Set Metric
open scoped Real Nat

namespace Azurite.DLMF

/-! ### The two signs -/

/-- The two signs of 8.12.5 (original form): `etaTWc 1 − etaTWc (−1) = −1`. -/
theorem etaTWc_sub {a : ℂ} (hG : Gamma (a + 1) ≠ 0) (w : ℂ) :
    etaTWc 1 a w - etaTWc (-1) a w = -1 := by
  have h := eiC_eq (1 + a) (Complex.log a + w + ((-1 : ℝ) : ℂ) * π * I)
  rw [eiC_eq_connConst, connConst] at h
  have hinc : ∀ W, incGammaUpperW (-a) W = eiP (1 + a) W := fun W => by
    rw [incGammaUpperW, sub_neg_eq_add]
  set X := cexp (π * I * a) with hX
  have hX0 : X ≠ 0 := Complex.exp_ne_zero _
  have h1 : cexp (2 * π * I * (1 + a)) = X ^ 2 := by
    rw [hX, ← Complex.exp_natCast_mul, show 2 * (π : ℂ) * I * (1 + a) = 2 * π * I + ((2 : ℕ) : ℂ) *
      (π * I * a) by push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  have h2 : cexp (π * I * (1 + a)) = -X := by
    rw [hX, show (π : ℂ) * I * (1 + a) = π * I + π * I * a by ring, Complex.exp_add,
      Complex.exp_pi_mul_I]; ring
  have h3 : cexp (((1 : ℝ) : ℂ) * π * I * a) = X := by rw [hX]; congr 1; push_cast; ring
  have h4 : cexp (((-1 : ℝ) : ℂ) * π * I * a) = X⁻¹ := by
    rw [hX, ← Complex.exp_neg]; congr 1; push_cast; ring
  have h5 : Complex.log a + w + ((-1 : ℝ) : ℂ) * π * I + 2 * π * I =
      Complex.log a + w + ((1 : ℝ) : ℂ) * π * I := by push_cast; ring
  rw [h1, h2, h5, ← hinc, ← hinc, add_comm (1 : ℂ) a] at h
  rw [etaTWc, etaTWc, h3, h4]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  field_simp at h ⊢
  linear_combination h

/-! ### The derivative of `T` -/

theorem cexp_log_add_pi {a : ℂ} (ha : a ≠ 0) (w : ℂ) :
    cexp (Complex.log a + w + ((1 : ℝ) : ℂ) * π * I) = -(a * cexp w) := by
  rw [show Complex.log a + w + ((1 : ℝ) : ℂ) * π * I = Complex.log a + w + π * I by push_cast; ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_log ha, Complex.exp_pi_mul_I]
  ring

/-- `∂_w [Γ(a+1) e^{πia}/(2πi) Γ(−a, ze^{πi})] = i (a/2)^{1/2} π^{−1/2} Γ*(a) e^{aφ}`. -/
theorem hasDerivAt_etaTWc {a : ℂ} (ha : a ≠ 0) (hG : Gamma a ≠ 0) (w : ℂ) :
    HasDerivAt (etaTWc 1 a)
      (I * (halfSqrt a / (Real.sqrt π : ℂ)) * scaledGamma a * gaussEW (-a) w) w := by
  set L := Complex.log a with hL
  have h1 : HasDerivAt (fun w => incGammaUpperW (-a) (L + w + ((1 : ℝ) : ℂ) * π * I))
      (-(cexp (-cexp (L + w + ((1 : ℝ) : ℂ) * π * I)) *
        cexp (-a * (L + w + ((1 : ℝ) : ℂ) * π * I)))) w := by
    have := (hasDerivAt_incGammaUpperW (-a) (L + w + ((1 : ℝ) : ℂ) * π * I)).comp w
      (((hasDerivAt_id' w).const_add L).add_const (((1 : ℝ) : ℂ) * π * I))
    rw [mul_one] at this
    exact this
  have h2 := h1.const_mul (Gamma (a + 1) * cexp (((1 : ℝ) : ℂ) * π * I * a) / (2 * π * I))
  unfold etaTWc
  refine h2.congr_deriv ?_
  rw [cexp_log_add_pi ha, neg_neg]
  -- collect the exponentials
  have hsg0 := scaledGamma_ne_zero_of_gamma ha hG
  have hpow0 : a ^ (a - 1 / 2) ≠ 0 := by
    rw [cpow_def_of_ne_zero ha]; exact Complex.exp_ne_zero _
  have hden : (Real.sqrt (2 * π) : ℂ) * cexp (-a) * a ^ (a - 1 / 2) ≠ 0 := by
    have h2π : (0 : ℝ) < Real.sqrt (2 * π) := by positivity
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast h2π.ne') (Complex.exp_ne_zero _)) hpow0
  have hGam : Gamma a = scaledGamma a * ((Real.sqrt (2 * π) : ℂ) * cexp (-a) * a ^ (a - 1 / 2)) := by
    rw [scaledGamma, div_mul_cancel₀ _ hden]
  have key : cexp (((1 : ℝ) : ℂ) * π * I * a) *
      (cexp (a * cexp w) * cexp (-a * (L + w + ((1 : ℝ) : ℂ) * π * I))) *
      (cexp (-a) * a ^ (a - 1 / 2)) * a = cexp (L / 2) * gaussEW (-a) w := by
    have hLe : cexp L = a := Complex.exp_log ha
    have key' : cexp (((1 : ℝ) : ℂ) * π * I * a) *
        (cexp (a * cexp w) * cexp (-a * (L + w + ((1 : ℝ) : ℂ) * π * I))) *
        (cexp (-a) * cexp (L * (a - 1 / 2))) * cexp L =
        cexp (L / 2) * cexp (-(-a) * (cexp w - 1 - w)) := by
      simp only [← Complex.exp_add]
      congr 1
      push_cast; ring
    rw [hLe] at key'
    rw [cpow_def_of_ne_zero ha, ← hL, gaussEW, phiW]
    exact key'
  have hpi : (0 : ℝ) < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have hπC : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have h2pos : (0 : ℝ) < Real.sqrt 2 := by positivity
  have h2C : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast h2pos.ne'
  have hs2π : (Real.sqrt (2 * π) : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt π : ℂ) := by
    rw [Real.sqrt_mul (by norm_num)]; push_cast; ring
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsqπ : (Real.sqrt π : ℂ) ^ 2 = π := by
    rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  rw [Complex.Gamma_add_one a ha, hGam, halfSqrt_eq_exp ha, ← hL, hs2π]
  have hstep : a * (scaledGamma a * ((Real.sqrt 2 : ℂ) * (Real.sqrt π : ℂ) * cexp (-a) *
      a ^ (a - 1 / 2))) * cexp (((1 : ℝ) : ℂ) * π * I * a) / (2 * π * I) *
      -(cexp (a * cexp w) * cexp (-a * (L + w + ((1 : ℝ) : ℂ) * π * I))) =
      -(scaledGamma a * ((Real.sqrt 2 : ℂ) * (Real.sqrt π : ℂ)) / (2 * π * I)) *
        (cexp (((1 : ℝ) : ℂ) * π * I * a) *
          (cexp (a * cexp w) * cexp (-a * (L + w + ((1 : ℝ) : ℂ) * π * I))) *
          (cexp (-a) * a ^ (a - 1 / 2)) * a) := by ring
  rw [hstep, key]
  have hpiC : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [← hsqπ, ← hsq2]
  field_simp
  linear_combination (-(gaussEW (-a) w)) * hI2

theorem gaussEW_neg_eq_exp_sq {a w : ℂ} (hw : w ∈ etaOm) :
    gaussEW (-a) w = cexp (-(I * (etaW w * halfSqrt a)) ^ 2) := by
  rw [gaussEW, mul_pow, mul_pow, etaW_sq hw, halfSqrt_sq, Complex.I_sq]
  congr 1; ring

/-- `∂_w T = (a/2)^{1/2} π^{−1/2} e^{aφ} (Γ*(a) − η′)`. -/
theorem hasDerivAt_etaTc {a : ℂ} (ha : a ≠ 0) (hG : Gamma a ≠ 0) {w : ℂ} (hw : w ∈ etaOm) :
    HasDerivAt (etaTc a)
      (halfSqrt a / (Real.sqrt π : ℂ) * gaussEW (-a) w * (scaledGamma a - deriv etaW w)) w := by
  have hT := hasDerivAt_etaTWc ha hG w
  have hE : HasDerivAt (fun w => erfc (I * (etaW w * halfSqrt a)))
      (-(2 / ((√π : ℝ) : ℂ) * cexp (-(I * (etaW w * halfSqrt a)) ^ 2)) *
        (I * (deriv etaW w * halfSqrt a))) w :=
    (hasDerivAt_erfc_complex _).comp w
      (((differentiableAt_etaW hw).hasDerivAt.mul_const (halfSqrt a)).const_mul I)
  have h := (hT.add (hE.div_const 2)).const_mul (-I)
  unfold etaTc
  refine h.congr_deriv ?_
  rw [← gaussEW_neg_eq_exp_sq hw]
  have hpi : (0 : ℝ) < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have hπC : ((√π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  field_simp
  linear_combination (-(halfSqrt a * gaussEW (-a) w * (scaledGamma a - deriv etaW w))) * hI2

/-! ### The remainder -/

/-- `ρ^T_K = Γ*(a) − ∑_{k ≤ K} ε_k (−a)^{−k}` (`ε_k (−1)^k = g_k`, the Stirling coefficients). -/
noncomputable def tRho (a : ℂ) (K : ℕ) : ℂ :=
  scaledGamma a - ∑ k ∈ Finset.range (K + 1), etaEps k * (-a)⁻¹ ^ k

/-- The bracket in `∂_w R^T_K`. -/
noncomputable def tB (a : ℂ) (K : ℕ) (w : ℂ) : ℂ :=
  tRho a K + (cexp w - 1) * etaCW K w * (-a)⁻¹ ^ K

/-- The remainder of 8.12.8 after `K` terms, as a function of `w = ln λ`. -/
noncomputable def etaRT (a : ℂ) (K : ℕ) (w : ℂ) : ℂ :=
  etaTc a w - gaussEW (-a) w / (2 * (Real.sqrt π : ℂ) * halfSqrt a) *
    ∑ k ∈ Finset.range K, etaCW k w * (-a)⁻¹ ^ k

/-- `∂_w R^T_K = (a/2)^{1/2} π^{−1/2} e^{aφ} (ρ^T_K + (e^w − 1) c_K (−a)^{−K})`. -/
theorem hasDerivAt_etaRT {a : ℂ} (ha : a ≠ 0) (hG : Gamma a ≠ 0) (K : ℕ) {w : ℂ}
    (hw : w ∈ etaOm) :
    HasDerivAt (etaRT a K)
      (halfSqrt a / (Real.sqrt π : ℂ) * (gaussEW (-a) w * tB a K w)) w := by
  have hS := hasDerivAt_etaTc ha hG hw
  have hGd := (hasDerivAt_gaussEW (-a) w).div_const (2 * (Real.sqrt π : ℂ) * halfSqrt a)
  have hsum : HasDerivAt (fun w => ∑ k ∈ Finset.range K, etaCW k w * (-a)⁻¹ ^ k)
      (∑ k ∈ Finset.range K, deriv (etaCW k) w * (-a)⁻¹ ^ k) w :=
    HasDerivAt.fun_sum fun k _ => ((differentiableAt_etaCW k hw).hasDerivAt).mul_const _
  have h := hS.sub (hGd.mul hsum)
  unfold etaRT
  refine h.congr_deriv ?_
  have htel := teleW (neg_ne_zero.mpr ha) K hw
  have hpi : (0 : ℝ) < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have hπC : ((√π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hr0 := halfSqrt_ne_zero ha
  have hq0 : 2 * (Real.sqrt π : ℂ) * halfSqrt a ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hπC) hr0
  have hr : halfSqrt a / (Real.sqrt π : ℂ) = a / (2 * (Real.sqrt π : ℂ) * halfSqrt a) := by
    have h2 := halfSqrt_sq a
    field_simp
    linear_combination (2 : ℂ) * h2
  rw [hr, tB, tRho]
  generalize ∑ k ∈ Finset.range K, etaCW k w * (-a)⁻¹ ^ k = S2 at *
  generalize ∑ k ∈ Finset.range K, deriv (etaCW k) w * (-a)⁻¹ ^ k = S1 at *
  generalize ∑ k ∈ Finset.range (K + 1), etaEps k * (-a)⁻¹ ^ k = S3 at *
  generalize 2 * (Real.sqrt π : ℂ) * halfSqrt a = q at *
  linear_combination (-(gaussEW (-a) w / q)) * htel

/-- `ρ^T_K = O(a^{−K−1})` in `|ph a| ≤ π − δ` (Stirling's series 5.11.3). -/
theorem tRho_bound_sector {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) (K : ℕ) :
    ∃ C R : ℝ, 0 ≤ C ∧ ∀ a : ℂ, |arg a| ≤ π - δ → R ≤ ‖a‖ →
      ‖tRho a K‖ ≤ C * ‖a‖⁻¹ ^ (K + 1) := by
  have h := isAsympExpansionDLMF_iff.mp (dlmf_5_11_3 hδ hδπ)
  obtain ⟨C, hC⟩ := (h (K + 1)).bound
  rw [Filter.eventually_inf_principal,
    (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff] at hC
  obtain ⟨R₀, -, hR₀⟩ := hC
  refine ⟨|C|, max R₀ 0 + 1, abs_nonneg _, fun a harg hR => ?_⟩
  have ha : a ∈ (Metric.closedBall (0 : ℂ) R₀)ᶜ := by
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
    linarith [le_max_left R₀ 0]
  have ha0 : a ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hR; linarith [le_max_right R₀ 0]
  have hX : a ∈ closedSectorDLMF 0 (π - δ) := ⟨ha0, by simpa using harg⟩
  have := hR₀ ha hX
  rw [eval_trunc_eq_sum, norm_pow, norm_inv] at this
  have hsum : ∑ k ∈ Finset.range (K + 1), etaEps k * (-a)⁻¹ ^ k =
      ∑ k ∈ Finset.range (K + 1), (BZ.stirlingCoeff k : ℂ) * a⁻¹ ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [etaEps_eq, inv_neg, neg_pow a⁻¹]
    have h1 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
    linear_combination ((BZ.stirlingCoeff k : ℂ) * a⁻¹ ^ k) * h1
  rw [tRho, hsum]
  simp only [PowerSeries.coeff_mk] at this
  exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))

/-- **The remainder of 8.12.8 is a `RemSys` for the parameter `−a`.** -/
theorem exists_remSys_T {δ δ₁ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) (hδ₁ : 0 < δ₁) (K : ℕ) :
    ∃ (C₀ Rr : ℝ), 0 ≤ C₀ ∧ ∀ a : ℂ, |arg a| ≤ π - δ → 1 ≤ ‖a‖ → Rr ≤ ‖a‖ →
      RemSys (-a) (etaRT a K) (tB a K) δ₁ (C₀ * ‖a‖⁻¹ ^ K) := by
  obtain ⟨Cρ, Rr, hCρ0, hρ⟩ := tRho_bound_sector hδ hδπ K
  obtain ⟨M, hM0, hM⟩ := etaCW_bound_strip K hδ₁
  refine ⟨Cρ + M, Rr, by positivity, fun a harg hA hR => ?_⟩
  have ha : a ≠ 0 := fun h => by rw [h] at hA; simp at hA; linarith
  have hG : Gamma a ≠ 0 := gamma_ne_zero_of_arg ha (by linarith)
  set P := ‖a‖⁻¹ ^ K with hP
  have hP0 : 0 ≤ P := by positivity
  have hinv : ‖a‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA
  have hρ' : ‖tRho a K‖ ≤ Cρ * P := by
    refine (hρ a harg hR).trans ?_
    rw [pow_succ, hP]
    have : ‖a‖⁻¹ ^ K * ‖a‖⁻¹ ≤ ‖a‖⁻¹ ^ K * 1 := mul_le_mul_of_nonneg_left hinv hP0
    nlinarith
  refine ⟨neg_ne_zero.mpr ha, by rw [norm_neg]; exact hA, by positivity, hδ₁,
    ⟨halfSqrt a / (Real.sqrt π : ℂ), ?_, fun w hw => hasDerivAt_etaRT ha hG K hw⟩, fun w hw => ?_⟩
  · have hpi : (0 : ℝ) < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
    rw [remC, norm_div, Complex.norm_real, Real.norm_of_nonneg hpi.le, norm_halfSqrt,
      norm_halfSqrt, norm_neg]
  · have h1 := (hM w hw).2
    have hs1 : 1 ≤ Real.sqrt (1 + Real.exp w.re) :=
      Real.one_le_sqrt.mpr (by linarith [Real.exp_pos w.re])
    have hnorm : ‖tB a K w‖ ≤ Cρ * P + ‖(cexp w - 1) * etaCW K w‖ * P := by
      rw [tB]
      refine (norm_add_le _ _).trans (add_le_add hρ' (le_of_eq ?_))
      rw [norm_mul, norm_pow, norm_inv, norm_neg]
    calc ‖tB a K w‖ ≤ Cρ * P + ‖(cexp w - 1) * etaCW K w‖ * P := hnorm
      _ ≤ Cρ * P * Real.sqrt (1 + Real.exp w.re) +
          M * Real.sqrt (1 + Real.exp w.re) * P := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_right h1 hP0)
          exact le_mul_of_one_le_right (by positivity) hs1
      _ = (Cρ + M) * P * Real.sqrt (1 + Real.exp w.re) := by ring

end Azurite.DLMF
