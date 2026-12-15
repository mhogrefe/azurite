/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12TExp

@[expose] public section

/-!
# DLMF §8.12: the expansion of `T` (8.12.8, 8.12.16)

* `oddSer_eq`: `∑ Γ(j+1) a_{2j+1} x^j = 1 + (∑ g_k x^k)(∑ c_k(0) x^k)`.
* `hasPowExpansion_etaT_one`: `(2πa)^{1/2} T(a, 0) ∼ ∑ c_k(0) (−a)^{−k}`, from 8.11.12 on
  `ph z = π` (`etaT_one`), the reciprocal of Stirling's series and `oddSer_eq`.
* **8.12.16** (`dlmf_8_12_16`), **8.12.8** (`dlmf_8_12_8`): real `a → ∞`, uniformly in `λ > 0`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

theorem hasPowExpansion_one {l : Filter ℝ} {y : ℝ → ℂ} (hy : Tendsto y l (𝓝 0)) :
    HasPowExpansion l y (fun _ => (1 : ℂ)) 1 := by
  have h := hasPowExpansion_polynomial hy (1 : Polynomial ℂ)
  simpa using h

/-- **`∑ Γ(j+1) a_{2j+1} x^j = 1 + (∑ g_k x^k)(∑ c_k(0) x^k)`.** -/
theorem oddSer_eq : oddSer = 1 + stirlingSer * cZeroSer := by
  have hy := tendsto_invVar
  have h2 : HasPowExpansion atTop invVar
      ((fun _ => (1 : ℂ)) + (fun a => (gammaStarR a : ℂ)) *
        fun a => ((Real.sqrt (2 * π * a) : ℝ) : ℂ) * (incGammaQ a a - 1 / 2))
      (1 + stirlingSer * cZeroSer) :=
    (hasPowExpansion_one hy).add (hasPowExpansion_gammaStarR.mul hy hasPowExpansion_Q_self)
  refine HasPowExpansion.unique hy invVar_ne_zero hasPowExpansion_saddle_real (h2.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with a ha
  have hQ := incGammaQ_self_eq ha
  have hq : ((Real.sqrt (2 * π * a) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt (2 * π * a) := by positivity
    exact_mod_cast this.ne'
  have hg : ((gammaStarR a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (gammaStarR_pos ha).ne'
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [hQ]
  field_simp
  ring

/-- `y′(a) = (−a)^{−1}`. -/
theorem tendsto_neg_invVar : Tendsto (fun a => -invVar a) atTop (𝓝 0) := by
  simpa using tendsto_invVar.neg

/-- On `ph z = π`: `(2πa)^{1/2} T(a, 0)/Γ*(a) + 1 ∼ ∑ Γ(j+1) a_{2j+1} (−a)^{−j}`. -/
theorem hasPowExpansion_saddle_pi :
    HasPowExpansion atTop (fun a => -invVar a)
      (fun a => etaT a 1 * ((Real.sqrt (2 * π * a) : ℝ) : ℂ) / (gammaStarR a : ℂ) + 1)
      oddSer := by
  refine hasPowExpansion_of_bound fun n => ?_
  obtain ⟨C1, R1, hC1, hR1, h1⟩ := saddle_err_bound n
  obtain ⟨C2, R2, hR2, h2⟩ := inv_gammaStarR_expansion (n + 1)
  refine ⟨C1 + 2 * |C2| + ‖(saddleA (2 * n + 1) : ℂ)‖, max R1 R2, fun a ha => ?_⟩
  have ha1 : 1 ≤ a := le_trans hR1 (le_trans (le_max_left _ _) ha)
  have ha0 : 0 < a := by linarith
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  set w : ℂ := ((Real.log a : ℝ) : ℂ) + π * I with hw
  have herr := h1 a (le_trans (le_max_left _ _) ha) w (by simp [hw])
    (by simp [hw, abs_of_pos Real.pi_pos])
  have hG := h2 a (le_trans (le_max_right _ _) ha)
  have hy : cexp (-w) = -invVar a := by
    rw [hw, neg_add, Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg,
      Real.exp_log ha0, Complex.exp_neg, Complex.exp_pi_mul_I, invVar]
    push_cast; ring
  have hhalf : cexp (-(w / 2)) = -I * ((Real.sqrt a : ℝ) : ℂ)⁻¹ := by
    rw [hw, show -((((Real.log a : ℝ) : ℂ) + π * I) / 2) =
      ((-(Real.log a / 2) : ℝ) : ℂ) + -(π * I / 2) by push_cast; ring, Complex.exp_add,
      cexp_neg_half_pi_I, ← Complex.ofReal_exp, Real.exp_neg, Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos ha0]
    push_cast
    rw [mul_comm]; congr 3; ring
  have hsqC : ((Real.sqrt a : ℝ) : ℂ) * (Real.sqrt a : ℝ) = a := by
    exact_mod_cast Real.mul_self_sqrt ha0.le
  have c1 : ((Real.sqrt a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsa.ne'
  have c5 : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  have hgs : ((gammaStarR a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (gammaStarR_pos ha0).ne'
  have c3 : ((Real.sqrt (2 * π) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < Real.sqrt (2 * π) := by positivity
    exact_mod_cast this.ne'
  have hsplit := saddleSum_two_mul (n + 1) w
  rw [hy, hhalf] at hsplit
  have hay : (a : ℂ) * invVar a = 1 := by rw [invVar]; exact mul_inv_cancel₀ c5
  have hT := etaT_one ha0
  rw [← hw] at hT
  have hG' : ‖((gammaStarR a : ℂ))⁻¹ -
      ∑ j ∈ Finset.range (n + 1), (BZ.stirlingCoeff j : ℂ) * (-invVar a) ^ j‖ ≤
      C2 * a⁻¹ ^ (n + 1) := by
    refine le_of_eq_of_le ?_ hG
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [invStirlingC_eq_alt, invVar, neg_pow]; ring
  have key : etaT a 1 * ((Real.sqrt (2 * π * a) : ℝ) : ℂ) / (gammaStarR a : ℂ) + 1 -
      ∑ j ∈ Finset.range n, (saddleA (2 * j + 1) : ℂ) * (-invVar a) ^ j =
      -((a : ℂ) * (saddleG w - saddleSum (2 * (n + 1)) w)) -
      I * ((Real.sqrt (2 * π * a) : ℝ) : ℂ) / 2 * (((gammaStarR a : ℂ))⁻¹ -
        ∑ j ∈ Finset.range (n + 1), (BZ.stirlingCoeff j : ℂ) * (-invVar a) ^ j) +
      (saddleA (2 * n + 1) : ℂ) * (-invVar a) ^ n := by
    rw [hT, hsplit, Finset.sum_range_succ (fun j => (saddleA (2 * j + 1) : ℂ) * (-invVar a) ^ j) n,
      sqrt_two_pi_mul]
    generalize ∑ j ∈ Finset.range n, (saddleA (2 * j + 1) : ℂ) * (-invVar a) ^ j = SA
    generalize ∑ j ∈ Finset.range (n + 1), (BZ.stirlingCoeff j : ℂ) * (-invVar a) ^ j = SG
    generalize invVar a = y at hay ⊢
    push_cast
    field_simp
    linear_combination (2 * ((Real.sqrt a : ℝ) : ℂ) * (gammaStarR a : ℂ) *
        (SA + y ^ n * (saddleA (2 * n + 1) : ℂ) * (-1) ^ n)) * hay -
      ((gammaStarR a : ℂ) * ((Real.sqrt (2 * π) : ℝ) : ℂ) * I * SG) * hsqC
  have hnorm : ‖-invVar a‖ = a⁻¹ := by rw [norm_neg, norm_invVar ha0]
  rw [hnorm, key]
  have hq := sqrt_two_pi_mul_le ha1
  have hq0 : 0 ≤ Real.sqrt (2 * π * a) := Real.sqrt_nonneg _
  have hpow : 0 ≤ a⁻¹ ^ n := by positivity
  have t2 : ‖I * ((Real.sqrt (2 * π * a) : ℝ) : ℂ) / 2 * (((gammaStarR a : ℂ))⁻¹ -
      ∑ j ∈ Finset.range (n + 1), (BZ.stirlingCoeff j : ℂ) * (-invVar a) ^ j)‖ ≤
      2 * |C2| * a⁻¹ ^ n := by
    rw [norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hq0]
    simp only [Complex.norm_ofNat]
    calc Real.sqrt (2 * π * a) / 2 * _ ≤ (3 * a / 2) * (|C2| * a⁻¹ ^ (n + 1)) := by
          apply mul_le_mul (by linarith) (hG'.trans (mul_le_mul_of_nonneg_right (le_abs_self C2)
            (by positivity))) (norm_nonneg _) (by positivity)
      _ = 3 / 2 * |C2| * a⁻¹ ^ n := by rw [pow_succ]; field_simp
      _ ≤ 2 * |C2| * a⁻¹ ^ n := by
          apply mul_le_mul_of_nonneg_right _ hpow
          nlinarith [abs_nonneg C2]
  have t3 : ‖(saddleA (2 * n + 1) : ℂ) * (-invVar a) ^ n‖ =
      ‖(saddleA (2 * n + 1) : ℂ)‖ * a⁻¹ ^ n := by
    rw [norm_mul, norm_pow, hnorm]
  calc _ ≤ ‖-((a : ℂ) * (saddleG w - saddleSum (2 * (n + 1)) w))‖ +
          ‖I * ((Real.sqrt (2 * π * a) : ℝ) : ℂ) / 2 * (((gammaStarR a : ℂ))⁻¹ -
            ∑ j ∈ Finset.range (n + 1), (BZ.stirlingCoeff j : ℂ) * (-invVar a) ^ j)‖ +
          ‖(saddleA (2 * n + 1) : ℂ) * (-invVar a) ^ n‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ C1 * a⁻¹ ^ n + 2 * |C2| * a⁻¹ ^ n + ‖(saddleA (2 * n + 1) : ℂ)‖ * a⁻¹ ^ n := by
        rw [t3, norm_neg]; exact add_le_add (add_le_add herr t2) le_rfl
    _ = _ := by ring

/-- **`(2πa)^{1/2} T(a, 0) ∼ ∑ c_k(0) (−a)^{−k}`.** -/
theorem hasPowExpansion_etaT_one :
    HasPowExpansion atTop (fun a => -invVar a)
      (fun a => etaT a 1 * ((Real.sqrt (2 * π * a) : ℝ) : ℂ)) cZeroSer := by
  have hy := tendsto_neg_invVar
  have hG := hasPowExpansion_gammaStarR.neg_var
  have hH := (hasPowExpansion_saddle_pi.sub (hasPowExpansion_one hy))
  have hprod := hG.mul hy hH
  have hser : PowerSeries.rescale (-1) stirlingSer * (oddSer - 1) = cZeroSer := by
    rw [oddSer_eq, add_sub_cancel_left, ← mul_assoc, rescale_stirlingSer_mul, one_mul]
  rw [hser] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  have hg : ((gammaStarR a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (gammaStarR_pos ha).ne'
  simp only [Pi.mul_apply, Pi.sub_apply]
  field_simp
  ring

/-- `R^T_K(1) = O(a^{−K}/(2πa)^{1/2})`. -/
theorem etaTRem_one_bound (K : ℕ) :
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ a : ℝ, R ≤ a →
      ‖etaTRem a K 1‖ ≤ C * a⁻¹ ^ K / Real.sqrt (2 * π * a) := by
  obtain ⟨C, R, h⟩ := hasPowExpansion_etaT_one.exists_bound K
  refine ⟨|C|, max R 1, abs_nonneg _, le_max_right _ _, fun a ha => ?_⟩
  have ha1 : 1 ≤ a := le_trans (le_max_right _ _) ha
  have ha0 : 0 < a := by linarith
  have hq : 0 < Real.sqrt (2 * π * a) := by positivity
  have hqC : ((Real.sqrt (2 * π * a) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have h1 := h a (le_trans (le_max_left _ _) ha)
  rw [norm_neg, norm_invVar ha0] at h1
  have heq : etaTRem a K 1 = (etaT a 1 * ((Real.sqrt (2 * π * a) : ℝ) : ℂ) -
      ∑ j ∈ Finset.range K, PowerSeries.coeff j cZeroSer * (-invVar a) ^ j) /
      ((Real.sqrt (2 * π * a) : ℝ) : ℂ) := by
    rw [etaTRem, gaussR_one, one_mul]
    have : ∑ j ∈ Finset.range K, PowerSeries.coeff j cZeroSer * (-invVar a) ^ j =
        ∑ k ∈ Finset.range K, etaC k ((1 : ℝ) : ℂ) * (-(a : ℂ))⁻¹ ^ k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [cZeroSer, PowerSeries.coeff_mk, invVar, neg_inv, Complex.ofReal_one]
    rw [this]
    push_cast
    field_simp
  rw [heq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
  apply div_le_div_of_nonneg_right _ hq.le
  exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))

theorem gaussR_le_one {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) : gaussR a t ≤ 1 := by
  rw [gaussR, Real.exp_le_one_iff]
  have := Real.log_le_sub_one_of_pos ht
  nlinarith

theorem cexp_eta_pos {a t : ℝ} (ht : 0 < t) :
    cexp ((a : ℂ) * etaFun t ^ 2 / 2) = ((1 / gaussR a t : ℝ) : ℂ) := by
  have h := cexp_eta_ofReal (a := a) ht
  rw [show (a : ℂ) * etaFun t ^ 2 / 2 = -(-(a : ℂ) * etaFun t ^ 2 / 2) by ring, Complex.exp_neg, h]
  push_cast; ring

theorem etaTRem_eq {a t : ℝ} (ht : 0 < t) (K : ℕ) :
    etaTRem a K t = etaT a t - cexp ((a : ℂ) * etaFun t ^ 2 / 2) /
      ((Real.sqrt (2 * π * a) : ℝ) : ℂ) * ∑ k ∈ Finset.range K, etaC k t * (-(a : ℂ))⁻¹ ^ k := by
  rw [etaTRem, cexp_eta_pos ht]; push_cast; ring

/-- **DLMF 8.12.8** (real `a → ∞`, uniformly for `λ > 0`):
`T(a, η) = e^{aη²/2}/(2πa)^{1/2} (∑_{k<K} c_k(η) (−a)^{−k} + O(a^{−K}))`. -/
theorem dlmf_8_12_8 (K : ℕ) :
    ∃ C A : ℝ, 0 < A ∧ ∀ a : ℝ, A ≤ a → ∀ t : ℝ, 0 < t →
      ‖etaT a t - cexp ((a : ℂ) * etaFun t ^ 2 / 2) / ((Real.sqrt (2 * π * a) : ℝ) : ℂ) *
          ∑ k ∈ Finset.range K, etaC k t * (-(a : ℂ))⁻¹ ^ k‖ ≤
        C * ‖cexp ((a : ℂ) * etaFun t ^ 2 / 2) / ((Real.sqrt (2 * π * a) : ℝ) : ℂ)‖ *
          a⁻¹ ^ K := by
  obtain ⟨B, A1, hB, hA1, h1⟩ := etaTRem_le K
  obtain ⟨C0, R0, hC0, hR0, h0⟩ := etaTRem_one_bound K
  refine ⟨C0 + 3 * B, max A1 R0, by positivity, fun a ha t ht => ?_⟩
  have ha1 : 1 ≤ a := le_trans hA1 (le_trans (le_max_left _ _) ha)
  have ha0 : 0 < a := by linarith
  have hq : 0 < Real.sqrt (2 * π * a) := by positivity
  have hg := gaussR_pos a t
  have hg1 := gaussR_le_one ha0.le ht
  have hpow : 0 ≤ a⁻¹ ^ K := by positivity
  have hW : ‖cexp ((a : ℂ) * etaFun t ^ 2 / 2) / ((Real.sqrt (2 * π * a) : ℝ) : ℂ)‖ =
      1 / (gaussR a t * Real.sqrt (2 * π * a)) := by
    rw [cexp_eta_pos ht, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity), div_div]
  rw [← etaTRem_eq ht, hW]
  have e1 := h1 a (le_trans (le_max_left _ _) ha) t ht
  have e0 := h0 a (le_trans (le_max_right _ _) ha)
  have e0' : C0 * a⁻¹ ^ K / Real.sqrt (2 * π * a) ≤
      C0 * a⁻¹ ^ K / (gaussR a t * Real.sqrt (2 * π * a)) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_of_le_one_left hq.le hg1
  calc ‖etaTRem a K t‖ ≤ C0 * a⁻¹ ^ K / (gaussR a t * Real.sqrt (2 * π * a)) +
        3 * B * a⁻¹ ^ K / (gaussR a t * Real.sqrt (2 * π * a)) := by linarith
    _ = (C0 + 3 * B) * (1 / (gaussR a t * Real.sqrt (2 * π * a))) * a⁻¹ ^ K := by ring

/-- **DLMF 8.12.16** (real `a → ∞`, `sin πa ≠ 0`):
`e^{±πia}/(2i sin πa) Q(−a, ae^{±πi}) = ±½ − i/(2πa)^{1/2} (∑_{k<K} c_k(0) (−a)^{−k} + O(a^{−K}))`. -/
theorem dlmf_8_12_16 (K : ℕ) :
    ∃ C A : ℝ, 0 < A ∧ ∀ a : ℝ, A ≤ a → Real.sin (π * a) ≠ 0 →
      ‖cexp (π * I * a) / (2 * I * Complex.sin (π * a)) *
          (incGammaUpperW (-a) (negArg 1 a 1) / Gamma (-a)) -
        (1 / 2 - I / ((Real.sqrt (2 * π * a) : ℝ) : ℂ) *
          ∑ k ∈ Finset.range K, etaC k 1 * (-(a : ℂ))⁻¹ ^ k)‖ ≤
        C / Real.sqrt (2 * π * a) * a⁻¹ ^ K ∧
      ‖cexp (-(π * I * a)) / (2 * I * Complex.sin (π * a)) *
          (incGammaUpperW (-a) (negArg (-1) a 1) / Gamma (-a)) -
        (-(1 / 2) - I / ((Real.sqrt (2 * π * a) : ℝ) : ℂ) *
          ∑ k ∈ Finset.range K, etaC k 1 * (-(a : ℂ))⁻¹ ^ k)‖ ≤
        C / Real.sqrt (2 * π * a) * a⁻¹ ^ K := by
  obtain ⟨C0, R0, hC0, hR0, h0⟩ := etaTRem_one_bound K
  refine ⟨C0, R0, by linarith, fun a ha hs => ?_⟩
  have ha0 : 0 < a := by linarith
  obtain ⟨h5a, h5b⟩ := dlmf_8_12_5 (t := 1) ha0 hs
  have hU0 : etaU a 1 = 0 := by
    have h0 : etaR 1 = 0 := by rw [etaR_eq one_pos]; ring
    rw [etaU, h0]; simp
  rw [hU0, mul_zero, erfc_zero] at h5a
  rw [hU0, mul_zero, neg_zero, erfc_zero] at h5b
  have hrem : etaTRem a K 1 = etaT a 1 - 1 / ((Real.sqrt (2 * π * a) : ℝ) : ℂ) *
      ∑ k ∈ Finset.range K, etaC k 1 * (-(a : ℂ))⁻¹ ^ k := by
    rw [etaTRem, gaussR_one, one_mul, Complex.ofReal_one]; push_cast; ring
  have hb := h0 a ha
  have hval : C0 * a⁻¹ ^ K / Real.sqrt (2 * π * a) = C0 / Real.sqrt (2 * π * a) * a⁻¹ ^ K := by
    ring
  rw [hval] at hb
  have hn : ∀ x : ℂ, x = -I * etaTRem a K 1 → ‖x‖ ≤ C0 / Real.sqrt (2 * π * a) * a⁻¹ ^ K := by
    intro x hx
    rw [hx, norm_mul, norm_neg, Complex.norm_I, one_mul]; exact hb
  constructor
  · apply hn; rw [h5a, hrem]; ring
  · apply hn; rw [h5b, hrem]; ring

end Azurite.DLMF
