/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section40

@[expose] public section

/-!
# DLMF §10.40: the `ν`-derivative (10.40.8, 10.40.9)

The remainder `R_ℓ(μ, z)` of 10.40.10 is entire in `μ`, and by 10.40.11–10.40.12 it is `O(|z|^{−ℓ})` uniformly for `μ` on the
circle `|μ − ν| = 1` (`besselKRem_uniform`). Cauchy's estimate gives `∂R_ℓ/∂ν = O(|z|^{−ℓ})`, so 10.40.2 may be differentiated
termwise with respect to `ν`, and `∂a_{k+1}(ν)/∂ν = να_k(ν)/8^k` (`hasDerivAt_hankelA_succ`).
-/

open Complex Set Filter Topology
open scoped Real Nat

namespace Azurite.DLMF

/-- **DLMF 10.40.9** as a polynomial: `α_k(ν) = (1/(k+1)!)∑_{j≤k}∏_{i≤k, i≠j}(4ν² − (2i+1)²)`. -/
noncomputable def besselKalpha (ν : ℂ) (k : ℕ) : ℂ :=
  (∑ j ∈ Finset.range (k + 1), ∏ i ∈ (Finset.range (k + 1)).erase j, (4 * ν ^ 2 - (2 * i + 1) ^ 2)) / (k + 1)!

/-- "Here `α_0(ν) = 1`". -/
theorem besselKalpha_zero (ν : ℂ) : besselKalpha ν 0 = 1 := by simp [besselKalpha]

/-- **DLMF 10.40.9** as printed (where no factor vanishes):
`α_k(ν) = ((4ν² − 1²)⋯(4ν² − (2k+1)²)/(k+1)!)(1/(4ν² − 1²) + ⋯ + 1/(4ν² − (2k+1)²))`. -/
theorem dlmf_10_40_9 {ν : ℂ} (k : ℕ) (h : ∀ j ≤ k, 4 * ν ^ 2 - (2 * (j : ℂ) + 1) ^ 2 ≠ 0) :
    besselKalpha ν k = (∏ j ∈ Finset.range (k + 1), (4 * ν ^ 2 - (2 * (j : ℂ) + 1) ^ 2)) / (k + 1)! *
      ∑ j ∈ Finset.range (k + 1), 1 / (4 * ν ^ 2 - (2 * (j : ℂ) + 1) ^ 2) := by
  rw [besselKalpha, div_mul_eq_mul_div, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.mul_prod_erase _ _ hj]
  have := h j (by have := Finset.mem_range.1 hj; omega)
  field_simp

/-- `∂a_{k+1}(ν)/∂ν = να_k(ν)/8^k`. -/
theorem hasDerivAt_hankelA_succ (ν : ℂ) (k : ℕ) :
    HasDerivAt (fun ν => hankelA ν (k + 1)) (ν * besselKalpha ν k / 8 ^ k) ν := by
  have h1 : ∀ j ∈ Finset.range (k + 1),
      HasDerivAt (fun ν : ℂ => 4 * ν ^ 2 - (2 * (j : ℂ) + 1) ^ 2) (8 * ν) ν := fun j _ =>
    ((((hasDerivAt_id' ν).pow 2).const_mul 4).sub_const _).congr_deriv (by push_cast; ring)
  have h2 := (HasDerivAt.fun_finsetProd h1).div_const (((k + 1)! : ℂ) * 8 ^ (k + 1))
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun ν => ?_)).congr_deriv ?_
  · simp only [hankelA]
  · have hf : ((k + 1)! : ℂ) ≠ 0 := by exact_mod_cast (k + 1).factorial_ne_zero
    simp only [smul_eq_mul, besselKalpha]
    rw [← Finset.sum_mul, pow_succ]
    field_simp
    ring

theorem differentiable_hankelA (k : ℕ) : Differentiable ℂ fun ν => hankelA ν k := by
  cases k with
  | zero => simp only [hankelA_zero]; exact differentiable_const _
  | succ k => exact fun ν => (hasDerivAt_hankelA_succ ν k).differentiableAt

/-- The constant in `𝒱_{z,∞}(t^{−m}) ≤ V_m|z|^{−m}` on `|ph z| ≤ 3π/2 − δ`. -/
noncomputable def besselVarC (δ : ℝ) (m : ℕ) : ℝ := 1 + |olverChi m| + 2 * |olverChi m| * Real.sin δ ^ (-(m : ℝ))

/-- 10.40.12 with one constant for the sector `|ph z| ≤ 3π/2 − δ`. -/
theorem exists_path_uniform {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) {w : ℂ} (hw : |w.im| ≤ 3 * π / 2 - δ) :
    ∃ P : HankelPath (w + π / 2 * I), ∀ m : ℕ, 1 ≤ m → olverVar P.γ m ≤ besselVarC δ m * Real.exp (-(m * w.re)) := by
  have hπ := Real.pi_pos
  have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith)
  have hp : ∀ m : ℕ, 0 < Real.sin δ ^ (-(m : ℝ)) := fun m => Real.rpow_pos_of_pos hs _
  have hn : ∀ m : ℕ, ‖cexp w‖ ^ (-(m : ℝ)) = Real.exp (-(m * w.re)) := fun m => by
    rw [norm_exp, ← Real.exp_mul]; congr 1; ring
  obtain ⟨h1, h2, h3⟩ := dlmf_10_40_12 w
  have hc := fun m : ℕ => abs_nonneg (olverChi m)
  rcases le_total |w.im| (π / 2) with ha | ha
  · obtain ⟨P, hP⟩ := h1 ha
    refine ⟨P, fun m hm => (hP m hm).trans ?_⟩
    rw [hn]
    refine le_mul_of_one_le_left (Real.exp_pos _).le ?_
    have := mul_nonneg (hc m) (hp m).le
    rw [besselVarC]; linarith [hc m]
  · rcases le_total |w.im| π with hb | hb
    · obtain ⟨P, hP⟩ := h2 ha hb
      refine ⟨P, fun m hm => (hP m hm).trans ?_⟩
      rw [hn]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have := mul_nonneg (hc m) (hp m).le
      rw [besselVarC]; linarith [hc m, le_abs_self (olverChi m)]
    · obtain ⟨P, hP⟩ := h3 hb (by linarith)
      refine ⟨P, fun m hm => (hP m hm).trans ?_⟩
      have hcos : Real.sin δ ≤ |Real.cos w.im| := by
        have h4 := cos_ge_sin_of_abs_le hδ.le (show |(|w.im| - π)| ≤ π / 2 - δ by rw [abs_of_nonneg (by linarith)]; linarith)
        rw [Real.cos_sub_pi, Real.cos_abs] at h4
        exact h4.trans (neg_le_abs _)
      have hre : |(cexp w).re| = Real.exp w.re * |Real.cos w.im| := by
        rw [exp_re, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h5 : |(cexp w).re| ^ (-(m : ℝ)) ≤ Real.sin δ ^ (-(m : ℝ)) * Real.exp (-(m * w.re)) := by
        rw [hre, Real.mul_rpow (Real.exp_pos _).le (abs_nonneg _), ← Real.exp_mul, mul_comm,
          show w.re * -(m : ℝ) = -(m * w.re) by ring]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hs hcos (by simp)) (Real.exp_pos _).le
      calc 2 * olverChi m * |(cexp w).re| ^ (-(m : ℝ))
          ≤ 2 * |olverChi m| * (Real.sin δ ^ (-(m : ℝ)) * Real.exp (-(m * w.re))) := by
            refine mul_le_mul (by linarith [le_abs_self (olverChi m)]) h5 (Real.rpow_nonneg (abs_nonneg _) _)
              (by linarith [hc m])
        _ ≤ besselVarC δ m * Real.exp (-(m * w.re)) := by
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            rw [besselVarC]; linarith [hc m]

theorem besselVarC_nonneg {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (m : ℕ) : 0 ≤ besselVarC δ m := by
  have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.pi_pos])
  have := Real.rpow_pos_of_pos hs (-(m : ℝ))
  rw [besselVarC]; positivity

/-- `R_ℓ(μ, z) = O(|z|^{−ℓ})` uniformly for `μ` on the unit circle about `ν`, `|ph z| ≤ 3π/2 − δ`, `|z| ≥ 1`. -/
theorem besselKRem_uniform (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ M : ℝ, ∀ μ ∈ Metric.sphere ν 1, ∀ w : ℂ, |w.im| ≤ 3 * π / 2 - δ → 0 ≤ w.re →
      ‖besselKRem μ ℓ w‖ ≤ M * Real.exp (-(ℓ * w.re)) := by
  obtain ⟨A, hA⟩ := (isCompact_sphere ν 1).exists_bound_of_continuousOn (differentiable_hankelA ℓ).continuous.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_sphere ν 1).exists_bound_of_continuousOn
    (f := fun μ : ℂ => μ ^ 2 - 1 / 4) (by fun_prop)
  have hVℓ := besselVarC_nonneg hδ hδ' ℓ
  have hV1 := besselVarC_nonneg hδ hδ' 1
  refine ⟨2 * A * besselVarC δ ℓ * Real.exp (B * besselVarC δ 1), fun μ hμ w hw hR => ?_⟩
  obtain ⟨P, hP⟩ := exists_path_uniform hδ hδ' hw
  have h1 := hP 1 le_rfl
  have h1' : olverVar P.γ 1 ≤ besselVarC δ 1 := h1.trans (mul_le_of_le_one_right hV1
    (Real.exp_le_one_iff.2 (by push_cast; linarith)))
  have hAn : 0 ≤ A := (norm_nonneg _).trans (hA μ hμ)
  calc ‖besselKRem μ ℓ w‖ ≤ 2 * ‖hankelA μ ℓ‖ * olverVar P.γ ℓ * Real.exp (‖μ ^ 2 - 1 / 4‖ * olverVar P.γ 1) :=
        dlmf_10_40_11 μ hℓ P
    _ ≤ 2 * ‖hankelA μ ℓ‖ * (besselVarC δ ℓ * Real.exp (-(ℓ * w.re))) * Real.exp (B * besselVarC δ 1) := by
        have e : ‖μ ^ 2 - 1 / 4‖ * olverVar P.γ 1 ≤ B * besselVarC δ 1 :=
          (mul_le_mul_of_nonneg_left h1' (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right (hB μ hμ) hV1)
        refine mul_le_mul (mul_le_mul_of_nonneg_left (hP ℓ hℓ) (by positivity)) (Real.exp_le_exp.2 e)
          (Real.exp_pos _).le (by positivity)
    _ ≤ 2 * A * (besselVarC δ ℓ * Real.exp (-(ℓ * w.re))) * Real.exp (B * besselVarC δ 1) := by
        have := hA μ hμ
        gcongr
    _ = _ := by ring

theorem besselKPre_ne_zero (w : ℂ) : besselKPre w ≠ 0 :=
  mul_ne_zero (mul_ne_zero (ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne') (Complex.exp_ne_zero _))
    (Complex.exp_ne_zero _)

theorem differentiable_besselKN_nu (w : ℂ) : Differentiable ℂ fun ν => besselKN ν w := by
  have e : (fun ν => besselKN ν w) = fun ν => (besselKPre w)⁻¹ * besselKL ν w := funext fun ν => by
    rw [besselKL_eq_KN, inv_mul_cancel_left₀ (besselKPre_ne_zero w)]
  rw [e]; exact (besselKL_entire_nu w).const_mul _

/-- **DLMF 10.40.8**: as `z → ∞` in `|ph z| ≤ 3π/2 − δ`, `ν` fixed,
`∂K_ν(z)/∂ν = (π/(2z))^{½}(νe^{−z}/z)(∑_{k<n}α_k(ν)/(8z)^k + O(z^{−n}))`. -/
theorem dlmf_10_40_8 (ν : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ π / 2) (n : ℕ) :
    ∃ C : ℝ, ∀ w : ℂ, |w.im| ≤ 3 * π / 2 - δ → 0 ≤ w.re → ∃ ρ : ℂ, ‖ρ‖ ≤ C * Real.exp (-(n * w.re)) ∧
      deriv (fun ν => besselKL ν w) ν = besselKPre w * (ν * cexp (-w)) *
        (∑ k ∈ Finset.range n, besselKalpha ν k / 8 ^ k * cexp (-(k : ℂ) * w) + ρ) := by
  rcases eq_or_ne ν 0 with rfl | hν
  · refine ⟨0, fun w _ _ => ⟨0, by simp, ?_⟩⟩
    rw [zero_mul, mul_zero, zero_mul]
    have h := deriv_comp_neg (fun ν => besselKL ν w) 0
    simp only [dlmf_10_27_3_L, neg_zero] at h
    exact self_eq_neg.1 h
  obtain ⟨M, hM⟩ := besselKRem_uniform ν hδ hδ' (Nat.le_add_left 1 n)
  refine ⟨M / ‖ν‖, fun w hw hR => ?_⟩
  set S := ∑ k ∈ Finset.range n, besselKalpha ν k / 8 ^ k * cexp (-(k : ℂ) * w) with hS
  -- the derivative of the remainder
  have hd : Differentiable ℂ fun μ => besselKRem μ (n + 1) w := by
    unfold besselKRem
    exact (differentiable_besselKN_nu w).sub (Differentiable.fun_sum fun k _ => (differentiable_hankelA k).mul_const _)
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hd.diffContOnCl
    fun μ hμ => hM μ hμ w hw hR
  rw [div_one] at hc
  have hsum : HasDerivAt (fun μ => ∑ k ∈ Finset.range (n + 1), hankelA μ k * cexp (-(k : ℂ) * w))
      (ν * cexp (-w) * S) ν := by
    have h1 : HasDerivAt (fun μ => ∑ k ∈ Finset.range n, hankelA μ (k + 1) * cexp (-((k + 1 : ℕ) : ℂ) * w))
        (∑ k ∈ Finset.range n, ν * besselKalpha ν k / 8 ^ k * cexp (-((k + 1 : ℕ) : ℂ) * w)) ν :=
      HasDerivAt.fun_sum fun k _ => (hasDerivAt_hankelA_succ ν k).mul_const _
    refine ((h1.add_const 1).congr_of_eventuallyEq (Eventually.of_forall fun μ => ?_)).congr_deriv ?_
    · beta_reduce
      rw [Finset.sum_range_succ', hankelA_zero]; simp
    · rw [hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show -((k + 1 : ℕ) : ℂ) * w = -w + -(k : ℂ) * w by push_cast; ring, Complex.exp_add]; ring
  have hKN := (differentiable_besselKN_nu w ν).hasDerivAt
  have hrem : deriv (fun μ => besselKRem μ (n + 1) w) ν = deriv (fun ν => besselKN ν w) ν - ν * cexp (-w) * S :=
    (hKN.sub hsum).deriv
  have hKL : deriv (fun ν => besselKL ν w) ν = besselKPre w * deriv (fun ν => besselKN ν w) ν := by
    simp only [besselKL_eq_KN]; exact (hKN.const_mul _).deriv
  have hne : ν * cexp (-w) ≠ 0 := mul_ne_zero hν (Complex.exp_ne_zero _)
  refine ⟨deriv (fun μ => besselKRem μ (n + 1) w) ν / (ν * cexp (-w)), ?_, ?_⟩
  · have h0 : 0 < ‖ν‖ := norm_pos_iff.2 hν
    rw [norm_div, norm_mul, norm_exp, neg_re, div_le_iff₀ (by positivity)]
    refine hc.trans (le_of_eq ?_)
    rw [show -(((n + 1 : ℕ) : ℝ) * w.re) = -(n * w.re) + -w.re by push_cast; ring, Real.exp_add]
    field_simp
  · rw [hKL, hrem]; field_simp; ring

end Azurite.DLMF
