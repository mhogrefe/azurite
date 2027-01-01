/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section11String

@[expose] public section

/-!
# DLMF 12.11.1–12.11.3: the string of complex zeros

`dlmf_12_11_1`: 12.11.1 with the corrected `τ_s`, and completeness of the strings `z_s`, `conj z_s`.
-/

open Complex Filter Topology Set
open scoped Real ComplexConjugate

namespace Azurite.DLMF

theorem tendsto_pczτ (a : ℝ) : Tendsto (fun s => ‖pczτ a s‖) atTop atTop ∧ Tendsto (fun s => (pczτ a s).re) atTop atTop ∧
    Tendsto (fun s => ‖pczLam (pczτ a s)‖ / ‖pczτ a s‖) atTop (𝓝 0) := by
  have hπ := Real.pi_pos
  have h1 : Tendsto (fun s : ℕ => (pczτ a s).re) atTop atTop := by
    have h2 : Tendsto (fun s : ℕ => 2 * (s : ℝ) - 1 / 2 + a) atTop atTop :=
      tendsto_atTop_add_const_right _ a (tendsto_atTop_add_const_right _ (-(1 / 2)) (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))
    exact (h2.atTop_mul_const hπ).congr fun s => (pczτ_re_im a s).1.symm
  have h2 := tendsto_atTop_mono (fun s => re_le_norm (pczτ a s)) h1
  refine ⟨h2, h1, ?_⟩
  have h3 : Tendsto (fun x : ℝ => (Real.log x + 2 * π) / x) atTop (𝓝 0) := by
    have l1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have := l1.add (tendsto_inv_atTop_zero.const_mul (2 * π))
    rw [mul_zero, add_zero] at this
    exact this.congr fun x => by ring
  refine squeeze_zero' (Eventually.of_forall fun s => by positivity) ?_ (h3.comp h2)
  filter_upwards [h2.eventually_ge_atTop 1] with s hs
  exact div_le_div_of_nonneg_right (norm_pczLam_le hs) (norm_nonneg _)

/-- 12.11.1 with a relative error term. -/
theorem pcz_rho {a K : ℝ} {T : ℂ} {s : ℕ} (k5 : 0 < (pczτ a s).re)
    (k6 : ‖cexp (pczW T) - pczApprox a (pczτ a s)‖ ≤ K * ‖pczτ a s‖ ^ (1 / 2 : ℝ) * (‖pczLam (pczτ a s)‖ / ‖pczτ a s‖) ^ 3) :
    ∃ ρ : ℂ, ‖ρ‖ ≤ K * (‖pczLam (pczτ a s)‖ / ‖pczτ a s‖) ^ 3 ∧ cexp (pczW T) = cexp (3 * π / 4 * I) * (2 * pczτ a s) ^ (1 / 2 : ℂ) *
      (1 - I * a * pczLam (pczτ a s) / (2 * pczτ a s) + (2 * a ^ 2 * pczLam (pczτ a s) ^ 2 - 8 * a ^ 2 * pczLam (pczτ a s) + 4 * a ^ 2 + 3) / (16 * pczτ a s ^ 2) + ρ) := by
  have hτ0 := ne_zero_of_re_pos_pcz k5
  set q := cexp (3 * π / 4 * I) * (2 * pczτ a s) ^ (1 / 2 : ℂ) with hq
  have hq0 : q ≠ 0 := mul_ne_zero (exp_ne_zero _) fun h0 => mul_ne_zero two_ne_zero hτ0 ((cpow_eq_zero_iff _ _).1 h0).1
  have hqn : ‖q‖ = 2 ^ (1 / 2 : ℝ) * ‖pczτ a s‖ ^ (1 / 2 : ℝ) := by
    rw [hq, norm_mul, show (3 * π / 4 * I : ℂ) = ((3 * π / 4 : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I, one_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real, norm_mul,
      RCLike.norm_ofNat, Real.mul_rpow two_pos.le (norm_nonneg _)]
  refine ⟨(cexp (pczW T) - pczApprox a (pczτ a s)) / q, ?_, ?_⟩
  · have hn : 0 < ‖pczτ a s‖ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (norm_pos_iff.2 hτ0) _
    have h21 : (1 : ℝ) ≤ 2 ^ (1 / 2 : ℝ) := Real.one_le_rpow one_le_two (by norm_num)
    rw [norm_div, hqn, div_le_iff₀ (by positivity)]
    have hle := k6
    have hKx : 0 ≤ K * ‖pczτ a s‖ ^ (1 / 2 : ℝ) * (‖pczLam (pczτ a s)‖ / ‖pczτ a s‖) ^ 3 := (norm_nonneg _).trans k6
    calc _ ≤ _ := k6
      _ ≤ K * ‖pczτ a s‖ ^ (1 / 2 : ℝ) * (‖pczLam (pczτ a s)‖ / ‖pczτ a s‖) ^ 3 * 2 ^ (1 / 2 : ℝ) := le_mul_of_one_le_right hKx h21
      _ = _ := by ring
  · rw [mul_add, mul_div_cancel₀ _ hq0, pczApprox, ← hq]; ring

/-- **DLMF 12.11.1–12.11.3** (with 12.11.2 corrected to `τ_s = (2s − ½ + a)π + i ln(π^{−½}2^{−a−½}Γ(½ + a))`), `a > −½`: there are zeros `z_s`, `s ≥ s₀`, of `U(a, z)` with
`z_s = e^{¾πi}√(2τ_s)(1 − iaλ_s/(2τ_s) + (2a²λ_s² − 8a²λ_s + 4a² + 3)/(16τ_s²) + O(λ_s³τ_s^{−3}))`, `λ_s = Log τ_s − ½πi`; all zeros of large modulus are among the `z_s`, `conj z_s`, and the `z_s` are distinct. -/
theorem dlmf_12_11_1 {a : ℝ} (ha : -1 / 2 < a) : ∃ (z : ℕ → ℂ) (s₀ : ℕ) (K : ℝ),
    (∀ s, s₀ ≤ s → pcfU a (z s) = 0 ∧ pcfU a (conj (z s)) = 0 ∧ 0 < (z s).im ∧ ∃ ρ : ℂ, ‖ρ‖ ≤ K * (‖pczLam (pczτ a s)‖ / ‖pczτ a s‖) ^ 3 ∧
      z s = cexp (3 * π / 4 * I) * (2 * pczτ a s) ^ (1 / 2 : ℂ) *
        (1 - I * a * pczLam (pczτ a s) / (2 * pczτ a s) + (2 * a ^ 2 * pczLam (pczτ a s) ^ 2 - 8 * a ^ 2 * pczLam (pczτ a s) + 4 * a ^ 2 + 3) / (16 * pczτ a s ^ 2) + ρ)) ∧
    (∀ s s', s₀ ≤ s → s₀ ≤ s' → z s = z s' → s = s') ∧
    ∃ R : ℝ, ∀ w : ℂ, R ≤ ‖w‖ → pcfU a w = 0 → ∃ s, s₀ ≤ s ∧ (w = z s ∨ w = conj (z s)) := by
  obtain ⟨T, s₀, K, h1, h2⟩ := exists_pcz_string ha
  have hconj (w : ℂ) (h : pcfU a w = 0) : pcfU a (conj w) = 0 := by
    have := (pcf_conj (a : ℂ) w).1
    rwa [conj_ofReal, h, map_zero] at this
  refine ⟨fun s => cexp (pczW (T s)), s₀, K, fun s hs => ?_, fun s s' hs hs' h => ?_, ?_⟩
  · obtain ⟨k1, k2, k3, k4, k5, k6, -⟩ := h1 s hs
    refine ⟨k3, hconj _ k3, ?_, ?_⟩
    · obtain ⟨i1, i2, -⟩ := pczW_im k1
      rw [exp_im]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) i2)
    · exact pcz_rho k5 k6
  · obtain ⟨k1, k2, -⟩ := h1 s hs
    obtain ⟨k1', k2', -⟩ := h1 s' hs'
    have hT : T s = T s' := by
      have e := congrArg (· ^ 2) h
      simp only [pczW_sq (ne_zero_of_re_pos_pcz k1), pczW_sq (ne_zero_of_re_pos_pcz k1')] at e
      exact mul_left_cancel₀ (mul_ne_zero (by norm_num) I_ne_zero) e
    have e2 : pczτ a s = pczτ a s' := by
      have : pczPhi a (pczτ a s) (T s) = pczPhi a (pczτ a s') (T s) := by rw [← k2]; nth_rw 2 [hT]; rw [← k2', hT]
      rw [pczPhi, pczPhi] at this; linear_combination this
    have e3 := congrArg re e2
    rw [(pczτ_re_im a s).1, (pczτ_re_im a s').1] at e3
    have e4 : (s : ℝ) = s' := by have := mul_right_cancel₀ Real.pi_pos.ne' e3; linarith
    exact_mod_cast e4
  · obtain ⟨R, hR⟩ := h2 s₀
    refine ⟨R, fun w hw h0 => ?_⟩
    rcases le_total 0 w.im with h | h
    · obtain ⟨s, hs, e⟩ := hR w hw h h0
      exact ⟨s, hs, Or.inl e⟩
    · obtain ⟨s, hs, e⟩ := hR (conj w) (by rwa [norm_conj]) (by rw [conj_im]; linarith) (hconj w h0)
      exact ⟨s, hs, Or.inr (by show w = conj (cexp (pczW (T s))); rw [← e, conj_conj])⟩

/-- `T − τ_s + iaλ_s → 0`: the zeros in terms of `T = ½iz²`. -/
theorem exists_pcz_seq {a : ℝ} (ha : -1 / 2 < a) : ∃ (T : ℕ → ℂ) (s₀ : ℕ), (∀ s, s₀ ≤ s → pcfU a (cexp (pczW (T s))) = 0 ∧ cexp (pczW (T s)) ^ 2 = -2 * I * T s) ∧
    Tendsto (fun s => T s - pczτ a s + I * a * pczLam (pczτ a s)) atTop (𝓝 0) ∧
    ∀ s₁, ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → 0 ≤ z.im → pcfU a z = 0 → ∃ s, s₁ ≤ s ∧ z = cexp (pczW (T s)) := by
  obtain ⟨T, s₀, K, h1, h2⟩ := exists_pcz_string ha
  refine ⟨T, s₀, fun s hs => ⟨(h1 s hs).2.2.1, pczW_sq (ne_zero_of_re_pos_pcz (h1 s hs).1)⟩, ?_, h2⟩
  have h3 := (tendsto_pczτ a).2.2.const_mul K
  rw [mul_zero] at h3
  refine squeeze_zero_norm' ?_ h3
  filter_upwards [eventually_ge_atTop s₀] with s hs using (h1 s hs).2.2.2.2.2.2

/-- `ph τ_s → 0`. -/
theorem tendsto_arg_pczτ (a : ℝ) : Tendsto (fun s => arg (pczτ a s)) atTop (𝓝 0) := by
  obtain ⟨h1, h2, -⟩ := tendsto_pczτ a
  have h3 : Tendsto (fun s => (pczτ a s).im / ‖pczτ a s‖) atTop (𝓝 0) := by
    refine Tendsto.congr (fun s => by rw [(pczτ_re_im a s).2]) (h1.inv_tendsto_atTop.const_mul (pczL a) |>.congr (fun s => (div_eq_mul_inv _ _).symm) |> fun h => by rwa [mul_zero] at h)
  have h4 := Real.continuous_arcsin.continuousAt.tendsto.comp h3
  rw [Real.arcsin_zero] at h4
  refine h4.congr' ?_
  filter_upwards [h2.eventually_ge_atTop 0] with s hs
  exact (arg_of_re_nonneg hs).symm

end Azurite.DLMF
