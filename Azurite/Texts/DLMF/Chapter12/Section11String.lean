/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section11Fixed

@[expose] public section

/-!
# DLMF §12.11(ii): asymptotic expansions of the large complex zeros of `U(a, z)`, `a > −½`

`pczτ a s = (2s − ½ + a)π + i ln(π^{−½}2^{−a−½}Γ(½ + a))`. DLMF 12.11.2 has `(2s + ½ − a)π`, which is wrong unless `2a` is an odd integer (`dlmf_12_11_2_erratum`).
`dlmf_12_11_1`: for `s ≥ s₀` there are zeros `z_s` with 12.11.1, and every zero of sufficiently large modulus is a `z_s` or a `conj z_s`.
-/

open Complex Filter Topology Set
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-- **DLMF 12.11.2** (corrected). -/
noncomputable def pczτ (a : ℝ) (s : ℕ) : ℂ := (2 * s - 1 / 2 + a) * π + pczL a * I
/-- The right-hand side of **12.11.1** without the error term. -/
noncomputable def pczApprox (a : ℝ) (τ : ℂ) : ℂ := cexp (3 * π / 4 * I) * (2 * τ) ^ (1 / 2 : ℂ) *
  (1 - I * a * pczLam τ / (2 * τ) + (2 * a ^ 2 * pczLam τ ^ 2 - 8 * a ^ 2 * pczLam τ + 4 * a ^ 2 + 3) / (16 * τ ^ 2))

theorem pczτ_re_im (a : ℝ) (s : ℕ) : (pczτ a s).re = (2 * s - 1 / 2 + a) * π ∧ (pczτ a s).im = pczL a := by
  have e : pczτ a s = (((2 * s - 1 / 2 + a) * π : ℝ) : ℂ) + (pczL a : ℂ) * I := by rw [pczτ]; push_cast; ring
  rw [e]; simp

/-- Large zeros in the closed upper half-plane lie in the sector `5π/8 ≤ ph z ≤ 7π/8`. -/
theorem pcz_large_zero {a : ℝ} (ha : -1 / 2 < a) : ∃ R : ℝ, 1 ≤ R ∧ ∀ z : ℂ, R ≤ ‖z‖ → 0 ≤ z.im → pcfU a z = 0 → 5 * π / 8 ≤ arg z ∧ arg z ≤ 7 * π / 8 := by
  have hπ := Real.pi_pos
  obtain ⟨C₁, h1⟩ := dlmf_12_9_1 (a : ℂ) (δ := π / 8) (by positivity) 1
  obtain ⟨C₂, hC₂, h2⟩ := exists_pcfUN_bound_shift (a : ℂ) (δ := π / 8) (by positivity) 1
  have hΓ : 0 < Real.Gamma (1 / 2 + a) := Real.Gamma_pos_of_pos (by linarith)
  set κ : ℝ := √(2 * π) / Real.Gamma (1 / 2 + a) with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨2 + |C₁| + 2 * C₂ + 17 / κ, by have := abs_nonneg C₁; have : 0 < 17 / κ := by positivity
                                         linarith, fun z hz him h0 => ?_⟩
  have hC1 := abs_nonneg C₁
  have hk : 0 < 17 / κ := by positivity
  have hr2 : 2 ≤ ‖z‖ := by linarith
  have hr0 : 0 < ‖z‖ := by linarith
  have hz0 : z ≠ 0 := norm_pos_iff.1 hr0
  have harg0 : 0 ≤ arg z := arg_nonneg_iff.2 him
  constructor
  · by_contra h
    obtain ⟨ρ, hρ, e⟩ := h1 z (abs_le.2 ⟨by linarith, by linarith [not_le.1 h]⟩) (by linarith)
    rw [e, mul_eq_zero, or_iff_right (mul_ne_zero (exp_ne_zero _) fun h3 => hz0 ((cpow_eq_zero_iff _ _).1 h3).1)] at h0
    simp only [Finset.sum_range_one, pow_zero, mul_zero, ascPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero, Nat.cast_one, mul_one, div_one] at h0
    have h4 : ‖ρ‖ = 1 := by rw [show ρ = -1 by linear_combination h0, norm_neg, norm_one]
    have h5 : C₁ * ‖z‖ ^ (-(2 * (1 : ℕ) : ℤ)) < 1 := by
      rw [zpow_neg, ← div_eq_mul_inv, div_lt_one (by positivity)]
      have : ‖z‖ ^ (2 * (1 : ℕ) : ℤ) = ‖z‖ ^ 2 := by norm_cast
      rw [this]; nlinarith [le_abs_self C₁]
    linarith
  · by_contra h
    have h' := not_le.1 h
    have hpi := arg_le_pi z
    have hre : (log z).re = Real.log ‖z‖ := log_re z
    have hE : Real.exp (2 * (log z).re) = ‖z‖ ^ 2 := by rw [hre, show 2 * Real.log ‖z‖ = ((2 : ℕ) : ℝ) * Real.log ‖z‖ by push_cast; ring, Real.exp_natCast_mul, Real.exp_log hr0]
    obtain ⟨b1, b2⟩ := h2 1 (log z) (Or.inl rfl) (by rw [hre]; exact Real.log_nonneg (by linarith))
    rw [log_im] at b1 b2
    have c1 := b1 (abs_le.2 ⟨by linarith, by linarith⟩)
    have c2 := b2 (abs_le.2 ⟨by linarith, by linarith⟩)
    have hsmall : C₂ * Real.exp (-(2 * (1 : ℕ) * (log z).re)) ≤ 1 / 2 := by
      rw [Nat.cast_one, mul_one, Real.exp_neg, hE, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; nlinarith
    have hAs : pcfAs a 1 (cexp (log z)) = 1 := by simp [pcfAs]
    have hBs : pcfBs a 1 (cexp (log z)) = 1 := by simp [pcfBs]
    rw [hBs] at c1; rw [hAs] at c2
    have two := pcfU_two_terms (a : ℂ) (log z) (σ := 1) (Or.inl rfl)
    replace c1 := c1.trans hsmall
    replace c2 := c2.trans hsmall
    push_cast at c1 c2
    set P := pcfUN a (log z - 1 * π * I) with hP
    set Q := pcfUN (-a) (log z - 1 * π / 2 * I) with hQ
    have nP : ‖P‖ ≤ 2 := by have := norm_le_norm_add_norm_sub' P 1; rw [norm_one] at this; linarith
    have nQ : 1 / 2 ≤ ‖Q‖ := by have := norm_le_norm_add_norm_sub Q 1; rw [norm_one] at this; linarith
    have hG : Gamma (1 / 2 + (a : ℂ)) = (Real.Gamma (1 / 2 + a) : ℝ) := by rw [← Gamma_ofReal]; push_cast; rfl
    rw [exp_log hz0, h0, hG, show ((√(2 * π) : ℝ) : ℂ) / (Real.Gamma (1 / 2 + a) : ℝ) = (κ : ℂ) by rw [hκ]; push_cast; rfl] at two
    have e3 : cexp (1 / 4 * z ^ 2) * cexp ((a - 1 / 2) * log z) = cexp (-(1 / 4 * z ^ 2)) * cexp (-((a + 1 / 2) * log z)) * cexp (1 / 2 * z ^ 2 + 2 * a * log z) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    rw [e3] at two
    have hPQ : P = -(1 * I * κ * cexp (-(1 * I * π * a)) * cexp (1 / 2 * z ^ 2 + 2 * a * log z) * Q) := by
      refine mul_left_cancel₀ (mul_ne_zero (exp_ne_zero (-(1 / 4 * z ^ 2))) (exp_ne_zero (-((a + 1 / 2) * log z)))) ?_
      linear_combination -two
    have n1 : ‖cexp (-(1 * I * π * a))‖ = 1 := by rw [show (-(1 * I * π * a) : ℂ) = ((-(π * a) : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
    have hzre : ‖z‖ ^ 2 / 2 ≤ (z ^ 2).re := by
      have e4 : z ^ 2 = (‖z‖ ^ 2 : ℝ) * cexp (((2 * arg z : ℝ) : ℂ) * I) := by
        nth_rw 1 [← norm_mul_exp_arg_mul_I z]; rw [mul_pow, ← Complex.exp_natCast_mul]; push_cast; ring_nf
      rw [e4, re_ofReal_mul, exp_ofReal_mul_I_re, div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Real.cos_pi_div_three, ← Real.cos_two_pi_sub (2 * arg z)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    have n2 : ‖cexp (1 / 2 * z ^ 2 + 2 * a * log z)‖ ≥ ‖z‖ / 4 := by
      rw [Complex.norm_exp]
      have e5 : (1 / 2 * z ^ 2 + 2 * a * log z : ℂ).re = 1 / 2 * (z ^ 2).re + 2 * a * Real.log ‖z‖ := by
        rw [show (1 / 2 * z ^ 2 + 2 * a * log z : ℂ) = ((1 / 2 : ℝ) : ℂ) * z ^ 2 + ((2 * a : ℝ) : ℂ) * log z by push_cast; ring, add_re, re_ofReal_mul, re_ofReal_mul, log_re]
      rw [e5]
      have hl := Real.log_nonneg (show 1 ≤ ‖z‖ by linarith)
      have h6 : ‖z‖ ^ 2 / 4 - Real.log ‖z‖ ≤ 1 / 2 * (z ^ 2).re + 2 * a * Real.log ‖z‖ := by nlinarith
      refine le_trans ?_ (Real.exp_le_exp.2 h6)
      rw [Real.exp_sub, Real.exp_log hr0, le_div_iff₀ hr0]
      have := Real.add_one_le_exp (‖z‖ ^ 2 / 4)
      linarith
    have n3 := congrArg norm hPQ
    rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, n1, norm_one, norm_I, Complex.norm_real, Real.norm_of_nonneg hκ0.le, one_mul, one_mul, mul_one] at n3
    have n4 : κ * (‖z‖ / 4) * (1 / 2) ≤ ‖P‖ := by rw [n3]; exact mul_le_mul (mul_le_mul_of_nonneg_left n2 hκ0.le) nQ (by norm_num) (by positivity)
    have n5 : 17 / κ < ‖z‖ := by linarith
    rw [div_lt_iff₀ hκ0] at n5
    nlinarith

/-- `T = ½iz²` for `z` in the sector. -/
theorem pczT_of_sector {z : ℂ} (hz : z ≠ 0) (h1 : 5 * π / 8 ≤ arg z) (h2 : arg z ≤ 7 * π / 8) :
    pczW (I / 2 * z ^ 2) = log z ∧ ‖I / 2 * z ^ 2‖ = ‖z‖ ^ 2 / 2 ∧ ‖I / 2 * z ^ 2‖ / 2 ≤ (I / 2 * z ^ 2).re := by
  have hπ := Real.pi_pos
  have e1 : 2 * (I / 2 * z ^ 2) = cexp (2 * log z - 3 * π / 2 * I) := by
    rw [Complex.exp_sub, show (2 : ℂ) * log z = ((2 : ℕ) : ℂ) * log z by push_cast; rfl, Complex.exp_natCast_mul, exp_log hz, show (3 * π / 2 * I : ℂ) = π * I + π / 2 * I by ring, Complex.exp_add, exp_pi_mul_I,
      exp_pi_div_two_mul_I]
    field_simp; linear_combination I_sq
  have him : (2 * log z - 3 * π / 2 * I : ℂ).im = 2 * arg z - 3 * π / 2 := by
    rw [show (2 * log z - 3 * π / 2 * I : ℂ) = ((2 : ℝ) : ℂ) * log z - ((3 * π / 2 : ℝ) : ℂ) * I by push_cast; ring, sub_im, im_ofReal_mul, im_ofReal_mul, log_im, I_im, mul_one]
  have hn : ‖I / 2 * z ^ 2‖ = ‖z‖ ^ 2 / 2 := by rw [norm_mul, norm_div, norm_I, norm_pow, RCLike.norm_ofNat]; ring
  refine ⟨?_, hn, ?_⟩
  · rw [pczW, e1, log_exp (by rw [him]; linarith) (by rw [him]; linarith)]; ring
  · have h3 : (2 * (I / 2 * z ^ 2)).re = Real.exp (2 * log z - 3 * π / 2 * I : ℂ).re * Real.cos (2 * arg z - 3 * π / 2) := by rw [e1, exp_re, him]
    have h4 : ‖2 * (I / 2 * z ^ 2)‖ = Real.exp (2 * log z - 3 * π / 2 * I : ℂ).re := by rw [e1, Complex.norm_exp]
    rw [← h4, norm_mul, RCLike.norm_ofNat] at h3
    have h5 : (2 * (I / 2 * z ^ 2)).re = 2 * (I / 2 * z ^ 2).re := by simp
    have h6 : 1 / 2 ≤ Real.cos (2 * arg z - 3 * π / 2) := by
      rw [← Real.cos_abs, ← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩)
    nlinarith [norm_nonneg (I / 2 * z ^ 2)]

/-- The solutions `T_s` of the zero equation, and all large zeros. -/
theorem exists_pcz_string {a : ℝ} (ha : -1 / 2 < a) : ∃ (T : ℕ → ℂ) (s₀ : ℕ) (K : ℝ), (∀ s, s₀ ≤ s → 0 < (T s).re ∧ T s = pczPhi a (pczτ a s) (T s) ∧ pcfU a (cexp (pczW (T s))) = 0 ∧
      1 ≤ ‖pczLam (pczτ a s)‖ ∧ 0 < (pczτ a s).re ∧
      ‖cexp (pczW (T s)) - pczApprox a (pczτ a s)‖ ≤ K * ‖pczτ a s‖ ^ (1 / 2 : ℝ) * (‖pczLam (pczτ a s)‖ / ‖pczτ a s‖) ^ 3 ∧
      ‖T s - pczτ a s + I * a * pczLam (pczτ a s)‖ ≤ K * (‖pczLam (pczτ a s)‖ / ‖pczτ a s‖)) ∧
    ∀ s₁, ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → 0 ≤ z.im → pcfU a z = 0 → ∃ s, s₁ ≤ s ∧ z = cexp (pczW (T s)) := by
  have hπ := Real.pi_pos
  obtain ⟨R₁, hR₁, hlip⟩ := exists_pczPhi_lip a
  obtain ⟨C, R₂, hC, hR₂, hH⟩ := exists_pczH_bound a
  obtain ⟨K, R₃, hK⟩ := pcz_expansion a
  set R := R₁ + R₂ with hR
  have hlip' : ∀ c T T' : ℂ, R ≤ T.re → R ≤ T'.re → ‖pczPhi a c T - pczPhi a c T'‖ ≤ 1 / 2 * ‖T - T'‖ := fun c T T' h1 h2 => hlip c T T' (by linarith) (by linarith)
  obtain ⟨X, hX⟩ := exists_pcz_fixed a |pczL a| (by linarith : 1 ≤ R) hlip'
  -- `ℜτ_s → ∞`
  have hτlarge (Y : ℝ) : ∃ s₀ : ℕ, ∀ s, s₀ ≤ s → Y ≤ (pczτ a s).re := by
    obtain ⟨s₀, hs₀⟩ := exists_nat_gt (|Y| + 1)
    refine ⟨s₀, fun s hs => ?_⟩
    have h1 : (s₀ : ℝ) ≤ s := by exact_mod_cast hs
    rw [(pczτ_re_im a s).1]
    have h2 : |Y| ≤ 2 * s - 1 / 2 + a := by have := abs_nonneg Y; linarith
    have h3 := le_abs_self Y
    nlinarith [abs_nonneg Y, Real.pi_gt_three]
  obtain ⟨s₀, hs₀⟩ := hτlarge (max X (max R₃ 3))
  have hex (s : ℕ) : ∃ T : ℂ, s₀ ≤ s → R ≤ T.re ∧ T = pczPhi a (pczτ a s) T ∧ ‖T - pczτ a s‖ ≤ ‖pczτ a s‖ / 4 := by
    by_cases hs : s₀ ≤ s
    · obtain ⟨T, hT⟩ := hX (pczτ a s) ((le_max_left _ _).trans (hs₀ s hs)) (by rw [(pczτ_re_im a s).2])
      exact ⟨T, fun _ => hT⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose T hT using hex
  have hfixiff {T' : ℂ} (h1 : 0 < T'.re) (h2 : R₂ ≤ ‖T'‖) : pcfU a (cexp (pczW T')) = 0 ↔ ∃ m : ℤ, T' = (2 * m - 1 / 2 + a) * π + pczL a * I - I * a * pczLam T' - I * pczH a T' := by
    obtain ⟨k1, k2, -⟩ := hH T' h1 h2
    exact pcz_eq_zero_iff ha h1 k1 k2
  refine ⟨T, s₀, |K| * 2 ^ (1 / 2 : ℝ) + |K|, fun s hs => ?_, fun s₁ => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hT s hs
    have hτ3 : 3 ≤ (pczτ a s).re := ((le_max_right _ _).trans (le_max_right _ _)).trans (hs₀ s hs)
    have hτn : (pczτ a s).re ≤ ‖pczτ a s‖ := re_le_norm _
    have hτR : R₃ ≤ ‖pczτ a s‖ := (((le_max_left _ _).trans (le_max_right _ _)).trans (hs₀ s hs)).trans hτn
    have hTr : 0 < (T s).re := by linarith
    have hlam : 1 ≤ ‖pczLam (pczτ a s)‖ := by
      have e : (pczLam (pczτ a s)).re = Real.log ‖pczτ a s‖ := by
        rw [pczLam, show (π / 2 * I : ℂ) = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, sub_re, log_re, re_ofReal_mul, I_re, mul_zero, sub_zero]
      refine le_trans ?_ (re_le_norm _)
      rw [e, Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_three]
    obtain ⟨k1, k2⟩ := hK (pczτ a s) (T s) hτR (by linarith) hTr hlam h3 h2
    have hx : 0 ≤ ‖pczLam (pczτ a s)‖ / ‖pczτ a s‖ := by positivity
    refine ⟨hTr, h2, (hfixiff hTr (by have := re_le_norm (T s); linarith)).2 ⟨s, ?_⟩, hlam, by linarith, ?_, ?_⟩
    · nth_rw 1 [h2]; rw [pczPhi, pczτ]; push_cast; ring
    · have hτ0 : pczτ a s ≠ 0 := ne_zero_of_re_pos_pcz (by linarith)
      have hq : cexp (3 * π / 4 * I) * (2 * pczτ a s) ^ (1 / 2 : ℂ) ≠ 0 := mul_ne_zero (exp_ne_zero _) fun h0 => mul_ne_zero two_ne_zero hτ0 ((cpow_eq_zero_iff _ _).1 h0).1
      have hqn : ‖cexp (3 * π / 4 * I) * (2 * pczτ a s) ^ (1 / 2 : ℂ)‖ = 2 ^ (1 / 2 : ℝ) * ‖pczτ a s‖ ^ (1 / 2 : ℝ) := by
        rw [norm_mul, show (3 * π / 4 * I : ℂ) = ((3 * π / 4 : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I, one_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real, norm_mul,
          RCLike.norm_ofNat, Real.mul_rpow two_pos.le (norm_nonneg _)]
      have e : cexp (pczW (T s)) - pczApprox a (pczτ a s) = cexp (3 * π / 4 * I) * (2 * pczτ a s) ^ (1 / 2 : ℂ) * (cexp (pczW (T s)) / (cexp (3 * π / 4 * I) * (2 * pczτ a s) ^ (1 / 2 : ℂ)) -
          (1 - I * a * pczLam (pczτ a s) / (2 * pczτ a s) + (2 * a ^ 2 * pczLam (pczτ a s) ^ 2 - 8 * a ^ 2 * pczLam (pczτ a s) + 4 * a ^ 2 + 3) / (16 * pczτ a s ^ 2))) := by
        rw [mul_sub, mul_div_cancel₀ _ hq, pczApprox]
      rw [e, norm_mul, hqn]
      have hx3 : 0 ≤ (‖pczLam (pczτ a s)‖ / ‖pczτ a s‖) ^ 3 := by positivity
      calc _ ≤ 2 ^ (1 / 2 : ℝ) * ‖pczτ a s‖ ^ (1 / 2 : ℝ) * (|K| * (‖pczLam (pczτ a s)‖ / ‖pczτ a s‖) ^ 3) :=
            mul_le_mul_of_nonneg_left (k1.trans (mul_le_mul_of_nonneg_right (le_abs_self K) hx3)) (by positivity)
        _ = |K| * 2 ^ (1 / 2 : ℝ) * ‖pczτ a s‖ ^ (1 / 2 : ℝ) * (‖pczLam (pczτ a s)‖ / ‖pczτ a s‖) ^ 3 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg K]) (by positivity)) hx3
    · exact k2.trans (mul_le_mul_of_nonneg_right (by have := le_abs_self K; have : 0 ≤ |K| * 2 ^ (1 / 2 : ℝ) := by positivity
                                                     linarith) hx)
  · obtain ⟨R₄, hR₄, hsec⟩ := pcz_large_zero ha
    -- `|a|(ln x + 2π) + C ≤ x/4`
    have hlog : ∀ᶠ x : ℝ in atTop, |a| * (Real.log x + 2 * π) + C ≤ x / 4 := by
      have h1 : Tendsto (fun x : ℝ => (|a| * (Real.log x + 2 * π) + C) / x) atTop (𝓝 0) := by
        have l1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
        have l2 : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
        have := (l1.const_mul |a|).add (l2.const_mul (|a| * (2 * π) + C))
        rw [mul_zero, mul_zero, add_zero] at this
        exact this.congr fun x => by ring
      filter_upwards [h1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)), eventually_gt_atTop 0] with x hx hx0
      rw [div_lt_iff₀ hx0] at hx; linarith
    obtain ⟨Y, hY⟩ := eventually_atTop.1 hlog
    set m₀ := s₀ + s₁ with hm₀
    set Z := |Y| + 2 * R + 4 * ((2 * m₀ + |a|) * π) with hZ
    have hZ0 : 0 ≤ (2 * (m₀ : ℝ) + |a|) * π := by positivity
    refine ⟨R₄ + 2 * Z + 2, fun z hz him h0 => ?_⟩
    have hR0 : 1 ≤ R := by linarith
    have hZ1 : 0 ≤ Z := by have := abs_nonneg Y; linarith
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
    obtain ⟨a1, a2⟩ := hsec z (by linarith) him h0
    obtain ⟨t1, t2, t3⟩ := pczT_of_sector hz0 a1 a2
    set T' := I / 2 * z ^ 2 with hT'
    have hTZ : Z ≤ ‖T'‖ := by rw [t2]; nlinarith
    have hYT : Y ≤ ‖T'‖ := by have := le_abs_self Y; linarith
    have hRT : R ≤ T'.re := by have := abs_nonneg Y; linarith
    have hzT : cexp (pczW T') = z := by rw [t1, exp_log hz0]
    have hTr : 0 < T'.re := by linarith
    have hR2 : R₂ ≤ ‖T'‖ := by have := re_le_norm T'; linarith
    obtain ⟨m, hm⟩ := (hfixiff hTr hR2).1 (by rw [hzT]; exact h0)
    -- `m` is large
    have hmr : ((2 * m - 1 / 2 + a) * π : ℝ) ≥ ‖T'‖ / 4 := by
      have e : (((2 * m - 1 / 2 + a) * π : ℝ) : ℂ) + pczL a * I = T' + (I * a * pczLam T' + I * pczH a T') := by push_cast; linear_combination -hm
      have e1 := congrArg re e
      rw [add_re, ofReal_re, add_re, re_ofReal_mul, I_re, mul_zero, add_zero] at e1
      have b1 : ‖I * a * pczLam T' + I * pczH a T'‖ ≤ ‖T'‖ / 4 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_mul, norm_I, one_mul, one_mul, Complex.norm_real, Real.norm_eq_abs]
        have hT1 : 1 ≤ ‖T'‖ := by linarith
        have k1 := (hH T' hTr hR2).2.2.2.2
        have k2 : C / ‖T'‖ ≤ C := div_le_self hC hT1
        have k6 : |a| * ‖pczLam T'‖ ≤ |a| * (Real.log ‖T'‖ + 2 * π) := mul_le_mul_of_nonneg_left (norm_pczLam_le hT1) (abs_nonneg a)
        have k5 := hY _ hYT
        linarith
      have b2 := (abs_le.1 ((abs_re_le_norm _).trans b1)).1
      rw [e1]; linarith
    have hm1 : (m₀ : ℝ) ≤ m := by
      by_contra h5
      have h6 := not_le.1 h5
      have h7 : (2 * m - 1 / 2 + a) * π < (2 * m₀ + |a|) * π := mul_lt_mul_of_pos_right (by linarith [le_abs_self a]) hπ
      have := abs_nonneg Y
      linarith
    have hm2 : (m₀ : ℤ) ≤ m := by exact_mod_cast hm1
    obtain ⟨s, rfl⟩ : ∃ s : ℕ, m = s := ⟨m.toNat, by omega⟩
    have hs : m₀ ≤ s := by exact_mod_cast hm2
    obtain ⟨h1, h2, -⟩ := hT s (by omega)
    refine ⟨s, by omega, ?_⟩
    have hT'fix : T' = pczPhi a (pczτ a s) T' := by nth_rw 1 [hm]; rw [pczPhi, pczτ]; push_cast; ring
    have h9 := hlip' (pczτ a s) T' (T s) hRT h1
    rw [← hT'fix, ← h2] at h9
    have h10 : ‖T' - T s‖ = 0 := by linarith [norm_nonneg (T' - T s)]
    rw [← hzT, sub_eq_zero.1 (norm_eq_zero.1 h10)]

end Azurite.DLMF
