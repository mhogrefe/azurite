/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter2.Section8AiryEnv
public import Azurite.Texts.DLMF.Chapter2.Section8CaseIIError
public import Azurite.Texts.DLMF.Chapter10.Section21UnifBound

@[expose] public section

/-!
# Scale bounds for the Airy modulus functions on `(−∞, 0]` (§10.21(viii))

With `s = √(1 − x)`: `M(x)²s ≍ 1` and `N(x)² ≤ Cs` for `x ≤ 0`, hence `MN ≤ K`
(`airyM_sq_scale_upper`, `airyM_sq_scale_lower`, `airyN_sq_scale_upper`, `airyMN_le`): 9.8.20–9.8.21
with one term for `x ≤ −2`, compactness on `[−2, 0]`.
-/

open Set Finset

namespace Azurite.DLMF

theorem sqrt_one_sub_le {x : ℝ} (hx : x ≤ -1) : √(1 - x) ≤ √2 * √(-x) := by
  rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)

theorem airyM_sq_scale_upper : ∃ C : ℝ, ∀ x ≤ 0, airyM x ^ 2 * √(1 - x) ≤ C := by
  have hc : Continuous fun x : ℝ => airyM x ^ 2 * √(1 - x) :=
    (continuous_airyM.pow 2).mul (by fun_prop)
  obtain ⟨C₂, h₂⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max (√2 / Real.pi) C₂, fun x hx => ?_⟩
  rcases le_or_gt x (-1) with h | h
  · have h1 := sqrt_mul_airyM_sq_le (by linarith : x < 0)
    have h2 := sqrt_one_sub_le h
    have := Real.pi_pos
    calc airyM x ^ 2 * √(1 - x) ≤ airyM x ^ 2 * (√2 * √(-x)) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = √2 * (√(-x) * airyM x ^ 2) := by ring
      _ ≤ √2 * (1 / Real.pi) := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = √2 / Real.pi := by ring
      _ ≤ _ := le_max_left _ _
  · have := h₂ x ⟨h.le, hx⟩
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_right _ _))

theorem airyM_sq_scale_lower : ∃ c : ℝ, 0 < c ∧ ∀ x ≤ 0, c ≤ airyM x ^ 2 * √(1 - x) := by
  have hc : Continuous fun x : ℝ => airyM x ^ 2 * √(1 - x) :=
    (continuous_airyM.pow 2).mul (by fun_prop)
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 0)).exists_isMinOn
    (nonempty_Icc.2 (by norm_num)) hc.continuousOn
  have hpos : 0 < airyM x₀ ^ 2 * √(1 - x₀) :=
    mul_pos (pow_pos (airyM_pos _) 2) (Real.sqrt_pos.2 (by linarith [hx₀.2]))
  refine ⟨min (1 / (2 * Real.pi)) (airyM x₀ ^ 2 * √(1 - x₀)),
    lt_min (by positivity) hpos, fun x hx => ?_⟩
  rcases le_or_gt x (-2) with h | h
  · have hx0 : x < 0 := by linarith
    obtain ⟨-, h2⟩ := dlmf_9_8_20 hx0 1
    simp only [range_one, sum_singleton, pow_one, neg_mul, one_mul] at h2
    have hc1 : airyMCoeff 0 = 1 := by simp [airyMCoeff]
    have hc2 : airyMCoeff 1 = 5 / 32 := airyMCoeff_vals.2.1
    rw [hc1, hc2] at h2
    have hs : 0 < √(-x) := Real.sqrt_pos.2 (by linarith)
    have hp := Real.pi_pos
    have hx3 : 8 ≤ (-x) ^ 3 := by nlinarith [sq_nonneg x]
    -- `M² ≥ (1 − (5/32)/8)/(π√(−x))`
    simp only [mul_zero, pow_zero, div_one, mul_one] at h2
    have h3a : 5 / 32 / (-x) ^ 3 ≤ 5 / 256 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h3 : 1 / (Real.pi * √(-x)) * (5 / 32 / (-x) ^ 3) ≤ 1 / (Real.pi * √(-x)) * (5 / 256) :=
      mul_le_mul_of_nonneg_left h3a (by positivity)
    have hM : 1 / (Real.pi * √(-x)) * (1 - 5 / 256) ≤ airyM x ^ 2 := by linarith
    have hsx : √(-x) ≤ √(1 - x) := Real.sqrt_le_sqrt (by linarith)
    have : 1 / (2 * Real.pi) ≤ airyM x ^ 2 * √(1 - x) := by
      have e : 1 / (Real.pi * √(-x)) * (1 - 5 / 256) * √(-x) = (1 - 5 / 256) / Real.pi := by
        field_simp
      calc 1 / (2 * Real.pi) ≤ (1 - 5 / 256) / Real.pi := by
            rw [div_le_div_iff₀ (by positivity) hp]; nlinarith
        _ = 1 / (Real.pi * √(-x)) * (1 - 5 / 256) * √(-x) := e.symm
        _ ≤ airyM x ^ 2 * √(1 - x) := mul_le_mul hM hsx hs.le (sq_nonneg _)
    exact (min_le_left _ _).trans this
  · exact (min_le_right _ _).trans (hmin ⟨h.le, hx⟩)

theorem airyN_sq_scale_upper : ∃ C : ℝ, ∀ x ≤ 0, airyN x ^ 2 ≤ C * √(1 - x) := by
  obtain ⟨C₂, h₂⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 0)).exists_bound_of_continuousOn
    (continuous_airyN.pow 2).continuousOn
  refine ⟨max (2 / Real.pi) |C₂|, fun x hx => ?_⟩
  have hs1 : 1 ≤ √(1 - x) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 - x by linarith); rwa [Real.sqrt_one] at this
  rcases le_or_gt x (-2) with h | h
  · have hx0 : x < 0 := by linarith
    obtain ⟨-, h2⟩ := dlmf_9_8_21 hx0 le_rfl
    simp only [range_one, sum_singleton, pow_zero, div_one, pow_two, CharP.cast_eq_zero,
      mul_zero, sub_zero, Nat.cast_one, mul_one] at h2
    have hc1 : airyMCoeff 0 = 1 := by simp [airyMCoeff]
    have hc2 : airyMCoeff 1 = 5 / 32 := airyMCoeff_vals.2.1
    rw [hc1, hc2] at h2
    have hs : 0 ≤ √(-x) := Real.sqrt_nonneg _
    have hp := Real.pi_pos
    have hx3 : 8 ≤ (-x) ^ 3 := by nlinarith [sq_nonneg x]
    have h3 : √(-x) / Real.pi * (5 / 32 * ((6 + 1) / (6 - 1)) / (-x) ^ 3) ≤ √(-x) / Real.pi := by
      have : 5 / 32 * ((6 + 1) / (6 - 1)) / (-x) ^ 3 ≤ (1 : ℝ) := by
        rw [div_le_one (by positivity)]; nlinarith
      calc _ ≤ √(-x) / Real.pi * 1 := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := mul_one _
    have hsx : √(-x) ≤ √(1 - x) := Real.sqrt_le_sqrt (by linarith)
    have hN : airyN x ^ 2 ≤ 2 * (√(-x) / Real.pi) := by
      norm_num at h2 h3 ⊢; linarith
    calc airyN x ^ 2 ≤ 2 / Real.pi * √(-x) := hN.trans_eq (by ring)
      _ ≤ 2 / Real.pi * √(1 - x) := by gcongr
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · have := h₂ x ⟨h.le, hx⟩
    rw [Real.norm_eq_abs] at this
    calc airyN x ^ 2 ≤ |C₂| := (le_abs_self _).trans (this.trans (le_abs_self _))
      _ ≤ |C₂| * √(1 - x) := le_mul_of_one_le_right (abs_nonneg _) hs1
      _ ≤ _ := by gcongr; exact le_max_right _ _

theorem airyMN_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ x ≤ 0, airyM x * airyN x ≤ K := by
  obtain ⟨C₁, h₁⟩ := airyM_sq_scale_upper
  obtain ⟨C₂, h₂⟩ := airyN_sq_scale_upper
  refine ⟨√(|C₁| * |C₂|), Real.sqrt_nonneg _, fun x hx => ?_⟩
  have hs : 0 < √(1 - x) := Real.sqrt_pos.2 (by linarith)
  have hM := h₁ x hx
  have hN := h₂ x hx
  have h0 : 0 ≤ airyM x * airyN x := (mul_pos (airyM_pos x) (airyN_pos x)).le
  rw [← Real.sqrt_sq h0]
  refine Real.sqrt_le_sqrt ?_
  have hC₂ : 0 ≤ C₂ := by
    have := (sq_nonneg (airyN x)).trans hN
    exact nonneg_of_mul_nonneg_left this hs
  have e : (airyM x * airyN x) ^ 2 * √(1 - x) = (airyM x ^ 2 * √(1 - x)) * airyN x ^ 2 := by ring
  have h3 : (airyM x * airyN x) ^ 2 * √(1 - x) ≤ |C₁| * (C₂ * √(1 - x)) := by
    rw [e]; exact mul_le_mul ((le_abs_self _).trans' hM) hN (sq_nonneg _) (abs_nonneg _)
  rw [abs_of_nonneg hC₂]
  have : (airyM x * airyN x) ^ 2 * √(1 - x) ≤ |C₁| * C₂ * √(1 - x) := by linarith
  exact le_of_mul_le_mul_right this hs

theorem eAi_le_sqrt_two_mul_airyM (x : ℝ) : eAi x ≤ √2 * airyM x := by
  rcases le_or_gt x airyC with h | h
  · rw [eAi_of_le h]
    have := airyM_pos x
    have : (1 : ℝ) ≤ √2 := by rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith
  · rw [eAi_of_gt h]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (airyM_envelope x).1)
      (Real.sqrt_nonneg _)

theorem envAiD_le_two_airyN (x : ℝ) : envAiD x ≤ 2 * airyN x := by
  rw [envAiD]
  have h1 := (airyN_envelope x).1
  have h2 := (airyN_envelope x).2
  have hr : eAi x / eBi x ≤ 1 :=
    (div_le_one (lt_of_lt_of_le (eAi_pos x) (eAi_le_eBi x))).2 (eAi_le_eBi x)
  have hr0 : 0 ≤ eAi x / eBi x := div_nonneg (eAi_pos x).le ((eAi_pos x).le.trans (eAi_le_eBi x))
  nlinarith [abs_nonneg (Airy.BiD x)]

end Azurite.DLMF
