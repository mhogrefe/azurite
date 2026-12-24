/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20YBi
public import Azurite.Texts.DLMF.Chapter10.Section20JWr

@[expose] public section

/-!
# Airy functions against the derivative envelopes

`|Ai(x)|(1 + |x|^{1/2}) ≤ K env Ai′(x)`, `env Ai(x) ≤ K env Ai′(x)` and the same for `Bi`
(`envAiD`, `envBiD` of §2.8). For `x ≥ 1`: `|Ai′(x)| ≥ x^{1/2}Ai(x)` (9.7.5–9.7.6); for
`x ≤ −1`: `|x|^{1/2}M(x)² ≤ 1/π ≤ N(x)²/|x|^{1/2}` (9.8.20–9.8.21); in between by compactness.
-/

open Filter Topology Set
open scoped Real

namespace Azurite.DLMF

theorem ratio_bound {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (hg0 : ∀ x, 0 < g x)
    {K₀ : ℝ} (hout : ∀ x, 1 ≤ |x| → f x ≤ K₀ * g x) : ∃ K, ∀ x, f x ≤ K * g x := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hf.div hg fun x => (hg0 x).ne').continuousOn
  refine ⟨max K₀ M, fun x => ?_⟩
  rcases le_or_gt 1 |x| with h | h
  · exact (hout x h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hg0 x).le)
  · have hx : x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    have := hM x hx
    rw [Real.norm_eq_abs, abs_le] at this
    have h2 : f x / g x ≤ max K₀ M := this.2.trans (le_max_right _ _)
    rwa [div_le_iff₀ (hg0 x)] at h2

theorem airyAiDPref_eq_mul {x : ℝ} (hx : 0 < x) : airyAiDPref x = airyAiPref x * √x := by
  unfold airyAiDPref airyAiPref
  have h4 : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx _
  have hs : x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = √x := by
    rw [← Real.rpow_add hx, Real.sqrt_eq_rpow]; norm_num
  rw [← hs]; field_simp

/-- `x^{1/2}Ai(x) ≤ |Ai′(x)|` for `x ≥ 1`. -/
theorem sqrt_mul_airyAi_le {x : ℝ} (hx : 1 ≤ x) : √x * Airy.Ai x ≤ |Airy.AiD x| := by
  have hx0 : 0 < x := by linarith
  have h1 := (dlmf_9_7_5_real hx0 0).2
  simp only [Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero, pow_zero, one_mul,
    div_one] at h1
  have hu : airyU 0 = 1 := by simp [airyU]
  rw [hu, mul_one] at h1
  have h2 := (dlmf_9_7_6_real hx0 le_rfl).1
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, div_one] at h2
  have hv : airyV 0 = 1 := by simp [airyV, airyU]
  rw [hv] at h2
  have hP : 0 < airyAiPref x := by unfold airyAiPref; positivity
  have hPD : 0 < airyAiDPref x := by rw [airyAiDPref_eq_mul hx0]; positivity
  have h3 : airyAiDPref x ≤ -Airy.AiD x := by
    norm_num at h2
    rw [le_div_iff₀ hPD, one_mul] at h2
    exact h2
  rw [airyAiDPref_eq_mul hx0] at h3
  have hs := Real.sqrt_nonneg x
  calc √x * Airy.Ai x ≤ √x * airyAiPref x := mul_le_mul_of_nonneg_left h1 hs
    _ = airyAiPref x * √x := mul_comm _ _
    _ ≤ -Airy.AiD x := h3
    _ ≤ |Airy.AiD x| := neg_le_abs _

/-- `x^{1/2}M(x) ≤ N(x)` for `x ≤ −1`. -/
theorem sqrt_mul_airyM_le {x : ℝ} (hx : x ≤ -1) : √(-x) * airyM x ≤ airyN x := by
  have hx0 : x < 0 := by linarith
  have hM := airyMScaled_le hx0
  rw [airyMScaled] at hM
  have hN := (dlmf_9_8_21 hx0 le_rfl).1
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, add_zero, sub_zero,
    div_one, pow_zero] at hN
  have hc0 : airyMCoeff 0 = 1 := by simp [airyMCoeff]
  rw [hc0] at hN
  norm_num at hN
  have hs := Real.sqrt_nonneg (-x)
  have hs2 : √(-x) ^ 2 = -x := Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ √(-x) := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  have hπ := Real.pi_pos
  have hsq : (√(-x) * airyM x) ^ 2 ≤ airyN x ^ 2 := by
    have e1 : (√(-x) * airyM x) ^ 2 = √(-x) * (√(-x) * airyM x ^ 2) := by
      rw [mul_pow, hs2]; nlinarith [hs2]
    rw [e1]
    have e2 : √(-x) * (√(-x) * airyM x ^ 2) ≤ √(-x) * (1 / π) := mul_le_mul_of_nonneg_left hM hs
    have e3 : √(-x) * (1 / π) ≤ airyN x ^ 2 := by
      have : √(-x) / π ≤ airyN x ^ 2 := by linarith
      rwa [mul_one_div]
    linarith
  exact (pow_le_pow_iff_left₀ (by have := airyM_pos x; positivity) (Real.sqrt_nonneg _)
    two_ne_zero).1 hsq

theorem airyN_le_abs_add (x : ℝ) : airyN x ≤ |Airy.AiD x| + |Airy.BiD x| := by
  rw [airyN, Real.sqrt_le_left (by positivity)]
  nlinarith [abs_nonneg (Airy.AiD x), abs_nonneg (Airy.BiD x), sq_abs (Airy.AiD x),
    sq_abs (Airy.BiD x)]

theorem airyN_le_envAiD {x : ℝ} (hx : x ≤ airyC) : airyN x ≤ envAiD x := by
  rw [envAiD, eAi_of_le hx, eBi_of_le hx, div_self (airyM_pos x).ne', mul_one]
  exact airyN_le_abs_add x

theorem airyN_le_envBiD {x : ℝ} (hx : x ≤ airyC) : airyN x ≤ envBiD x := by
  rw [envBiD, eAi_of_le hx, eBi_of_le hx, div_self (airyM_pos x).ne', mul_one, add_comm]
  exact airyN_le_abs_add x

theorem abs_AiD_le_envAiD (x : ℝ) : |Airy.AiD x| ≤ envAiD x := by
  unfold envAiD
  have := eAi_pos x; have := eBi_pos x
  have : 0 ≤ |Airy.BiD x| * (eAi x / eBi x) := by positivity
  linarith

theorem abs_BiD_le_envBiD (x : ℝ) : |Airy.BiD x| ≤ envBiD x := by
  unfold envBiD
  have := eAi_pos x; have := eBi_pos x
  have : 0 ≤ |Airy.AiD x| * (eBi x / eAi x) := by positivity
  linarith

theorem AiD_BiD_ne (x : ℝ) : Airy.AiD x ≠ 0 ∨ Airy.BiD x ≠ 0 := by
  by_contra h
  push Not at h
  have hw := Airy.wronskian_Ai_Bi x
  rw [h.1, h.2] at hw
  have : (1 / π : ℝ) ≠ 0 := by have := Real.pi_pos; positivity
  exact this (by linarith)

theorem envAiD_pos (x : ℝ) : 0 < envAiD x := by
  unfold envAiD
  have hr : 0 < eAi x / eBi x := div_pos (eAi_pos x) (eBi_pos x)
  rcases AiD_BiD_ne x with h | h
  · have := abs_pos.2 h; have : 0 ≤ |Airy.BiD x| * (eAi x / eBi x) := by positivity
    linarith
  · have := mul_pos (abs_pos.2 h) hr; have := abs_nonneg (Airy.AiD x); linarith

theorem envBiD_pos (x : ℝ) : 0 < envBiD x := by
  unfold envBiD
  have hr : 0 < eBi x / eAi x := div_pos (eBi_pos x) (eAi_pos x)
  rcases AiD_BiD_ne x with h | h
  · have := mul_pos (abs_pos.2 h) hr; have := abs_nonneg (Airy.BiD x); linarith
  · have := abs_pos.2 h; have : 0 ≤ |Airy.AiD x| * (eBi x / eAi x) := by positivity
    linarith

theorem continuous_envAiD : Continuous envAiD :=
  continuous_airyAiD.abs.add (continuous_airyBiD.abs.mul
    (continuous_eAi.div continuous_eBi fun x => (eBi_pos x).ne'))

theorem continuous_envBiD : Continuous envBiD :=
  continuous_airyBiD.abs.add (continuous_airyAiD.abs.mul
    (continuous_eBi.div continuous_eAi fun x => (eAi_pos x).ne'))

theorem abs_airyM_bound {x : ℝ} (hx : x ≤ -1) {f : ℝ} (hf : |f| ≤ airyM x) :
    |f| * (1 + √|x|) ≤ 2 * airyN x := by
  have h := sqrt_mul_airyM_le hx
  have hs1 : 1 ≤ √(-x) := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  rw [abs_of_neg (by linarith : x < 0)]
  have hM := (airyM_pos x).le
  calc |f| * (1 + √(-x)) ≤ airyM x * (2 * √(-x)) :=
        mul_le_mul hf (by linarith) (by positivity) hM
    _ = 2 * (√(-x) * airyM x) := by ring
    _ ≤ 2 * airyN x := by linarith

theorem abs_Ai_le_airyM (x : ℝ) : |Airy.Ai x| ≤ airyM x := by
  rw [airyM]; exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (Airy.Bi x)])

theorem abs_Bi_le_airyM (x : ℝ) : |Airy.Bi x| ≤ airyM x := by
  rw [airyM]; exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (Airy.Ai x)])

/-- **`|Ai(x)|(1 + |x|^{1/2}) ≤ K env Ai′(x)`.** -/
theorem airyAi_envD : ∃ K, ∀ x, |Airy.Ai x| * (1 + √|x|) ≤ K * envAiD x := by
  refine ratio_bound (continuous_airyAi.abs.mul (continuous_const.add
    (Real.continuous_sqrt.comp continuous_abs))) continuous_envAiD envAiD_pos (K₀ := 2)
    fun x hx => ?_
  rcases le_or_gt 0 x with h0 | h0
  · have hx1 : 1 ≤ x := by rwa [abs_of_nonneg h0] at hx
    have hA := airyAi_pos_of_ge_c (show airyC ≤ x by linarith [airyC_lt])
    have h1 := sqrt_mul_airyAi_le hx1
    have hs1 : 1 ≤ √x := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hx1
    rw [abs_of_pos hA, abs_of_nonneg h0]
    have := abs_AiD_le_envAiD x
    nlinarith
  · have hx1 : x ≤ -1 := by rw [abs_of_neg h0] at hx; linarith
    exact (abs_airyM_bound hx1 (abs_Ai_le_airyM x)).trans
      (mul_le_mul_of_nonneg_left (airyN_le_envAiD (by linarith [airyC_gt])) (by norm_num))

/-- **`|Bi(x)|(1 + |x|^{1/2}) ≤ K env Bi′(x)`.** -/
theorem airyBi_envD : ∃ K, ∀ x, |Airy.Bi x| * (1 + √|x|) ≤ K * envBiD x := by
  refine ratio_bound (continuous_airyBi.abs.mul (continuous_const.add
    (Real.continuous_sqrt.comp continuous_abs))) continuous_envBiD envBiD_pos (K₀ := 2)
    fun x hx => ?_
  rcases le_or_gt 0 x with h0 | h0
  · have hx1 : 1 ≤ x := by rwa [abs_of_nonneg h0] at hx
    have hc : airyC < x := by linarith [airyC_lt]
    have hA := airyAi_pos_of_ge_c hc.le
    have hB := airyBi_pos_of_ge_c hc.le
    have h1 := sqrt_mul_airyAi_le hx1
    have hs1 : 1 ≤ √x := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hx1
    have hE : √x * Airy.Bi x ≤ envBiD x := by
      unfold envBiD
      rw [eAi_of_gt hc, eBi_of_gt hc,
        show √2 * Airy.Bi x / (√2 * Airy.Ai x) = Airy.Bi x / Airy.Ai x by field_simp]
      have h2 : √x * Airy.Bi x ≤ |Airy.AiD x| * (Airy.Bi x / Airy.Ai x) := by
        rw [mul_div_assoc', le_div_iff₀ hA]; nlinarith
      have := abs_nonneg (Airy.BiD x)
      linarith
    rw [abs_of_pos hB, abs_of_nonneg h0]
    nlinarith
  · have hx1 : x ≤ -1 := by rw [abs_of_neg h0] at hx; linarith
    exact (abs_airyM_bound hx1 (abs_Bi_le_airyM x)).trans
      (mul_le_mul_of_nonneg_left (airyN_le_envBiD (by linarith [airyC_gt])) (by norm_num))

/-- **`env Ai ≤ K env Ai′`.** -/
theorem eAi_envD : ∃ K, ∀ x, eAi x ≤ K * envAiD x := by
  obtain ⟨K, hK⟩ := airyAi_envD
  refine ratio_bound continuous_eAi continuous_envAiD envAiD_pos (K₀ := 2 * K + 2) fun x hx => ?_
  rcases le_or_gt 0 x with h0 | h0
  · have hc : airyC < x := by linarith [airyC_lt]
    rw [eAi_of_gt hc]
    have hA := airyAi_pos_of_ge_c hc.le
    have h := hK x
    rw [abs_of_pos hA] at h
    have hs : 0 ≤ √|x| := Real.sqrt_nonneg _
    have h2 : √2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have := envAiD_pos x
    have h3 : Airy.Ai x * √|x| ≥ 0 := by positivity
    nlinarith
  · have hx1 : x ≤ -1 := by rw [abs_of_neg h0] at hx; linarith
    rw [eAi_of_le (by linarith [airyC_gt])]
    have h := abs_airyM_bound hx1 (f := airyM x) (by rw [abs_of_pos (airyM_pos x)])
    have hN := airyN_le_envAiD (show x ≤ airyC by linarith [airyC_gt])
    have hK0 : 0 ≤ K := by
      have := hK x; have := envAiD_pos x
      nlinarith [abs_nonneg (Airy.Ai x), Real.sqrt_nonneg |x|]
    have hs : 0 ≤ √|x| := Real.sqrt_nonneg _
    have hM := (airyM_pos x).le
    rw [abs_of_pos (airyM_pos x)] at h
    have hE := envAiD_pos x
    have h3 : airyM x * √|x| ≥ 0 := mul_nonneg hM hs
    nlinarith

/-- **`env Bi ≤ K env Bi′`.** -/
theorem eBi_envD : ∃ K, ∀ x, eBi x ≤ K * envBiD x := by
  obtain ⟨K, hK⟩ := airyBi_envD
  refine ratio_bound continuous_eBi continuous_envBiD envBiD_pos (K₀ := 2 * K + 2) fun x hx => ?_
  rcases le_or_gt 0 x with h0 | h0
  · have hc : airyC < x := by linarith [airyC_lt]
    rw [eBi_of_gt hc]
    have hB := airyBi_pos_of_ge_c hc.le
    have h := hK x
    rw [abs_of_pos hB] at h
    have hs : 0 ≤ √|x| := Real.sqrt_nonneg _
    have h2 : √2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have := envBiD_pos x
    nlinarith
  · have hx1 : x ≤ -1 := by rw [abs_of_neg h0] at hx; linarith
    rw [eBi_of_le (by linarith [airyC_gt])]
    have h := abs_airyM_bound hx1 (f := airyM x) (by rw [abs_of_pos (airyM_pos x)])
    have hN := airyN_le_envBiD (show x ≤ airyC by linarith [airyC_gt])
    rw [abs_of_pos (airyM_pos x)] at h
    have hs : 0 ≤ √|x| := Real.sqrt_nonneg _
    have hM := (airyM_pos x).le
    have := envBiD_pos x
    have hK0 : 0 ≤ K := by
      have := hK x
      nlinarith [abs_nonneg (Airy.Bi x)]
    nlinarith

end Azurite.DLMF
