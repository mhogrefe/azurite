/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section10Upper

@[expose] public section

/-!
# DLMF §12.10(ii)–(v): expansions in elementary functions

The real forms of `exists_pcfN0_bound`, `exists_pcfNp_bound`, `exists_pcfNm_bound`; `U(a, x) = pcfUr a x`, `V(a, x) = pcfVr a x`, `U′`, `V′` are `pcfUDr`, `pcfVDr`.
Every `~` is stated as: for each `n` there are `C`, `u₀` such that for `μ² ≥ u₀` and all `t` in the region the partial sum with `n` terms has an error of absolute value
at most `C μ^{−2n}` (`C μ^{−4n}` for the double series).

* 12.10.3–12.10.6 (`t ≥ 1 + δ`): the formulas for `V` are the real part of the expansion of `ΓV − iU`.
* 12.10.18–12.10.21 (`|t| ≤ 1 − δ`): `ΓV + iU = 2g(1 − t²)^{−¼}e^{iχ}(∑Qₛ(p)μ^{−2s} + …)`, `p = −it/(1 − t²)^{½}`; real and imaginary parts.
* 12.10.25, 12.10.29 (every real `t`).
-/

open Complex Set Filter Topology Polynomial
open scoped Real

namespace Azurite.DLMF

/-! ### Variables and coefficients -/

/-- **DLMF 12.10.7**: `ξ = ½t√(t² − 1) − ½ln(t + √(t² − 1))`. -/
noncomputable def pcfξ (t : ℝ) : ℝ := 1 / 2 * t * √(t ^ 2 - 1) - 1 / 2 * Real.log (t + √(t ^ 2 - 1))
/-- **DLMF 12.10.23**: `η = ½arccos t − ½t√(1 − t²)`. -/
noncomputable def pcfη (t : ℝ) : ℝ := 1 / 2 * Real.arccos t - 1 / 2 * t * √(1 - t ^ 2)
/-- **DLMF 12.10.26**: `ξ̄ = ½t√(t² + 1) + ½ln(t + √(t² + 1))`. -/
noncomputable def pcfξb (t : ℝ) : ℝ := 1 / 2 * t * √(t ^ 2 + 1) + 1 / 2 * Real.log (t + √(t ^ 2 + 1))

/-- **DLMF 12.10.8**: `𝒜ₛ(t) = uₛ(t)/(t² − 1)^{3s/2}`, `ℬₛ(t) = vₛ(t)/(t² − 1)^{3s/2}`. -/
noncomputable def pcfcA (s : ℕ) (t : ℝ) : ℝ := aeval t (pcfuP s) / (t ^ 2 - 1) ^ (3 / 2 * s : ℝ)
noncomputable def pcfcB (s : ℕ) (t : ℝ) : ℝ := aeval t (pcfvP s) / (t ^ 2 - 1) ^ (3 / 2 * s : ℝ)
/-- **DLMF 12.10.24**: `𝒜̃ₛ(t) = uₛ(t)/(1 − t²)^{3s/2}`, `ℬ̃ₛ(t) = vₛ(t)/(1 − t²)^{3s/2}`. -/
noncomputable def pcfcAt (s : ℕ) (t : ℝ) : ℝ := aeval t (pcfuP s) / (1 - t ^ 2) ^ (3 / 2 * s : ℝ)
noncomputable def pcfcBt (s : ℕ) (t : ℝ) : ℝ := aeval t (pcfvP s) / (1 - t ^ 2) ^ (3 / 2 * s : ℝ)
/-- **DLMF 12.10.27, 12.10.30**: `ūₛ(t) = iˢuₛ(−it)`, `v̄ₛ(t) = iˢvₛ(−it)`. -/
noncomputable def pcfubP (s : ℕ) (t : ℝ) : ℂ := I ^ s * aeval (-I * t) (pcfuP s)
noncomputable def pcfvbP (s : ℕ) (t : ℝ) : ℂ := I ^ s * aeval (-I * t) (pcfvP s)

theorem aeval_ofReal' (P : ℚ[X]) (x : ℝ) : aeval (x : ℂ) P = ((aeval x P : ℝ) : ℂ) := by
  rw [← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply]

theorem rpow_three_half {x : ℝ} (hx : 0 < x) (s : ℕ) : x ^ (3 / 2 * s : ℝ) = √x ^ (3 * s) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]; congr 1; push_cast; ring

/-- The functions of `Section10LG` at real `t > 1`. -/
theorem lg_real_gt {t : ℝ} (ht : 1 < t) : lgr 1 t = (√(t ^ 2 - 1) : ℝ) ∧ lgρ 1 t = (((t ^ 2 - 1) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ∧ lgξ 1 t = (pcfξ t : ℝ) ∧ lgp 1 t = ((t / √(t ^ 2 - 1) : ℝ) : ℂ) := by
  have h0 : 0 < t ^ 2 - 1 := by nlinarith
  have hq : lgq 1 (t : ℂ) = ((t ^ 2 - 1 : ℝ) : ℂ) := by rw [lgq]; push_cast; rfl
  have hr : lgr 1 (t : ℂ) = (√(t ^ 2 - 1) : ℝ) := by
    rw [lgr, hq, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow h0.le, ← Real.sqrt_eq_rpow]
  have hs : 0 < t + √(t ^ 2 - 1) := by have := Real.sqrt_nonneg (t ^ 2 - 1); linarith
  refine ⟨hr, ?_, ?_, by rw [lgp, hr, ofReal_div]⟩
  · rw [lgρ, hq, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow h0.le]
  · rw [lgξ, hr, ← ofReal_add, ← ofReal_log hs.le, pcfξ]; push_cast; ring

/-- The truncated expansions at real `t > 1`. -/
theorem lgS_real_gt {t : ℝ} (ht : 1 < t) (c : ℝ) (n : ℕ) (μ : ℝ) : lgS lgQ c n (μ ^ 2) (lgp 1 t) = ((∑ s ∈ Finset.range n, c ^ s * (pcfcA s t / μ ^ (2 * s)) : ℝ) : ℂ) ∧
    lgS (lgDer lgQ) c n (μ ^ 2) (lgp 1 t) = ((∑ s ∈ Finset.range n, c ^ s * (pcfcB s t / μ ^ (2 * s)) : ℝ) : ℂ) := by
  have h0 : 0 < t ^ 2 - 1 := by nlinarith
  obtain ⟨h1, h2⟩ := lg_sqrt ht
  have key (P : ℕ → ℚ[X]) (U : ℕ → ℝ) (hU : ∀ s, U s = aeval (t / √(t ^ 2 - 1)) (P s)) :
      lgS P c n (μ ^ 2) (lgp 1 t) = ((∑ s ∈ Finset.range n, c ^ s * (U s / μ ^ (2 * s)) : ℝ) : ℂ) := by
    rw [lgS, (lg_real_gt ht).2.2.2]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← ofReal_div, aeval_ofReal', hU, pow_mul]; ring
  refine ⟨key lgQ (fun s => pcfcA s t) fun s => ?_, key (lgDer lgQ) (fun s => pcfcB s t) fun s => ?_⟩
  · simp only [pcfcA]; rw [pcfuP_aeval s h1 h2.ne', rpow_three_half h0, mul_div_cancel_left₀ _ (by positivity)]
  · simp only [pcfcB]; rw [pcfvP_aeval s h1 h2.ne', rpow_three_half h0, mul_div_cancel_left₀ _ (by positivity)]

/-- `U`, `ΓV` and the derivatives are real. -/
theorem pcfμ_real (μ t : ℝ) : pcfUμ μ t = (pcfUr (-(1 / 2 * μ ^ 2)) (μ * t * √2) : ℝ) ∧ pcfVμ μ t = ((Real.Gamma (1 / 2 + 1 / 2 * μ ^ 2) * pcfVr (-(1 / 2 * μ ^ 2)) (μ * t * √2) : ℝ) : ℂ) ∧
    pcfUDμ μ t = (pcfUDr (-(1 / 2 * μ ^ 2)) (μ * t * √2) : ℝ) ∧ pcfVDμ μ t = ((Real.Gamma (1 / 2 + 1 / 2 * μ ^ 2) * pcfVDr (-(1 / 2 * μ ^ 2)) (μ * t * √2) : ℝ) : ℂ) := by
  have e1 : (-((μ : ℂ) ^ 2 / 2)) = ((-(1 / 2 * μ ^ 2) : ℝ) : ℂ) := by push_cast; ring
  have e2 : (μ : ℂ) * (√2 : ℝ) * t = ((μ * t * √2 : ℝ) : ℂ) := by push_cast; ring
  have e3 : 1 / 2 + μ ^ 2 / 2 = 1 / 2 + 1 / 2 * μ ^ 2 := by ring
  have hD (a x : ℝ) : pcfUD a x = pcfUDr a x ∧ pcfVD a x = pcfVDr a x := by
    constructor
    · exact (isPCFOn_pcfU a x (mem_univ _)).1.comp_ofReal.unique (((hasDerivAt_pcf_real a x).1.1.ofReal_comp).congr_of_eventuallyEq (Eventually.of_forall fun y => (pcf_ofReal a y).1))
    · exact (isPCFOn_pcfV a x (mem_univ _)).1.comp_ofReal.unique (((hasDerivAt_pcf_real a x).2.1.ofReal_comp).congr_of_eventuallyEq (Eventually.of_forall fun y => (pcf_ofReal a y).2))
  rw [pcfUμ, pcfVμ, pcfUDμ, pcfVDμ, e1, e2, e3, (pcf_ofReal _ _).1, (pcf_ofReal _ _).2, (hD _ _).1, (hD _ _).2, ofReal_mul, ofReal_mul]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### (ii) `t ≥ 1 + δ` -/

theorem abs_re_sub_le {z : ℂ} {x ε : ℝ} (h : ‖z - x‖ ≤ ε) : |z.re - x| ≤ ε := by
  have := (abs_re_le_norm (z - x)).trans h; simpa using this

/-- **DLMF 12.10.3, 12.10.4**: uniformly for `t ≥ 1 + δ`,
`U(−½μ², μt√2) = (g(μ)e^{−μ²ξ}/(t² − 1)^{¼})(∑_{s<n}𝒜ₛ(t)/μ^{2s} + O(μ^{−2n}))`,
`U′(−½μ², μt√2) = −(μ/√2)g(μ)(t² − 1)^{¼}e^{−μ²ξ}(∑_{s<n}ℬₛ(t)/μ^{2s} + O(μ^{−2n}))`. -/
theorem dlmf_12_10_3_4 {δ : ℝ} (hδ : 0 < δ) (n : ℕ) : ∃ C u₀ : ℝ, ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → ∀ t : ℝ, 1 + δ ≤ t →
    (∃ ρ : ℝ, |ρ| ≤ C / μ ^ (2 * n) ∧ pcfUr (-(1 / 2 * μ ^ 2)) (μ * t * √2) =
      pcfg μ * Real.exp (-(μ ^ 2 * pcfξ t)) / (t ^ 2 - 1) ^ (1 / 4 : ℝ) * (∑ s ∈ Finset.range n, pcfcA s t / μ ^ (2 * s) + ρ)) ∧
    ∃ ρ : ℝ, |ρ| ≤ C / μ ^ (2 * n) ∧ pcfUDr (-(1 / 2 * μ ^ 2)) (μ * t * √2) =
      -(μ / √2 * pcfg μ * (t ^ 2 - 1) ^ (1 / 4 : ℝ) * Real.exp (-(μ ^ 2 * pcfξ t))) * (∑ s ∈ Finset.range n, pcfcB s t / μ ^ (2 * s) + ρ) := by
  obtain ⟨C, u₀, -, -, h⟩ := exists_pcfN0_bound (δ := min δ 1) (lt_min hδ one_pos) (min_le_right _ _) n
  refine ⟨C, u₀, fun μ hμ hu t ht => ?_⟩
  have ht1 : 1 < t := by linarith
  have h0 : 0 < t ^ 2 - 1 := by nlinarith
  obtain ⟨-, e1, e2, -⟩ := lg_real_gt ht1
  obtain ⟨s1, s2⟩ := lgS_real_gt ht1 1 n μ
  obtain ⟨u1, -, u3, -⟩ := pcfμ_real μ t
  obtain ⟨k1, k2⟩ := h μ hμ hu t (Or.inl (by rw [ofReal_re]; linarith [min_le_left δ 1]))
  have hg := pcfg_pos hμ
  set r := (t ^ 2 - 1) ^ (1 / 4 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos h0 _
  have hs2 : 0 < √2 := by positivity
  have hss : √2 * √2 = 2 := Real.mul_self_sqrt two_pos.le
  have hE : Real.exp (-(μ ^ 2 * pcfξ t)) * Real.exp (μ ^ 2 * pcfξ t) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have eE : cexp (((μ ^ 2 : ℝ) : ℂ) * (pcfξ t : ℝ)) = (Real.exp (μ ^ 2 * pcfξ t) : ℝ) := by rw [← ofReal_mul, ← ofReal_exp]
  rw [ofReal_one] at s1 s2
  rw [pcfN0, e1, e2, u1, eE, s1, ← pow_mul] at k1
  rw [pcfN0D, e1, e2, u3, eE, s2, ← pow_mul] at k2
  simp only [one_pow, one_mul] at k1 k2
  refine ⟨⟨r * Real.exp (μ ^ 2 * pcfξ t) * pcfUr (-(1 / 2 * μ ^ 2)) (μ * t * √2) / pcfg μ - ∑ s ∈ Finset.range n, pcfcA s t / μ ^ (2 * s), ?_, ?_⟩,
    ⟨-(√2 / μ * Real.exp (μ ^ 2 * pcfξ t) * pcfUDr (-(1 / 2 * μ ^ 2)) (μ * t * √2) / (r * pcfg μ)) - ∑ s ∈ Finset.range n, pcfcB s t / μ ^ (2 * s), ?_, ?_⟩⟩
  · rw [← Real.norm_eq_abs, ← Complex.norm_real]; refine le_trans (le_of_eq ?_) k1; congr 1; push_cast; ring
  · rw [add_sub_cancel]; generalize pcfUr (-(1 / 2 * μ ^ 2)) (μ * t * √2) = W; field_simp; linear_combination (-W) * hE
  · rw [← Real.norm_eq_abs, ← Complex.norm_real]; refine le_trans (le_of_eq ?_) k2; congr 1; push_cast; ring
  · rw [add_sub_cancel]; generalize pcfUDr (-(1 / 2 * μ ^ 2)) (μ * t * √2) = W; field_simp; linear_combination (-W) * hE

/-- **DLMF 12.10.5, 12.10.6**: uniformly for `t ≥ 1 + δ`,
`V(−½μ², μt√2) = (2g(μ)/Γ(½ + ½μ²))(e^{μ²ξ}/(t² − 1)^{¼})(∑_{s<n}(−1)ˢ𝒜ₛ(t)/μ^{2s} + O(μ^{−2n}))`,
`V′(−½μ², μt√2) = (√2μg(μ)/Γ(½ + ½μ²))(t² − 1)^{¼}e^{μ²ξ}(∑_{s<n}(−1)ˢℬₛ(t)/μ^{2s} + O(μ^{−2n}))`. -/
theorem dlmf_12_10_5_6 {δ : ℝ} (hδ : 0 < δ) (n : ℕ) : ∃ C u₀ : ℝ, ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → ∀ t : ℝ, 1 + δ ≤ t →
    (∃ ρ : ℝ, |ρ| ≤ C / μ ^ (2 * n) ∧ pcfVr (-(1 / 2 * μ ^ 2)) (μ * t * √2) =
      2 * pcfg μ / Real.Gamma (1 / 2 + 1 / 2 * μ ^ 2) * (Real.exp (μ ^ 2 * pcfξ t) / (t ^ 2 - 1) ^ (1 / 4 : ℝ)) * (∑ s ∈ Finset.range n, (-1) ^ s * (pcfcA s t / μ ^ (2 * s)) + ρ)) ∧
    ∃ ρ : ℝ, |ρ| ≤ C / μ ^ (2 * n) ∧ pcfVDr (-(1 / 2 * μ ^ 2)) (μ * t * √2) =
      √2 * μ * pcfg μ / Real.Gamma (1 / 2 + 1 / 2 * μ ^ 2) * (t ^ 2 - 1) ^ (1 / 4 : ℝ) * Real.exp (μ ^ 2 * pcfξ t) * (∑ s ∈ Finset.range n, (-1) ^ s * (pcfcB s t / μ ^ (2 * s)) + ρ) := by
  obtain ⟨C, u₀, -, -, h⟩ := exists_pcfNp_bound (δ := min δ 1) (lt_min hδ one_pos) (min_le_right _ _) n
  refine ⟨C, u₀, fun μ hμ hu t ht => ?_⟩
  have ht1 : 1 < t := by linarith
  have h0 : 0 < t ^ 2 - 1 := by nlinarith
  obtain ⟨-, e1, e2, -⟩ := lg_real_gt ht1
  obtain ⟨s1, s2⟩ := lgS_real_gt ht1 (-1) n μ
  obtain ⟨u1, u2, u3, u4⟩ := pcfμ_real μ t
  obtain ⟨k1, k2⟩ := h μ hμ hu t (by simp) (Or.inl ⟨by rw [ofReal_re]; linarith, by
    rw [← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith [min_le_left δ 1]⟩)
  have hg := pcfg_pos hμ
  have hΓ : 0 < Real.Gamma (1 / 2 + 1 / 2 * μ ^ 2) := Real.Gamma_pos_of_pos (by positivity)
  set r := (t ^ 2 - 1) ^ (1 / 4 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos h0 _
  have hs2 : 0 < √2 := by positivity
  have hss : √2 * √2 = 2 := Real.mul_self_sqrt two_pos.le
  have hE : Real.exp (-(μ ^ 2 * pcfξ t)) * Real.exp (μ ^ 2 * pcfξ t) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have eE : cexp (-(((μ ^ 2 : ℝ) : ℂ) * (pcfξ t : ℝ))) = (Real.exp (-(μ ^ 2 * pcfξ t)) : ℝ) := by rw [← ofReal_mul, ← ofReal_neg, ← ofReal_exp]
  rw [ofReal_neg, ofReal_one] at s1 s2
  rw [pcfNp, e1, e2, u1, u2, eE, s1, ← pow_mul] at k1
  rw [pcfNpD, e1, e2, u3, u4, eE, s2, ← pow_mul] at k2
  have m1 : (((r : ℝ) : ℂ) * (Real.exp (-(μ ^ 2 * pcfξ t)) : ℝ) * (((Real.Gamma (1 / 2 + 1 / 2 * μ ^ 2) * pcfVr (-(1 / 2 * μ ^ 2)) (μ * t * √2) : ℝ) : ℂ) -
      I * (pcfUr (-(1 / 2 * μ ^ 2)) (μ * t * √2) : ℝ)) / (2 * pcfg μ)).re = r * Real.exp (-(μ ^ 2 * pcfξ t)) * (Real.Gamma (1 / 2 + 1 / 2 * μ ^ 2) * pcfVr (-(1 / 2 * μ ^ 2)) (μ * t * √2)) / (2 * pcfg μ) := by
    rw [show (2 * (pcfg μ : ℂ)) = ((2 * pcfg μ : ℝ) : ℂ) by push_cast; rfl, div_ofReal_re, ← ofReal_mul, re_ofReal_mul]; simp
  have m2 : (((√2 : ℝ) : ℂ) / μ * (Real.exp (-(μ ^ 2 * pcfξ t)) : ℝ) * (((Real.Gamma (1 / 2 + 1 / 2 * μ ^ 2) * pcfVDr (-(1 / 2 * μ ^ 2)) (μ * t * √2) : ℝ) : ℂ) -
      I * (pcfUDr (-(1 / 2 * μ ^ 2)) (μ * t * √2) : ℝ)) / ((r : ℝ) * (2 * pcfg μ))).re = √2 / μ * Real.exp (-(μ ^ 2 * pcfξ t)) * (Real.Gamma (1 / 2 + 1 / 2 * μ ^ 2) * pcfVDr (-(1 / 2 * μ ^ 2)) (μ * t * √2)) / (r * (2 * pcfg μ)) := by
    rw [show ((r : ℝ) : ℂ) * (2 * (pcfg μ : ℂ)) = ((r * (2 * pcfg μ) : ℝ) : ℂ) by push_cast; rfl, div_ofReal_re, ← ofReal_div, ← ofReal_mul, re_ofReal_mul]; simp
  have k1' := abs_re_sub_le k1
  have k2' := abs_re_sub_le k2
  rw [m1] at k1'; rw [m2] at k2'
  refine ⟨⟨_, k1', ?_⟩, ⟨_, k2', ?_⟩⟩
  · rw [add_sub_cancel]; generalize pcfVr (-(1 / 2 * μ ^ 2)) (μ * t * √2) = W; field_simp; linear_combination (-W) * hE
  · rw [add_sub_cancel]; generalize pcfVDr (-(1 / 2 * μ ^ 2)) (μ * t * √2) = W; field_simp; linear_combination (-(W * √2 ^ 2)) * hE - W * hss

/-! ### (iv) `|t| ≤ 1 − δ` -/

theorem lg_real_lt {t : ℝ} (ht : |t| < 1) : lgr 1 t = I * (√(1 - t ^ 2) : ℝ) ∧ lgρ 1 t = (((1 - t ^ 2) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * cexp (π / 4 * I) ∧ lgξ 1 t = -(I * (pcfη t : ℝ)) := by
  have h1 : 0 < 1 - t ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  obtain ⟨l, u⟩ := abs_lt.1 ht
  have hup := lgUp_of_real ht
  have hl : log (lgq 1 (t : ℂ)) = ((Real.log (1 - t ^ 2) : ℝ) : ℂ) + π * I := by
    have h2 := hup.log_neg
    rw [show -lgq 1 (t : ℂ) = ((1 - t ^ 2 : ℝ) : ℂ) by rw [lgq]; push_cast; ring, ← ofReal_log h1.le] at h2
    rw [h2]; ring
  have hr : lgr 1 (t : ℂ) = I * (√(1 - t ^ 2) : ℝ) := by
    rw [lgr, cpow_def_of_ne_zero hup.q_ne, hl, add_mul, Complex.exp_add, show (π * I * (1 / 2) : ℂ) = π / 2 * I by ring, exp_pi_div_two_mul_I,
      Real.sqrt_eq_rpow, Real.rpow_def_of_pos h1]
    push_cast; ring
  refine ⟨hr, ?_, ?_⟩
  · rw [lgρ, cpow_def_of_ne_zero hup.q_ne, hl, add_mul, Complex.exp_add, Real.rpow_def_of_pos h1]
    push_cast; congr 2; ring
  · have e : (t : ℂ) + lgr 1 t = cexp ((Real.arccos t : ℝ) * I) := by
      rw [hr, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_arccos l.le u.le, Real.sin_arccos]; ring
    have h2 := Real.arccos_nonneg t
    have h3 := Real.arccos_le_pi t
    have hlog : log ((t : ℂ) + lgr 1 t) = (Real.arccos t : ℝ) * I := by
      rw [e, Complex.log_exp] <;> simp <;> linarith [Real.pi_pos]
    rw [lgξ, hlog, hr, pcfη]; push_cast; ring

theorem pcf_sum_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) : ∑ s ∈ Finset.range (2 * n), f s = ∑ s ∈ Finset.range n, (f (2 * s) + f (2 * s + 1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

/-- The truncated expansion with `2n` terms at `|t| < 1`. -/
theorem lgS_real_lt {t : ℝ} (ht : |t| < 1) (n : ℕ) (μ : ℝ) :
    lgS lgQ 1 (2 * n) (μ ^ 2) (lgp 1 t) = ((∑ s ∈ Finset.range n, (-1) ^ s * (pcfcAt (2 * s) t / μ ^ (4 * s)) : ℝ) : ℂ) + I * ((∑ s ∈ Finset.range n, (-1) ^ s * (pcfcAt (2 * s + 1) t / μ ^ (4 * s + 2)) : ℝ) : ℂ) ∧
    lgS (lgDer lgQ) 1 (2 * n) (μ ^ 2) (lgp 1 t) = ((∑ s ∈ Finset.range n, (-1) ^ s * (pcfcBt (2 * s) t / μ ^ (4 * s)) : ℝ) : ℂ) + I * ((∑ s ∈ Finset.range n, (-1) ^ s * (pcfcBt (2 * s + 1) t / μ ^ (4 * s + 2)) : ℝ) : ℂ) := by
  have h1 : 0 < 1 - t ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  have hr := (lg_real_lt ht).1
  have hr2 : lgr 1 (t : ℂ) ^ 2 = (t : ℂ) ^ 2 - 1 := lgr_sq 1 t
  have hr0 : lgr 1 (t : ℂ) ≠ 0 := by rw [hr]; exact mul_ne_zero I_ne_zero (ofReal_ne_zero.2 (Real.sqrt_pos.2 h1).ne')
  have key (P : ℕ → ℚ[X]) (U : ℕ → ℚ[X]) (hU : ∀ s, aeval (t : ℂ) (U s) = lgr 1 t ^ (3 * s) * aeval (t / lgr 1 t : ℂ) (P s)) :
      lgS P 1 (2 * n) (μ ^ 2) (lgp 1 t) = ((∑ s ∈ Finset.range n, (-1) ^ s * (aeval t (U (2 * s)) / (1 - t ^ 2) ^ (3 / 2 * (2 * s : ℕ) : ℝ) / μ ^ (4 * s)) : ℝ) : ℂ) +
        I * ((∑ s ∈ Finset.range n, (-1) ^ s * (aeval t (U (2 * s + 1)) / (1 - t ^ 2) ^ (3 / 2 * (2 * s + 1 : ℕ) : ℝ) / μ ^ (4 * s + 2)) : ℝ) : ℂ) := by
    have hP (s : ℕ) : aeval (lgp 1 t) (P s) = I ^ s * ((aeval t (U s) / (1 - t ^ 2) ^ (3 / 2 * s : ℝ) : ℝ) : ℂ) := by
      have hI : I ^ (3 * s) * I ^ s = 1 := by rw [← pow_add, show 3 * s + s = 4 * s by ring, pow_mul, I_pow_four, one_pow]
      have hsq : ((√(1 - t ^ 2) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 h1).ne'
      rw [rpow_three_half h1, ofReal_div, ← aeval_ofReal', hU s, lgp, hr, mul_pow]
      push_cast
      field_simp
      linear_combination (-(aeval (t / (I * (√(1 - t ^ 2) : ℝ)) : ℂ) (P s))) * hI
    rw [lgS, pcf_sum_two_mul]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hP, hP, one_pow, one_pow, pow_succ I, pow_mul I, I_sq, ← pow_mul (μ : ℂ), ← pow_mul (μ : ℂ), show 2 * (2 * s) = 4 * s by ring, show 2 * (2 * s + 1) = 4 * s + 2 by ring]
    push_cast; ring
  exact ⟨key lgQ pcfuP fun s => pcfuP_aeval s hr2 hr0, key (lgDer lgQ) pcfvP fun s => pcfvP_aeval s hr2 hr0⟩

/-- **DLMF 12.10.22**: `κ = μ²η − ¼π`, `χ = μ²η + ¼π`. -/
noncomputable def pcfκ (μ t : ℝ) : ℝ := μ ^ 2 * pcfη t - 1 / 4 * π
noncomputable def pcfχ (μ t : ℝ) : ℝ := μ ^ 2 * pcfη t + 1 / 4 * π

theorem pcfχ_eq (μ t : ℝ) : Real.cos (pcfχ μ t) = -Real.sin (pcfκ μ t) ∧ Real.sin (pcfχ μ t) = Real.cos (pcfκ μ t) := by
  rw [show pcfχ μ t = pcfκ μ t + π / 2 by rw [pcfχ, pcfκ]; ring, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; exact ⟨rfl, rfl⟩

/-- **DLMF 12.10.18–12.10.21**: uniformly for `|t| ≤ 1 − δ`, with `E = ∑_{s<n}(−1)ˢ𝒜̃₂ₛ(t)/μ^{4s}`, `O = ∑_{s<n}(−1)ˢ𝒜̃₂ₛ₊₁(t)/μ^{4s+2}`, the same with `ℬ̃`, and errors
`O(μ^{−4n})` in each sum. -/
theorem dlmf_12_10_18_21 {δ : ℝ} (hδ : 0 < δ) (n : ℕ) : ∃ C u₀ : ℝ, ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → ∀ t : ℝ, |t| ≤ 1 - δ →
    (∃ ρ₁ ρ₂ : ℝ, |ρ₁| ≤ C / μ ^ (4 * n) ∧ |ρ₂| ≤ C / μ ^ (4 * n) ∧
      pcfUr (-(1 / 2 * μ ^ 2)) (μ * t * √2) = 2 * pcfg μ / (1 - t ^ 2) ^ (1 / 4 : ℝ) *
        (Real.cos (pcfκ μ t) * (∑ s ∈ Finset.range n, (-1) ^ s * (pcfcAt (2 * s) t / μ ^ (4 * s)) + ρ₁) -
          Real.sin (pcfκ μ t) * (∑ s ∈ Finset.range n, (-1) ^ s * (pcfcAt (2 * s + 1) t / μ ^ (4 * s + 2)) + ρ₂)) ∧
      pcfVr (-(1 / 2 * μ ^ 2)) (μ * t * √2) = 2 * pcfg μ / (Real.Gamma (1 / 2 + 1 / 2 * μ ^ 2) * (1 - t ^ 2) ^ (1 / 4 : ℝ)) *
        (Real.cos (pcfχ μ t) * (∑ s ∈ Finset.range n, (-1) ^ s * (pcfcAt (2 * s) t / μ ^ (4 * s)) + ρ₁) -
          Real.sin (pcfχ μ t) * (∑ s ∈ Finset.range n, (-1) ^ s * (pcfcAt (2 * s + 1) t / μ ^ (4 * s + 2)) + ρ₂))) ∧
    ∃ ρ₁ ρ₂ : ℝ, |ρ₁| ≤ C / μ ^ (4 * n) ∧ |ρ₂| ≤ C / μ ^ (4 * n) ∧
      pcfUDr (-(1 / 2 * μ ^ 2)) (μ * t * √2) = μ * √2 * pcfg μ * (1 - t ^ 2) ^ (1 / 4 : ℝ) *
        (Real.sin (pcfκ μ t) * (∑ s ∈ Finset.range n, (-1) ^ s * (pcfcBt (2 * s) t / μ ^ (4 * s)) + ρ₁) +
          Real.cos (pcfκ μ t) * (∑ s ∈ Finset.range n, (-1) ^ s * (pcfcBt (2 * s + 1) t / μ ^ (4 * s + 2)) + ρ₂)) ∧
      pcfVDr (-(1 / 2 * μ ^ 2)) (μ * t * √2) = μ * √2 * pcfg μ * (1 - t ^ 2) ^ (1 / 4 : ℝ) / Real.Gamma (1 / 2 + 1 / 2 * μ ^ 2) *
        (Real.sin (pcfχ μ t) * (∑ s ∈ Finset.range n, (-1) ^ s * (pcfcBt (2 * s) t / μ ^ (4 * s)) + ρ₁) +
          Real.cos (pcfχ μ t) * (∑ s ∈ Finset.range n, (-1) ^ s * (pcfcBt (2 * s + 1) t / μ ^ (4 * s + 2)) + ρ₂)) := by
  obtain ⟨C, u₀, -, -, h⟩ := exists_pcfNm_bound hδ (2 * n)
  refine ⟨C, u₀, fun μ hμ hu t ht => ?_⟩
  have ht1 : |t| < 1 := by linarith
  have h0 : 0 < 1 - t ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  obtain ⟨-, e1, e2⟩ := lg_real_lt ht1
  obtain ⟨s1, s2⟩ := lgS_real_lt ht1 n μ
  obtain ⟨u1, u2, u3, u4⟩ := pcfμ_real μ t
  obtain ⟨k1, k2⟩ := h μ hμ hu t (lgUp_of_real ht1) (by rwa [ofReal_re])
  rw [s1, ← pow_mul, show 2 * (2 * n) = 4 * n by ring] at k1
  rw [s2, ← pow_mul, show 2 * (2 * n) = 4 * n by ring] at k2
  obtain ⟨c1, c2⟩ := pcfχ_eq μ t
  have hg := pcfg_pos hμ
  have hΓ : 0 < Real.Gamma (1 / 2 + 1 / 2 * μ ^ 2) := Real.Gamma_pos_of_pos (by positivity)
  set r := (1 - t ^ 2) ^ (1 / 4 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos h0 _
  have hrc : ((r : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hr0.ne'
  have hgc : ((pcfg μ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hg.ne'
  have hμc : (μ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ.ne'
  have hs := sqrt_two_sq_c
  have hs0 := sqrt_two_ne_zero_c
  have eχ : cexp (pcfχ μ t * I) = cexp (((μ ^ 2 : ℝ) : ℂ) * (I * (pcfη t : ℝ))) * cexp (π / 4 * I) := by rw [← Complex.exp_add, pcfχ]; congr 1; push_cast; ring
  have n1 : cexp (((μ ^ 2 : ℝ) : ℂ) * -(I * (pcfη t : ℝ))) * cexp (((μ ^ 2 : ℝ) : ℂ) * (I * (pcfη t : ℝ))) = 1 := by rw [← Complex.exp_add, ← mul_add, neg_add_cancel, mul_zero, Complex.exp_zero]
  have n2 : cexp (π / 4 * I) * cexp (π / 4 * I) = I := by
    rw [← Complex.exp_add, show (π / 4 * I + π / 4 * I : ℂ) = π / 2 * I by ring, exp_pi_div_two_mul_I]
  have n3 := Complex.exp_ne_zero (π / 4 * I)
  -- `ΓV + iU`, `ΓV′ + iU′`
  have w1 : pcfVμ μ t + I * pcfUμ μ t = 2 * pcfg μ / r * (cexp (pcfχ μ t * I) * pcfNm μ t) := by
    rw [pcfNm, e1, e2, eχ]
    generalize pcfVμ μ t + I * pcfUμ μ t = W
    generalize cexp (π / 4 * I) = E at n2 n3 ⊢
    generalize cexp (((μ ^ 2 : ℝ) : ℂ) * -(I * (pcfη t : ℝ))) = X' at n1 ⊢
    generalize cexp (((μ ^ 2 : ℝ) : ℂ) * (I * (pcfη t : ℝ))) = X at n1 ⊢
    field_simp
    linear_combination (W * I * E ^ 2) * n1 + (W * I) * n2 + W * I_sq
  have w2 : pcfVDμ μ t + I * pcfUDμ μ t = μ * (√2 : ℝ) * pcfg μ * r * (-I * cexp (pcfχ μ t * I) * pcfNmD μ t) := by
    rw [pcfNmD, e1, e2, eχ]
    generalize pcfVDμ μ t + I * pcfUDμ μ t = W
    generalize cexp (π / 4 * I) = E at n2 n3 ⊢
    generalize cexp (((μ ^ 2 : ℝ) : ℂ) * -(I * (pcfη t : ℝ))) = X' at n1 ⊢
    generalize cexp (((μ ^ 2 : ℝ) : ℂ) * (I * (pcfη t : ℝ))) = X at n1 ⊢
    field_simp
    linear_combination (W * I ^ 2 * (√2 : ℝ) ^ 2) * n1 + (W * (√2 : ℝ) ^ 2) * I_sq - W * hs
  have split {A B K c s x y : ℝ} (h : ((A : ℝ) : ℂ) + I * (B : ℝ) = (K : ℝ) * (((c : ℝ) + (s : ℝ) * I) * ((x : ℝ) + I * (y : ℝ)))) :
      A = K * (c * x - s * y) ∧ B = K * (s * x + c * y) := by
    have h1 := congrArg re h
    have h2 := congrArg im h
    simp at h1 h2
    exact ⟨h1, by linear_combination h2⟩
  have dec (N : ℂ) (x y : ℝ) : N = ((x + (N - (x + I * y)).re : ℝ) : ℂ) + I * ((y + (N - (x + I * y)).im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  have ecs : cexp (pcfχ μ t * I) = (Real.cos (pcfχ μ t) : ℝ) + (Real.sin (pcfχ μ t) : ℝ) * I := by rw [Complex.exp_mul_I, ofReal_cos, ofReal_sin]
  constructor
  · set x := ∑ s ∈ Finset.range n, (-1) ^ s * (pcfcAt (2 * s) t / μ ^ (4 * s)) with hx
    set y := ∑ s ∈ Finset.range n, (-1) ^ s * (pcfcAt (2 * s + 1) t / μ ^ (4 * s + 2)) with hy
    refine ⟨(pcfNm μ t - (x + I * y)).re, (pcfNm μ t - (x + I * y)).im, (abs_re_le_norm _).trans k1, (abs_im_le_norm _).trans k1, ?_⟩
    have h1 := split (A := Real.Gamma (1 / 2 + 1 / 2 * μ ^ 2) * pcfVr (-(1 / 2 * μ ^ 2)) (μ * t * √2)) (B := pcfUr (-(1 / 2 * μ ^ 2)) (μ * t * √2)) (K := 2 * pcfg μ / r)
      (c := Real.cos (pcfχ μ t)) (s := Real.sin (pcfχ μ t)) (x := x + (pcfNm μ t - (x + I * y)).re) (y := y + (pcfNm μ t - (x + I * y)).im) (by
        rw [← dec, ← ecs, ← u1, ← u2, w1]; push_cast; ring)
    refine ⟨by rw [h1.2, c1, c2]; ring, ?_⟩
    rw [eq_comm, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    have h2 := h1.1
    rw [div_mul_eq_mul_div (2 * pcfg μ) r, eq_div_iff hr0.ne'] at h2
    linear_combination -h2
  · set x := ∑ s ∈ Finset.range n, (-1) ^ s * (pcfcBt (2 * s) t / μ ^ (4 * s)) with hx
    set y := ∑ s ∈ Finset.range n, (-1) ^ s * (pcfcBt (2 * s + 1) t / μ ^ (4 * s + 2)) with hy
    refine ⟨(pcfNmD μ t - (x + I * y)).re, (pcfNmD μ t - (x + I * y)).im, (abs_re_le_norm _).trans k2, (abs_im_le_norm _).trans k2, ?_⟩
    have h1 := split (A := Real.Gamma (1 / 2 + 1 / 2 * μ ^ 2) * pcfVDr (-(1 / 2 * μ ^ 2)) (μ * t * √2)) (B := pcfUDr (-(1 / 2 * μ ^ 2)) (μ * t * √2)) (K := μ * √2 * pcfg μ * r)
      (c := Real.sin (pcfχ μ t)) (s := -Real.cos (pcfχ μ t)) (x := x + (pcfNmD μ t - (x + I * y)).re) (y := y + (pcfNmD μ t - (x + I * y)).im) (by
        rw [← dec, ← u3, ← u4, w2, ecs]; simp only [ofReal_mul, ofReal_neg]; linear_combination (-(μ * (√2 : ℝ) * pcfg μ * r * pcfNmD μ t * (Real.sin (pcfχ μ t) : ℝ) : ℂ)) * I_sq)
    refine ⟨by rw [h1.2, c1, c2]; ring, ?_⟩
    rw [eq_comm, div_mul_eq_mul_div, div_eq_iff hΓ.ne']
    linear_combination -h1.1

/-! ### (v) `a = ½μ²` -/

/-- **DLMF 12.10.25, 12.10.29**: uniformly for `t ∈ ℝ`,
`U(½μ², μt√2) = (ḡ(μ)e^{−μ²ξ̄}/(t² + 1)^{¼})(∑_{s<n}ūₛ(t)/((t² + 1)^{3s/2}μ^{2s}) + O(μ^{−2n}))`,
`U′(½μ², μt√2) = −(μ/√2)ḡ(μ)(t² + 1)^{¼}e^{−μ²ξ̄}(∑_{s<n}v̄ₛ(t)/((t² + 1)^{3s/2}μ^{2s}) + O(μ^{−2n}))`. -/
theorem dlmf_12_10_25_29 (n : ℕ) : ∃ C u₀ : ℝ, ∀ μ : ℝ, 0 < μ → u₀ ≤ μ ^ 2 → ∀ t : ℝ,
    (∃ ρ : ℂ, ‖ρ‖ ≤ C / μ ^ (2 * n) ∧ (pcfUr (1 / 2 * μ ^ 2) (μ * t * √2) : ℂ) =
      ((pcfgb μ * Real.exp (-(μ ^ 2 * pcfξb t)) / (t ^ 2 + 1) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (∑ s ∈ Finset.range n, pcfubP s t / ((t ^ 2 + 1) ^ (3 / 2 * s : ℝ) : ℝ) * (1 / (μ : ℂ) ^ (2 * s)) + ρ)) ∧
    ∃ ρ : ℂ, ‖ρ‖ ≤ C / μ ^ (2 * n) ∧ (pcfUDr (1 / 2 * μ ^ 2) (μ * t * √2) : ℂ) =
      -((μ / √2 * pcfgb μ * (t ^ 2 + 1) ^ (1 / 4 : ℝ) * Real.exp (-(μ ^ 2 * pcfξb t)) : ℝ) : ℂ) * (∑ s ∈ Finset.range n, pcfvbP s t / ((t ^ 2 + 1) ^ (3 / 2 * s : ℝ) : ℝ) * (1 / (μ : ℂ) ^ (2 * s)) + ρ) := by
  obtain ⟨C, u₀, -, -, h⟩ := exists_lgQ_bound (c := -1) (Or.inr rfl) one_pos n
  refine ⟨C, u₀, fun μ hμ hu t => ?_⟩
  obtain ⟨k1, k2⟩ := h μ hμ hu 0 t (lgLine_neg_one t) t le_rfl
  rw [ofReal_zero, zero_mul, add_zero, (lgH_mul_lgG hμ).2, ← pow_mul] at k1 k2
  have h0 : 0 < t ^ 2 + 1 := by positivity
  have hq : lgq (-1) (t : ℂ) = ((t ^ 2 + 1 : ℝ) : ℂ) := by rw [lgq]; push_cast; ring
  have hr : lgr (-1) (t : ℂ) = (√(t ^ 2 + 1) : ℝ) := by
    rw [lgr, hq, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow h0.le, ← Real.sqrt_eq_rpow]
  have hρ : lgρ (-1) (t : ℂ) = (((t ^ 2 + 1) ^ (1 / 4 : ℝ) : ℝ) : ℂ) := by rw [lgρ, hq, show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow h0.le]
  have hs0 : 0 < √(t ^ 2 + 1) := Real.sqrt_pos.2 h0
  have hsc : ((√(t ^ 2 + 1) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs0.ne'
  have hts : 0 < t + √(t ^ 2 + 1) := by
    have : |t| < √(t ^ 2 + 1) := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)
    linarith [neg_abs_le t]
  have hξ : lgξ (-1) (t : ℂ) = (pcfξb t : ℝ) := by rw [lgξ, hr, ← ofReal_add, ← ofReal_log hts.le, pcfξb]; push_cast; ring
  -- the sums
  have hS (P U : ℕ → ℚ[X]) (hU : ∀ s, aeval (-I * t : ℂ) (U s) = (-I * (√(t ^ 2 + 1) : ℝ)) ^ (3 * s) * aeval (-I * t / (-I * (√(t ^ 2 + 1) : ℝ)) : ℂ) (P s)) :
      lgS P (-1) n (μ ^ 2) (lgp (-1) t) = ∑ s ∈ Finset.range n, I ^ s * aeval (-I * t : ℂ) (U s) / ((t ^ 2 + 1) ^ (3 / 2 * s : ℝ) : ℝ) * (1 / (μ : ℂ) ^ (2 * s)) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    have hI : I ^ s * (-I) ^ (3 * s) = (-1) ^ s := by
      rw [pow_mul, ← mul_pow]; congr 1; linear_combination (-(I ^ 2) + 1) * I_sq
    rw [hU s, rpow_three_half h0, mul_div_mul_left _ _ (neg_ne_zero.2 I_ne_zero), lgp, hr, mul_pow, ← hI]
    push_cast
    rw [← pow_mul]
    field_simp
  have hr2 : (-I * ((√(t ^ 2 + 1) : ℝ) : ℂ)) ^ 2 = (-I * t) ^ 2 - 1 := by
    have : ((√(t ^ 2 + 1) : ℝ) : ℂ) ^ 2 = (t : ℂ) ^ 2 + 1 := by rw [← ofReal_pow, Real.sq_sqrt h0.le]; push_cast; rfl
    rw [mul_pow, mul_pow, this, neg_sq, I_sq]; ring
  have hr3 : -I * ((√(t ^ 2 + 1) : ℝ) : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hsc
  rw [hS lgQ pcfuP fun s => pcfuP_aeval s hr2 hr3] at k1
  rw [hS (lgDer lgQ) pcfvP fun s => pcfvP_aeval s hr2 hr3] at k2
  have e1 : pcfLG (-1) μ t = (pcfUr (1 / 2 * μ ^ 2) (μ * t * √2) : ℝ) ∧ pcfLGD (-1) μ t = μ * (√2 : ℝ) * (pcfUDr (1 / 2 * μ ^ 2) (μ * t * √2) : ℝ) := by
    have a1 : (-(-1 * (μ : ℂ) ^ 2 / 2)) = ((1 / 2 * μ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have a2 : (μ : ℂ) * (√2 : ℝ) * t = ((μ * t * √2 : ℝ) : ℂ) := by push_cast; ring
    have hD (a x : ℝ) : pcfUD a x = pcfUDr a x :=
      (isPCFOn_pcfU a x (mem_univ _)).1.comp_ofReal.unique (((hasDerivAt_pcf_real a x).1.1.ofReal_comp).congr_of_eventuallyEq (Eventually.of_forall fun y => (pcf_ofReal a y).1))
    rw [pcfLG, pcfLGD, a1, a2, (pcf_ofReal _ _).1, hD]; exact ⟨rfl, rfl⟩
  have hg := pcfgb_pos hμ
  have hgc : ((pcfgb μ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hg.ne'
  have hμc : (μ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ.ne'
  have hs := sqrt_two_sq_c
  have hs20 := sqrt_two_ne_zero_c
  have hρ0 : (((t ^ 2 + 1) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.rpow_pos_of_pos h0 _).ne'
  have hE : cexp (-((μ : ℂ) ^ 2 * (pcfξb t : ℝ))) * cexp ((μ : ℂ) ^ 2 * (pcfξb t : ℝ)) = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [lgY, hρ, hξ, e1.1] at k1
  rw [lgX, hρ, hξ, e1.2] at k2
  refine ⟨⟨_, k1, ?_⟩, ⟨_, k2, ?_⟩⟩
  · simp only [pcfubP]
    rw [add_sub_cancel]
    generalize ((pcfUr (1 / 2 * μ ^ 2) (μ * t * √2) : ℝ) : ℂ) = W
    rw [ofReal_div, ofReal_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_pow]
    field_simp; linear_combination (-W) * hE
  · simp only [pcfvbP]
    rw [add_sub_cancel]
    generalize ((pcfUDr (1 / 2 * μ ^ 2) (μ * t * √2) : ℝ) : ℂ) = W
    rw [ofReal_mul, ofReal_mul, ofReal_mul, ofReal_div, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_pow]
    field_simp; linear_combination (-W) * hE

end Azurite.DLMF
