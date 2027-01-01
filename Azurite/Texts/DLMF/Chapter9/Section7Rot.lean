/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section7AiD
public import Azurite.Texts.DLMF.Chapter9.Section2Connection

@[expose] public section

/-!
# DLMF §9.7: `Ai`, `Ai′` at rotated arguments

For `z ≠ 0` and real `θ` with `|ph z + θ| ≤ π − δ`, the point `z e^{iθ}` lies in the sector of
(9.7.5)–(9.7.6), and `(z e^{iθ})^c = z^c e^{icθ}` (`cpow_rot`). This gives the expansions of
`Ai(z e^{iθ})` and `Ai′(z e^{iθ})` in terms of `z^{1/4}` and `ζ = (2/3) z^{3/2}` (`airyAi_rot_eq`,
`airyAiD_rot_eq`), the input for the connection-formula expansions (9.7.7)–(9.7.14). Also the
differentiated connection formulas (`deriv_airy_comb`).
-/

open Complex Filter Topology Set
open scoped Real

namespace Azurite.DLMF

theorem log_rot {z : ℂ} (hz : z ≠ 0) {θ : ℝ} (h1 : -π < arg z + θ) (h2 : arg z + θ ≤ π) :
    log (z * cexp (θ * I)) = log z + θ * I := by
  rw [show z * cexp (θ * I) = cexp (log z + θ * I) by rw [Complex.exp_add, exp_log hz]]
  exact log_exp (by simpa [log_im] using h1) (by simpa [log_im] using h2)

theorem cpow_rot {z : ℂ} (hz : z ≠ 0) {θ : ℝ} (h1 : -π < arg z + θ) (h2 : arg z + θ ≤ π) (c : ℂ) :
    (z * cexp (θ * I)) ^ c = z ^ c * cexp (c * θ * I) := by
  have h0 : z * cexp (θ * I) ≠ 0 := mul_ne_zero hz (Complex.exp_ne_zero _)
  rw [cpow_def_of_ne_zero h0, log_rot hz h1 h2, cpow_def_of_ne_zero hz, ← Complex.exp_add]
  ring_nf

theorem airy_arg_rot {z : ℂ} (hz : z ≠ 0) {θ : ℝ} (h1 : -π < arg z + θ) (h2 : arg z + θ ≤ π) :
    arg (z * cexp (θ * I)) = arg z + θ := by
  rw [← log_im, log_rot hz h1 h2]; simp [log_im]

theorem mem_sector_rot {z : ℂ} (hz : z ≠ 0) {θ δ : ℝ} (hδ : 0 < δ) (hθ : |arg z + θ| ≤ π - δ) :
    z * cexp (θ * I) ∈ closedSectorDLMF 0 (π - δ) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hθ
  have hr := airy_arg_rot hz (θ := θ) (by linarith) (by linarith)
  simp only [closedSectorDLMF, mem_ofPred_eq, ofReal_zero, zero_mul, neg_zero, Complex.exp_zero,
    mul_one]
  exact ⟨mul_ne_zero hz (Complex.exp_ne_zero _), by rw [hr]; exact hθ⟩

theorem airyZeta_rot {z : ℂ} (hz : z ≠ 0) {θ : ℝ} (h1 : -π < arg z + θ) (h2 : arg z + θ ≤ π) :
    airyZeta (z * cexp (θ * I)) = airyZeta z * cexp (3 / 2 * θ * I) := by
  rw [airyZeta, airyZeta, cpow_rot hz h1 h2]; ring

theorem norm_cexp_real_mul_I (c : ℝ) : ‖cexp (c * I)‖ = 1 := by
  rw [Complex.norm_exp]; simp

/-- `Ai(z e^{iθ})`: `2√π z^{1/4} e^{iθ/4} e^{ζ e^{3iθ/2}} Ai(z e^{iθ}) = ∑_{k<n} (−1)^k u_k/(ζ e^{3iθ/2})^k + r`
with `|r| ≤ u_n/(|ζ|ⁿ sin(δ/2)^{3n + 1/2})`. -/
theorem airyAi_rot_eq {z : ℂ} (hz : z ≠ 0) {θ δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π)
    (hθ : |arg z + θ| ≤ π - δ) (n : ℕ) :
    ∃ r : ℂ, ‖r‖ ≤ airyU n / (‖airyZeta z‖ ^ n * Real.sin (δ / 2) ^ (3 * n) *
        Real.sqrt (Real.sin (δ / 2))) ∧
      2 * Real.sqrt π * (z ^ (1 / 4 : ℂ) * cexp (1 / 4 * θ * I)) *
          cexp (airyZeta z * cexp (3 / 2 * θ * I)) * airyAi (z * cexp (θ * I)) =
        ∑ k ∈ Finset.range n, (-1) ^ k * (airyU k : ℂ) / (airyZeta z * cexp (3 / 2 * θ * I)) ^ k +
          r := by
  obtain ⟨h1, h2⟩ := abs_le.1 hθ
  have h := dlmf_9_7_5 hδ hδπ n (mem_sector_rot hz hδ hθ)
  have hn : ‖airyZeta z * cexp (3 / 2 * θ * I)‖ = ‖airyZeta z‖ := by
    rw [norm_mul, show (3 / 2 * (θ : ℂ) * I) = ((3 / 2 * θ : ℝ) : ℂ) * I by push_cast; ring,
      norm_cexp_real_mul_I, mul_one]
  rw [airyZeta_rot hz (by linarith) (by linarith), cpow_rot hz (by linarith) (by linarith), hn] at h
  exact ⟨_, h, by ring⟩

/-- `Ai′(z e^{iθ})`: `−2√π e^{ζ e^{3iθ/2}}/(z^{1/4} e^{iθ/4}) Ai′(z e^{iθ}) =
∑_{k≤n} (−1)^k v_k/(ζ e^{3iθ/2})^k + r`. -/
theorem airyAiD_rot_eq {z : ℂ} (hz : z ≠ 0) {θ δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π)
    (hθ : |arg z + θ| ≤ π - δ) (n : ℕ) :
    ∃ r : ℂ, ‖r‖ ≤ (airyU (n + 1) + (6 * n + 1) / 6 * airyU n) / (‖airyZeta z‖ ^ (n + 1) *
        Real.sin (δ / 2) ^ (3 * (n + 1)) * Real.sqrt (Real.sin (δ / 2))) ∧
      -(2 * Real.sqrt π * cexp (airyZeta z * cexp (3 / 2 * θ * I)) /
          (z ^ (1 / 4 : ℂ) * cexp (1 / 4 * θ * I))) * airyAiD (z * cexp (θ * I)) =
        ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (airyV k : ℂ) /
          (airyZeta z * cexp (3 / 2 * θ * I)) ^ k + r := by
  obtain ⟨h1, h2⟩ := abs_le.1 hθ
  have h := dlmf_9_7_6 hδ hδπ n (mem_sector_rot hz hδ hθ)
  have hn : ‖airyZeta z * cexp (3 / 2 * θ * I)‖ = ‖airyZeta z‖ := by
    rw [norm_mul, show (3 / 2 * (θ : ℂ) * I) = ((3 / 2 * θ : ℝ) : ℂ) * I by push_cast; ring,
      norm_cexp_real_mul_I, mul_one]
  rw [airyZeta_rot hz (by linarith) (by linarith), cpow_rot hz (by linarith) (by linarith), hn] at h
  exact ⟨_, h, by ring⟩

/-- Differentiated connection formulas: if `F(z) = a Ai(zω₁) + b Ai(zω₂)` for all `z`, then
`F′(z) = a ω₁ Ai′(zω₁) + b ω₂ Ai′(zω₂)`. -/
theorem deriv_airy_comb {F F' : ℂ → ℂ} (hF : ∀ z, HasDerivAt F (F' z) z) (a b ω₁ ω₂ : ℂ)
    (h : ∀ z, F z = a * airyAi (z * ω₁) + b * airyAi (z * ω₂)) (z : ℂ) :
    F' z = a * ω₁ * airyAiD (z * ω₁) + b * ω₂ * airyAiD (z * ω₂) := by
  have hfun : F = fun z => a * airyAi (z * ω₁) + b * airyAi (z * ω₂) := funext h
  have h1 := ((hasDerivAt_airyAi (z * ω₁)).comp z ((hasDerivAt_id z).mul_const ω₁)).const_mul a
  have h2 := ((hasDerivAt_airyAi (z * ω₂)).comp z ((hasDerivAt_id z).mul_const ω₂)).const_mul b
  have hd := (h1.add h2)
  have := (hF z).unique (by rw [hfun]; exact hd)
  rw [this]; ring

end Azurite.DLMF
