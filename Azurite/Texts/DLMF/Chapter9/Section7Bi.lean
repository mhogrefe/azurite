/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section7Rot

@[expose] public section

/-!
# DLMF §9.7(ii): the expansions of `Bi` and `Bi′`

From `Bi(z) = e^{−πi/6} Ai(z e^{−2πi/3}) + e^{πi/6} Ai(z e^{2πi/3})` (9.2.10) and the expansions
of `Ai`, `Ai′` at `z e^{±2πi/3}` (where `ζ ↦ −ζ`): **9.7.7** (`dlmf_9_7_7`) and **9.7.8**
(`dlmf_9_7_8`), uniformly in `|ph z| ≤ π/3 − δ`, with the remainder bounds of (9.7.5)–(9.7.6).
-/

open Complex Filter Topology Set
open scoped Real

namespace Azurite.DLMF

theorem sum_neg_zeta (c : ℕ → ℝ) (N : ℕ) (ζ : ℂ) :
    ∑ k ∈ Finset.range N, (-1) ^ k * (c k : ℂ) / (ζ * -1) ^ k =
      ∑ k ∈ Finset.range N, (c k : ℂ) / ζ ^ k := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow, mul_comm (ζ ^ k), mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num))]

theorem cexp_three_halves_two_pi_thirds :
    cexp (3 / 2 * ((2 * π / 3 : ℝ) : ℂ) * I) = -1 := by
  rw [show 3 / 2 * ((2 * π / 3 : ℝ) : ℂ) * I = π * I by push_cast; ring, Complex.exp_pi_mul_I]

theorem cexp_three_halves_neg_two_pi_thirds :
    cexp (3 / 2 * ((-(2 * π / 3) : ℝ) : ℂ) * I) = -1 := by
  rw [show 3 / 2 * ((-(2 * π / 3) : ℝ) : ℂ) * I = -(π * I) by push_cast; ring, Complex.exp_neg,
    Complex.exp_pi_mul_I]; norm_num

theorem arg_bounds_of_sector {z : ℂ} {α : ℝ} (hz : z ∈ closedSectorDLMF 0 α) :
    z ≠ 0 ∧ -α ≤ arg z ∧ arg z ≤ α := by
  have h : z ≠ 0 ∧ |arg z| ≤ α := by simpa [closedSectorDLMF] using hz
  exact ⟨h.1, (abs_le.1 h.2).1, (abs_le.1 h.2).2⟩

/-- **DLMF 9.7.7**: `Bi(z) ∼ e^{ζ}/(√π z^{1/4}) ∑ u_k/ζ^k`, uniformly in `|ph z| ≤ π/3 − δ`:
`|√π z^{1/4} e^{−ζ} Bi(z) − ∑_{k<n} u_k/ζ^k| ≤ u_n/(|ζ|ⁿ sin(δ/2)^{3n + 1/2})`. -/
theorem dlmf_9_7_7 {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) (n : ℕ) {z : ℂ}
    (hz : z ∈ closedSectorDLMF 0 (π / 3 - δ)) :
    ‖Real.sqrt π * z ^ (1 / 4 : ℂ) * cexp (-airyZeta z) * airyBi z -
        ∑ k ∈ Finset.range n, (airyU k : ℂ) / airyZeta z ^ k‖ ≤
      airyU n / (‖airyZeta z‖ ^ n * Real.sin (δ / 2) ^ (3 * n) * Real.sqrt (Real.sin (δ / 2))) := by
  obtain ⟨hz0, ha1, ha2⟩ := arg_bounds_of_sector hz
  obtain ⟨rp, hrp, hp⟩ := airyAi_rot_eq hz0 (θ := 2 * π / 3) hδ hδπ
    (abs_le.2 ⟨by linarith, by linarith⟩) n
  obtain ⟨rm, hrm, hm⟩ := airyAi_rot_eq hz0 (θ := -(2 * π / 3)) hδ hδπ
    (abs_le.2 ⟨by linarith, by linarith⟩) n
  rw [cexp_three_halves_two_pi_thirds, sum_neg_zeta] at hp
  rw [cexp_three_halves_neg_two_pi_thirds, sum_neg_zeta] at hm
  have e1 : cexp (1 / 4 * ((2 * π / 3 : ℝ) : ℂ) * I) = cexp (π * I / 6) := by
    congr 1; push_cast; ring
  have e2 : cexp (1 / 4 * ((-(2 * π / 3) : ℝ) : ℂ) * I) = cexp (-(π * I / 6)) := by
    congr 1; push_cast; ring
  have e3 : cexp (((2 * π / 3 : ℝ) : ℂ) * I) = cexp (2 * π * I / 3) := by congr 1; push_cast; ring
  have e4 : cexp (((-(2 * π / 3) : ℝ) : ℂ) * I) = cexp (-(2 * π * I / 3)) := by
    congr 1; push_cast; ring
  rw [e1, e3, mul_neg_one] at hp
  rw [e2, e4, mul_neg_one] at hm
  have key : Real.sqrt π * z ^ (1 / 4 : ℂ) * cexp (-airyZeta z) * airyBi z -
      ∑ k ∈ Finset.range n, (airyU k : ℂ) / airyZeta z ^ k = (rp + rm) / 2 := by
    rw [dlmf_9_2_10]
    linear_combination (hp + hm) / 2
  rw [key, norm_div, Complex.norm_ofNat]
  linarith [norm_add_le rp rm]

/-- **DLMF 9.7.8**: `Bi′(z) ∼ z^{1/4} e^{ζ}/√π ∑ v_k/ζ^k`, uniformly in `|ph z| ≤ π/3 − δ`:
`|√π z^{−1/4} e^{−ζ} Bi′(z) − ∑_{k≤n} v_k/ζ^k| ≤
(u_{n+1} + (6n + 1)u_n/6)/(|ζ|^{n+1} sin(δ/2)^{3(n+1) + 1/2})`. -/
theorem dlmf_9_7_8 {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) (n : ℕ) {z : ℂ}
    (hz : z ∈ closedSectorDLMF 0 (π / 3 - δ)) :
    ‖Real.sqrt π * cexp (-airyZeta z) / z ^ (1 / 4 : ℂ) * airyBiD z -
        ∑ k ∈ Finset.range (n + 1), (airyV k : ℂ) / airyZeta z ^ k‖ ≤
      (airyU (n + 1) + (6 * n + 1) / 6 * airyU n) / (‖airyZeta z‖ ^ (n + 1) *
        Real.sin (δ / 2) ^ (3 * (n + 1)) * Real.sqrt (Real.sin (δ / 2))) := by
  obtain ⟨hz0, ha1, ha2⟩ := arg_bounds_of_sector hz
  obtain ⟨rp, hrp, hp⟩ := airyAiD_rot_eq hz0 (θ := 2 * π / 3) hδ hδπ
    (abs_le.2 ⟨by linarith, by linarith⟩) n
  obtain ⟨rm, hrm, hm⟩ := airyAiD_rot_eq hz0 (θ := -(2 * π / 3)) hδ hδπ
    (abs_le.2 ⟨by linarith, by linarith⟩) n
  rw [cexp_three_halves_two_pi_thirds, sum_neg_zeta] at hp
  rw [cexp_three_halves_neg_two_pi_thirds, sum_neg_zeta] at hm
  have e1 : cexp (1 / 4 * ((2 * π / 3 : ℝ) : ℂ) * I) = cexp (π * I / 6) := by
    congr 1; push_cast; ring
  have e2 : cexp (1 / 4 * ((-(2 * π / 3) : ℝ) : ℂ) * I) = cexp (-(π * I / 6)) := by
    congr 1; push_cast; ring
  have e3 : cexp (((2 * π / 3 : ℝ) : ℂ) * I) = cexp (2 * π * I / 3) := by congr 1; push_cast; ring
  have e4 : cexp (((-(2 * π / 3) : ℝ) : ℂ) * I) = cexp (-(2 * π * I / 3)) := by
    congr 1; push_cast; ring
  rw [e1, e3, mul_neg_one] at hp
  rw [e2, e4, mul_neg_one] at hm
  have hD := deriv_airy_comb hasDerivAt_airyBi _ _ _ _ dlmf_9_2_10 z
  have cp : cexp (π * I / 6) * cexp (2 * π * I / 3) = -(cexp (π * I / 6))⁻¹ := by
    rw [eq_neg_iff_add_eq_zero, ← Complex.exp_neg, ← Complex.exp_add,
      show π * I / 6 + 2 * π * I / 3 = π * I + -(π * I / 6) by ring, Complex.exp_add,
      Complex.exp_pi_mul_I]; ring
  have cm : cexp (-(π * I / 6)) * cexp (-(2 * π * I / 3)) = -(cexp (-(π * I / 6)))⁻¹ := by
    rw [eq_neg_iff_add_eq_zero, ← Complex.exp_neg, ← Complex.exp_add,
      show -(π * I / 6) + -(2 * π * I / 3) = -(π * I) + -(-(π * I / 6)) by ring, Complex.exp_add,
      Complex.exp_neg (π * I), Complex.exp_pi_mul_I]; ring
  have key : Real.sqrt π * cexp (-airyZeta z) / z ^ (1 / 4 : ℂ) * airyBiD z -
      ∑ k ∈ Finset.range (n + 1), (airyV k : ℂ) / airyZeta z ^ k = (rp + rm) / 2 := by
    rw [hD, cp, cm]
    linear_combination (hp + hm) / 2
  rw [key, norm_div, Complex.norm_ofNat]
  linarith [norm_add_le rp rm]

end Azurite.DLMF
