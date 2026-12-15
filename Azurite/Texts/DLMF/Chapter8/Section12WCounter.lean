/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12WMain

@[expose] public section

/-!
# DLMF 8.12.7 fails on part of the sector `|ph λ| ≤ 2π − δ`

DLMF states 8.12.7 "uniformly with respect to `λ` in the sector `|ph λ| ≤ 2π − δ`". For a fixed
`a` this is false. At `ln λ = w₀ = 6 + (7π/4)i` (so `ph λ = 7π/4`) and positive integers `a = n`:

* `Q(n, z)` is entire in `z`, so its values at `ln λ = w₀` and at `w₀ − 2πi` agree
  (`etaQU_natCast_sub_two_pi`), and the latter is `O(e^{−nρ})`, `ρ = ℜφ(w₀) > 0`, by 8.12.7 for
  principal `z` (`ph z = −π/4`);
* the continuous branch of `η` has `ℜ(η(w₀)(n/2)^{1/2}) < 0`, so `½ erfc(η(n/2)^{1/2}) → 1`.

Hence `S(n, η) → −1`, while `e^{−nη²/2}/(2πn)^{1/2} → 0` exponentially:
**`dlmf_8_12_7_fails`** — already the leading-order bound `S = O(e^{−aη²/2}/(2πa)^{1/2})` fails.
-/

open Complex Filter Topology Set Metric
open scoped Real Nat

namespace Azurite.DLMF

/-- The point `ln λ = 6 + (7π/4)i`. -/
noncomputable def wBad : ℂ := ⟨6, 7 * π / 4⟩

/-- The point on the principal sheet below it, `6 − (π/4)i`. -/
noncomputable def wGood : ℂ := ⟨6, -(π / 4)⟩

theorem wBad_eq : wBad = wGood + 2 * π * I := by
  apply Complex.ext <;> simp [wBad, wGood]
  ring

/-- For a positive integer `a`, `Q(a, ·)` does not see the sheet. -/
theorem etaQU_natCast_sub_two_pi (n : ℕ) : etaQU (n : ℂ) wBad = etaQU (n : ℂ) wGood := by
  have hc := one_sub_incGammaUpperW_add_two_pi_I (n : ℂ) (Complex.log (n : ℂ) + wGood)
  have he : cexp (2 * π * I * (n : ℂ)) = 1 := by
    rw [show 2 * (π : ℂ) * I * (n : ℂ) = (n : ℂ) * (2 * π * I) by ring]
    exact Complex.exp_nat_mul_two_pi_mul_I n
  rw [he, one_mul, show Complex.log (n : ℂ) + wGood + 2 * π * I = Complex.log (n : ℂ) + wBad by
    rw [wBad_eq]; ring] at hc
  rw [etaQU, etaQU, div_eq_mul_inv, div_eq_mul_inv]
  linear_combination -hc

/-- `ρ = ℜφ(w₀) = e^6 cos(π/4) − 7 > 0`. -/
noncomputable def rhoBad : ℝ := Real.exp 6 * (Real.sqrt 2 / 2) - 7

theorem rhoBad_pos : 0 < rhoBad := by
  unfold rhoBad
  have h1 := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)
  have h2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  nlinarith

theorem cos_seven_pi_div_four : Real.cos (7 * π / 4) = Real.sqrt 2 / 2 := by
  rw [show 7 * π / 4 = 2 * π - π / 4 by ring, Real.cos_two_pi_sub, Real.cos_pi_div_four]

theorem re_phiW_wBad : (phiW wBad).re = rhoBad := by
  rw [phiW_re, rhoBad]
  simp only [wBad]
  rw [cos_seven_pi_div_four]; ring

theorem re_phiW_wGood : (phiW wGood).re = rhoBad := by
  rw [phiW_re, rhoBad]
  simp only [wGood]
  rw [Real.cos_neg, Real.cos_pi_div_four]; ring

theorem norm_gaussEW_natCast (n : ℕ) {w : ℂ} (hw : (phiW w).re = rhoBad) :
    ‖gaussEW (n : ℂ) w‖ = Real.exp (-(n * rhoBad)) := by
  rw [norm_gaussEW, show ((n : ℂ) * phiW w).re = n * (phiW w).re by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul], hw]

/-- **8.12.7 fails at `ph λ = 7π/4`**: even `S(n, η) = O(e^{−nη²/2}/(2πn)^{1/2})` is false along
the positive integers. -/
theorem dlmf_8_12_7_fails :
    ¬ ∃ C A₀ : ℝ, ∀ n : ℕ, A₀ ≤ n →
      ‖etaSW (n : ℂ) wBad‖ ≤
        C * ‖gaussEW (n : ℂ) wBad / (2 * (Real.sqrt π : ℂ) * halfSqrt (n : ℂ))‖ := by
  rintro ⟨C, A₀, hbad⟩
  obtain ⟨C₁, A₁, hC₁0, hA₁, hgood⟩ := dlmf_8_12_7_surface (δ := π / 2) (by positivity) le_rfl 0
  have hpi := Real.pi_pos
  have hρ := rhoBad_pos
  -- for large `n` all Gaussian factors are below `1/(2(|C| + C₁ + 1))`
  have hlim : Tendsto (fun n : ℕ => (|C| + C₁ + 1) * Real.exp (-(n * rhoBad))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => -((n : ℝ) * rhoBad)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const hρ)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (|C| + C₁ + 1)
  obtain ⟨n, hn⟩ := ((hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).and
    ((eventually_ge_atTop ⌈max (max A₀ A₁) 1⌉₊))).exists
  obtain ⟨hsmall, hnge⟩ := hn
  have hnR : max (max A₀ A₁) 1 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hnge)
  have hnA₀ : A₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnR
  have hnA₁ : A₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnR
  have hn1 : (1 : ℝ) ≤ n := le_trans (le_max_right _ _) hnR
  have hn0 : (n : ℂ) ≠ 0 := by
    have : (0 : ℝ) < n := by linarith
    exact_mod_cast this.ne'
  have hargn : arg (n : ℂ) = 0 := by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.arg_ofReal_of_nonneg (by linarith)
  have hnorm_n : ‖(n : ℂ)‖ = n := by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  set E := Real.exp (-(n * rhoBad)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  -- the size of `2 π^{1/2} (n/2)^{1/2}`
  have hq1 : 1 ≤ ‖2 * (Real.sqrt π : ℂ) * halfSqrt (n : ℂ)‖ := by
    have hsp : 1 ≤ Real.sqrt π := Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
    have hs2 : 1 / 2 ≤ Real.sqrt ((n : ℝ) / 2) := by
      rw [Real.le_sqrt' (by norm_num)]; linarith
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), norm_halfSqrt, hnorm_n]
    nlinarith
  have hgq : ∀ w : ℂ, (phiW w).re = rhoBad →
      ‖gaussEW (n : ℂ) w / (2 * (Real.sqrt π : ℂ) * halfSqrt (n : ℂ))‖ ≤ E := by
    intro w hw
    rw [norm_div, norm_gaussEW_natCast n hw]
    exact div_le_self hE0.le hq1
  -- the good point
  have hS' : ‖etaSW (n : ℂ) wGood‖ ≤ C₁ * E := by
    have := hgood (n : ℂ) wGood (by rw [hnorm_n]; exact hnA₁)
      (by rw [hargn]; simp; linarith)
      (by rw [hargn, zero_add]; simp only [wGood]; rw [abs_neg, abs_of_pos (by positivity)]; linarith)
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero, pow_zero, mul_one] at this
    exact this.trans (mul_le_mul_of_nonneg_left (hgq wGood re_phiW_wGood) hC₁0)
  have hΩg : wGood ∈ etaOm := Or.inl (by
    simp only [wGood]; rw [abs_neg, abs_of_pos (by positivity)]; linarith)
  have hΩb : wBad ∈ etaOm := Or.inl (by
    simp only [wBad]; rw [abs_of_pos (by positivity)]; linarith)
  have herfc_g : ‖erfc (etaW wGood * halfSqrt (n : ℂ))‖ ≤ E := by
    rw [hE, ← norm_gaussEW_natCast n re_phiW_wGood]
    refine norm_erfc_le_gaussEW hΩg (re_etaW_mul_halfSqrt_right_nonneg hn0
      (by simp [wGood]; norm_num) (by
        simp only [wGood]; rw [abs_neg, abs_of_pos (by positivity)]; linarith) ?_)
    rw [hargn, add_zero]
    simp only [wGood]
    exact abs_sin_half_le_cos_half (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
      (by rw [Real.cos_neg, Real.cos_pi_div_four]; positivity)
  have herfc_b : ‖erfc (etaW wBad * halfSqrt (n : ℂ)) - 2‖ ≤ E := by
    rw [hE, ← norm_gaussEW_natCast n re_phiW_wBad]
    refine norm_erfc_sub_two_le_gaussEW hΩb (re_etaW_mul_halfSqrt_right_nonpos hn0
      (by simp [wBad]; norm_num) (by
        simp only [wBad]; rw [abs_of_pos (by positivity)]; linarith) ?_)
    rw [hargn, add_zero]
    simp only [wBad]
    -- `α = 7π/8 = π − π/8`
    rw [show 7 * π / 4 / 2 = π - π / 4 / 2 by ring, Real.cos_pi_sub, Real.sin_pi_sub]
    have := abs_sin_half_le_cos_half (ψ := π / 4)
      (by rw [abs_of_pos (by positivity)]; linarith) (by rw [Real.cos_pi_div_four]; positivity)
    linarith
  -- `S(n, w₀) + 1` is small
  have hS1 : ‖etaSW (n : ℂ) wBad + 1‖ ≤ (C₁ + 1) * E := by
    have e : etaSW (n : ℂ) wBad + 1 = etaSW (n : ℂ) wGood +
        erfc (etaW wGood * halfSqrt (n : ℂ)) / 2 -
        (erfc (etaW wBad * halfSqrt (n : ℂ)) - 2) / 2 := by
      rw [etaSW, etaSW, etaQU_natCast_sub_two_pi]; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    rw [norm_div, norm_div, Complex.norm_ofNat]
    linarith
  -- contradiction
  have hSb := hbad n hnA₀
  have hSb' : ‖etaSW (n : ℂ) wBad‖ ≤ |C| * E :=
    hSb.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hgq wBad re_phiW_wBad) (abs_nonneg C)))
  have h1 : (1 : ℝ) ≤ ‖etaSW (n : ℂ) wBad‖ + ‖etaSW (n : ℂ) wBad + 1‖ := by
    have := norm_sub_le (etaSW (n : ℂ) wBad + 1) (etaSW (n : ℂ) wBad)
    simp only [add_sub_cancel_left, norm_one] at this
    linarith
  have hfin : (|C| + C₁ + 1) * E < 1 := hsmall
  nlinarith

end Azurite.DLMF
