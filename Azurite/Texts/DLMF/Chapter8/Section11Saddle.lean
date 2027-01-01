/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section11Lambda
public import Azurite.Texts.DLMF.Chapter5.Section11LaplaceAsymp

@[expose] public section

/-!
# §8.11(v): `Γ(z, z)` and `S_n(1)` by Laplace's method

With `p(τ) = τ − 1 − ln τ` (`laplaceP`), `t = xτ` gives
`Γ(x + 1, x) = x^{x+1} e^{−x} ∫₁^∞ e^{−xp}` and `γ(x + 1, x) = x^{x+1} e^{−x} ∫₀¹ e^{−xp}`
(`incGammaUpperR_self_add_one`, `incGammaLower_self_add_one`). §5.11 expands both integrals by
Laplace's method (`laplace_right`, `laplace_left`): the coefficients are Stirling's `aₛ`
(5.11.6, `stirlingA`) and `(−1)ˢ aₛ`. So
* `Γ(x, x) = x^{x−1} e^{−x} (x ∫₁^∞ e^{−xp} − 1) ∼ x^{x−1} e^{−x} (∑ Γ((s+1)/2) aₛ x^{(1−s)/2} − 1)`
  (8.11.12, real `z`);
* `S_n(1) − ½ n! eⁿ/nⁿ = ½ n (∫₀¹ − ∫₁^∞) e^{−np} ∼ −∑ j! a_{2j+1} n^{−j}` (8.11.16), and with
  Stirling's formula 8.11.13 at `x = 1`.

The values `a₀, …, a₇` are computed from 5.11.6 (`stirlingA_one` … `stirlingA_seven`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Stirling's coefficients `a₁, …, a₇` -/

theorem sqrtTwo_pow_two : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
theorem sqrtTwo_pow_three : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, sqrtTwo_pow_two]
theorem sqrtTwo_pow_four : Real.sqrt 2 ^ 4 = 4 := by
  rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, sqrtTwo_pow_two]; norm_num
theorem sqrtTwo_pow_five : Real.sqrt 2 ^ 5 = 4 * Real.sqrt 2 := by
  rw [pow_succ, sqrtTwo_pow_four]
theorem sqrtTwo_pow_six : Real.sqrt 2 ^ 6 = 8 := by
  rw [show Real.sqrt 2 ^ 6 = (Real.sqrt 2 ^ 2) ^ 3 by ring, sqrtTwo_pow_two]; norm_num
theorem sqrtTwo_pow_seven : Real.sqrt 2 ^ 7 = 8 * Real.sqrt 2 := by
  rw [pow_succ, sqrtTwo_pow_six]
theorem sqrtTwo_pow_eight : Real.sqrt 2 ^ 8 = 16 := by
  rw [show Real.sqrt 2 ^ 8 = (Real.sqrt 2 ^ 2) ^ 4 by ring, sqrtTwo_pow_two]; norm_num

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem stirlingA_one : stirlingA 1 = 2 / 3 := by
  rw [stirlingA]; simp [stirlingA_zero]; field_simp

theorem stirlingA_two : stirlingA 2 = Real.sqrt 2 / 12 := by
  rw [stirlingA]; simp [Fin.sum_univ_succ, stirlingA_zero, stirlingA_one]
  field_simp
  all_goals ring_nf
  all_goals (try simp only [sqrtTwo_pow_two, sqrtTwo_pow_three, sqrtTwo_pow_four,
    sqrtTwo_pow_five, sqrtTwo_pow_six, sqrtTwo_pow_seven, sqrtTwo_pow_eight])
  all_goals (try ring_nf)
  all_goals (try norm_num)

theorem stirlingA_three : stirlingA 3 = -4 / 135 := by
  rw [stirlingA]; simp [Fin.sum_univ_succ, stirlingA_zero, stirlingA_one, stirlingA_two]
  field_simp
  all_goals ring_nf
  all_goals (try simp only [sqrtTwo_pow_two, sqrtTwo_pow_three, sqrtTwo_pow_four,
    sqrtTwo_pow_five, sqrtTwo_pow_six, sqrtTwo_pow_seven, sqrtTwo_pow_eight])
  all_goals (try ring_nf)
  all_goals (try norm_num)

theorem stirlingA_four : stirlingA 4 = Real.sqrt 2 / 432 := by
  rw [stirlingA]
  simp [Fin.sum_univ_succ, stirlingA_zero, stirlingA_one, stirlingA_two, stirlingA_three]
  field_simp
  all_goals ring_nf
  all_goals (try simp only [sqrtTwo_pow_two, sqrtTwo_pow_three, sqrtTwo_pow_four,
    sqrtTwo_pow_five, sqrtTwo_pow_six, sqrtTwo_pow_seven, sqrtTwo_pow_eight])
  all_goals (try ring_nf)
  all_goals (try norm_num)

theorem stirlingA_five : stirlingA 5 = 4 / 2835 := by
  rw [stirlingA]
  simp [Fin.sum_univ_succ, stirlingA_zero, stirlingA_one, stirlingA_two, stirlingA_three,
    stirlingA_four]
  field_simp
  all_goals ring_nf
  all_goals (try simp only [sqrtTwo_pow_two, sqrtTwo_pow_three, sqrtTwo_pow_four,
    sqrtTwo_pow_five, sqrtTwo_pow_six, sqrtTwo_pow_seven, sqrtTwo_pow_eight])
  all_goals (try ring_nf)
  all_goals (try norm_num)

theorem stirlingA_six : stirlingA 6 = -139 * Real.sqrt 2 / 194400 := by
  rw [stirlingA]
  simp [Fin.sum_univ_succ, stirlingA_zero, stirlingA_one, stirlingA_two, stirlingA_three,
    stirlingA_four, stirlingA_five]
  field_simp
  all_goals ring_nf
  all_goals (try simp only [sqrtTwo_pow_two, sqrtTwo_pow_three, sqrtTwo_pow_four,
    sqrtTwo_pow_five, sqrtTwo_pow_six, sqrtTwo_pow_seven, sqrtTwo_pow_eight])
  all_goals (try ring_nf)
  all_goals (try norm_num)

theorem stirlingA_seven : stirlingA 7 = 8 / 25515 := by
  rw [stirlingA]
  simp [Fin.sum_univ_succ, stirlingA_zero, stirlingA_one, stirlingA_two, stirlingA_three,
    stirlingA_four, stirlingA_five, stirlingA_six]
  field_simp
  all_goals ring_nf
  all_goals (try simp only [sqrtTwo_pow_two, sqrtTwo_pow_three, sqrtTwo_pow_four,
    sqrtTwo_pow_five, sqrtTwo_pow_six, sqrtTwo_pow_seven, sqrtTwo_pow_eight])
  all_goals (try ring_nf)
  all_goals (try norm_num)

set_option linter.unusedSimpArgs true
set_option linter.unusedTactic true
set_option linter.unreachableTactic true

/-! ### `Γ(x + 1, x)` and `γ(x + 1, x)` as Laplace integrals -/

theorem integral_Ioi_comp_add_right (f : ℝ → ℝ) (a d : ℝ) :
    ∫ x in Ioi a, f (x + d) = ∫ x in Ioi (a + d), f x := by
  have h := (measurePreserving_add_right volume d).setIntegral_preimage_emb
    (MeasurableEquiv.addRight d).measurableEmbedding f (Ioi (a + d))
  rw [preimage_add_const_Ioi, add_sub_cancel_right] at h
  exact h

/-- `Γ(x + 1, x) = x^{x+1} e^{−x} ∫₁^∞ e^{−x p(τ)} dτ`. -/
theorem incGammaUpperR_self_add_one {x : ℝ} (hx : 0 < x) :
    incGammaUpperR (x + 1) x =
      x ^ (x + 1) * Real.exp (-x) * ∫ τ in Ioi (1 : ℝ), Real.exp (-(x * laplaceP τ)) := by
  rw [incGammaUpperR_eq_ray _ hx, incGammaRayR, add_sub_cancel_right]
  congr 1
  have h := integral_Ioi_comp_add_right (fun τ => Real.exp (-(x * laplaceP τ))) 0 1
  rw [zero_add] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : (0 : ℝ) < t := ht
  simp only [laplaceP]
  rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < 1 + t), ← Real.exp_add, add_comm t 1]
  congr 1
  ring

/-- An explicit bound from a Laplace expansion in `x^{−(s+1)/2}`. -/
theorem laplace_bound {f : ℝ → ℂ} {c : ℕ → ℂ}
    (h : IsGenAsympExpansionDLMF atTop (fun s x => ((x ^ (-watsonExp 1 2 s) : ℝ) : ℂ)) f
      (fun s x => c s * ((x ^ (-watsonExp 1 2 s) : ℝ) : ℂ))) (n : ℕ) :
    ∃ C X₀ : ℝ, 0 < X₀ ∧ ∀ x, X₀ ≤ x →
      ‖f x - ∑ s ∈ Finset.range n, c s * ((x ^ (-watsonExp 1 2 s) : ℝ) : ℂ)‖ ≤
        C * x ^ (-watsonExp 1 2 n) := by
  obtain ⟨C, hC⟩ := h.2 n
  rw [eventually_map, eventually_atTop] at hC
  obtain ⟨X, hX⟩ := hC
  refine ⟨C, max X 1, by positivity, fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hpos := Real.rpow_pos_of_pos hx0 (-watsonExp 1 2 n)
  have h1 := hX x (le_of_max_le_left hx)
  simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le] at h1
  rwa [div_le_iff₀ hpos] at h1

theorem rpow_neg_half_succ {x : ℝ} (hx : 0 < x) (s : ℕ) :
    x ^ (-watsonExp 1 2 s) = (Real.sqrt x ^ (s + 1))⁻¹ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx.le, Real.rpow_neg hx.le,
    watsonExp]
  congr 2
  push_cast
  ring

theorem Real.Gamma_three_halves : Real.Gamma (3 / 2) = Real.sqrt π / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]; ring

theorem Real.Gamma_five_halves : Real.Gamma (5 / 2) = 3 * Real.sqrt π / 4 := by
  rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_three_halves]; ring

/-- The Laplace integral `∫₁^∞ e^{−xp}` in real form. -/
noncomputable def laplaceRight (x : ℝ) : ℝ := ∫ τ in Ioi (1 : ℝ), Real.exp (-(x * laplaceP τ))

theorem laplace_right_ofReal (x : ℝ) :
    (∫ t in Ioi (1 : ℝ), (Real.exp (-(x * laplaceP t)) : ℂ) * 1) = (laplaceRight x : ℂ) := by
  rw [laplaceRight, ← integral_complex_ofReal]
  simp

/-- `Γ(x, x) = x^{x−1} e^{−x} (x ∫₁^∞ e^{−xp} − 1)`. -/
theorem incGammaUpperR_self {x : ℝ} (hx : 0 < x) :
    incGammaUpperR x x / (x ^ (x - 1) * Real.exp (-x)) = x * laplaceRight x - 1 := by
  have h1 := incGammaUpperR_add_one x hx
  rw [incGammaUpperR_self_add_one hx] at h1
  have hp : 0 < x ^ (x - 1) := Real.rpow_pos_of_pos hx _
  have hx1 : x ^ (x + 1) = x ^ (x - 1) * x ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx]; push_cast; ring_nf
  have hx0 : x ^ x = x ^ (x - 1) * x := by
    rw [← Real.rpow_add_one hx.ne', sub_add_cancel]
  rw [hx1, hx0] at h1
  rw [div_eq_iff (by positivity)]
  have : x * incGammaUpperR x x = x * ((x * laplaceRight x - 1) * (x ^ (x - 1) * Real.exp (-x))) := by
    rw [laplaceRight]; linear_combination -h1
  exact mul_left_cancel₀ hx.ne' this

/-- **DLMF 8.11.12** for real `z = x → +∞`:
`Γ(x, x) ∼ x^{x−1} e^{−x} (√(π/2) x^{1/2} − ⅓ + √(2π)/(24 x^{1/2}) − 4/(135x) +
√(2π)/(576 x^{3/2}) + 8/(2835 x²) + ⋯)`. The complex sector `|ph z| ≤ 2π − δ` is
`dlmf_8_11_12_complex` (`Section11SaddleExt.lean`). -/
theorem dlmf_8_11_12 :
    ∃ C X₀ : ℝ, 0 < X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      |incGammaUpperR x x / (x ^ (x - 1) * Real.exp (-x)) -
        (Real.sqrt (π / 2) * Real.sqrt x - 1 / 3 + Real.sqrt (2 * π) / (24 * Real.sqrt x) -
          4 / (135 * x) + Real.sqrt (2 * π) / (576 * (x * Real.sqrt x)) + 8 / (2835 * x ^ 2))| ≤
        C * x ^ (-(5 / 2 : ℝ)) := by
  obtain ⟨C, X, hX0, hb⟩ := laplace_bound laplace_right 6
  refine ⟨C, X, hX0, fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le hX0 hx
  have h := hb x hx
  rw [laplace_right_ofReal] at h
  set y := Real.sqrt x with hy
  have hy0 : 0 < y := Real.sqrt_pos.2 hx0
  have hyx : y ^ 2 = x := Real.sq_sqrt hx0.le
  have hsum : ∑ s ∈ Finset.range 6, (Real.Gamma (watsonExp 1 2 s) : ℂ) * laplaceB (-1) s *
      ((x ^ (-watsonExp 1 2 s) : ℝ) : ℂ) =
      ((Real.sqrt π * stirlingA 0 / y + stirlingA 1 / y ^ 2 + Real.sqrt π / 2 * stirlingA 2 / y ^ 3 +
        stirlingA 3 / y ^ 4 + 3 * Real.sqrt π / 4 * stirlingA 4 / y ^ 5 +
        2 * stirlingA 5 / y ^ 6 : ℝ) : ℂ) := by
    simp only [laplaceCoeff_neg_one, rpow_neg_half_succ hx0]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, watsonExp]
    norm_num [Real.Gamma_one_half_eq, Real.Gamma_three_halves, Real.Gamma_five_halves]
    rw [hy]; ring
  rw [hsum, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  set S := Real.sqrt π * stirlingA 0 / y + stirlingA 1 / y ^ 2 + Real.sqrt π / 2 * stirlingA 2 / y ^ 3 +
    stirlingA 3 / y ^ 4 + 3 * Real.sqrt π / 4 * stirlingA 4 / y ^ 5 + 2 * stirlingA 5 / y ^ 6
    with hS
  have hT : x * S - 1 = Real.sqrt (π / 2) * Real.sqrt x - 1 / 3 +
      Real.sqrt (2 * π) / (24 * Real.sqrt x) - 4 / (135 * x) +
      Real.sqrt (2 * π) / (576 * (x * Real.sqrt x)) + 8 / (2835 * x ^ 2) := by
    rw [hS, ← hy, ← hyx, Real.sqrt_div' π (show (0 : ℝ) ≤ 2 by norm_num),
      Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num), stirlingA_zero, stirlingA_one, stirlingA_two,
      stirlingA_three, stirlingA_four, stirlingA_five]
    have h2 := sqrtTwo_pow_two
    have h20 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    ring_nf
    rw [h2]
    ring
  rw [incGammaUpperR_self hx0, ← hT, show x * laplaceRight x - 1 - (x * S - 1) =
    x * (laplaceRight x - S) by ring, abs_mul, abs_of_pos hx0]
  have hw : x ^ (-(5 / 2 : ℝ)) = x * x ^ (-watsonExp 1 2 6) := by
    rw [watsonExp, ← Real.rpow_one_add' hx0.le (by norm_num)]
    norm_num
  rw [hw]
  calc x * |laplaceRight x - S| ≤ x * (C * x ^ (-watsonExp 1 2 6)) :=
        mul_le_mul_of_nonneg_left h hx0.le
    _ = C * (x * x ^ (-watsonExp 1 2 6)) := by ring

/-! ### 8.11.16 -/

/-- The Laplace integral `∫₀¹ e^{−xp}` in the form of `laplace_left`. -/
noncomputable def laplaceLeft (x : ℝ) : ℂ :=
  ∫ t in Ioo (-1 : ℝ) 0, (Real.exp (-(x * laplaceP (-t))) : ℂ) * 1

/-- `γ(x + 1, x) = x^{x+1} e^{−x} ∫₀¹ e^{−xp}`. -/
theorem incGammaLower_self_add_one {x : ℝ} (hx : 1 ≤ x) :
    incGammaLower ((x : ℂ) + 1) x = ((x ^ (x + 1) * Real.exp (-x) : ℝ) : ℂ) * laplaceLeft x := by
  have hx0 : 0 < x := by linarith
  have hre : 0 < ((x : ℂ) + 1).re := by simp; linarith
  have h3 := dlmf_8_2_3 hre (ofReal_mem_slitPlane.2 hx0)
  have hU : incGammaUpper ((x : ℂ) + 1) x = ((x ^ (x + 1) * Real.exp (-x) : ℝ) : ℂ) * laplaceRight x := by
    rw [show (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) by push_cast; ring, incGammaUpper_ofReal _ hx0.le,
      incGammaUpperR_self_add_one hx0, laplaceRight]
    push_cast; ring
  have hG : Gamma ((x : ℂ) + 1) = ((x ^ (x + 1) * Real.exp (-x) : ℝ) : ℂ) *
      (laplaceLeft x + laplaceRight x) := by
    rw [show (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
      Gamma_add_one_eq_laplace hx0, ofReal_mul, integral_laplace_split hx, laplace_right_ofReal,
      laplaceLeft]
  rw [hU, hG] at h3
  linear_combination h3

theorem Real.Gamma_three : Real.Gamma 3 = 2 := by
  rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num

theorem Real.Gamma_four : Real.Gamma 4 = 6 := by
  rw [show (4 : ℝ) = (3 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num

/-- **DLMF 8.11.16**: `S_n(1) − ½ n! eⁿ/nⁿ ∼ −⅔ + (4/135) n^{−1} − (8/2835) n^{−2} −
(16/8505) n^{−3} + ⋯`. -/
theorem dlmf_8_11_16 :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ‖ramanujanS n 1 - 1 / 2 * ((n ! : ℂ) * cexp n / (n : ℂ) ^ n) -
        (-2 / 3 + 4 / 135 * (n : ℂ)⁻¹ - 8 / 2835 * (n : ℂ)⁻¹ ^ 2 - 16 / 8505 * (n : ℂ)⁻¹ ^ 3)‖ ≤
        C / (n : ℝ) ^ 4 := by
  obtain ⟨C1, X1, hX1, hL⟩ := laplace_bound laplace_left 9
  obtain ⟨C2, X2, hX2, hR⟩ := laplace_bound laplace_right 9
  refine ⟨(C1 + C2) / 2, ⌈max (max X1 X2) 1⌉₊, fun n hn => ?_⟩
  have hn' : max (max X1 X2) 1 ≤ (n : ℝ) := (Nat.ceil_le).1 hn
  have hx1 : (1 : ℝ) ≤ n := le_of_max_le_right hn'
  have hxL : X1 ≤ (n : ℝ) := (le_max_left _ _).trans (le_of_max_le_left hn')
  have hxR : X2 ≤ (n : ℝ) := (le_max_right _ _).trans (le_of_max_le_left hn')
  have hx0 : (0 : ℝ) < n := by linarith
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hγ := incGammaLower_self_add_one hx1
  have hpow : (((n : ℝ) ^ ((n : ℝ) + 1) * Real.exp (-(n : ℝ)) : ℝ) : ℂ) =
      (n : ℂ) ^ (n + 1) * cexp (-(n : ℂ)) := by
    rw [ofReal_mul, show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, ofReal_exp]
    push_cast; ring
  have hfact : (n ! : ℂ) = (n : ℂ) ^ (n + 1) * cexp (-(n : ℂ)) *
      (laplaceLeft n + laplaceRight n) := by
    have h := Gamma_add_one_eq_laplace hx0
    rw [Real.Gamma_nat_eq_factorial] at h
    have h' := congrArg (fun r : ℝ => (r : ℂ)) h
    simp only [ofReal_natCast] at h'
    rw [ofReal_mul, integral_laplace_split hx1, laplace_right_ofReal] at h'
    rw [h', hpow, laplaceLeft]
  have hS : ramanujanS n 1 = n * laplaceLeft n := by
    rw [ramanujanS, ofReal_one, mul_one, ← ofReal_natCast, hγ, hpow, ofReal_natCast]
    have he := Complex.exp_ne_zero (-(n : ℂ))
    field_simp
    ring
  have hQ : ramanujanS n 1 - 1 / 2 * ((n ! : ℂ) * cexp n / (n : ℂ) ^ n) =
      n / 2 * (laplaceLeft n - laplaceRight n) := by
    rw [hS, hfact]
    have he : cexp (-(n : ℂ)) * cexp n = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    field_simp
    linear_combination (-((n : ℂ) * (n : ℂ) ^ n * (laplaceLeft n + laplaceRight n))) * he
  -- the expansions
  have hbL := hL n hxL
  have hbR := hR n hxR
  rw [laplace_right_ofReal] at hbR
  have hw9 : (n : ℝ) ^ (-watsonExp 1 2 9) = ((n : ℝ) ^ 5)⁻¹ := by
    rw [rpow_neg_half_succ hx0, show 9 + 1 = 2 * 5 by rfl, pow_mul, Real.sq_sqrt hx0.le]
  rw [hw9] at hbL hbR
  set SL := ∑ s ∈ Finset.range 9, (Real.Gamma (watsonExp 1 2 s) : ℂ) * laplaceB 1 s *
      (((n : ℝ) ^ (-watsonExp 1 2 s) : ℝ) : ℂ) with hSL
  set SR := ∑ s ∈ Finset.range 9, (Real.Gamma (watsonExp 1 2 s) : ℂ) * laplaceB (-1) s *
      (((n : ℝ) ^ (-watsonExp 1 2 s) : ℝ) : ℂ) with hSR
  have hsum : SL - SR = -2 * ((stirlingA 1 : ℂ) / n + stirlingA 3 / (n : ℂ) ^ 2 +
      2 * stirlingA 5 / (n : ℂ) ^ 3 + 6 * stirlingA 7 / (n : ℂ) ^ 4) := by
    rw [hSL, hSR, ← Finset.sum_sub_distrib]
    simp only [laplaceCoeff_one, laplaceCoeff_neg_one, rpow_neg_half_succ hx0]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, watsonExp]
    have hy : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt hx0.le
    have h4 : Real.sqrt (n : ℝ) ^ 4 = (n : ℝ) ^ 2 := by rw [show 4 = 2 * 2 by rfl, pow_mul, hy]
    have h6 : Real.sqrt (n : ℝ) ^ 6 = (n : ℝ) ^ 3 := by rw [show 6 = 2 * 3 by rfl, pow_mul, hy]
    have h8 : Real.sqrt (n : ℝ) ^ 8 = (n : ℝ) ^ 4 := by rw [show 8 = 2 * 4 by rfl, pow_mul, hy]
    norm_num [Real.Gamma_three, Real.Gamma_four, hy, h4, h6, h8]
    ring
  have hval : (n : ℂ) / 2 * (-2 * ((stirlingA 1 : ℂ) / n + stirlingA 3 / (n : ℂ) ^ 2 +
      2 * stirlingA 5 / (n : ℂ) ^ 3 + 6 * stirlingA 7 / (n : ℂ) ^ 4)) =
      -2 / 3 + 4 / 135 * (n : ℂ)⁻¹ - 8 / 2835 * (n : ℂ)⁻¹ ^ 2 - 16 / 8505 * (n : ℂ)⁻¹ ^ 3 := by
    rw [stirlingA_one, stirlingA_three, stirlingA_five, stirlingA_seven]
    push_cast
    field_simp
    ring
  rw [hQ, ← hval, ← hsum, show (n : ℂ) / 2 * (laplaceLeft n - laplaceRight n) -
    (n : ℂ) / 2 * (SL - SR) = (n : ℂ) / 2 * ((laplaceLeft n - SL) - (laplaceRight n - SR)) by ring,
    norm_mul]
  have hn2 : ‖(n : ℂ) / 2‖ = (n : ℝ) / 2 := by
    rw [norm_div, Complex.norm_natCast]; norm_num
  rw [hn2]
  have hLR : ‖(laplaceLeft n - SL) - (laplaceRight n - SR)‖ ≤
      C1 * ((n : ℝ) ^ 5)⁻¹ + C2 * ((n : ℝ) ^ 5)⁻¹ :=
    (norm_sub_le _ _).trans (add_le_add hbL hbR)
  calc (n : ℝ) / 2 * ‖(laplaceLeft n - SL) - (laplaceRight n - SR)‖ ≤
      (n : ℝ) / 2 * (C1 * ((n : ℝ) ^ 5)⁻¹ + C2 * ((n : ℝ) ^ 5)⁻¹) :=
        mul_le_mul_of_nonneg_left hLR (by positivity)
    _ = (C1 + C2) / 2 / (n : ℝ) ^ 4 := by field_simp

/-! ### 8.11.13 -/

theorem mul_exp_one_sub_lt_one {x : ℝ} (hx : x ≠ 1) : x * Real.exp (1 - x) < 1 := by
  have h := Real.add_one_lt_exp (sub_ne_zero.2 hx)
  have he : Real.exp (x - 1) * Real.exp (1 - x) = 1 := by
    rw [← Real.exp_add]; simp
  have hp := Real.exp_pos (1 - x)
  nlinarith

/-- `(nx)ⁿ e^{−nx}/n! ≤ (x e^{1−x})ⁿ` (`n^n/n! ≤ eⁿ`). -/
theorem pow_mul_exp_div_factorial_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ((n : ℝ) * x) ^ n * Real.exp (-((n : ℝ) * x)) / n ! ≤ (x * Real.exp (1 - x)) ^ n := by
  have h := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
  have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  rw [mul_pow, mul_pow, ← Real.exp_natCast_mul]
  have he : Real.exp ((n : ℝ) * (1 - x)) = Real.exp (n : ℝ) * Real.exp (-((n : ℝ) * x)) := by
    rw [← Real.exp_add]; ring_nf
  rw [he]
  have hxn : 0 ≤ x ^ n := pow_nonneg hx n
  have hen := Real.exp_pos (-((n : ℝ) * x))
  calc (n : ℝ) ^ n * x ^ n * Real.exp (-((n : ℝ) * x)) / n ! =
      ((n : ℝ) ^ n / n !) * (x ^ n * Real.exp (-((n : ℝ) * x))) := by ring
    _ ≤ Real.exp n * (x ^ n * Real.exp (-((n : ℝ) * x))) := by gcongr
    _ = _ := by ring

theorem pow_div_factorial_le_of_le {y : ℝ} {k : ℕ} : ∀ m : ℕ, k ≤ m → (m : ℝ) ≤ y →
    y ^ k / k ! ≤ y ^ m / m ! := by
  intro m hkm
  induction m, hkm using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ m hkm ih =>
    intro hy
    have hy' : (m : ℝ) ≤ y := by push_cast at hy; linarith
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hf : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos m
    refine (ih hy').trans ?_
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    rw [show y ^ m * y / (((m : ℝ) + 1) * m !) = y ^ m / m ! * (y / ((m : ℝ) + 1)) by
      field_simp]
    have hy0 : 0 ≤ y ^ m / m ! := div_nonneg (pow_nonneg (by linarith) _) hf.le
    have h1 : 1 ≤ y / ((m : ℝ) + 1) := by rw [le_div_iff₀ hm1]; push_cast at hy; linarith
    nlinarith

theorem norm_cpow_natCast_mul {x : ℝ} (hx : 0 ≤ x) (n m : ℕ) :
    ‖((n : ℂ) * x) ^ m‖ = ((n : ℝ) * x) ^ m := by
  rw [norm_pow, show (n : ℂ) * x = (((n : ℝ) * x : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

theorem norm_cexp_natCast_mul (x : ℝ) (n : ℕ) :
    ‖cexp ((n : ℂ) * x)‖ = Real.exp ((n : ℝ) * x) := by
  rw [show (n : ℂ) * x = (((n : ℝ) * x : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal]

/-- The ratio `e_n(nx)/e^{nx} = 1 − ((nx)ⁿ e^{−nx}/n!) S_n(x)` (8.11.14). -/
theorem expPartialSum_div_exp (n : ℕ) (x : ℝ) :
    expPartialSum n ((n : ℂ) * x) / cexp ((n : ℂ) * x) =
      1 - ((n : ℂ) * x) ^ n / n ! / cexp ((n : ℂ) * x) * ramanujanS n x := by
  have h := dlmf_8_11_14 n x
  have he := Complex.exp_ne_zero ((n : ℂ) * x)
  have h' : expPartialSum n ((n : ℂ) * x) =
      cexp ((n : ℂ) * x) - ((n : ℂ) * x) ^ n / n ! * ramanujanS n x := by
    linear_combination -h
  rw [h', sub_div, div_self he]
  ring

/-- **DLMF 8.11.13**: `e_n(nx)/e^{nx} → 0` (`x > 1`), `½` (`x = 1`), `1` (`0 ≤ x < 1`). -/
theorem dlmf_8_11_13 :
    (∀ x : ℝ, 1 < x → Tendsto (fun n : ℕ => expPartialSum n ((n : ℂ) * x) / cexp ((n : ℂ) * x))
      atTop (𝓝 0)) ∧
    Tendsto (fun n : ℕ => expPartialSum n ((n : ℂ) * (1 : ℝ)) / cexp ((n : ℂ) * (1 : ℝ)))
      atTop (𝓝 (1 / 2)) ∧
    (∀ x : ℝ, 0 ≤ x → x < 1 → Tendsto (fun n : ℕ =>
      expPartialSum n ((n : ℂ) * x) / cexp ((n : ℂ) * x)) atTop (𝓝 1)) := by
  refine ⟨fun x hx => ?_, ?_, fun x hx0 hx1 => ?_⟩
  · -- `x > 1`
    set r := x * Real.exp (1 - x) with hr
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := mul_exp_one_sub_lt_one hx.ne'
    have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * r ^ n) atTop (𝓝 0) := by
      have h1 := tendsto_self_mul_const_pow_of_lt_one hr0 hr1
      have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
      simpa [add_mul] using h1.add h2
    refine squeeze_zero_norm (fun n => ?_) hlim
    have he := Complex.exp_ne_zero ((n : ℂ) * x)
    rw [norm_div, norm_cexp_natCast_mul, expPartialSum]
    have hnx : (n : ℝ) ≤ (n : ℝ) * x := le_mul_of_one_le_right (Nat.cast_nonneg n) hx.le
    have hsum : ‖∑ k ∈ Finset.range (n + 1), ((n : ℂ) * x) ^ k / (k ! : ℂ)‖ ≤
        ((n : ℝ) + 1) * (((n : ℝ) * x) ^ n / n !) := by
      refine (norm_sum_le _ _).trans ?_
      have : ∀ k ∈ Finset.range (n + 1), ‖((n : ℂ) * x) ^ k / (k ! : ℂ)‖ ≤ ((n : ℝ) * x) ^ n / n ! := by
        intro k hk
        rw [norm_div, norm_cpow_natCast_mul (show (0 : ℝ) ≤ x by linarith), Complex.norm_natCast]
        exact pow_div_factorial_le_of_le n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hnx
      refine (Finset.sum_le_sum this).trans ?_
      simp
    have hw := pow_mul_exp_div_factorial_le (show (0 : ℝ) ≤ x by linarith) n
    have hep := Real.exp_pos ((n : ℝ) * x)
    rw [div_le_iff₀ hep]
    have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    have he2 : Real.exp (-((n : ℝ) * x)) * Real.exp ((n : ℝ) * x) = 1 := by
      rw [← Real.exp_add]; simp
    calc ‖∑ k ∈ Finset.range (n + 1), ((n : ℂ) * x) ^ k / (k ! : ℂ)‖ ≤
        ((n : ℝ) + 1) * (((n : ℝ) * x) ^ n / n !) := hsum
      _ = ((n : ℝ) + 1) * (((n : ℝ) * x) ^ n * Real.exp (-((n : ℝ) * x)) / n !) *
          Real.exp ((n : ℝ) * x) := by
          rw [mul_assoc, div_mul_eq_mul_div, mul_assoc (((n : ℝ) * x) ^ n), he2, mul_one]
      _ ≤ ((n : ℝ) + 1) * r ^ n * Real.exp ((n : ℝ) * x) := by gcongr
  · -- `x = 1`
    obtain ⟨C, N₀, hC⟩ := dlmf_8_11_16
    -- `v_n = nⁿ e^{−n}/n! → 0`
    have hv : Tendsto (fun n : ℕ => ((n : ℝ) ^ n * Real.exp (-(n : ℝ)) / n !)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => Stirling.stirlingSeq n * Real.sqrt (2 * n)) atTop atTop :=
        Filter.Tendsto.pos_mul_atTop (Real.sqrt_pos.2 Real.pi_pos) Stirling.tendsto_stirlingSeq_sqrt_pi
          (Real.tendsto_sqrt_atTop.comp
            (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))
      refine (h1.inv_tendsto_atTop).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hs : 0 < Real.sqrt (2 * n) := Real.sqrt_pos.2 (by positivity)
      have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
      simp only [Stirling.stirlingSeq, Pi.inv_apply]
      rw [div_pow, Real.exp_one_pow, Real.exp_neg]
      field_simp
    -- `B_n = S_n(1) − ½ n! eⁿ/nⁿ` is bounded
    have hB : ∀ n : ℕ, N₀ ≤ n → 1 ≤ n →
        ‖ramanujanS n 1 - 1 / 2 * ((n ! : ℂ) * cexp n / (n : ℂ) ^ n)‖ ≤ C + 1 := by
      intro n hn hn1
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have hinv : ‖(n : ℂ)⁻¹‖ ≤ 1 := by
        rw [norm_inv, Complex.norm_natCast]; exact inv_le_one_of_one_le₀ hn'
      have hT : ‖(-2 / 3 + 4 / 135 * (n : ℂ)⁻¹ - 8 / 2835 * (n : ℂ)⁻¹ ^ 2 -
          16 / 8505 * (n : ℂ)⁻¹ ^ 3 : ℂ)‖ ≤ 1 := by
        have h0 : 0 ≤ ‖(n : ℂ)⁻¹‖ := norm_nonneg _
        have h2 := pow_le_one₀ h0 hinv (n := 2)
        have h3 := pow_le_one₀ h0 hinv (n := 3)
        calc _ ≤ ‖(-2 / 3 : ℂ)‖ + ‖(4 / 135 : ℂ) * (n : ℂ)⁻¹‖ + ‖(8 / 2835 : ℂ) * (n : ℂ)⁻¹ ^ 2‖ +
              ‖(16 / 8505 : ℂ) * (n : ℂ)⁻¹ ^ 3‖ :=
            (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
              (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
          _ ≤ 1 := by
            rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
            generalize ‖(n : ℂ)⁻¹‖ = u at *
            norm_num
            nlinarith
      have hc := hC n hn
      have hC4 : C / (n : ℝ) ^ 4 ≤ C := by
        have hC0 : 0 ≤ C := by
          have := (norm_nonneg _).trans hc
          exact (div_nonneg_iff.mp this).elim (fun h => h.1) fun h => by
            exfalso; have := pow_pos (show (0 : ℝ) < n by linarith) 4; linarith [h.2]
        exact div_le_self hC0 (one_le_pow₀ hn')
      calc _ = ‖(ramanujanS n 1 - 1 / 2 * ((n ! : ℂ) * cexp n / (n : ℂ) ^ n) -
            (-2 / 3 + 4 / 135 * (n : ℂ)⁻¹ - 8 / 2835 * (n : ℂ)⁻¹ ^ 2 -
              16 / 8505 * (n : ℂ)⁻¹ ^ 3)) + (-2 / 3 + 4 / 135 * (n : ℂ)⁻¹ -
              8 / 2835 * (n : ℂ)⁻¹ ^ 2 - 16 / 8505 * (n : ℂ)⁻¹ ^ 3)‖ := by ring_nf
        _ ≤ C + 1 := (norm_add_le _ _).trans (add_le_add (hc.trans hC4) hT)
    set B : ℕ → ℂ := fun n => ramanujanS n 1 - 1 / 2 * ((n ! : ℂ) * cexp n / (n : ℂ) ^ n) with hBdef
    set v : ℕ → ℝ := fun n => (n : ℝ) ^ n * Real.exp (-(n : ℝ)) / n ! with hvdef
    have hev : ∀ᶠ n : ℕ in atTop, expPartialSum n ((n : ℂ) * ((1 : ℝ) : ℂ)) /
        cexp ((n : ℂ) * ((1 : ℝ) : ℂ)) = 1 / 2 - ((v n : ℝ) : ℂ) * B n := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
      have he : cexp (n : ℂ) * cexp (-(n : ℂ)) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      have he0 := Complex.exp_ne_zero (n : ℂ)
      rw [expPartialSum_div_exp, ofReal_one, mul_one, hBdef, hvdef]
      simp only
      push_cast
      rw [Complex.exp_neg]
      field_simp
      ring
    have h0 : Tendsto (fun n : ℕ => ((v n : ℝ) : ℂ) * B n) atTop (𝓝 0) := by
      have hvC : Tendsto (fun n : ℕ => v n * (C + 1)) atTop (𝓝 0) := by
        simpa using hv.mul_const (C + 1)
      refine squeeze_zero_norm' ?_ hvC
      filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hB n (le_of_max_le_left hn) (le_of_max_le_right hn))
        (by positivity)
    refine (tendsto_congr' hev).mpr ?_
    simpa using (tendsto_const_nhds (x := (1 / 2 : ℂ))).sub h0
  · -- `0 ≤ x < 1`
    obtain ⟨C, hC⟩ := dlmf_8_11_18 (δ := 1 - x) (by linarith) (by linarith) 1 le_rfl
    set r := x * Real.exp (1 - x) with hr
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := mul_exp_one_sub_lt_one hx1.ne
    have hlim : Tendsto (fun n : ℕ => r ^ n * (|C| + |ramanujanD 0 x|)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (|C| + |ramanujanD 0 x|)
    have h0 : Tendsto (fun n : ℕ => ((n : ℂ) * x) ^ n / n ! / cexp ((n : ℂ) * x) * ramanujanS n x)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hS := hC n hn x (by linarith)
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, div_one] at hS
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hSb : ‖ramanujanS n x‖ ≤ |C| + |ramanujanD 0 x| := by
        calc ‖ramanujanS n x‖ ≤ ‖ramanujanS n x - (ramanujanD 0 x : ℂ)‖ + ‖((ramanujanD 0 x : ℝ) : ℂ)‖ :=
              norm_le_norm_sub_add _ _
          _ ≤ |C| + |ramanujanD 0 x| := by
              rw [Complex.norm_real, Real.norm_eq_abs]
              refine add_le_add (hS.trans ?_) le_rfl
              rw [pow_one]
              refine (le_abs_self _).trans ?_
              rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < n)]
              exact div_le_self (abs_nonneg _) hn'
      have hw := pow_mul_exp_div_factorial_le hx0 n
      have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
      rw [norm_mul, norm_div, norm_div, norm_cpow_natCast_mul hx0, Complex.norm_natCast,
        norm_cexp_natCast_mul]
      have heq : ((n : ℝ) * x) ^ n / n ! / Real.exp ((n : ℝ) * x) =
          ((n : ℝ) * x) ^ n * Real.exp (-((n : ℝ) * x)) / n ! := by
        rw [Real.exp_neg]; field_simp
      rw [heq]
      exact mul_le_mul hw hSb (norm_nonneg _) (pow_nonneg hr0 _)
    refine (tendsto_congr (fun n => (expPartialSum_div_exp n x))).mpr ?_
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub h0

end Azurite.DLMF
