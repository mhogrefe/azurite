/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section20CxPt

@[expose] public section

/-!
# The size of `φ` (hence of `ζ`) near `z = 0` and `z = ∞`

`φ = ln(1 + w) − ln z − w`. For `|z| ≥ 10⁴`: `|z|/2 ≤ |φ| ≤ 2|z|` (`norm_phiC_far`, since
`|w| ≍ |z|` and the logarithms are `O(√|z|)`); for `|z| ≤ e^{−16}`, with `L = log(1/|z|)`:
`L/2 ≤ |φ| ≤ 2L` (`norm_phiC_near`, since `|w − 1| ≤ |z|²`). With `|ζ|^{3/2} = (3/2)|φ|`
(`norm_zetaCut_rpow`) this pins down `|ζ|` at both ends.
-/

open Filter Topology Set Complex
open scoped Real

namespace Azurite.DLMF

theorem norm_log_le' {u : ℂ} (_hu : u ≠ 0) : ‖log u‖ ≤ |Real.log ‖u‖| + π := by
  have h := norm_le_abs_re_add_abs_im (log u)
  rw [log_re, log_im] at h
  linarith [Complex.abs_arg_le_pi u]

theorem norm_cw_sq (z : ℂ) : ‖cw z‖ ^ 2 = ‖1 - z ^ 2‖ := by
  rw [← norm_pow, cw_sq]

/-- `log x ≤ 2√x`. -/
theorem log_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2 * Real.sqrt x := by
  have := Real.log_le_rpow_div hx (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Real.sqrt_eq_rpow]; linarith

/-- **`|z|/2 ≤ |φ| ≤ 2|z|`** for `|z| ≥ 10⁴`. -/
theorem norm_phiC_far {z : ℂ} (hz : 10000 ≤ ‖z‖) :
    ‖z‖ / 2 ≤ ‖phiC z‖ ∧ ‖phiC z‖ ≤ 2 * ‖z‖ := by
  set r := ‖z‖
  have hr1 : 1 ≤ r := by linarith
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have hw2 := norm_cw_sq z
  have hzz : ‖1 - z ^ 2‖ ≤ r ^ 2 + 1 := by
    refine (norm_sub_le _ _).trans ?_; rw [norm_one, norm_pow]; linarith
  have hzz' : r ^ 2 - 1 ≤ ‖1 - z ^ 2‖ := by
    have := norm_sub_norm_le (z ^ 2) 1
    rw [norm_pow, norm_one, norm_sub_rev] at this; linarith
  have hw0 : 0 ≤ ‖cw z‖ := norm_nonneg _
  have hwl : 3 / 4 * r ≤ ‖cw z‖ := by nlinarith
  have hwu : ‖cw z‖ ≤ r + 1 := by nlinarith
  have h1w := one_le_norm_one_add_cw z
  have h1w' : ‖1 + cw z‖ ≤ r + 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have hl1 : ‖log (1 + cw z)‖ ≤ 2 * Real.sqrt (r + 2) + π := by
    refine (norm_log_le' (one_add_cw_ne_zero z)).trans ?_
    rw [abs_of_nonneg (Real.log_nonneg h1w)]
    have := log_le_two_sqrt (by linarith : (0 : ℝ) ≤ r + 2)
    linarith [Real.log_le_log (by linarith) h1w']
  have hl2 : ‖log z‖ ≤ 2 * Real.sqrt (r + 2) + π := by
    refine (norm_log_le' hz0).trans ?_
    rw [abs_of_nonneg (Real.log_nonneg hr1)]
    have := log_le_two_sqrt (by linarith : (0 : ℝ) ≤ r + 2)
    linarith [Real.log_le_log (by linarith) (by linarith : r ≤ r + 2)]
  -- `4√(r + 2) + 2π ≤ r/4`
  have hsq : 4 * Real.sqrt (r + 2) + 2 * π ≤ r / 4 := by
    have hs : Real.sqrt (r + 2) ≤ Real.sqrt (2 * r) := Real.sqrt_le_sqrt (by linarith)
    have hs2 : Real.sqrt (2 * r) ^ 2 = 2 * r := Real.sq_sqrt (by linarith)
    have hs0 := Real.sqrt_nonneg (2 * r)
    have h141 : 141 ≤ Real.sqrt (2 * r) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; nlinarith
    nlinarith [Real.pi_lt_d2]
  have hφ : ‖phiC z + cw z‖ ≤ r / 4 := by
    rw [phiC, show log (1 + cw z) - log z - cw z + cw z = log (1 + cw z) - log z by ring]
    exact (norm_sub_le _ _).trans (by linarith)
  have e1 := norm_sub_norm_le (cw z) (-(phiC z))
  rw [sub_neg_eq_add, norm_neg, add_comm] at e1
  have e2 := norm_sub_le (phiC z + cw z) (cw z)
  rw [add_sub_cancel_right] at e2
  constructor <;> linarith

/-- **`L/2 ≤ |φ| ≤ 2L`** for `|z| ≤ e^{−16}`, `L = log(1/|z|)`. -/
theorem norm_phiC_near {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ ≤ Real.exp (-16)) :
    -Real.log ‖z‖ / 2 ≤ ‖phiC z‖ ∧ ‖phiC z‖ ≤ 2 * -Real.log ‖z‖ := by
  set r := ‖z‖
  have hr0 : 0 < r := norm_pos_iff.2 hz0
  have hL : 16 ≤ -Real.log r := by
    have := Real.log_le_log hr0 hz; rw [Real.log_exp] at this; linarith
  have hr1 : r ≤ 1 := hz.trans (by rw [Real.exp_le_one_iff]; norm_num)
  have hw := norm_cw_sub_one_le z
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  have hw2 : ‖cw z‖ ≤ 2 := by
    have := norm_le_norm_add_norm_sub' (cw z) 1
    rw [norm_one] at this; linarith
  have h1w := one_le_norm_one_add_cw z
  have h1w' : ‖1 + cw z‖ ≤ 3 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have hl1 : ‖log (1 + cw z)‖ ≤ 2 + π := by
    refine (norm_log_le' (one_add_cw_ne_zero z)).trans ?_
    rw [abs_of_nonneg (Real.log_nonneg h1w)]
    have := Real.log_le_sub_one_of_pos (x := ‖1 + cw z‖) (by linarith)
    linarith
  have hlz : ‖log z‖ ≤ -Real.log r + π := by
    refine (norm_log_le' hz0).trans ?_
    rw [abs_of_nonpos (Real.log_nonpos hr0.le hr1)]
  have hlz' : -Real.log r ≤ ‖log z‖ := by
    have := Complex.abs_re_le_norm (log z)
    rw [log_re, abs_of_nonpos (Real.log_nonpos hr0.le hr1)] at this; exact this
  have hφ : ‖phiC z + log z‖ ≤ 4 + π := by
    rw [phiC, show log (1 + cw z) - log z - cw z + log z = log (1 + cw z) - cw z by ring]
    exact (norm_sub_le _ _).trans (by linarith)
  have e1 := norm_sub_norm_le (log z) (-(phiC z))
  rw [sub_neg_eq_add, norm_neg, add_comm] at e1
  have e2 := norm_sub_le (phiC z + log z) (log z)
  rw [add_sub_cancel_right] at e2
  have hπ := Real.pi_lt_d2
  constructor <;> linarith

/-- **`|ζ|^{3/2} = (3/2)|φ|`** (upper half-plane, real points in `(0, 1)`). -/
theorem norm_zetaCut_rpow {z : ℂ} (h : UpPt z) :
    ‖zetaCut z‖ ^ (3 / 2 : ℝ) = 3 / 2 * ‖phiC z‖ := by
  have := congrArg norm h.cpow
  have e : ‖zetaCut z ^ (3 / 2 : ℂ)‖ = ‖zetaCut z‖ ^ (3 / 2 : ℝ) := by
    rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real]
    exact h.zetaCut_ne_zero
  rw [e, norm_mul] at this
  rw [this]; norm_num

end Azurite.DLMF
