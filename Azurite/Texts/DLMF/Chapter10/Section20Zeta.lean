/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# DLMF §10.20(i): the variable `ζ(z)`

`ζ(z)` (`unifZeta`) is defined by 10.20.2 for `0 < z ≤ 1` and by 10.20.3 for `z ≥ 1`. With
`s = 1 − z²` both closed forms are `(2/3)|ζ|^{3/2} = |s|^{3/2} G(s)`, `G(s) = ∑ sⁿ/(2n+3)`
(`unifG`; the artanh and arctan series), so `ζ = (3/2)^{2/3} s G(s)^{2/3}` near `z = 1`
(`unifZeta_eq_G`): `ζ` is `C^∞` on `(0, ∞)` including the turning point `z = 1`.
-/

open Real Set Filter Topology

namespace Azurite.DLMF

/-! ### The series `G(s) = ∑ sⁿ/(2n+3)` -/

/-- `1/(2n+3)`. -/
noncomputable def unifGC (n : ℕ) : ℝ := 1 / (2 * n + 3)

noncomputable def unifGP : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ unifGC

/-- `G(s) = ∑_{n ≥ 0} sⁿ/(2n+3)`. -/
noncomputable def unifG (s : ℝ) : ℝ := unifGP.sum s

theorem unifGC_le (n : ℕ) : ‖unifGC n‖ ≤ 1 := by
  rw [unifGC, Real.norm_eq_abs, abs_of_pos (by positivity), div_le_one (by positivity)]
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

theorem one_le_unifGP_radius : 1 ≤ unifGP.radius := by
  refine unifGP.le_radius_of_bound 1 fun n => ?_
  rw [unifGP, FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one]
  exact unifGC_le n

theorem unifG_hasFPowerSeriesOnBall : HasFPowerSeriesOnBall unifG unifGP 0 1 := by
  have h := unifGP.hasFPowerSeriesOnBall (zero_lt_one.trans_le one_le_unifGP_radius)
  exact h.mono one_pos one_le_unifGP_radius

theorem unifG_hasSum {s : ℝ} (hs : |s| < 1) : HasSum (fun n => unifGC n * s ^ n) (unifG s) := by
  have h := unifG_hasFPowerSeriesOnBall.hasSum (y := s) (by
    simp [Metric.mem_eball, edist_dist]; exact_mod_cast hs)
  simpa [unifGP, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using h

theorem unifG_analyticAt {s : ℝ} (hs : |s| < 1) : AnalyticAt ℝ unifG s :=
  unifG_hasFPowerSeriesOnBall.analyticAt_of_mem (by
    simp [Metric.mem_eball, edist_dist]; exact_mod_cast hs)

/-! ### The two closed forms as series -/

/-- `½ log((1+x)/(1−x)) − x = x³ G(x²)` for `0 ≤ x < 1`. -/
theorem artanh_sub_eq {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    (Real.log (1 + x) - Real.log (1 - x)) / 2 - x = x ^ 3 * unifG (x ^ 2) := by
  have hx : |x| < 1 := by rw [abs_of_nonneg h0]; exact h1
  have h := ((hasSum_log_sub_log_of_abs_lt_one hx).div_const 2)
  have h' := (hasSum_nat_add_iff' 1).2 h
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, zero_add, pow_one] at h'
  have hG := (unifG_hasSum (s := x ^ 2) (by rw [abs_of_nonneg (by positivity)]; nlinarith)).mul_left
    (x ^ 3)
  have := h'.unique (hG.congr_fun fun k => ?_)
  · linarith
  simp only [unifGC]
  push_cast
  rw [← pow_mul, show 2 * (k + 1) + 1 = 3 + 2 * k by ring, pow_add]
  field_simp
  ring

/-- `y − arctan y = y³ G(−y²)` for `0 ≤ y < 1`. -/
theorem sub_arctan_eq {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) :
    y - Real.arctan y = y ^ 3 * unifG (-y ^ 2) := by
  have hy : ‖y‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have h := (hasSum_nat_add_iff' 1).2 (Real.hasSum_arctan hy)
  simp only [Finset.sum_range_one, pow_zero, mul_zero, zero_add, pow_one, one_mul,
    Nat.cast_one, div_one] at h
  have hG := (unifG_hasSum (s := -y ^ 2) (by
    rw [abs_neg, abs_of_nonneg (by positivity)]; nlinarith)).mul_left (y ^ 3)
  have h2 := h.neg
  rw [neg_sub] at h2
  refine h2.unique (hG.congr_fun fun k => ?_)
  simp only [unifGC]
  push_cast
  rw [neg_pow (y ^ 2) k, ← pow_mul, show 2 * (k + 1) + 1 = 3 + 2 * k by ring, pow_add,
    pow_succ (-1 : ℝ)]
  field_simp
  ring

/-- `G(s) > 0` for `|s| < 1`. -/
theorem unifG_pos {s : ℝ} (hs : |s| < 1) : 0 < unifG s := by
  rcases le_or_gt 0 s with h | h
  · have := le_hasSum (unifG_hasSum hs) 0 fun n _ => by
      simp only [unifGC]; positivity
    simp only [unifGC, pow_zero, mul_one, Nat.cast_zero, mul_zero, zero_add] at this
    linarith
  · set y := √(-s)
    have hy0 : 0 < y := Real.sqrt_pos.2 (by linarith)
    have hys : y ^ 2 = -s := Real.sq_sqrt (by linarith)
    have hy1 : y < 1 := by
      rw [abs_of_neg h] at hs
      nlinarith
    have he := sub_arctan_eq hy0.le hy1
    rw [show -y ^ 2 = s by linarith] at he
    have := Real.arctan_lt_self hy0
    have hy3 : 0 < y ^ 3 := by positivity
    nlinarith

/-! ### `ζ(z)` -/

/-- `ln((1 + √(1 − z²))/z) − √(1 − z²)` (10.20.2, `0 < z ≤ 1`). -/
noncomputable def unifPhiP (z : ℝ) : ℝ := Real.log ((1 + √(1 - z ^ 2)) / z) - √(1 - z ^ 2)

/-- `√(z² − 1) − arcsec z` (10.20.3, `z ≥ 1`). -/
noncomputable def unifPhiN (z : ℝ) : ℝ := √(z ^ 2 - 1) - Real.arccos (1 / z)

/-- **`ζ(z)`** (10.20.2–10.20.3): `(⅔)ζ^{3/2} = unifPhiP z` for `0 < z ≤ 1`,
`(⅔)(−ζ)^{3/2} = unifPhiN z` for `z ≥ 1`. -/
noncomputable def unifZeta (z : ℝ) : ℝ :=
  if z ≤ 1 then (3 / 2 * unifPhiP z) ^ (2 / 3 : ℝ) else -(3 / 2 * unifPhiN z) ^ (2 / 3 : ℝ)

theorem unifPhiP_eq {z : ℝ} (h0 : 0 < z) (h1 : z ≤ 1) :
    unifPhiP z = √(1 - z ^ 2) ^ 3 * unifG (1 - z ^ 2) := by
  set x := √(1 - z ^ 2)
  have hx2 : x ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (by nlinarith)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx1 : x < 1 := by nlinarith
  show Real.log ((1 + x) / z) - x = x ^ 3 * unifG (1 - z ^ 2)
  rw [← hx2, ← artanh_sub_eq hx0 hx1]
  have h1x : 0 < 1 + x := by linarith
  have h2x : 0 < 1 - x := by linarith
  have hlz : 2 * Real.log z = Real.log (1 + x) + Real.log (1 - x) := by
    rw [← Real.log_mul h1x.ne' h2x.ne', show (1 + x) * (1 - x) = z ^ 2 by nlinarith, Real.log_pow]
    push_cast; ring
  rw [Real.log_div h1x.ne' h0.ne']
  linarith

theorem arccos_inv_eq_arctan {z : ℝ} (h1 : 1 ≤ z) : Real.arccos (1 / z) = Real.arctan √(z ^ 2 - 1) := by
  have hz : 0 < z := by linarith
  rw [Real.arccos_eq_arctan (by positivity)]
  congr 1
  rw [show 1 - (1 / z) ^ 2 = (z ^ 2 - 1) / z ^ 2 by field_simp, Real.sqrt_div (by nlinarith),
    Real.sqrt_sq hz.le]
  field_simp

theorem unifPhiN_eq {z : ℝ} (h1 : 1 ≤ z) (h2 : z ^ 2 < 2) :
    unifPhiN z = √(z ^ 2 - 1) ^ 3 * unifG (1 - z ^ 2) := by
  set y := √(z ^ 2 - 1)
  have hy2 : y ^ 2 = z ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hy1 : y < 1 := by nlinarith
  rw [unifPhiN, arccos_inv_eq_arctan h1, sub_arctan_eq hy0 hy1, show -y ^ 2 = 1 - z ^ 2 by linarith]

theorem unifPhiP_pos {z : ℝ} (h0 : 0 < z) (h1 : z < 1) : 0 < unifPhiP z := by
  rw [unifPhiP_eq h0 h1.le]
  have hs : |1 - z ^ 2| < 1 := by rw [abs_of_nonneg (by nlinarith)]; nlinarith
  have : 0 < √(1 - z ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  exact mul_pos (by positivity) (unifG_pos hs)

theorem unifPhiN_pos {z : ℝ} (h1 : 1 < z) : 0 < unifPhiN z := by
  rw [unifPhiN, arccos_inv_eq_arctan h1.le]
  linarith [Real.arctan_lt_self (Real.sqrt_pos.2 (show 0 < z ^ 2 - 1 by nlinarith))]

/-- **The unified form near the turning point**: `ζ(z) = (3/2)^{2/3} s G(s)^{2/3}`, `s = 1 − z²`,
for `0 < z < √2`. -/
theorem unifZeta_eq_G {z : ℝ} (h0 : 0 < z) (h2 : z ^ 2 < 2) :
    unifZeta z = (3 / 2 : ℝ) ^ (2 / 3 : ℝ) * (1 - z ^ 2) * unifG (1 - z ^ 2) ^ (2 / 3 : ℝ) := by
  have hs : |1 - z ^ 2| < 1 := by rw [abs_lt]; constructor <;> nlinarith
  have hG := unifG_pos hs
  have hcube : ∀ t : ℝ, 0 ≤ t → (t ^ 3) ^ (2 / 3 : ℝ) = t ^ 2 := fun t ht => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; norm_num
  unfold unifZeta
  split_ifs with h
  · rw [unifPhiP_eq h0 h, ← mul_assoc, Real.mul_rpow (by positivity) hG.le,
      Real.mul_rpow (by norm_num) (by positivity), hcube _ (Real.sqrt_nonneg _),
      Real.sq_sqrt (by nlinarith)]
  · push Not at h
    rw [unifPhiN_eq h.le h2, ← mul_assoc, Real.mul_rpow (by positivity) hG.le,
      Real.mul_rpow (by norm_num) (by positivity), hcube _ (Real.sqrt_nonneg _),
      Real.sq_sqrt (by nlinarith)]
    ring

/-! ### Derivatives -/

theorem hasDerivAt_unifPhiP {z : ℝ} (h0 : 0 < z) (h1 : z < 1) :
    HasDerivAt unifPhiP (-(√(1 - z ^ 2) / z)) z := by
  set q := √(1 - z ^ 2)
  have hq0 : 0 < q := Real.sqrt_pos.2 (by nlinarith)
  have hq2 : q ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (by nlinarith)
  have hq : HasDerivAt (fun t => √(1 - t ^ 2)) (-z / q) z := by
    have := HasDerivAt.sqrt ((hasDerivAt_pow 2 z).const_sub 1) (by nlinarith)
    convert this using 1; simp only [q]; push_cast; field_simp
  have hg : HasDerivAt (fun t => Real.log (1 + √(1 - t ^ 2)) - Real.log t - √(1 - t ^ 2))
      ((-z / q) / (1 + q) - 1 / z - -z / q) z := by
    refine (((hq.const_add 1).log (by positivity)).sub ((Real.hasDerivAt_log h0.ne'))).sub hq
      |>.congr_deriv ?_
    simp only [one_div]; rfl
  refine (hg.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds h0] with t ht
    rw [unifPhiP, Real.log_div (by positivity) ht.ne']
  · field_simp
    linear_combination q * hq2

theorem hasDerivAt_unifPhiN {z : ℝ} (h1 : 1 < z) :
    HasDerivAt unifPhiN (√(z ^ 2 - 1) / z) z := by
  set r := √(z ^ 2 - 1)
  have hz : 0 < z := by linarith
  have hr0 : 0 < r := Real.sqrt_pos.2 (by nlinarith)
  have hr2 : r ^ 2 = z ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hr : HasDerivAt (fun t => √(t ^ 2 - 1)) (z / r) z := by
    have := HasDerivAt.sqrt ((hasDerivAt_pow 2 z).sub_const 1) (by nlinarith)
    convert this using 1; simp only [r]; push_cast; field_simp
  have hg : HasDerivAt (fun t => √(t ^ 2 - 1) - Real.arctan √(t ^ 2 - 1))
      (z / r - 1 / (1 + r ^ 2) * (z / r)) z := hr.sub (hr.arctan)
  refine (hg.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds h1] with t ht
    rw [unifPhiN, arccos_inv_eq_arctan ht.le]
  · rw [hr2]; field_simp; linear_combination (-z ^ 2) * hr2

/-! ### 10.20.1 -/

theorem unifZeta_of_le {z : ℝ} (h : z ≤ 1) : unifZeta z = (3 / 2 * unifPhiP z) ^ (2 / 3 : ℝ) := by
  simp only [unifZeta, h, ↓reduceIte]

theorem unifZeta_of_gt {z : ℝ} (h : 1 < z) : unifZeta z = -(3 / 2 * unifPhiN z) ^ (2 / 3 : ℝ) := by
  simp only [unifZeta, not_le.2 h, ↓reduceIte]

/-- `ζ′ = (3/2 φ)^{−1/3} φ′` for `0 < z < 1`. -/
theorem hasDerivAt_unifZeta_lt {z : ℝ} (h0 : 0 < z) (h1 : z < 1) :
    HasDerivAt unifZeta ((3 / 2 * unifPhiP z) ^ (-(1 / 3) : ℝ) * -(√(1 - z ^ 2) / z)) z := by
  have hφ := unifPhiP_pos h0 h1
  have h := ((hasDerivAt_unifPhiP h0 h1).const_mul (3 / 2)).rpow_const (p := 2 / 3)
    (Or.inl (by positivity))
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [gt_mem_nhds h1] with t ht
    exact unifZeta_of_le ht.le
  · rw [show (2 / 3 : ℝ) - 1 = -(1 / 3) by norm_num]; ring

/-- `ζ′ = −(3/2 φ)^{−1/3} φ′` for `z > 1`. -/
theorem hasDerivAt_unifZeta_gt {z : ℝ} (h1 : 1 < z) :
    HasDerivAt unifZeta (-((3 / 2 * unifPhiN z) ^ (-(1 / 3) : ℝ) * (√(z ^ 2 - 1) / z))) z := by
  have hφ := unifPhiN_pos h1
  have h := (((hasDerivAt_unifPhiN h1).const_mul (3 / 2)).rpow_const (p := 2 / 3)
    (Or.inl (by positivity))).neg
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds h1] with t ht
    exact unifZeta_of_gt ht
  · rw [show (2 / 3 : ℝ) - 1 = -(1 / 3) by norm_num]; ring

theorem rpow_neg_third_sq_mul {X : ℝ} (hX : 0 < X) :
    (X ^ (-(1 / 3) : ℝ)) ^ 2 * X ^ (2 / 3 : ℝ) = 1 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le, ← Real.rpow_add hX]; norm_num

/-- **DLMF 10.20.1**: `(dζ/dz)² = (1 − z²)/(ζz²)` for `z > 0`, `z ≠ 1`. -/
theorem dlmf_10_20_1 {z : ℝ} (h0 : 0 < z) (h1 : z ≠ 1) :
    deriv unifZeta z ^ 2 = (1 - z ^ 2) / (unifZeta z * z ^ 2) := by
  rcases lt_or_gt_of_ne h1 with h | h
  · have hφ := unifPhiP_pos h0 h
    have hX : 0 < 3 / 2 * unifPhiP z := by positivity
    have hζ : 0 < unifZeta z := by rw [unifZeta_of_le h.le]; positivity
    rw [(hasDerivAt_unifZeta_lt h0 h).deriv, eq_div_iff (by positivity)]
    have hq2 : √(1 - z ^ 2) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt (by nlinarith)
    have e := rpow_neg_third_sq_mul hX
    rw [unifZeta_of_le h.le]
    set X := 3 / 2 * unifPhiP z
    rw [show (X ^ (-(1 / 3) : ℝ) * -(√(1 - z ^ 2) / z)) ^ 2 * (X ^ (2 / 3 : ℝ) * z ^ 2) =
      ((X ^ (-(1 / 3) : ℝ)) ^ 2 * X ^ (2 / 3 : ℝ)) * √(1 - z ^ 2) ^ 2 by field_simp, e, hq2]
    ring
  · have hφ := unifPhiN_pos h
    have hX : 0 < 3 / 2 * unifPhiN z := by positivity
    have hz : 0 < z := by linarith
    have hζ : unifZeta z < 0 := by rw [unifZeta_of_gt h]; have := Real.rpow_pos_of_pos hX (2 / 3); linarith
    rw [(hasDerivAt_unifZeta_gt h).deriv, eq_div_iff (mul_ne_zero hζ.ne (by positivity))]
    have hr2 : √(z ^ 2 - 1) ^ 2 = z ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
    have e := rpow_neg_third_sq_mul hX
    rw [unifZeta_of_gt h]
    set X := 3 / 2 * unifPhiN z
    rw [show (-(X ^ (-(1 / 3) : ℝ) * (√(z ^ 2 - 1) / z))) ^ 2 * (-X ^ (2 / 3 : ℝ) * z ^ 2) =
      -(((X ^ (-(1 / 3) : ℝ)) ^ 2 * X ^ (2 / 3 : ℝ)) * √(z ^ 2 - 1) ^ 2) by field_simp, e, hr2]
    ring

/-! ### 10.20.2, 10.20.3 -/

theorem unifPhiP_one : unifPhiP 1 = 0 := by simp [unifPhiP]

theorem unifPhiN_one : unifPhiN 1 = 0 := by simp [unifPhiN]

theorem unifZeta_one : unifZeta 1 = 0 := by
  rw [unifZeta_of_le le_rfl, unifPhiP_one, mul_zero, Real.zero_rpow (by norm_num)]

theorem unifPhiP_nonneg {z : ℝ} (h0 : 0 < z) (h1 : z ≤ 1) : 0 ≤ unifPhiP z := by
  rcases h1.lt_or_eq with h | h
  · exact (unifPhiP_pos h0 h).le
  · rw [h, unifPhiP_one]

theorem unifPhiN_nonneg {z : ℝ} (h1 : 1 ≤ z) : 0 ≤ unifPhiN z := by
  rcases h1.lt_or_eq with h | h
  · exact (unifPhiN_pos h).le
  · rw [← h, unifPhiN_one]

theorem unifZeta_of_ge {z : ℝ} (h : 1 ≤ z) : unifZeta z = -(3 / 2 * unifPhiN z) ^ (2 / 3 : ℝ) := by
  rcases h.lt_or_eq with h | h
  · exact unifZeta_of_gt h
  · rw [← h, unifZeta_one, unifPhiN_one, mul_zero, Real.zero_rpow (by norm_num), neg_zero]

theorem two_thirds_rpow_three_halves {X : ℝ} (hX : 0 ≤ X) :
    (2 / 3 : ℝ) * (X ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = 2 / 3 * X := by
  rw [← Real.rpow_mul hX]; norm_num

theorem continuousOn_unifPhiP {a : ℝ} (ha : 0 < a) : ContinuousOn unifPhiP (Icc a 1) := by
  intro t ht
  have ht0 : 0 < t := ha.trans_le ht.1
  have hc : ContinuousAt (fun t : ℝ => √(1 - t ^ 2)) t := by fun_prop
  have hpos : (1 + √(1 - t ^ 2)) / id t ≠ 0 := by
    simp only [id]; have := Real.sqrt_nonneg (1 - t ^ 2); positivity
  exact ((((continuousAt_const.add hc).div continuousAt_id ht0.ne').log hpos).sub
    hc).continuousWithinAt

theorem continuousOn_unifPhiN {b : ℝ} : ContinuousOn unifPhiN (Icc 1 b) := by
  intro t ht
  have ht0 : 0 < t := by linarith [ht.1]
  exact (((by fun_prop : ContinuousAt (fun t : ℝ => √(t ^ 2 - 1)) t)).sub
    (Real.continuous_arccos.continuousAt.comp (continuousAt_const.div continuousAt_id
      ht0.ne'))).continuousWithinAt

/-- **DLMF 10.20.2**: `(⅔)ζ^{3/2} = ∫_z^1 √(1 − t²)/t dt = ln((1 + √(1 − z²))/z) − √(1 − z²)`,
`0 < z ≤ 1`. -/
theorem dlmf_10_20_2 {z : ℝ} (h0 : 0 < z) (h1 : z ≤ 1) :
    2 / 3 * unifZeta z ^ (3 / 2 : ℝ) = ∫ t in z..1, √(1 - t ^ 2) / t ∧
      ∫ t in z..1, √(1 - t ^ 2) / t = Real.log ((1 + √(1 - z ^ 2)) / z) - √(1 - z ^ 2) := by
  have hint : ∫ t in z..1, √(1 - t ^ 2) / t = unifPhiP z := by
    have hc : ContinuousOn (fun t : ℝ => -(√(1 - t ^ 2) / t)) (Icc z 1) := fun t ht =>
      ((by fun_prop : ContinuousAt (fun t : ℝ => √(1 - t ^ 2)) t).div continuousAt_id
        (h0.trans_le ht.1).ne').neg.continuousWithinAt
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h1 (continuousOn_unifPhiP h0)
      (fun t ht => hasDerivAt_unifPhiP (h0.trans ht.1) ht.2) (hc.intervalIntegrable_of_Icc h1)
    rw [intervalIntegral.integral_neg, unifPhiP_one] at h
    linarith
  refine ⟨?_, hint.trans rfl⟩
  rw [hint, unifZeta_of_le h1, two_thirds_rpow_three_halves (by
    have := unifPhiP_nonneg h0 h1; positivity)]
  ring

/-- **DLMF 10.20.3**: `(⅔)(−ζ)^{3/2} = ∫_1^z √(t² − 1)/t dt = √(z² − 1) − arcsec z`, `z ≥ 1`. -/
theorem dlmf_10_20_3 {z : ℝ} (h1 : 1 ≤ z) :
    2 / 3 * (-unifZeta z) ^ (3 / 2 : ℝ) = ∫ t in (1 : ℝ)..z, √(t ^ 2 - 1) / t ∧
      ∫ t in (1 : ℝ)..z, √(t ^ 2 - 1) / t = √(z ^ 2 - 1) - Real.arccos (1 / z) := by
  have hint : ∫ t in (1 : ℝ)..z, √(t ^ 2 - 1) / t = unifPhiN z := by
    have hc : ContinuousOn (fun t : ℝ => √(t ^ 2 - 1) / t) (Icc 1 z) := fun t ht =>
      ((by fun_prop : ContinuousAt (fun t : ℝ => √(t ^ 2 - 1)) t).div continuousAt_id
        (by simp only [id]; linarith [ht.1])).continuousWithinAt
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h1 continuousOn_unifPhiN
      (fun t ht => hasDerivAt_unifPhiN ht.1) (hc.intervalIntegrable_of_Icc h1)
    rw [unifPhiN_one] at h
    linarith
  refine ⟨?_, hint.trans rfl⟩
  rw [hint, unifZeta_of_ge h1, neg_neg, two_thirds_rpow_three_halves (by
    have := unifPhiN_nonneg h1; positivity)]
  ring

/-! ### Smoothness through the turning point -/

/-- The unified form `F(z) = (3/2)^{2/3}(1 − z²) G(1 − z²)^{2/3}`. -/
noncomputable def unifZetaF (z : ℝ) : ℝ :=
  (3 / 2 : ℝ) ^ (2 / 3 : ℝ) * (1 - z ^ 2) * unifG (1 - z ^ 2) ^ (2 / 3 : ℝ)

theorem abs_one_sub_sq_lt {z : ℝ} (h0 : 0 < z) (h2 : z ^ 2 < 2) : |1 - z ^ 2| < 1 := by
  rw [abs_lt]; constructor <;> nlinarith

theorem contDiffAt_unifZetaF {n : WithTop ℕ∞} {z : ℝ} (h0 : 0 < z) (h2 : z ^ 2 < 2) :
    ContDiffAt ℝ n unifZetaF z := by
  have hs := abs_one_sub_sq_lt h0 h2
  have hG : ContDiffAt ℝ n (fun t : ℝ => unifG (1 - t ^ 2)) z :=
    (unifG_analyticAt hs).contDiffAt.comp z (contDiffAt_const.sub (contDiffAt_id.pow 2))
  exact (contDiffAt_const.mul (contDiffAt_const.sub (contDiffAt_id.pow 2))).mul
    (hG.rpow_const_of_ne (unifG_pos hs).ne')

theorem unifZeta_eventuallyEq_F {z : ℝ} (h0 : 0 < z) (h2 : z ^ 2 < 2) :
    unifZeta =ᶠ[𝓝 z] unifZetaF := by
  filter_upwards [lt_mem_nhds h0, (continuous_pow 2).continuousAt.eventually (gt_mem_nhds h2)]
    with t ht0 ht2
  exact unifZeta_eq_G ht0 ht2

/-- **`ζ` is `C^∞` on `(0, ∞)`**, including the turning point `z = 1`. -/
theorem contDiffOn_unifZeta {n : ℕ∞} : ContDiffOn ℝ n unifZeta (Ioi 0) := by
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  rcases lt_or_ge (z ^ 2) 2 with h2 | h2
  · exact (contDiffAt_unifZetaF hz h2).congr_of_eventuallyEq (unifZeta_eventuallyEq_F hz h2)
  · have hz' : 0 < z := hz
    have h1 : 1 < z := by nlinarith
    set r : ℝ → ℝ := fun t => √(t ^ 2 - 1)
    have hr : ContDiffAt ℝ n r z :=
      (contDiffAt_id.pow 2 |>.sub contDiffAt_const).sqrt (by simp only [id]; nlinarith)
    have hφ : ContDiffAt ℝ n unifPhiN z := by
      refine (hr.sub (Real.contDiff_arctan.contDiffAt.comp z hr)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds h1] with t ht
      rw [unifPhiN, arccos_inv_eq_arctan ht.le]; rfl
    refine (((contDiffAt_const (c := (3 / 2 : ℝ))).mul hφ).rpow_const_of_ne (p := 2 / 3)
      ?_).neg.congr_of_eventuallyEq ?_
    · exact (mul_pos (by norm_num) (unifPhiN_pos h1)).ne'
    · filter_upwards [lt_mem_nhds h1] with t ht
      exact unifZeta_of_gt ht

/-! ### `ζ′(1) = −2^{1/3}`, monotonicity, limits -/

theorem unifG_zero : unifG 0 = 1 / 3 := by
  have h := unifG_hasSum (s := 0) (by simp)
  have h' : HasSum (fun n => unifGC n * (0 : ℝ) ^ n) (1 / 3) := by
    convert hasSum_single (f := fun n => unifGC n * (0 : ℝ) ^ n) 0 (fun n hn => by simp [hn])
      using 1
    simp [unifGC]
  exact h.unique h'

theorem hasDerivAt_unifZeta_one : HasDerivAt unifZeta (-(2 : ℝ) ^ (1 / 3 : ℝ)) 1 := by
  have hGd := (unifG_analyticAt (s := 1 - (1 : ℝ) ^ 2) (by norm_num)).differentiableAt.hasDerivAt.comp
    (1 : ℝ) ((hasDerivAt_pow 2 (1 : ℝ)).const_sub 1)
  have hG0 : unifG (1 - (1 : ℝ) ^ 2) = 1 / 3 := by norm_num [unifG_zero]
  have hR := hGd.rpow_const (p := 2 / 3) (Or.inl (by simp only [Function.comp_apply]; rw [hG0]; norm_num))
  have hF := (((hasDerivAt_pow 2 (1 : ℝ)).const_sub 1).const_mul ((3 / 2 : ℝ) ^ (2 / 3 : ℝ))).mul hR
  refine (hF.congr_of_eventuallyEq (unifZeta_eventuallyEq_F one_pos (by norm_num))).congr_deriv ?_
  simp only [Function.comp_apply, one_pow, sub_self, unifG_zero, mul_zero, zero_mul, add_zero,
    Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
  rw [show (3 / 2 : ℝ) ^ (2 / 3 : ℝ) * -2 * (1 / 3 : ℝ) ^ (2 / 3 : ℝ) =
    -(2 * ((3 / 2 : ℝ) ^ (2 / 3 : ℝ) * (1 / 3 : ℝ) ^ (2 / 3 : ℝ))) by ring,
    ← Real.mul_rpow (by norm_num) (by norm_num), show (3 / 2 : ℝ) * (1 / 3) = 2⁻¹ by norm_num,
    Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
  congr 1
  rw [show (2 : ℝ) * 2 ^ (-(2 / 3) : ℝ) = 2 ^ (1 : ℝ) * 2 ^ (-(2 / 3) : ℝ) by rw [Real.rpow_one],
    ← Real.rpow_add (by norm_num)]
  norm_num

theorem deriv_unifZeta_neg {z : ℝ} (h0 : 0 < z) : deriv unifZeta z < 0 := by
  rcases lt_trichotomy z 1 with h | h | h
  · rw [(hasDerivAt_unifZeta_lt h0 h).deriv]
    have := unifPhiP_pos h0 h
    have hq : 0 < √(1 - z ^ 2) := Real.sqrt_pos.2 (by nlinarith)
    have : 0 < (3 / 2 * unifPhiP z) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    have : 0 < √(1 - z ^ 2) / z := by positivity
    nlinarith
  · rw [h, hasDerivAt_unifZeta_one.deriv]
    have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (1 / 3); linarith
  · rw [(hasDerivAt_unifZeta_gt h).deriv]
    have := unifPhiN_pos h
    have hr : 0 < √(z ^ 2 - 1) := Real.sqrt_pos.2 (by nlinarith)
    have : 0 < (3 / 2 * unifPhiN z) ^ (-(1 / 3) : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    have : 0 < √(z ^ 2 - 1) / z := by positivity
    nlinarith

/-- `ζ` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_unifZeta : StrictAntiOn unifZeta (Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 0) (contDiffOn_unifZeta (n := 0)).continuousOn
    fun z hz => deriv_unifZeta_neg (by rwa [interior_Ioi] at hz)

/-- `ζ → ∞` as `z → 0+`. -/
theorem tendsto_unifZeta_zero : Tendsto unifZeta (𝓝[>] 0) atTop := by
  have hlow : Tendsto (fun z : ℝ => (3 / 2 * (-Real.log z - 1)) ^ (2 / 3 : ℝ)) (𝓝[>] 0) atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (Tendsto.const_mul_atTop (by norm_num)
      (tendsto_atTop_add_const_right _ _ (tendsto_neg_atBot_atTop.comp
        Real.tendsto_log_nhdsGT_zero)))
  refine tendsto_atTop_mono' _ ?_ hlow
  filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-1))] with z hz
  obtain ⟨h0, h1⟩ := hz
  have he1 : Real.exp (-1) < 1 := by
    have := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num); rwa [Real.exp_zero] at this
  rw [unifZeta_of_le (by linarith)]
  have hq0 := Real.sqrt_nonneg (1 - z ^ 2)
  have hq1 : √(1 - z ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
  have hlog : -Real.log z - 1 ≤ unifPhiP z := by
    rw [unifPhiP, Real.log_div (by positivity) h0.ne']
    have := Real.log_nonneg (show 1 ≤ 1 + √(1 - z ^ 2) by linarith)
    linarith
  have hpos : 0 ≤ -Real.log z - 1 := by
    have : Real.log z ≤ -1 := by rw [← Real.log_exp (-1)]; exact Real.log_le_log h0 h1.le
    linarith
  exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)

/-- `ζ → −∞` as `z → ∞`. -/
theorem tendsto_unifZeta_atTop : Tendsto unifZeta atTop atBot := by
  have hlow : Tendsto (fun z : ℝ => -(3 / 2 * (z - 1 - π)) ^ (2 / 3 : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp ((tendsto_rpow_atTop (by norm_num)).comp
      (Tendsto.const_mul_atTop (by norm_num) ((tendsto_atTop_add_const_right atTop (-(1 + π))
        tendsto_id).congr fun z => by simp only [id]; ring)))
  refine tendsto_atBot_mono' _ ?_ hlow
  filter_upwards [eventually_ge_atTop (2 + π)] with z hz
  have h1 : 1 < z := by linarith [Real.pi_pos]
  rw [unifZeta_of_gt h1]
  have hφ : z - 1 - π ≤ unifPhiN z := by
    rw [unifPhiN]
    have : z - 1 ≤ √(z ^ 2 - 1) := Real.le_sqrt_of_sq_le (by nlinarith)
    linarith [Real.arccos_le_pi (1 / z)]
  have : 0 ≤ z - 1 - π := by linarith
  have := Real.rpow_le_rpow (by positivity) (show 3 / 2 * (z - 1 - π) ≤ 3 / 2 * unifPhiN z by
    linarith) (show (0 : ℝ) ≤ 2 / 3 by norm_num)
  linarith

end Azurite.DLMF
