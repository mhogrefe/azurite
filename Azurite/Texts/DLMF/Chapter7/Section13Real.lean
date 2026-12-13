/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section13

@[expose] public section

/-!
# Real Fresnel integrals: positivity

These facts feed the zero counts of §7.13.
- `f(x) > 0` and `g(x) > 0` for `x ≥ 0`, from 7.7.10–7.7.11.
- `f(x) ≤ 1/(πx)` and `g(x) ≤ 1/(π²x³)` for `x > 0`: the `n = 0` cases of the §7.12(ii) bounds.
- `C(x) > 0` and `S(x) > 0` for `x > 0`. On `(0, 1]` the integrands are positive. For `x ≥ 1` use
  `(½ − C)² + (½ − S)² = f² + g² ≤ 1/π² + 1/π⁴ < ¼` (7.5.11).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

theorem fresnelIntA_ofReal (x : ℝ) :
    fresnelIntA x = ((∫ s in Ioi (0 : ℝ), Real.exp (-(π / 2 * x ^ 2) * s ^ 2) / (s ^ 4 + 1) : ℝ) :
      ℂ) := by
  rw [fresnelIntA, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  push_cast
  rfl

theorem fresnelIntB_ofReal (x : ℝ) :
    fresnelIntB x = ((∫ s in Ioi (0 : ℝ),
      s ^ 2 * Real.exp (-(π / 2 * x ^ 2) * s ^ 2) / (s ^ 4 + 1) : ℝ) : ℂ) := by
  rw [fresnelIntB, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  push_cast
  rfl

theorem setIntegral_Ioi_pos_of_pos {f : ℝ → ℝ} (hpos : ∀ s, 0 < s → 0 < f s)
    (hint : IntegrableOn f (Ioi 0)) : 0 < ∫ s in Ioi (0 : ℝ), f s := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s (hs : 0 < s) =>
      (hpos s hs).le)) hint]
  have : Ioi (0 : ℝ) ⊆ Function.support f ∩ Ioi 0 := fun s (hs : 0 < s) => ⟨(hpos s hs).ne', hs⟩
  exact lt_of_lt_of_le (by simp) (measure_mono this)

theorem integral_fresnelA_real_pos (x : ℝ) :
    0 < ∫ s in Ioi (0 : ℝ), Real.exp (-(π / 2 * x ^ 2) * s ^ 2) / (s ^ 4 + 1) := by
  refine setIntegral_Ioi_pos_of_pos (fun s _ => by positivity) ?_
  refine integrableOn_two_inv_one_add_sq.mono' ((by fun_prop : Measurable fun s : ℝ =>
    Real.exp (-(π / 2 * x ^ 2) * s ^ 2) / (s ^ 4 + 1)).aestronglyMeasurable)
    (Eventually.of_forall fun s => ?_)
  have he : Real.exp (-(π / 2 * x ^ 2) * s ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by
    rw [neg_mul]; exact neg_nonpos.2 (mul_nonneg (by positivity) (sq_nonneg s)))
  have h2 : 1 / (s ^ 4 + 1) ≤ 2 * (1 + s ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (s ^ 2 - 1), sq_nonneg s]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc Real.exp (-(π / 2 * x ^ 2) * s ^ 2) / (s ^ 4 + 1) ≤ 1 / (s ^ 4 + 1) := by gcongr
    _ ≤ _ := h2

theorem integral_fresnelB_real_pos (x : ℝ) :
    0 < ∫ s in Ioi (0 : ℝ), s ^ 2 * Real.exp (-(π / 2 * x ^ 2) * s ^ 2) / (s ^ 4 + 1) := by
  refine setIntegral_Ioi_pos_of_pos (fun s hs => by positivity) ?_
  refine integrableOn_two_inv_one_add_sq.mono' ((by fun_prop : Measurable fun s : ℝ =>
    s ^ 2 * Real.exp (-(π / 2 * x ^ 2) * s ^ 2) / (s ^ 4 + 1)).aestronglyMeasurable)
    (Eventually.of_forall fun s => ?_)
  have he : Real.exp (-(π / 2 * x ^ 2) * s ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by
    rw [neg_mul]; exact neg_nonpos.2 (mul_nonneg (by positivity) (sq_nonneg s)))
  have h1 : s ^ 2 * Real.exp (-(π / 2 * x ^ 2) * s ^ 2) ≤ s ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg s) he
  have h2 : s ^ 2 / (s ^ 4 + 1) ≤ 2 * (1 + s ^ 2)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (s ^ 2 - 1), sq_nonneg s]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc s ^ 2 * Real.exp (-(π / 2 * x ^ 2) * s ^ 2) / (s ^ 4 + 1) ≤ s ^ 2 / (s ^ 4 + 1) := by
        gcongr
    _ ≤ _ := h2

/-- `f(x) > 0` and `g(x) > 0` for `x ≥ 0` (7.7.10–7.7.11). -/
theorem fresnelAuxR_pos {x : ℝ} (hx : 0 ≤ x) : 0 < fresnelAuxFR x ∧ 0 < fresnelAuxGR x := by
  have hπ := Real.pi_pos
  have hle : |(x : ℂ).im| ≤ (x : ℂ).re := by simp [hx]
  obtain ⟨hA, hB⟩ := fresnelInt_of_le hle
  rw [fresnelIntA_ofReal, fresnelAuxF_ofReal] at hA
  rw [fresnelIntB_ofReal, fresnelAuxG_ofReal] at hB
  have h2 : (0 : ℝ) < √2 := by positivity
  have eA : ∫ s in Ioi (0 : ℝ), Real.exp (-(π / 2 * x ^ 2) * s ^ 2) / (s ^ 4 + 1) =
      π / √2 * fresnelAuxFR x := by exact_mod_cast hA
  have eB : ∫ s in Ioi (0 : ℝ), s ^ 2 * Real.exp (-(π / 2 * x ^ 2) * s ^ 2) / (s ^ 4 + 1) =
      π / √2 * fresnelAuxGR x := by exact_mod_cast hB
  have pA := integral_fresnelA_real_pos x
  have pB := integral_fresnelB_real_pos x
  rw [eA] at pA
  rw [eB] at pB
  exact ⟨pos_of_mul_pos_right pA (div_pos hπ h2).le, pos_of_mul_pos_right pB (div_pos hπ h2).le⟩

/-- `f(x) ≤ 1/(πx)` and `g(x) ≤ 1/(π²x³)` for `x > 0` (§7.12(ii) at `n = 0`). -/
theorem fresnelAuxR_le {x : ℝ} (hx : 0 < x) :
    fresnelAuxFR x ≤ 1 / (π * x) ∧ fresnelAuxGR x ≤ 1 / (π ^ 2 * x ^ 3) := by
  have hπ := Real.pi_pos
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have harg : |arg (x : ℂ)| ≤ π / 8 := by rw [arg_ofReal_of_nonneg hx.le, abs_zero]; positivity
  have harg' : |arg (x : ℂ)| < π / 4 := by rw [arg_ofReal_of_nonneg hx.le, abs_zero]; positivity
  obtain ⟨hF, hG⟩ := dlmf_7_12_ii_remainder_right hx0 harg 0
  have eF := dlmf_7_12_4 hx0 harg' 0
  have eG := dlmf_7_12_5 hx0 harg' 0
  rw [show fresnelFAsymp 0 (x : ℂ) = 0 by simp [fresnelFAsymp], zero_add] at eF
  rw [show fresnelGAsymp 0 (x : ℂ) = 0 by simp [fresnelGAsymp], zero_add] at eG
  rw [← eF, fresnelAuxF_ofReal, norm_fresnelFAsymp_succ_sub, Complex.norm_real,
    Real.norm_eq_abs] at hF
  rw [← eG, fresnelAuxG_ofReal, norm_fresnelGAsymp_succ_sub, Complex.norm_real,
    Real.norm_eq_abs] at hG
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx] at hF hG
  simp at hF hG
  refine ⟨(le_abs_self _).trans (hF.trans (le_of_eq (by ring))), (le_abs_self _).trans
    (hG.trans (le_of_eq ?_))⟩
  field_simp

/-- `C(x) > 0` and `S(x) > 0` for `x > 0`. -/
theorem fresnelR_pos {x : ℝ} (hx : 0 < x) : 0 < fresnelCR x ∧ 0 < fresnelSR x := by
  have hπ := Real.pi_pos
  rcases le_or_gt x 1 with h1 | h1
  · have hC : 0 < fresnelCR x := intervalIntegral.intervalIntegral_pos_of_pos_on
      ((by fun_prop : Continuous fun t : ℝ => Real.cos (π / 2 * t ^ 2)).intervalIntegrable _ _)
      (fun t ht => by
        have ht1 : t < 1 := lt_of_lt_of_le ht.2 h1
        have : t ^ 2 < 1 := by nlinarith [ht.1]
        exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [sq_nonneg t], by nlinarith⟩) hx
    have hS : 0 < fresnelSR x := intervalIntegral.intervalIntegral_pos_of_pos_on
      ((by fun_prop : Continuous fun t : ℝ => Real.sin (π / 2 * t ^ 2)).intervalIntegrable _ _)
      (fun t ht => by
        have ht1 : t < 1 := lt_of_lt_of_le ht.2 h1
        have : t ^ 2 < 1 := by nlinarith [ht.1]
        exact Real.sin_pos_of_pos_of_lt_pi (by have := ht.1; positivity) (by nlinarith)) hx
    exact ⟨hC, hS⟩
  · have h := (dlmf_7_3_F4 x).symm.trans (dlmf_7_5_11 x)
    obtain ⟨hf0, hg0⟩ := fresnelAuxR_pos hx.le
    obtain ⟨hf, hg⟩ := fresnelAuxR_le hx
    have hf1 : fresnelAuxFR x ≤ 1 / π := hf.trans (by
      rw [div_le_div_iff₀ (by positivity) hπ]; nlinarith)
    have hg1 : fresnelAuxGR x ≤ 1 / π ^ 2 := hg.trans (by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 1 ≤ x ^ 3 := one_le_pow₀ h1.le
      nlinarith [sq_nonneg π])
    have hπ3 : 3 < π := Real.pi_gt_three
    have hb : fresnelAuxFR x ^ 2 + fresnelAuxGR x ^ 2 < 1 / 4 := by
      have e1 : fresnelAuxFR x ^ 2 ≤ (1 / π) ^ 2 := pow_le_pow_left₀ hf0.le hf1 2
      have e2 : fresnelAuxGR x ^ 2 ≤ (1 / π ^ 2) ^ 2 := pow_le_pow_left₀ hg0.le hg1 2
      have e3 : (1 / π) ^ 2 < 1 / 9 := by
        rw [div_pow, one_pow, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      have e4 : (1 / π ^ 2) ^ 2 < 1 / 81 := by
        rw [div_pow, one_pow, div_lt_div_iff₀ (by positivity) (by norm_num)]
        have : 9 < π ^ 2 := by nlinarith
        nlinarith
      linarith
    constructor
    · nlinarith [sq_nonneg (1 / 2 - fresnelSR x)]
    · nlinarith [sq_nonneg (1 / 2 - fresnelCR x)]

end Azurite.DLMF
