/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.AzBigExpFloat.Equiv.ConstantKernel
public import Azurite.AzBigExpFloat.Equiv.GammaConstantsEncl
public import Azurite.Texts.DLMF.Chapter8.Section2Cont
import all Init.Data.UInt.Log2
import all Init.Data.Fin.Log2
import all Init.Data.BitVec.BasicAux
import all Init.Data.Repr
import all Init.Data.Int.Repr
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String


@[expose] public section

/-!
# §8.3: graphics

§8.3 consists of figures. What their captions assert is formalized here:
* Figures 8.3.4–8.3.7: `γ*(a, x) = x^{−a} P(a, x)`, `x^{−a} − γ*(a, x) = x^{−a} Q(a, x)`
  (`dlmf_8_3_fig4`, `dlmf_8_3_fig5`).
* Figures 8.3.8, 8.3.14: `Γ(a, 0) = Γ(a)` (`incGammaUpper_zero`). The decimals are:
  - `Γ(0.25) = 3.625…`, from AzBigExpFloat's enclosure `gammaOneQuarterEncl 64` evaluated in the
    kernel (`dlmf_8_3_fig8`);
  - `Γ(2.5) = 3√π/4 = 1.329…` (`dlmf_8_3_fig14`).
* Figures 8.3.11–8.3.13, `a = 1`, which have no cut: `Γ(1, z) = e^{−z}`, `γ(1, z) = 1 − e^{−z}`,
  `γ*(1, z) = (1 − e^{−z})/z`. (`γ*(a, z)` is entire in `z` for every `ℜa > 0`:
  `differentiable_incGammaStar_integral`, Section2.)
* "There is a cut along the negative real axis" (Figures 8.3.8, 8.3.9, 8.3.14, 8.3.15): for real
  `a > 0` not an integer, the principal `γ(a, z)` and `Γ(a, z)` are discontinuous at every `x < 0`
  (`dlmf_8_3_cut_lower`, `dlmf_8_3_cut_upper`). The one-sided limits are
  `|x|^a e^{±πia} J_{a−1}(x)` (`tendsto_incGammaLower_cut`).

The pictures themselves, and the monotonicity properties cited from Erdélyi et al., are not
formalized.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

open Azurite.AzBigExpFloat Encl

/-! ### Captions of Figures 8.3.4–8.3.7 -/

/-- Figures 8.3.4, 8.3.6: `γ*(a, x) = x^{−a} P(a, x)`. -/
theorem dlmf_8_3_fig4 (a z : ℂ) : incGammaStar a z = z ^ (-a) * incGammaP a z := rfl

/-- Figures 8.3.5, 8.3.7: `x^{−a} − γ*(a, x) = x^{−a} Q(a, x)` (`ℜa > 0`, `z ∉ (−∞, 0]`). -/
theorem dlmf_8_3_fig5 {a : ℂ} (ha : 0 < a.re) {z : ℂ} (hz : z ∈ slitPlane) :
    z ^ (-a) - incGammaStar a z = z ^ (-a) * incGammaQ a z := by
  have h := dlmf_8_2_5 ha hz
  rw [incGammaStar]
  linear_combination (-z ^ (-a)) * h

/-! ### Captions of Figures 8.3.8, 8.3.14: `Γ(a, 0) = Γ(a)` -/

/-- `Γ(a, 0) = Γ(a)`, `ℜa > 0`. -/
theorem incGammaUpper_zero {a : ℂ} (ha : 0 < a.re) : incGammaUpper a 0 = Gamma a := by
  rw [incGammaUpper, Gamma_eq_integral ha, GammaIntegral]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  simp only [zero_add]; push_cast; ring

set_option maxRecDepth 100000 in
/-- The ends of the AzBigExpFloat enclosure `gammaOneQuarterEncl 64` of `Γ(1/4)`. -/
theorem gammaOneQuarter64_data :
    (valData (gammaOneQuarterEncl 64).1, valData (gammaOneQuarterEncl 64).2) =
      (some (true, 71812602755483090377780052625, 19807040628566084398385987584),
        some (true, 71812602755483090377780052633, 19807040628566084398385987584)) := by
  decide +kernel

/-- Figure 8.3.8: `Γ(0.25, 0) = Γ(0.25) = 3.625…` (enclosure evaluated in the kernel). -/
theorem dlmf_8_3_fig8 :
    incGammaUpper (1 / 4) 0 = Gamma (1 / 4) ∧
      3.625 < Real.Gamma (1 / 4) ∧ Real.Gamma (1 / 4) < 3.626 := by
  refine ⟨incGammaUpper_zero (by norm_num), ?_⟩
  obtain ⟨d1, d2⟩ := Prod.mk.inj gammaOneQuarter64_data
  obtain ⟨l, u⟩ := (gammaOneQuarterEncl_spec (w := 64) (by norm_num)).bounds d1 d2
  simp only [signedVal, ite_true] at l u
  exact ⟨lt_of_lt_of_le (by norm_num) l, lt_of_le_of_lt u (by norm_num)⟩

/-- Figure 8.3.14: `Γ(2.5, 0) = Γ(2.5) = 1.329…` (`Γ(5/2) = 3√π/4`). -/
theorem dlmf_8_3_fig14 :
    incGammaUpper (5 / 2) 0 = Gamma (5 / 2) ∧
      1.329 < Real.Gamma (5 / 2) ∧ Real.Gamma (5 / 2) < 1.330 := by
  refine ⟨incGammaUpper_zero (by norm_num), ?_⟩
  have hG : Real.Gamma (5 / 2) = 3 / 4 * √π := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  rw [hG]
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  have hs := Real.sq_sqrt Real.pi_pos.le
  have hs0 := Real.sqrt_nonneg π
  constructor <;> nlinarith

/-! ### The panels at `a = 1` (Figures 8.3.11–8.3.13): no cut -/

/-- Figure 8.3.11: `Γ(1, z) = e^{−z}`, entire. -/
theorem incGammaUpper_one_left (z : ℂ) : incGammaUpper 1 z = cexp (-z) := by
  rw [incGammaUpper]
  simp only [sub_self, cpow_zero, one_mul]
  have h := integral_exp_mul_complex_Ioi (a := -1) (by simp) 0
  simp only [ofReal_zero, mul_zero, Complex.exp_zero] at h
  calc ∫ s in Ioi (0 : ℝ), cexp (-(z + s)) = ∫ s in Ioi (0 : ℝ), cexp (-z) * cexp (-1 * s) :=
        setIntegral_congr_fun measurableSet_Ioi fun s _ => by
          rw [← Complex.exp_add]; ring_nf
    _ = cexp (-z) := by rw [integral_const_mul, h]; ring

/-- Figure 8.3.12: `γ(1, z) = 1 − e^{−z}`, entire. -/
theorem incGammaLower_one_left (z : ℂ) : incGammaLower 1 z = 1 - cexp (-z) := by
  rw [incGammaLower]
  simp only [sub_self, cpow_zero, one_mul]
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => -cexp (-(z * s))) (cexp (-(z * s)) * z) s :=
    fun s _ => by
      have := (((hasDerivAt_id (s : ℂ)).const_mul z).neg.cexp.neg).comp_ofReal
      exact this.congr_deriv (by simp only [id, Pi.neg_apply]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s : ℝ => cexp (-(z * s)) * z).intervalIntegrable _ _)]
  simp; ring

/-- Figure 8.3.13: `γ*(1, z) = (1 − e^{−z})/z`, `z ≠ 0` (entire after removing `z = 0`). -/
theorem incGammaStar_one_left {z : ℂ} (hz : z ≠ 0) : incGammaStar 1 z = (1 - cexp (-z)) / z := by
  rw [incGammaStar, incGammaP, incGammaLower_one_left, Complex.Gamma_one, cpow_neg_one]
  field_simp

/-! ### "There is a cut along the negative real axis" (Figures 8.3.8, 8.3.9, 8.3.14, 8.3.15) -/

theorem incGammaJ_ofReal_ne_zero {a : ℝ} (ha : 0 < a) (x : ℝ) :
    incGammaJ ((a : ℂ) - 1) x ≠ 0 := by
  have he : incGammaJ ((a : ℂ) - 1) x =
      ((∫ t in (0 : ℝ)..1, t ^ (a - 1) * Real.exp (-(x * t)) : ℝ) : ℂ) := by
    rw [incGammaJ, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le zero_le_one] at ht
    rw [ofReal_mul, ofReal_cpow ht.1.le, ofReal_exp]
    push_cast; ring_nf
  rw [he, ofReal_ne_zero]
  refine (intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun t ht => ?_) one_pos).ne'
  · exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn
      (by fun_prop)
  · exact mul_pos (Real.rpow_pos_of_pos ht.1 _) (Real.exp_pos _)

theorem tendsto_upper_seq (x : ℝ) :
    Tendsto (fun n : ℕ => (x : ℂ) + I / (n + 1)) atTop (𝓝[{w : ℂ | 0 ≤ w.im}] (x : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
  · have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul I
    rw [mul_zero] at this
    have h := tendsto_const_nhds (x := (x : ℂ)) |>.add ((continuous_ofReal.tendsto 0).comp
      tendsto_one_div_add_atTop_nhds_zero_nat |>.const_mul I)
    simp only [ofReal_zero, mul_zero, add_zero] at h
    refine h.congr fun n => ?_
    simp only [Function.comp_apply]; push_cast; ring
  · simp only [Set.mem_ofPred_eq, add_im, ofReal_im, zero_add]
    rw [show I / ((n : ℂ) + 1) = (((1 : ℝ) / (n + 1) : ℝ) : ℂ) * I by push_cast; ring]
    simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    positivity

theorem tendsto_lower_seq (x : ℝ) :
    Tendsto (fun n : ℕ => (x : ℂ) - I / (n + 1)) atTop (𝓝[{w : ℂ | w.im < 0}] (x : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
  · have h := tendsto_const_nhds (x := (x : ℂ)) |>.sub ((continuous_ofReal.tendsto 0).comp
      tendsto_one_div_add_atTop_nhds_zero_nat |>.const_mul I)
    simp only [ofReal_zero, mul_zero, sub_zero] at h
    refine h.congr fun n => ?_
    simp only [Function.comp_apply]; push_cast; ring
  · simp only [Set.mem_ofPred_eq, sub_im, ofReal_im, zero_sub]
    rw [show I / ((n : ℂ) + 1) = (((1 : ℝ) / (n + 1) : ℝ) : ℂ) * I by push_cast; ring]
    simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero,
      neg_neg_iff_pos]
    positivity

/-- The one-sided limits of the principal `γ(a, z)` at a point `x < 0` of the cut:
`|x|^a e^{±πia} J_{a−1}(x)` from above / below (`ℜa > 0`). -/
theorem tendsto_incGammaLower_cut {a : ℂ} (ha : 0 < a.re) {x : ℝ} (hx : x < 0) :
    Tendsto (fun n : ℕ => incGammaLower a ((x : ℂ) + I / (n + 1))) atTop
        (𝓝 (cexp ((Real.log ‖(x : ℂ)‖ + π * I) * a) * incGammaJ (a - 1) x)) ∧
      Tendsto (fun n : ℕ => incGammaLower a ((x : ℂ) - I / (n + 1))) atTop
        (𝓝 (cexp ((Real.log ‖(x : ℂ)‖ - π * I) * a) * incGammaJ (a - 1) x)) := by
  have hre : ((x : ℂ)).re < 0 := by simpa using hx
  have him : ((x : ℂ)).im = 0 := by simp
  have hJ : Continuous (incGammaJ (a - 1)) :=
    (differentiable_incGammaJ (by simp only [sub_re, one_re]; linarith)).continuous
  have hup := tendsto_upper_seq x
  have hlo := tendsto_lower_seq x
  have hne : ∀ n : ℕ, (x : ℂ) + I / (n + 1) ≠ 0 ∧ (x : ℂ) - I / (n + 1) ≠ 0 := by
    intro n
    have h1 := (tendsto_nhdsWithin_iff.1 hup).2
    have him1 : 0 < ((x : ℂ) + I / (n + 1)).im := by
      rw [show I / ((n : ℂ) + 1) = (((1 : ℝ) / (n + 1) : ℝ) : ℂ) * I by push_cast; ring]
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add]
      positivity
    have him2 : ((x : ℂ) - I / (n + 1)).im < 0 := (tendsto_nhdsWithin_iff.1 hlo).2.exists.elim
      fun _ _ => by
        rw [show I / ((n : ℂ) + 1) = (((1 : ℝ) / (n + 1) : ℝ) : ℂ) * I by push_cast; ring]
        simp only [sub_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
          zero_sub, neg_neg_iff_pos]
        positivity
    exact ⟨fun h => by rw [h, zero_im] at him1; exact lt_irrefl _ him1,
      fun h => by rw [h, zero_im] at him2; exact lt_irrefl _ him2⟩
  have heq : ∀ w : ℂ, w ≠ 0 → incGammaLower a w = cexp (log w * a) * incGammaJ (a - 1) w :=
    fun w hw => by rw [incGammaLower_eq_cpow_mul hw, cpow_def_of_ne_zero hw]
  constructor
  · have hl := (tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hre him).comp hup
    have hj := (hJ.tendsto _).comp (hup.mono_right nhdsWithin_le_nhds)
    refine (((continuous_exp.tendsto _).comp (hl.mul_const a)).mul hj).congr fun n => ?_
    simp only [Function.comp_apply]
    rw [heq _ (hne n).1]
  · have hl := (tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero hre him).comp hlo
    have hj := (hJ.tendsto _).comp (hlo.mono_right nhdsWithin_le_nhds)
    refine (((continuous_exp.tendsto _).comp (hl.mul_const a)).mul hj).congr fun n => ?_
    simp only [Function.comp_apply]
    rw [heq _ (hne n).2]

/-- The two one-sided limits differ: `e^{πia} ≠ e^{−πia}` for real `a > 0` not an integer. -/
theorem cut_limits_ne {a : ℝ} (ha : 0 < a) (hna : ∀ n : ℤ, a ≠ n) {x : ℝ} (_hx : x < 0) :
    cexp ((Real.log ‖(x : ℂ)‖ + π * I) * a) * incGammaJ ((a : ℂ) - 1) x ≠
      cexp ((Real.log ‖(x : ℂ)‖ - π * I) * a) * incGammaJ ((a : ℂ) - 1) x := by
  intro h
  have hJ := incGammaJ_ofReal_ne_zero ha x
  have h1 := mul_right_cancel₀ hJ h
  have h2 : cexp (2 * π * I * a) = 1 := by
    have e : (Real.log ‖(x : ℂ)‖ + π * I) * a =
        (Real.log ‖(x : ℂ)‖ - π * I) * a + 2 * π * I * a := by
      ring
    rw [e, Complex.exp_add] at h1
    have hne := Complex.exp_ne_zero ((Real.log ‖(x : ℂ)‖ - π * I) * a)
    have := mul_left_cancel₀ hne (h1.trans (mul_one _).symm)
    exact this
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h2
  apply hna n
  have : (a : ℂ) = n := by
    have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    apply mul_left_cancel₀ hpi
    linear_combination hn
  exact_mod_cast this

/-- **"There is a cut along the negative real axis"** (Figures 8.3.9, 8.3.15): for real `a > 0`
not an integer (e.g. `a = 0.25`, `2.5`), the principal `γ(a, z)` is discontinuous at every
`x < 0`. -/
theorem dlmf_8_3_cut_lower {a : ℝ} (ha : 0 < a) (hna : ∀ n : ℤ, a ≠ n) {x : ℝ} (hx : x < 0) :
    ¬ ContinuousAt (incGammaLower a) x := by
  intro hc
  obtain ⟨hu, hl⟩ := tendsto_incGammaLower_cut (a := a) (by simpa using ha) hx
  have h1 := (hc.tendsto.comp ((tendsto_upper_seq x).mono_right nhdsWithin_le_nhds))
  have h2 := (hc.tendsto.comp ((tendsto_lower_seq x).mono_right nhdsWithin_le_nhds))
  exact cut_limits_ne ha hna hx ((tendsto_nhds_unique hu h1).trans (tendsto_nhds_unique h2 hl))

/-- **"There is a cut along the negative real axis"** (Figures 8.3.8, 8.3.14): the same for the
principal `Γ(a, z)`. -/
theorem dlmf_8_3_cut_upper {a : ℝ} (ha : 0 < a) (hna : ∀ n : ℤ, a ≠ n) {x : ℝ} (hx : x < 0) :
    ¬ ContinuousAt (incGammaUpper a) x := by
  intro hc
  have ha' : 0 < (a : ℂ).re := by simpa using ha
  obtain ⟨hu, hl⟩ := tendsto_incGammaLower_cut ha' hx
  have hsl : ∀ w : ℂ, w.im ≠ 0 → incGammaLower a w = Gamma a - incGammaUpper a w := fun w hw => by
    rw [← dlmf_8_2_3 ha' (mem_slitPlane_iff.2 (Or.inr hw))]; ring
  have hu' : Tendsto (fun n : ℕ => incGammaLower a ((x : ℂ) + I / (n + 1))) atTop
      (𝓝 (Gamma a - incGammaUpper a x)) := by
    refine ((tendsto_const_nhds).sub (hc.tendsto.comp ((tendsto_upper_seq x).mono_right
      nhdsWithin_le_nhds))).congr fun n => ?_
    simp only [Function.comp_apply]
    rw [hsl]
    rw [show I / ((n : ℂ) + 1) = (((1 : ℝ) / (n + 1) : ℝ) : ℂ) * I by push_cast; ring]
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add]
    positivity
  have hl' : Tendsto (fun n : ℕ => incGammaLower a ((x : ℂ) - I / (n + 1))) atTop
      (𝓝 (Gamma a - incGammaUpper a x)) := by
    refine ((tendsto_const_nhds).sub (hc.tendsto.comp ((tendsto_lower_seq x).mono_right
      nhdsWithin_le_nhds))).congr fun n => ?_
    simp only [Function.comp_apply]
    rw [hsl]
    rw [show I / ((n : ℂ) + 1) = (((1 : ℝ) / (n + 1) : ℝ) : ℂ) * I by push_cast; ring]
    simp only [sub_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_sub, ne_eq, neg_eq_zero]
    positivity
  exact cut_limits_ne ha hna hx ((tendsto_nhds_unique hu hu').trans (tendsto_nhds_unique hl' hl))

end Azurite.DLMF
