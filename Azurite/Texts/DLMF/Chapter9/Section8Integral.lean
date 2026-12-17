/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section8
public import Azurite.Texts.DLMF.Chapter9.Section5
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# DLMF §9.8: an integral for `M²`

The tool for §9.8(iii)–(iv):

  `M²(x) = π^{−3/2} ∫_0^∞ t^{−1/2} exp(xt − t³/12) dt`   (`airyM_sq_eq_integral`).

* `J_a(x) = ∫_0^∞ t^a e^{xt − t³/12} dt` (`airyNichJ`, `a > −1`) has `J_a′ = J_{a+1}`, and
  `∫_0^∞ d/dt (t^{1/2} e^{xt − t³/12}) dt = 0` gives `J_{5/2} = 4xJ_{1/2} + 2J_{−1/2}`, the
  equation 9.8.18 satisfied by `M²`.
* A solution `y` of `y‴ = 4xy′ + 2y` and a solution `f` of `f″ = xf` have the constant
  `½y″f² − y′ff′ + y(f′² − xf²)`; taking `f = Bi(x₀)Ai − Ai(x₀)Bi` (zero at `x₀`) shows that
  a solution with zero data at `0` vanishes at `x₀` (`airy_cubic_eq_zero`).
* The data at `0`: `J_a(0) = 12^{(a+1)/3} Γ((a+1)/3)/3`, with Legendre's duplication for `Γ(1/6)`
  and `Γ(5/6)`.
-/

open Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### The integrals `J_a` -/

/-- `t^a e^{xt − t³/12}`. -/
noncomputable def airyNichF (a x t : ℝ) : ℝ := t ^ a * Real.exp (x * t - t ^ 3 / 12)

/-- `J_a(x) = ∫_0^∞ t^a e^{xt − t³/12} dt`. -/
noncomputable def airyNichJ (a x : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), airyNichF a x t

/-- `Rt − t³/12 ≤ (R + 1)(12R + 13) − t` for `R, t ≥ 0`. -/
theorem cubic12_le {R t : ℝ} (hR : 0 ≤ R) (ht : 0 ≤ t) :
    R * t - t ^ 3 / 12 ≤ (R + 1) * (12 * R + 13) - t := by
  rcases le_or_gt (12 * (R + 1)) (t ^ 2) with h | h
  · have : (R + 1) * t ≤ t ^ 3 / 12 := by nlinarith
    nlinarith
  · have ht1 : t ≤ 12 * R + 13 := by nlinarith [sq_nonneg (t - 1)]
    nlinarith [mul_le_mul_of_nonneg_left ht1 (by linarith : (0 : ℝ) ≤ R + 1), pow_nonneg ht 3]

theorem airyNichF_pos (a x : ℝ) {t : ℝ} (ht : 0 < t) : 0 < airyNichF a x t := by
  unfold airyNichF; positivity

theorem norm_airyNichF_le {a R y t : ℝ} (hy : |y| ≤ R) (ht : 0 < t) :
    ‖airyNichF a y t‖ ≤ Real.exp ((R + 1) * (12 * R + 13)) * (Real.exp (-t) * t ^ a) := by
  have hR : 0 ≤ R := (abs_nonneg y).trans hy
  rw [Real.norm_of_nonneg (airyNichF_pos a y ht).le]
  unfold airyNichF
  have h1 : y * t ≤ R * t := mul_le_mul_of_nonneg_right (le_trans (le_abs_self y) hy) ht.le
  have h2 := cubic12_le hR ht.le
  calc t ^ a * Real.exp (y * t - t ^ 3 / 12)
      ≤ t ^ a * Real.exp ((R + 1) * (12 * R + 13) + -t) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

theorem continuousOn_airyNichF (a x : ℝ) : ContinuousOn (airyNichF a x) (Ioi 0) := by
  show ContinuousOn (fun t => t ^ a * Real.exp (x * t - t ^ 3 / 12)) (Ioi 0)
  exact (continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt ht)).mul (by fun_prop)

theorem integrableOn_airyNichF {a : ℝ} (ha : -1 < a) (x : ℝ) :
    IntegrableOn (airyNichF a x) (Ioi 0) := by
  have hg := (Real.GammaIntegral_convergent (s := a + 1) (by linarith)).const_mul
    (Real.exp ((|x| + 1) * (12 * |x| + 13)))
  refine hg.mono' ((continuousOn_airyNichF a x).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
  rw [add_sub_cancel_right]
  exact norm_airyNichF_le le_rfl ht

theorem airyNichJ_pos {a : ℝ} (ha : -1 < a) (x : ℝ) : 0 < airyNichJ a x := by
  unfold airyNichJ
  rw [integral_pos_iff_support_of_nonneg_ae _ (integrableOn_airyNichF ha x)]
  · rw [Measure.restrict_apply' measurableSet_Ioi]
    have : Function.support (airyNichF a x) ∩ Ioi 0 = Ioi 0 := by
      ext t; constructor
      · exact fun h => h.2
      · exact fun h => ⟨(airyNichF_pos a x h).ne', h⟩
    rw [this]; simp
  · exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => (airyNichF_pos a x ht).le

/-- `J_a′ = J_{a+1}`. -/
theorem hasDerivAt_airyNichJ {a : ℝ} (ha : -1 < a) (x : ℝ) :
    HasDerivAt (airyNichJ a) (airyNichJ (a + 1) x) x := by
  set R := |x| + 1 with hR
  have hd : ∀ t, 0 < t → ∀ y, HasDerivAt (fun y => airyNichF a y t) (airyNichF (a + 1) y t) y := by
    intro t ht y
    have h : HasDerivAt (fun y => t ^ a * Real.exp (y * t - t ^ 3 / 12))
        (t ^ a * (Real.exp (y * t - t ^ 3 / 12) * (1 * t))) y :=
      (((hasDerivAt_id y).mul_const t).sub_const (t ^ 3 / 12)).exp.const_mul (t ^ a)
    refine h.congr_deriv ?_
    unfold airyNichF
    rw [Real.rpow_add_one ht.ne']; ring
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun y t => airyNichF a y t) (F' := fun y t => airyNichF (a + 1) y t) (x₀ := x)
    (bound := fun t => Real.exp ((R + 1) * (12 * R + 13)) *
      (Real.exp (-t) * t ^ (a + 1 + 1 - 1)))
    (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun y =>
      (continuousOn_airyNichF a y).aestronglyMeasurable measurableSet_Ioi)
    (integrableOn_airyNichF ha x)
    ((continuousOn_airyNichF (a + 1) x).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht y hy => by
      have hy' : |y| ≤ R := by
        rw [Metric.mem_ball, Real.dist_eq] at hy
        have := abs_sub_abs_le_abs_sub y x
        rw [hR]; linarith
      rw [add_sub_cancel_right]
      exact norm_airyNichF_le hy' ht)
    ((Real.GammaIntegral_convergent (by linarith : (0 : ℝ) < a + 1 + 1)).const_mul _)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht y _ => hd t ht y)
  exact key.2

theorem continuous_airyNichJ {a : ℝ} (ha : -1 < a) : Continuous (airyNichJ a) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_airyNichJ ha x).continuousAt

/-- `t^{1/2} t² = t^{5/2}`. -/
theorem rpow_half_mul_sq {t : ℝ} (ht : 0 < t) : t ^ (1 / 2 : ℝ) * t ^ 2 = t ^ (5 / 2 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_add ht]; norm_num

/-- **The ODE**: `J_{5/2} − 4xJ_{1/2} − 2J_{−1/2} = 0`. -/
theorem airyNichJ_ode (x : ℝ) :
    airyNichJ (5 / 2) x - 4 * x * airyNichJ (1 / 2) x - 2 * airyNichJ (-1 / 2) x = 0 := by
  set f : ℝ → ℝ := fun t => t ^ (1 / 2 : ℝ) * Real.exp (x * t - t ^ 3 / 12) with hf
  set f' : ℝ → ℝ := fun t => 1 / 2 * airyNichF (-1 / 2) x t + x * airyNichF (1 / 2) x t -
    1 / 4 * airyNichF (5 / 2) x t with hf'
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have h1 : HasDerivAt (fun t : ℝ => t ^ (1 / 2 : ℝ)) (1 / 2 * t ^ (-1 / 2 : ℝ)) t := by
      have := Real.hasDerivAt_rpow_const (x := t) (p := 1 / 2) (Or.inl ht0.ne')
      rwa [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num] at this
    have hi : HasDerivAt (fun t : ℝ => x * t - t ^ 3 / 12) (x - t ^ 2 / 4) t := by
      have h : HasDerivAt (fun t : ℝ => x * t - t ^ 3 / 12) (x * 1 - (3 : ℕ) * t ^ (3 - 1) / 12) t :=
        ((hasDerivAt_id t).const_mul x).sub ((hasDerivAt_pow 3 t).div_const 12)
      refine h.congr_deriv ?_
      norm_num; ring
    have h2 : HasDerivAt f (1 / 2 * t ^ (-1 / 2 : ℝ) * Real.exp (x * t - t ^ 3 / 12) +
        t ^ (1 / 2 : ℝ) * (Real.exp (x * t - t ^ 3 / 12) * (x - t ^ 2 / 4))) t :=
      h1.mul hi.exp
    refine h2.congr_deriv ?_
    simp only [hf', airyNichF]
    rw [← rpow_half_mul_sq ht0]
    ring
  have hint : IntegrableOn f' (Ioi 0) :=
    ((((integrableOn_airyNichF (by norm_num) x).const_mul (1 / 2)).add
      ((integrableOn_airyNichF (by norm_num) x).const_mul x)).sub
      ((integrableOn_airyNichF (by norm_num) x).const_mul (1 / 4)))
  have hcont : ContinuousWithinAt f (Ici 0) 0 :=
    ((Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))).mul
      (by fun_prop : Continuous fun t : ℝ => Real.exp (x * t - t ^ 3 / 12)).continuousAt
      ).continuousWithinAt
  have htend : Tendsto f atTop (𝓝 0) := by
    have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) 1 one_pos).const_mul
      (Real.exp ((|x| + 1 + 1) * (12 * (|x| + 1) + 13)))
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht
      exact (airyNichF_pos (1 / 2) x ht).le
    · filter_upwards [eventually_gt_atTop 0] with t ht
      have := norm_airyNichF_le (a := 1 / 2) (R := |x| + 1) (y := x) (by linarith) ht
      rw [Real.norm_of_nonneg (airyNichF_pos _ x ht).le] at this
      calc f t = airyNichF (1 / 2) x t := rfl
        _ ≤ _ := this
        _ = Real.exp ((|x| + 1 + 1) * (12 * (|x| + 1) + 13)) *
            (t ^ (1 / 2 : ℝ) * Real.exp (-1 * t)) := by rw [neg_one_mul]; ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend
  have hf0 : f 0 = 0 := by simp [hf]
  rw [hf0, sub_zero] at h
  have hsplit : ∫ t in Ioi (0 : ℝ), f' t = 1 / 2 * airyNichJ (-1 / 2) x +
      x * airyNichJ (1 / 2) x - 1 / 4 * airyNichJ (5 / 2) x := by
    simp only [hf', airyNichJ]
    rw [integral_sub, integral_add, integral_const_mul, integral_const_mul, integral_const_mul]
    · exact (integrableOn_airyNichF (by norm_num) x).const_mul _
    · exact (integrableOn_airyNichF (by norm_num) x).const_mul _
    · exact ((integrableOn_airyNichF (by norm_num) x).const_mul _).add
        ((integrableOn_airyNichF (by norm_num) x).const_mul _)
    · exact (integrableOn_airyNichF (by norm_num) x).const_mul _
  rw [hsplit] at h
  linarith

/-! ### Uniqueness for `y‴ = 4xy′ + 2y` -/

/-- A solution of `y‴ = 4xy′ + 2y` with zero data at `0` vanishes. -/
theorem airy_cubic_eq_zero {G G1 G2 : ℝ → ℝ} (h0 : ∀ x, HasDerivAt G (G1 x) x)
    (h1 : ∀ x, HasDerivAt G1 (G2 x) x) (h2 : ∀ x, HasDerivAt G2 (4 * x * G1 x + 2 * G x) x)
    (i0 : G 0 = 0) (i1 : G1 0 = 0) (i2 : G2 0 = 0) (x : ℝ) : G x = 0 := by
  set f : ℝ → ℝ := fun y => Airy.Bi x * Airy.Ai y - Airy.Ai x * Airy.Bi y with hf
  set f' : ℝ → ℝ := fun y => Airy.Bi x * Airy.AiD y - Airy.Ai x * Airy.BiD y with hf'
  have df : ∀ y, HasDerivAt f (f' y) y := fun y =>
    ((Airy.hasDerivAt_Ai y).const_mul _).sub ((Airy.hasDerivAt_Bi y).const_mul _)
  have df' : ∀ y, HasDerivAt f' (y * f y) y := fun y => by
    have := ((Airy.hasDerivAt_AiD y).const_mul (Airy.Bi x)).sub
      ((Airy.hasDerivAt_BiD y).const_mul (Airy.Ai x))
    refine (show HasDerivAt f' _ y from this).congr_deriv ?_
    simp only [hf]; ring
  set I : ℝ → ℝ := fun y => 1 / 2 * G2 y * f y ^ 2 - G1 y * f y * f' y +
    G y * (f' y ^ 2 - y * f y ^ 2) with hI
  have dI : ∀ y, HasDerivAt I 0 y := fun y => by
    have h := ((((h2 y).const_mul (1 / 2)).mul ((df y).pow 2)).sub
      (((h1 y).mul (df y)).mul (df' y))).add
      ((h0 y).mul (((df' y).pow 2).sub ((hasDerivAt_id y).mul ((df y).pow 2))))
    refine (show HasDerivAt I _ y from h).congr_deriv ?_
    simp only [id, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply, Pi.mul_apply,
      Pi.sub_apply]
    ring
  have hc : I x = I 0 := is_const_of_deriv_eq_zero (fun y => (dI y).differentiableAt)
    (fun y => (dI y).deriv) x 0
  have hI0 : I 0 = 0 := by simp [hI, i0, i1, i2]
  have hfx : f x = 0 := by simp only [hf]; ring
  have hf'x : f' x = -(1 / π) := by
    simp only [hf']; rw [← Airy.wronskian_Ai_Bi x]; ring
  rw [hI0] at hc
  simp only [hI, hfx, hf'x] at hc
  have hp := Real.pi_pos.ne'
  have : G x * (1 / π) ^ 2 = 0 := by linear_combination hc
  rcases mul_eq_zero.1 this with h | h
  · exact h
  · exact absurd h (by positivity)

/-! ### The data at `0` -/

theorem airyNichJ_zero {q : ℝ} (hq : -1 < q) :
    airyNichJ q 0 = (1 / 12 : ℝ) ^ (-(q + 1) / 3) * (1 / 3) * Real.Gamma ((q + 1) / 3) := by
  rw [← integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0 : ℝ) < 3) hq (by norm_num)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [airyNichF]
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  ring_nf

/-- `(y⁶)^{k/6} = y^k`. -/
theorem pow_six_rpow {y : ℝ} (hy : 0 ≤ y) (k : ℕ) : (y ^ 6) ^ ((k : ℝ) / 6) = y ^ k := by
  rw [← Real.rpow_natCast y 6, ← Real.rpow_mul hy, ← Real.rpow_natCast]
  congr 1; push_cast; ring

/-- `(1/12)^{−k/6} = (2^{1/3} 3^{1/6})^k`. -/
theorem one_twelfth_rpow (k : ℕ) :
    (1 / 12 : ℝ) ^ (-((k : ℝ) / 6)) = ((2 : ℝ) ^ (1 / 3 : ℝ) * (3 : ℝ) ^ (1 / 6 : ℝ)) ^ k := by
  have h12 : (12 : ℝ) = ((2 : ℝ) ^ (1 / 3 : ℝ) * (3 : ℝ) ^ (1 / 6 : ℝ)) ^ 6 := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast
      ((3 : ℝ) ^ (1 / 6 : ℝ)), ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv, h12,
    pow_six_rpow (by positivity)]

theorem two_third_cube : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

theorem three_sixth_pow_six : ((3 : ℝ) ^ (1 / 6 : ℝ)) ^ 6 = 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

theorem sqrt_three_eq_rpow : Real.sqrt 3 = ((3 : ℝ) ^ (1 / 6 : ℝ)) ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

theorem three_rpow_neg_two_thirds : (3 : ℝ) ^ (-(2 / 3) : ℝ) = (((3 : ℝ) ^ (1 / 6 : ℝ)) ^ 4)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num)]; norm_num

theorem three_rpow_neg_one_third : (3 : ℝ) ^ (-(1 / 3) : ℝ) = (((3 : ℝ) ^ (1 / 6 : ℝ)) ^ 2)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num)]; norm_num

theorem two_rpow_two_thirds : (2 : ℝ) ^ (2 / 3 : ℝ) = ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

/-- `π^{−3/2} J_{−1/2}(0) = M²(0) = 4c₁²`. -/
theorem airyNichJ_zero_neg_half :
    1 / (π * Real.sqrt π) * airyNichJ (-1 / 2) 0 = airyM 0 ^ 2 := by
  rw [airyNichJ_zero (by norm_num), airyM_zero, Airy.c₁, three_rpow_neg_two_thirds,
    show -((-1 / 2 : ℝ) + 1) / 3 = -(((1 : ℕ) : ℝ) / 6) by norm_num, one_twelfth_rpow,
    show ((-1 / 2 : ℝ) + 1) / 3 = 1 / 6 by norm_num]
  have hdup := Real.Gamma_mul_Gamma_add_half (1 / 6)
  rw [show (1 / 6 : ℝ) + 1 / 2 = 2 / 3 by norm_num,
    show (1 : ℝ) - 2 * (1 / 6) = 2 / 3 by norm_num, show (2 : ℝ) * (1 / 6) = 1 / 3 by norm_num,
    two_rpow_two_thirds] at hdup
  have hrefl := gamma_third_mul_gamma_two_thirds
  rw [sqrt_three_eq_rpow] at hrefl
  set a2 := (2 : ℝ) ^ (1 / 3 : ℝ) with ha2
  set a3 := (3 : ℝ) ^ (1 / 6 : ℝ) with ha3
  have h2 : a2 ^ 3 = 2 := two_third_cube
  have h3 : a3 ^ 6 = 3 := three_sixth_pow_six
  have ha3p : 0 < a3 := by positivity
  have hG23 : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  have hG16 : Real.Gamma (1 / 6) = 2 * π * a2 ^ 2 * Real.sqrt π / (a3 ^ 3 * Real.Gamma (2 / 3) ^ 2) := by
    have hG13 : Real.Gamma (1 / 3) = 2 * π / a3 ^ 3 / Real.Gamma (2 / 3) := by
      rw [← hrefl]; field_simp
    rw [hG13] at hdup
    field_simp
    field_simp at hdup
    linear_combination hdup
  rw [hG16]
  have hp := Real.pi_pos
  field_simp
  linear_combination a3 ^ 6 * h2 + 2 * h3

theorem airyP_zero : airyP 0 = 2 * Airy.c₁ * Airy.c₂ := by
  simp only [airyP, Airy.Ai_zero, Airy.Bi_zero, Airy.AiD_zero, Airy.BiD_zero]
  have := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  linear_combination Airy.c₁ * Airy.c₂ * this

/-- `π^{−3/2} J_{1/2}(0) = (M²)′(0) = 2P(0)`. -/
theorem airyNichJ_zero_half : 1 / (π * Real.sqrt π) * airyNichJ (1 / 2) 0 = 2 * airyP 0 := by
  rw [airyNichJ_zero (by norm_num), airyP_zero,
    show -((1 / 2 : ℝ) + 1) / 3 = -(((3 : ℕ) : ℝ) / 6) by norm_num, one_twelfth_rpow,
    show ((1 / 2 : ℝ) + 1) / 3 = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
    show 2 * Airy.c₁ * Airy.c₂ = 2 * (Airy.c₁ * Airy.c₂) by ring, Airy.c₁_mul_c₂,
    sqrt_three_eq_rpow]
  set a2 := (2 : ℝ) ^ (1 / 3 : ℝ) with ha2
  set a3 := (3 : ℝ) ^ (1 / 6 : ℝ) with ha3
  have h2 : a2 ^ 3 = 2 := two_third_cube
  have h3 : a3 ^ 6 = 3 := three_sixth_pow_six
  have ha3p : 0 < a3 := by positivity
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  have hp := Real.pi_pos
  field_simp
  linear_combination a3 ^ 6 * h2 + 2 * h3

/-- `π^{−3/2} J_{3/2}(0) = (M²)″(0) = 2N²(0)`. -/
theorem airyNichJ_zero_three_halves :
    1 / (π * Real.sqrt π) * airyNichJ (3 / 2) 0 = 2 * airyN 0 ^ 2 := by
  rw [airyNichJ_zero (by norm_num), airyN_zero, Airy.c₂, three_rpow_neg_one_third,
    show -((3 / 2 : ℝ) + 1) / 3 = -(((5 : ℕ) : ℝ) / 6) by norm_num, one_twelfth_rpow,
    show ((3 / 2 : ℝ) + 1) / 3 = 5 / 6 by norm_num]
  have hdup := Real.Gamma_mul_Gamma_add_half (1 / 3)
  rw [show (1 / 3 : ℝ) + 1 / 2 = 5 / 6 by norm_num,
    show (1 : ℝ) - 2 * (1 / 3) = 1 / 3 by norm_num, show (2 : ℝ) * (1 / 3) = 2 / 3 by norm_num]
    at hdup
  have hrefl := gamma_third_mul_gamma_two_thirds
  rw [sqrt_three_eq_rpow] at hrefl
  set a2 := (2 : ℝ) ^ (1 / 3 : ℝ) with ha2
  set a3 := (3 : ℝ) ^ (1 / 6 : ℝ) with ha3
  have h2 : a2 ^ 3 = 2 := two_third_cube
  have h3 : a3 ^ 6 = 3 := three_sixth_pow_six
  have ha3p : 0 < a3 := by positivity
  have hG13 : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  have hsp : 0 < Real.sqrt π := Real.sqrt_pos.2 Real.pi_pos
  have hG56 : Real.Gamma (5 / 6) = 2 * π * a2 * Real.sqrt π / (a3 ^ 3 * Real.Gamma (1 / 3) ^ 2) := by
    have hG23 : Real.Gamma (2 / 3) = 2 * π / a3 ^ 3 / Real.Gamma (1 / 3) := by
      rw [← hrefl]; field_simp
    rw [hG23] at hdup
    field_simp
    field_simp at hdup
    linear_combination hdup
  rw [hG56]
  have hp := Real.pi_pos
  field_simp
  linear_combination a3 ^ 6 * (a2 ^ 3 + 2) * h2 + 4 * h3

/-- `M²(x) = π^{−3/2} ∫_0^∞ t^{−1/2} exp(xt − t³/12) dt`. -/
theorem airyM_sq_eq_integral (x : ℝ) :
    airyM x ^ 2 = 1 / (π * Real.sqrt π) * airyNichJ (-1 / 2) x := by
  set c := 1 / (π * Real.sqrt π) with hc
  have hJ : ∀ a b : ℝ, -1 < a → a + 1 = b → ∀ y, HasDerivAt (airyNichJ a) (airyNichJ b y) y := by
    intro a b ha hb y; rw [← hb]; exact hasDerivAt_airyNichJ ha y
  have key := airy_cubic_eq_zero (G := fun y => c * airyNichJ (-1 / 2) y - airyM y ^ 2)
    (G1 := fun y => c * airyNichJ (1 / 2) y - 2 * airyP y)
    (G2 := fun y => c * airyNichJ (3 / 2) y - 2 * (airyN y ^ 2 + y * airyM y ^ 2))
    (fun y => ((hJ _ _ (by norm_num) (by norm_num) y).const_mul c).sub (hasDerivAt_airyM_sq y))
    (fun y => ((hJ _ _ (by norm_num) (by norm_num) y).const_mul c).sub
      ((hasDerivAt_airyP y).const_mul 2))
    (fun y => by
      have h := ((hJ (3 / 2) (5 / 2) (by norm_num) (by norm_num) y).const_mul c).sub
        (((hasDerivAt_airyN_sq y).add ((hasDerivAt_id y).mul (hasDerivAt_airyM_sq y))).const_mul 2)
      refine h.congr_deriv ?_
      simp only [id]
      linear_combination c * airyNichJ_ode y)
    (by rw [hc, airyNichJ_zero_neg_half]; ring)
    (by rw [hc, airyNichJ_zero_half]; ring)
    (by rw [hc, airyNichJ_zero_three_halves]; ring)
    x
  linarith
