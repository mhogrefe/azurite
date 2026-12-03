/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Fermat.StripForm
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Bounds for the differentials on the strip

`docs/schneider_beta_plan.md`, F3.  For exponents `α, β ∈ [−1, 1]` with `α + β ≤ 0` and
`−κ ≤ α, β` (`0 ≤ κ`):

* `rpow_le_add`: `r^α ≤ lo^{−κ} + hi` for `0 < lo ≤ r ≤ hi` — a bound that does not depend on the
  sign of `α`.
* **`norm_sF_le_exp`**: `‖sF α β φ‖ ≤ 32·exp((α+β)·|Im φ|)` for `|Im φ| ≥ 1`.
* **`norm_sF_le_mF`**: on the closed strip `cS`, off the real axis, `‖sF α β φ‖ ≤ mF κ δ (Im φ)`
  with `δ = −(α+β)`, where `mF κ δ y` is `8(|y|^{−κ} + 2)` for `|y| ≤ 1` and `32·e^{−δ|y|}`
  beyond; **`integrable_mF`** for `κ < 1`, `δ > 0`.
-/

namespace Azurite.Fermat

open Complex Set MeasureTheory
open scoped Real

/-! ### Powers -/

theorem rpow_le_add {lo r hi α κ : ℝ} (hlo : 0 < lo) (h1 : lo ≤ r) (h2 : r ≤ hi)
    (hκ : -κ ≤ α) (hκ0 : 0 ≤ κ) (hα : α ≤ 1) : r ^ α ≤ lo ^ (-κ) + hi := by
  have hr : 0 < r := hlo.trans_le h1
  rcases le_total 1 r with h | h
  · calc r ^ α ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h hα
      _ = r := Real.rpow_one r
      _ ≤ hi := h2
      _ ≤ lo ^ (-κ) + hi := le_add_of_nonneg_left (Real.rpow_nonneg hlo.le _)
  · calc r ^ α ≤ r ^ (-κ) := Real.rpow_le_rpow_of_exponent_ge hr h hκ
      _ ≤ lo ^ (-κ) := Real.rpow_le_rpow_of_nonpos hlo h1 (by linarith)
      _ ≤ lo ^ (-κ) + hi := le_add_of_nonneg_right (hr.le.trans h2)

theorem rpow_le_two_mul {C r α : ℝ} (hC : 0 < C) (h1 : C / 2 ≤ r) (h2 : r ≤ C) (hα : -1 ≤ α) :
    r ^ α ≤ 2 * C ^ α := by
  have hr : 0 < r := (half_pos hC).trans_le h1
  have hCα : 0 < C ^ α := Real.rpow_pos_of_pos hC α
  rcases le_total 0 α with h | h
  · calc r ^ α ≤ C ^ α := Real.rpow_le_rpow hr.le h2 h
      _ ≤ 2 * C ^ α := by linarith
  · calc r ^ α ≤ (C / 2) ^ α := Real.rpow_le_rpow_of_nonpos (half_pos hC) h1 h
      _ = C ^ α * (2 : ℝ) ^ (-α) := by
          rw [Real.div_rpow hC.le (by norm_num), Real.rpow_neg (by norm_num), div_eq_mul_inv]
      _ ≤ C ^ α * (2 : ℝ) ^ (1 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) hCα.le
      _ = 2 * C ^ α := by rw [Real.rpow_one, mul_comm]

/-! ### Sine and cosine on horizontal lines -/

theorem norm_sin_le_cosh (φ : ℂ) : ‖Complex.sin φ‖ ≤ Real.cosh φ.im := by
  have h1 := norm_sin_sq φ
  have h2 := Real.cosh_sq φ.im
  have h3 := Real.sin_sq_le_one φ.re
  have h4 := Real.cosh_pos φ.im
  nlinarith [norm_nonneg (Complex.sin φ)]

theorem norm_cos_le_cosh (φ : ℂ) : ‖Complex.cos φ‖ ≤ Real.cosh φ.im := by
  have h1 := norm_cos_sq φ
  have h2 := Real.cosh_sq φ.im
  have h3 := Real.cos_sq_le_one φ.re
  have h4 := Real.cosh_pos φ.im
  nlinarith [norm_nonneg (Complex.cos φ)]

theorem abs_sinh_le_norm_sin (φ : ℂ) : |Real.sinh φ.im| ≤ ‖Complex.sin φ‖ := by
  have h1 := norm_sin_sq φ
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  nlinarith [sq_nonneg (Real.sin φ.re)]

theorem abs_sinh_le_norm_cos (φ : ℂ) : |Real.sinh φ.im| ≤ ‖Complex.cos φ‖ := by
  have h1 := norm_cos_sq φ
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  nlinarith [sq_nonneg (Real.cos φ.re)]

theorem abs_sin_le_norm_sin (φ : ℂ) : |Real.sin φ.re| ≤ ‖Complex.sin φ‖ := by
  have h1 := norm_sin_sq φ
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  nlinarith [sq_nonneg (Real.sinh φ.im)]

theorem abs_cos_le_norm_cos (φ : ℂ) : |Real.cos φ.re| ≤ ‖Complex.cos φ‖ := by
  have h1 := norm_cos_sq φ
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  nlinarith [sq_nonneg (Real.sinh φ.im)]

theorem cosh_one_le_two : Real.cosh 1 ≤ 2 := by
  rw [Real.cosh_eq]
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  linarith

theorem cosh_ge_of_one_le {y : ℝ} (hy : 1 ≤ |y|) : (27 : ℝ) / 20 ≤ Real.cosh y := by
  have h1 : Real.cosh 1 ≤ Real.cosh y := Real.cosh_le_cosh.mpr (by simpa using hy)
  have h2 : (27 : ℝ) / 20 ≤ Real.cosh 1 := by
    rw [Real.cosh_eq]
    have := Real.exp_one_gt_d9
    have := Real.exp_pos (-1)
    linarith
  linarith

theorem half_cosh_le_abs_sinh {y : ℝ} (hy : 1 ≤ |y|) : Real.cosh y / 2 ≤ |Real.sinh y| := by
  have h1 := cosh_ge_of_one_le hy
  have h2 := Real.cosh_sq y
  refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
  rw [sq_abs]
  nlinarith

theorem exp_abs_le_two_cosh (y : ℝ) : Real.exp |y| / 2 ≤ Real.cosh y := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have := Real.exp_pos (-|y|)
  linarith

/-- **Exponential decay of the integrand.** -/
theorem norm_sF_le_exp {α β : ℝ} (hα : -1 ≤ α) (hβ : -1 ≤ β) (hαβ : α + β ≤ 0)
    {φ : ℂ} (hy : 1 ≤ |φ.im|) :
    ‖sF α β φ‖ ≤ 32 * Real.exp ((α + β) * |φ.im|) := by
  have hC : 0 < Real.cosh φ.im := Real.cosh_pos _
  have h1 := rpow_le_two_mul (α := α) hC
    ((half_cosh_le_abs_sinh hy).trans (abs_sinh_le_norm_sin φ)) (norm_sin_le_cosh φ) hα
  have h2 := rpow_le_two_mul (α := β) hC
    ((half_cosh_le_abs_sinh hy).trans (abs_sinh_le_norm_cos φ)) (norm_cos_le_cosh φ) hβ
  have h3 : Real.cosh φ.im ^ (α + β) ≤ 4 * Real.exp ((α + β) * |φ.im|) := by
    have hE : 0 < Real.exp |φ.im| / 2 := by positivity
    calc Real.cosh φ.im ^ (α + β) ≤ (Real.exp |φ.im| / 2) ^ (α + β) :=
          Real.rpow_le_rpow_of_nonpos hE (exp_abs_le_two_cosh _) hαβ
      _ = Real.exp ((α + β) * |φ.im|) * (2 : ℝ) ^ (-(α + β)) := by
          rw [Real.div_rpow (Real.exp_pos _).le (by norm_num), Real.rpow_neg (by norm_num),
            div_eq_mul_inv, ← Real.exp_mul, mul_comm (α + β)]
      _ ≤ Real.exp ((α + β) * |φ.im|) * (2 : ℝ) ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (Real.exp_pos _).le
      _ = 4 * Real.exp ((α + β) * |φ.im|) := by
          rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num, mul_comm]
  have h4 : Real.cosh φ.im ^ α * Real.cosh φ.im ^ β = Real.cosh φ.im ^ (α + β) :=
    (Real.rpow_add hC α β).symm
  have hs0 : 0 ≤ ‖Complex.sin φ‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
  have hc0 : 0 ≤ ‖Complex.cos φ‖ ^ β := Real.rpow_nonneg (norm_nonneg _) _
  have hCα : 0 < Real.cosh φ.im ^ α := Real.rpow_pos_of_pos hC α
  have hCβ : 0 < Real.cosh φ.im ^ β := Real.rpow_pos_of_pos hC β
  rw [norm_sF]
  calc 2 * ‖Complex.sin φ‖ ^ α * ‖Complex.cos φ‖ ^ β
      ≤ 2 * (2 * Real.cosh φ.im ^ α) * (2 * Real.cosh φ.im ^ β) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 hc0 (by positivity)
    _ = 8 * Real.cosh φ.im ^ (α + β) := by rw [← h4]; ring
    _ ≤ 32 * Real.exp ((α + β) * |φ.im|) := by linarith

/-! ### The closed strip and the majorant -/

/-- The closed strip `0 ≤ Re φ ≤ π/2`. -/
def cS : Set ℂ := {φ | 0 ≤ φ.re ∧ φ.re ≤ π / 2}

/-- The majorant of the integrands along vertical lines. -/
noncomputable def mF (κ δ y : ℝ) : ℝ :=
  if |y| ≤ 1 then 8 * (|y| ^ (-κ) + 2) else 32 * Real.exp (-(δ * |y|))

theorem mF_nonneg (κ δ y : ℝ) : 0 ≤ mF κ δ y := by
  unfold mF
  split_ifs
  · have := Real.rpow_nonneg (abs_nonneg y) (-κ)
    positivity
  · positivity

/-- **The majorant on the closed strip.** -/
theorem norm_sF_le_mF {α β κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hα : -κ ≤ α) (hβ : -κ ≤ β)
    (hα1 : α ≤ 1) (hβ1 : β ≤ 1) (hαβ : α + β ≤ 0) {φ : ℂ} (hφ : φ ∈ cS) (hy : φ.im ≠ 0) :
    ‖sF α β φ‖ ≤ mF κ (-(α + β)) φ.im := by
  have hπ := Real.pi_pos
  unfold mF
  split_ifs with h1
  · have hy0 : 0 < |φ.im| := abs_pos.mpr hy
    have hsinh : |φ.im| ≤ |Real.sinh φ.im| := by
      rw [Real.abs_sinh]
      exact Real.self_le_sinh_iff.mpr (abs_nonneg _)
    have hcosh : Real.cosh φ.im ≤ 2 :=
      (Real.cosh_le_cosh.mpr (by simpa using h1)).trans cosh_one_le_two
    have hhalf : (1 / 2 : ℝ) ^ (-κ) ≤ 2 := by
      rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
      calc ((1 / 2 : ℝ)⁻¹) ^ κ = (2 : ℝ) ^ κ := by norm_num
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hκ1
        _ = 2 := Real.rpow_one 2
    have hy' : 0 ≤ |φ.im| ^ (-κ) := Real.rpow_nonneg (abs_nonneg _) _
    rw [norm_sF]
    rcases le_total φ.re (π / 3) with hre | hre
    · -- near the left boundary: `cos` is bounded below
      have hc : (1 / 2 : ℝ) ≤ ‖Complex.cos φ‖ := by
        refine le_trans ?_ ((le_abs_self _).trans (abs_cos_le_norm_cos φ))
        rw [← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi hφ.1 (by linarith) hre
      have b1 := rpow_le_add (α := α) hy0 (hsinh.trans (abs_sinh_le_norm_sin φ))
        ((norm_sin_le_cosh φ).trans hcosh) hα hκ0 hα1
      have b2 := rpow_le_add (α := β) (by norm_num) hc
        ((norm_cos_le_cosh φ).trans hcosh) hβ hκ0 hβ1
      have b3 : ‖Complex.cos φ‖ ^ β ≤ 4 := by linarith
      calc 2 * ‖Complex.sin φ‖ ^ α * ‖Complex.cos φ‖ ^ β
          ≤ 2 * (|φ.im| ^ (-κ) + 2) * 4 :=
            mul_le_mul (mul_le_mul_of_nonneg_left b1 (by norm_num)) b3
              (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
        _ = 8 * (|φ.im| ^ (-κ) + 2) := by ring
    · -- near the right boundary: `sin` is bounded below
      have hs : (1 / 2 : ℝ) ≤ ‖Complex.sin φ‖ := by
        refine le_trans ?_ ((le_abs_self _).trans (abs_sin_le_norm_sin φ))
        rw [← Real.sin_pi_div_six]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hφ.2 (by linarith)
      have b1 := rpow_le_add (α := β) hy0 (hsinh.trans (abs_sinh_le_norm_cos φ))
        ((norm_cos_le_cosh φ).trans hcosh) hβ hκ0 hβ1
      have b2 := rpow_le_add (α := α) (by norm_num) hs
        ((norm_sin_le_cosh φ).trans hcosh) hα hκ0 hα1
      have b3 : ‖Complex.sin φ‖ ^ α ≤ 4 := by linarith
      calc 2 * ‖Complex.sin φ‖ ^ α * ‖Complex.cos φ‖ ^ β
          ≤ 2 * 4 * (|φ.im| ^ (-κ) + 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left b3 (by norm_num)) b1
              (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
        _ = 8 * (|φ.im| ^ (-κ) + 2) := by ring
  · push Not at h1
    have := norm_sF_le_exp (α := α) (β := β) (by linarith) (by linarith) hαβ (φ := φ) h1.le
    rw [show -(-(α + β) * |φ.im|) = (α + β) * |φ.im| by ring]
    exact this

theorem integrable_exp_neg_mul_abs {δ : ℝ} (hδ : 0 < δ) :
    Integrable fun y : ℝ => Real.exp (-(δ * |y|)) := by
  have h1 : IntegrableOn (fun y : ℝ => Real.exp (-(δ * |y|))) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (a := -δ) (by linarith) 0).congr_fun (fun y hy => ?_)
      measurableSet_Ioi
    simp only [abs_of_pos (mem_Ioi.mp hy)]
    ring_nf
  have h2 : IntegrableOn (fun y : ℝ => Real.exp (-(δ * |y|))) (Iic 0) := by
    refine (integrableOn_exp_mul_Iic (a := δ) hδ 0).congr_fun (fun y hy => ?_) measurableSet_Iic
    simp only [abs_of_nonpos (mem_Iic.mp hy)]
    ring_nf
  have := h2.union h1
  rwa [Iic_union_Ioi, integrableOn_univ] at this

theorem intervalIntegrable_abs_rpow {r : ℝ} (hr : -1 < r) (a b : ℝ) :
    IntervalIntegrable (fun y : ℝ => |y| ^ r) volume a b := by
  have h0 : ∀ c : ℝ, 0 ≤ c → IntervalIntegrable (fun y : ℝ => |y| ^ r) volume 0 c := by
    intro c hc
    refine (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c) hr).congr ?_
    rw [uIoc_of_le hc]
    intro y hy
    show y ^ r = |y| ^ r
    rw [abs_of_pos hy.1]
  have h1 : ∀ c : ℝ, IntervalIntegrable (fun y : ℝ => |y| ^ r) volume 0 c := by
    intro c
    rcases le_total 0 c with hc | hc
    · exact h0 c hc
    · have := (IntervalIntegrable.iff_comp_neg).mp (h0 (-c) (by linarith))
      simpa using this
  exact (h1 a).symm.trans (h1 b)

theorem measurable_mF (κ δ : ℝ) : Measurable (mF κ δ) := by
  unfold mF
  refine Measurable.ite (measurableSet_le (by fun_prop) measurable_const) ?_ (by fun_prop)
  exact (((_root_.continuous_abs.measurable).pow_const _).add_const _).const_mul _

/-- **The majorant is integrable.** -/
theorem integrable_mF {κ δ : ℝ} (hκ : κ < 1) (hδ : 0 < δ) : Integrable (mF κ δ) := by
  have h1 : IntegrableOn (fun y : ℝ => 8 * (|y| ^ (-κ) + 2)) (Icc (-1) 1) := by
    have := ((intervalIntegrable_abs_rpow (r := -κ) (by linarith) (-1) 1).add
      (intervalIntegrable_const (c := (2 : ℝ)))).const_mul 8
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp this
  have h2 : Integrable fun y : ℝ =>
      (Icc (-1 : ℝ) 1).indicator (fun y : ℝ => 8 * (|y| ^ (-κ) + 2)) y
        + 32 * Real.exp (-(δ * |y|)) :=
    (h1.integrable_indicator measurableSet_Icc).add ((integrable_exp_neg_mul_abs hδ).const_mul 32)
  refine h2.mono' (measurable_mF κ δ).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mF_nonneg κ δ y)]
  unfold mF
  split_ifs with h
  · rw [indicator_of_mem (abs_le.mp h)]
    have := Real.exp_pos (-(δ * |y|))
    linarith
  · rw [indicator_of_notMem (fun hm => h (abs_le.mpr hm)), zero_add]

end Azurite.Fermat
