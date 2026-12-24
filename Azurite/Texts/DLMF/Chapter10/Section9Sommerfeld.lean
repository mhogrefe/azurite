/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section9Schlafli
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Azurite.Texts.DLMF.Chapter10.Section3
public import Azurite.Texts.DLMF.Chapter2.Section10ContourLimit

@[expose] public section

/-!
# DLMF §10.9: Sommerfeld's path and Hankel's integrals

`f(w) = e^{z sinh w − νw}` is entire. Cauchy's theorem on the rectangles `[−R, 0] × [0, ½π]` and
`[0, R] × [½π, π]` (`sommerfeld_rect`) moves the path `−R → 0 → πi → R + πi` onto the line
`ℑw = ½π`, up to the two vertical sides at `ℜw = ∓R`.
-/

open Complex Filter Topology Set MeasureTheory intervalIntegral
open scoped Real

namespace Azurite.DLMF

/-- `f(w) = e^{z sinh w − νw}`. -/
noncomputable def sommerF (z ν w : ℂ) : ℂ := cexp (z * Complex.sinh w - ν * w)

theorem differentiable_sommerF (z ν : ℂ) : Differentiable ℂ (sommerF z ν) := by
  unfold sommerF; fun_prop

theorem continuous_sommerF (z ν : ℂ) : Continuous (sommerF z ν) :=
  (differentiable_sommerF z ν).continuous

/-- The two rectangles: the line `ℑw = ½π` equals the path `−R → 0 → πi → R + πi` minus the
vertical sides. -/
theorem sommerfeld_rect (z ν : ℂ) (R : ℝ) :
    ∫ x in (-R)..R, sommerF z ν (x + (π / 2 : ℝ) * I) =
      (∫ x in (-R)..0, sommerF z ν x) + I * (∫ y in (0 : ℝ)..π, sommerF z ν (y * I)) +
        (∫ x in (0 : ℝ)..R, sommerF z ν (x + (π : ℝ) * I)) -
        I * ((∫ y in (0 : ℝ)..(π / 2), sommerF z ν ((-R : ℝ) + y * I)) +
          ∫ y in (π / 2)..π, sommerF z ν (R + y * I)) := by
  have hd := differentiable_sommerF z ν
  have h1 := integral_boundary_rect_eq_zero_of_differentiableOn (sommerF z ν)
    ((-R : ℝ) : ℂ) (((π / 2 : ℝ) : ℂ) * I) hd.differentiableOn
  have h2 := integral_boundary_rect_eq_zero_of_differentiableOn (sommerF z ν)
    (((π / 2 : ℝ) : ℂ) * I) ((R : ℂ) + ((π : ℝ) : ℂ) * I) hd.differentiableOn
  simp only [ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, add_re, add_im, mul_zero,
    zero_mul, sub_zero, mul_one, add_zero, zero_add, ofReal_zero, smul_eq_mul] at h1 h2
  have hc : ∀ (c : ℂ), Continuous fun x : ℝ => sommerF z ν (x + c) := fun c =>
    (continuous_sommerF z ν).comp (continuous_ofReal.add continuous_const)
  have hcI : ∀ (c : ℂ), Continuous fun y : ℝ => sommerF z ν (c + y * I) := fun c =>
    (continuous_sommerF z ν).comp (continuous_const.add (continuous_ofReal.mul continuous_const))
  rw [← integral_add_adjacent_intervals (b := 0) ((hc _).intervalIntegrable _ _)
    ((hc _).intervalIntegrable _ _),
    ← integral_add_adjacent_intervals (f := fun y : ℝ => sommerF z ν (y * I)) (a := 0)
      (b := π / 2) (c := π)
      (((continuous_sommerF z ν).comp (continuous_ofReal.mul continuous_const)).intervalIntegrable
        _ _)
      (((continuous_sommerF z ν).comp (continuous_ofReal.mul continuous_const)).intervalIntegrable
        _ _)]
  linear_combination -h1 + h2


/-! ### The vertical sides -/

theorem norm_sommerF (z ν : ℂ) (x y : ℝ) :
    ‖sommerF z ν (x + y * I)‖ = Real.exp (z.re * Real.sinh x * Real.cos y -
      z.im * Real.cosh x * Real.sin y - ν.re * x + ν.im * y) := by
  rw [sommerF, Complex.norm_exp, Complex.sinh_add, sinh_mul_I, cosh_mul_I, ← ofReal_sinh,
    ← ofReal_cosh, ← ofReal_sin, ← ofReal_cos]
  congr 1
  simp only [sub_re, mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im, mul_im, add_im]
  ring

/-- The core integral `K(R) = ∫₀^{π/2} e^{−(a sinh R cos y + b cosh R sin y)} dy`. -/
noncomputable def sideK (a b R : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..(π / 2), Real.exp (-(a * Real.sinh R * Real.cos y + b * Real.cosh R * Real.sin y))

theorem cos_ge_jordan {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ π / 2) : 1 - 2 / π * y ≤ Real.cos y := by
  have := Real.mul_le_sin (x := π / 2 - y) (by linarith) (by linarith)
  rw [Real.sin_pi_div_two_sub] at this
  have hπ := Real.pi_pos
  calc 1 - 2 / π * y = 2 / π * (π / 2 - y) := by field_simp
    _ ≤ Real.cos y := this

/-- `K(R) ≤ π/(2a sinh R)` (Jordan's inequality). -/
theorem sideK_le_jordan {a b R : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hR : 0 < R) :
    sideK a b R ≤ π / (2 * (a * Real.sinh R)) := by
  set A := a * Real.sinh R
  have hA : 0 < A := mul_pos ha (Real.sinh_pos_iff.2 hR)
  have hπ := Real.pi_pos
  have hle : sideK a b R ≤ ∫ y in (0 : ℝ)..(π / 2), Real.exp (-A + 2 * A / π * y) := by
    refine integral_mono_on (by positivity) (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop) fun y hy => ?_
    apply Real.exp_le_exp.2
    have hc := cos_ge_jordan hy.1 hy.2
    have hs : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy.1 (by linarith [hy.2])
    have hch : 0 ≤ b * Real.cosh R * Real.sin y := by positivity
    have : A * (1 - 2 / π * y) ≤ A * Real.cos y := mul_le_mul_of_nonneg_left hc hA.le
    have e : -A + 2 * A / π * y = -(A * (1 - 2 / π * y)) := by ring
    rw [e]
    simp only [A] at this ⊢
    linarith
  have hcalc : ∫ y in (0 : ℝ)..(π / 2), Real.exp (-A + 2 * A / π * y) =
      π / (2 * A) * (1 - Real.exp (-A)) := by
    have hd : ∀ y ∈ uIcc (0 : ℝ) (π / 2), HasDerivAt (fun y => π / (2 * A) *
        Real.exp (-A + 2 * A / π * y)) (Real.exp (-A + 2 * A / π * y)) y := fun y _ => by
      have := ((((hasDerivAt_id y).const_mul (2 * A / π)).const_add (-A)).exp).const_mul
        (π / (2 * A))
      refine this.congr_deriv ?_
      simp only [id]
      field_simp
    rw [integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
    simp only [mul_zero, add_zero]
    rw [show -A + 2 * A / π * (π / 2) = 0 by field_simp; ring, Real.exp_zero]
    ring
  rw [hcalc] at hle
  calc sideK a b R ≤ π / (2 * A) * (1 - Real.exp (-A)) := hle
    _ ≤ π / (2 * A) * 1 := by gcongr; linarith [Real.exp_pos (-A)]
    _ = _ := mul_one _

/-- `K(R) ≤ (π/2) e^{−min(a,b) sinh R}`. -/
theorem sideK_le_min {a b R : ℝ} (ha : 0 < a) (hb : 0 < b) (hR : 0 ≤ R) :
    sideK a b R ≤ π / 2 * Real.exp (-(min a b * Real.sinh R)) := by
  have hπ := Real.pi_pos
  have hs0 : 0 ≤ Real.sinh R := Real.sinh_nonneg_iff.2 hR
  have hsc : Real.sinh R ≤ Real.cosh R := (Real.sinh_lt_cosh R).le
  have hle : sideK a b R ≤ ∫ _ in (0 : ℝ)..(π / 2), Real.exp (-(min a b * Real.sinh R)) := by
    refine integral_mono_on (by positivity) (by apply Continuous.intervalIntegrable; fun_prop)
      intervalIntegrable_const fun y hy => ?_
    apply Real.exp_le_exp.2
    have hc : 0 ≤ Real.cos y := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [hy.1]) hy.2
    have hs : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy.1 (by linarith [hy.2])
    have hcs : 1 ≤ Real.cos y + Real.sin y := by
      have h2 := Real.sin_sq_add_cos_sq y
      have hc1 := Real.cos_le_one y
      have hs1 := Real.sin_le_one y
      nlinarith
    have hm1 := min_le_left a b
    have hm2 := min_le_right a b
    have hm0 : 0 < min a b := lt_min ha hb
    nlinarith [mul_nonneg hs0 hc, mul_nonneg hs0 hs, mul_nonneg (sub_nonneg.2 hsc) hs,
      mul_nonneg hm0.le hs0]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
  exact hle

/-- The left side `∫₀^{π/2} f(−R + iy) dy`, bounded by `e^{|ℜν|R + |ℑν|π} K(R)`. -/
theorem norm_sideL_le (z ν : ℂ) (R : ℝ) (hR : 0 ≤ R) :
    ‖∫ y in (0 : ℝ)..(π / 2), sommerF z ν ((-R : ℝ) + y * I)‖ ≤
      Real.exp (|ν.re| * R + |ν.im| * π) * sideK z.re z.im R := by
  have hπ := Real.pi_pos
  rw [sideK, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le (by positivity) (Eventually.of_forall
    fun y hy => ?_) (by apply Continuous.intervalIntegrable; fun_prop)
  rw [norm_sommerF, ← Real.exp_add]
  apply Real.exp_le_exp.2
  rw [Real.sinh_neg, Real.cosh_neg]
  have h1 := le_abs_self ν.re
  have h2 : ν.im * y ≤ |ν.im| * π := by
    have hyπ : y ≤ π := by linarith [hy.2]
    calc ν.im * y ≤ |ν.im| * y := mul_le_mul_of_nonneg_right (le_abs_self _) hy.1.le
      _ ≤ |ν.im| * π := mul_le_mul_of_nonneg_left hyπ (abs_nonneg _)
  nlinarith

/-- The right side `∫_{π/2}^π f(R + iy) dy`, bounded by `e^{|ℜν|R + |ℑν|π} K(R)`. -/
theorem norm_sideR_le (z ν : ℂ) (R : ℝ) (hR : 0 ≤ R) :
    ‖∫ y in (π / 2)..π, sommerF z ν (R + y * I)‖ ≤
      Real.exp (|ν.re| * R + |ν.im| * π) * sideK z.re z.im R := by
  have hπ := Real.pi_pos
  have e := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := π / 2)
    (fun y : ℝ => sommerF z ν (R + y * I)) π
  rw [sub_zero, show π - π / 2 = π / 2 by ring] at e
  rw [← e, sideK, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le (by positivity) (Eventually.of_forall
    fun y hy => ?_) (by apply Continuous.intervalIntegrable; fun_prop)
  rw [show ((R : ℂ) + ((π - y : ℝ) : ℂ) * I) = ((R : ℝ) : ℂ) + ((π - y : ℝ) : ℂ) * I from rfl,
    norm_sommerF, ← Real.exp_add, Real.cos_pi_sub, Real.sin_pi_sub]
  apply Real.exp_le_exp.2
  have h1 := neg_abs_le ν.re
  have h2 : ν.im * (π - y) ≤ |ν.im| * π := by
    have := neg_abs_le ν.im
    have h3 : 0 ≤ π - y := by linarith [hy.2]
    have h4 : π - y ≤ π := by linarith [hy.1]
    nlinarith [abs_nonneg ν.im, le_abs_self ν.im]
  nlinarith


/-! ### The limit `R → ∞` -/

theorem sinh_ge_exp_div_four {R : ℝ} (hR : 1 ≤ R) : Real.exp R / 4 ≤ Real.sinh R := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-R) ≤ Real.exp R / 2 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos R)]
    have : 2 ≤ Real.exp R * Real.exp R := by
      rw [← Real.exp_add]
      have := Real.add_one_le_exp (R + R); linarith
    linarith
  linarith

/-- The vertical sides vanish as `R → ∞` when `ℑz > 0`, or when `|ℜν| < 1` (`ℜz > 0`, `ℑz ≥ 0`). -/
theorem tendsto_sides (z ν : ℂ) (ha : 0 < z.re) (hb : 0 ≤ z.im) (h : 0 < z.im ∨ |ν.re| < 1) :
    Tendsto (fun R : ℝ => (∫ y in (0 : ℝ)..(π / 2), sommerF z ν ((-R : ℝ) + y * I)) +
      ∫ y in (π / 2)..π, sommerF z ν (R + y * I)) atTop (𝓝 0) := by
  have hπ := Real.pi_pos
  set c := |ν.re|
  set d := |ν.im| * π
  have hbound : ∀ R : ℝ, 0 ≤ R → ‖(∫ y in (0 : ℝ)..(π / 2), sommerF z ν ((-R : ℝ) + y * I)) +
      ∫ y in (π / 2)..π, sommerF z ν (R + y * I)‖ ≤
      2 * Real.exp d * (Real.exp (c * R) * sideK z.re z.im R) := fun R hR => by
    refine (norm_add_le _ _).trans ?_
    have h1 := norm_sideL_le z ν R hR
    have h2 := norm_sideR_le z ν R hR
    rw [show c * R + d = c * R + d from rfl] at h1
    rw [Real.exp_add] at h1 h2
    linarith
  rcases h with hb' | hν
  · set m := min z.re z.im
    have hm : 0 < m := lt_min ha hb'
    obtain ⟨K, hK⟩ := exp_mul_sub_sinh_le c hm
    refine squeeze_zero_norm' (a := fun R => 2 * Real.exp d * (π / 2 * (K * Real.exp (-R)))) ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with R hR
      refine (hbound R hR).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      calc Real.exp (c * R) * sideK z.re z.im R
          ≤ Real.exp (c * R) * (π / 2 * Real.exp (-(m * Real.sinh R))) := by
            gcongr; exact sideK_le_min ha hb' hR
        _ = π / 2 * Real.exp (c * R - m * Real.sinh R) := by
            rw [show c * R - m * Real.sinh R = c * R + -(m * Real.sinh R) by ring, Real.exp_add]
            ring
        _ ≤ π / 2 * (K * Real.exp (-R)) := by gcongr; exact hK R hR
    · have := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul K).const_mul (π / 2) |>.const_mul
        (2 * Real.exp d)
      simpa using this
  · have hc1 : 0 < 1 - c := by linarith
    refine squeeze_zero_norm'
      (a := fun R => 2 * Real.exp d * (2 * π / z.re * Real.exp (-((1 - c) * R)))) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with R hR
      refine (hbound R (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hs := sinh_ge_exp_div_four hR
      have hsp : 0 < Real.sinh R := Real.sinh_pos_iff.2 (by linarith)
      calc Real.exp (c * R) * sideK z.re z.im R
          ≤ Real.exp (c * R) * (π / (2 * (z.re * Real.sinh R))) := by
            gcongr; exact sideK_le_jordan ha hb (by linarith)
        _ ≤ Real.exp (c * R) * (π / (2 * (z.re * (Real.exp R / 4)))) := by gcongr
        _ = 2 * π / z.re * Real.exp (-((1 - c) * R)) := by
            rw [show -((1 - c) * R) = c * R + -R by ring, Real.exp_add, Real.exp_neg]
            field_simp
            norm_num
    · have h1 : Tendsto (fun R : ℝ => (1 - c) * R) atTop atTop :=
        tendsto_id.const_mul_atTop hc1
      have := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (2 * π / z.re)).const_mul
        (2 * Real.exp d)
      simpa [Function.comp] using this


/-! ### The pieces -/

theorem sommerF_neg (z ν : ℂ) (t : ℝ) :
    sommerF z ν ((-t : ℝ) : ℂ) = cexp (-(z * Real.sinh t) - -ν * t) := by
  rw [sommerF, ofReal_neg, Complex.sinh_neg, ← ofReal_sinh]; ring_nf

theorem sommerF_add_pi (z ν : ℂ) (x : ℝ) :
    sommerF z ν (x + (π : ℝ) * I) = cexp (-(ν * π * I)) * cexp (-(z * Real.sinh x) - ν * x) := by
  rw [sommerF, Complex.sinh_add, sinh_mul_I, cosh_mul_I, ← ofReal_sin, ← ofReal_cos,
    Real.sin_pi, Real.cos_pi, ← Complex.exp_add, ← ofReal_sinh]
  congr 1; push_cast; ring

theorem sommerF_mul_I (z ν : ℂ) (y : ℝ) :
    sommerF z ν (y * I) = cexp (I * (z * Real.sin y - ν * y)) := by
  rw [sommerF, sinh_mul_I, ← ofReal_sin]; congr 1; ring

theorem sommerF_add_pi_div_two (z ν : ℂ) (x : ℝ) :
    sommerF z ν (x + (π / 2 : ℝ) * I) =
      cexp (-(ν * π * I / 2)) * cexp (I * z * Real.cosh x - ν * x) := by
  rw [sommerF, Complex.sinh_add, sinh_mul_I, cosh_mul_I, ← ofReal_sin, ← ofReal_cos,
    Real.sin_pi_div_two, Real.cos_pi_div_two, ← Complex.exp_add, ← ofReal_cosh]
  congr 1; push_cast; ring

/-- From 10.9.6–10.9.7 (`ℜz > 0`): `πi H^{(1)}_ν(z) = T_{−ν} + i ∫₀^π e^{i(z sin θ − νθ)} dθ
+ e^{−νπi} T_ν` (DLMF 10.9.18 along `−∞ → 0 → πi → ∞ + πi`). -/
theorem pi_I_mul_hankelH1 (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    π * I * hankelH1 ν z = schlafliT z (-ν) +
      I * (∫ θ in (0 : ℝ)..π, cexp (I * (z * Real.sin θ - ν * θ))) +
        cexp (-(ν * π * I)) * schlafliT z ν := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hE : ∫ θ in (0 : ℝ)..π, cexp (I * (z * Real.sin θ - ν * θ)) =
      (∫ θ in (0 : ℝ)..π, cos (z * Real.sin θ - ν * θ)) + I * schlafliS z ν := by
    rw [schlafliS, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [show I * (z * Real.sin θ - ν * θ) = (z * Real.sin θ - ν * θ) * I by ring,
      Complex.exp_mul_I]
    ring
  rw [hankelH1, dlmf_10_9_6 ν hz, dlmf_10_9_7 ν hz, integral_schlafliY_eq hz, hE,
    show -(ν * π * I) = (-(ν * π)) * I by ring, Complex.exp_mul_I, Complex.cos_neg,
    Complex.sin_neg]
  simp only [schlafliS, schlafliT]
  field_simp
  ring_nf
  rw [I_sq]; ring

/-- **The truncated Hankel integral**: for `ℜz > 0`, `ℑz ≥ 0` and (`ℑz > 0` or `|ℜν| < 1`),
`∫_{−R}^{R} e^{iz cosh t − νt} dt → πi e^{νπi/2} H^{(1)}_ν(z)` as `R → ∞`. -/
theorem tendsto_integral_hankelH1 (ν : ℂ) {z : ℂ} (ha : 0 < z.re) (hb : 0 ≤ z.im)
    (h : 0 < z.im ∨ |ν.re| < 1) :
    Tendsto (fun R : ℝ => ∫ t in (-R)..R, cexp (I * z * Real.cosh t - ν * t)) atTop
      (𝓝 (π * I * cexp (ν * π * I / 2) * hankelH1 ν z)) := by
  -- the three pieces of the Sommerfeld path
  have hA : Tendsto (fun R : ℝ => ∫ x in (-R)..0, sommerF z ν x) atTop (𝓝 (schlafliT z (-ν))) := by
    have e : ∀ R : ℝ, ∫ x in (-R)..0, sommerF z ν x =
        ∫ t in (0 : ℝ)..R, cexp (-(z * Real.sinh t) - -ν * t) := fun R => by
      have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R)
        (fun x : ℝ => sommerF z ν x)
      rw [neg_zero] at this
      rw [← this]
      exact intervalIntegral.integral_congr fun t _ => by
        rw [← sommerF_neg]
    simp_rw [e]
    exact intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_schlafliT ha (-ν)) tendsto_id
  have hB : Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, sommerF z ν (x + (π : ℝ) * I)) atTop
      (𝓝 (cexp (-(ν * π * I)) * schlafliT z ν)) := by
    simp_rw [sommerF_add_pi, intervalIntegral.integral_const_mul]
    exact (intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_schlafliT ha ν)
      tendsto_id).const_mul _
  have hS := tendsto_sides z ν ha hb h
  have hlim := ((hA.add (tendsto_const_nhds (x := I * ∫ y in (0 : ℝ)..π, sommerF z ν (y * I)))).add
    hB).sub (hS.const_mul I)
  rw [mul_zero, sub_zero] at hlim
  have hline : Tendsto (fun R : ℝ => ∫ x in (-R)..R, sommerF z ν (x + (π / 2 : ℝ) * I)) atTop
      (𝓝 (π * I * hankelH1 ν z)) := by
    have hP : ∫ y in (0 : ℝ)..π, sommerF z ν (y * I) =
        ∫ θ in (0 : ℝ)..π, cexp (I * (z * Real.sin θ - ν * θ)) :=
      intervalIntegral.integral_congr fun y _ => sommerF_mul_I z ν y
    rw [pi_I_mul_hankelH1 ν ha, ← hP]
    exact hlim.congr' (Eventually.of_forall fun R => (sommerfeld_rect z ν R).symm)
  have he : ∀ R : ℝ, ∫ t in (-R)..R, cexp (I * z * Real.cosh t - ν * t) =
      cexp (ν * π * I / 2) * ∫ x in (-R)..R, sommerF z ν (x + (π / 2 : ℝ) * I) := fun R => by
    simp_rw [sommerF_add_pi_div_two, intervalIntegral.integral_const_mul, ← mul_assoc,
      ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  simp_rw [he]
  have := hline.const_mul (cexp (ν * π * I / 2))
  rw [show cexp (ν * π * I / 2) * (π * I * hankelH1 ν z) =
    π * I * cexp (ν * π * I / 2) * hankelH1 ν z by ring] at this
  exact this


/-! ### 10.9.10 on the upper half-plane -/

theorem integrable_exp_abs_sub_sinh_abs (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Integrable fun t : ℝ => Real.exp (c * |t| - ε * Real.sinh |t|) := by
  set g : ℝ → ℝ := (Ici 0).indicator fun t => Real.exp (c * t - ε * Real.sinh t)
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ici).2
    ((integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).2 (integrableOn_exp_mul_sub_sinh c hε))
  refine (hg.add hg.comp_neg).mono'
    ((by fun_prop : Continuous fun t : ℝ => Real.exp (c * |t| - ε * Real.sinh |t|)).aestronglyMeasurable)
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h0 : ∀ u : ℝ, 0 ≤ g u := fun u => by
    simp only [g]; exact indicator_nonneg (fun _ _ => (Real.exp_pos _).le) u
  rcases le_total 0 t with ht | ht
  · have : g t = Real.exp (c * |t| - ε * Real.sinh |t|) := by
      simp only [g, indicator_of_mem (show t ∈ Ici 0 from ht), abs_of_nonneg ht]
    simp only [Pi.add_apply]; linarith [h0 (-t)]
  · have : g (-t) = Real.exp (c * |t| - ε * Real.sinh |t|) := by
      simp only [g, indicator_of_mem (show -t ∈ Ici 0 by simp; linarith), abs_of_nonpos ht]
    simp only [Pi.add_apply]; linarith [h0 t]

theorem norm_cexp_hankel (z ν : ℂ) (t : ℝ) :
    ‖cexp (I * z * Real.cosh t - ν * t)‖ = Real.exp (-(z.im * Real.cosh t) - ν.re * t) := by
  rw [Complex.norm_exp]; congr 1
  simp only [sub_re, mul_re, I_re, I_im, ofReal_re, ofReal_im]; ring

theorem norm_cexp_hankel_le (z ν : ℂ) {ε : ℝ} (hε : ε ≤ z.im) (hε0 : 0 ≤ ε) (t : ℝ) :
    ‖cexp (I * z * Real.cosh t - ν * t)‖ ≤ Real.exp (|ν.re| * |t| - ε * Real.sinh |t|) := by
  rw [norm_cexp_hankel]
  apply Real.exp_le_exp.2
  have h1 : Real.sinh |t| ≤ Real.cosh t := by
    rw [← Real.cosh_abs]; exact (Real.sinh_lt_cosh _).le
  have h2 : -(ν.re * t) ≤ |ν.re| * |t| := by
    rw [← abs_mul]; exact neg_le_abs _
  have h3 : 0 ≤ Real.sinh |t| := Real.sinh_nonneg_iff.2 (abs_nonneg t)
  nlinarith [mul_le_mul hε h1 h3 (by linarith)]

theorem integrable_hankel (ν : ℂ) {z : ℂ} (hz : 0 < z.im) :
    Integrable fun t : ℝ => cexp (I * z * Real.cosh t - ν * t) :=
  (integrable_exp_abs_sub_sinh_abs |ν.re| hz).mono'
    ((by fun_prop : Continuous fun t : ℝ => cexp (I * z * Real.cosh t - ν * t)).aestronglyMeasurable)
    (Eventually.of_forall fun t => norm_cexp_hankel_le z ν le_rfl hz.le t)

/-- `z ↦ ∫_{−∞}^{∞} e^{iz cosh t − νt} dt` is holomorphic on `ℑz > 0`. -/
theorem differentiableOn_hankelInt (ν : ℂ) :
    DifferentiableOn ℂ (fun z => ∫ t : ℝ, cexp (I * z * Real.cosh t - ν * t)) {z | 0 < z.im} := by
  intro z₀ hz₀
  have hz₀' : 0 < z₀.im := hz₀
  set ε := z₀.im / 2
  have hε : 0 < ε := by positivity
  have him : ∀ z ∈ Metric.ball z₀ ε, ε < z.im := fun z hz => by
    have := (Complex.abs_im_le_norm (z - z₀)).trans_lt (by rwa [← dist_eq_norm])
    rw [sub_im, abs_lt] at this; simp only [ε] at this ⊢; linarith [this.1]
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun z t => cexp (I * z * Real.cosh t - ν * t))
    (F' := fun z t => I * Real.cosh t * cexp (I * z * Real.cosh t - ν * t))
    (bound := fun t => Real.exp ((|ν.re| + 1) * |t| - ε * Real.sinh |t|))
    (Metric.ball_mem_nhds z₀ hε)
    (Eventually.of_forall fun z => (by fun_prop : Continuous fun t : ℝ =>
      cexp (I * z * Real.cosh t - ν * t)).aestronglyMeasurable)
    (integrable_hankel ν hz₀')
    ((by fun_prop : Continuous fun t : ℝ =>
      I * Real.cosh t * cexp (I * z₀ * Real.cosh t - ν * t)).aestronglyMeasurable)
    (Eventually.of_forall fun t z hz => by
      rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.cosh_pos t)]
      have hb := norm_cexp_hankel_le z ν (him z hz).le hε.le t
      have hc : Real.cosh t ≤ Real.exp |t| := by
        rw [← Real.cosh_abs, Real.cosh_eq]
        linarith [Real.exp_le_exp.2 (show -|t| ≤ |t| by linarith [abs_nonneg t])]
      calc Real.cosh t * ‖cexp (I * z * Real.cosh t - ν * t)‖
          ≤ Real.exp |t| * Real.exp (|ν.re| * |t| - ε * Real.sinh |t|) :=
            mul_le_mul hc hb (norm_nonneg _) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; ring_nf)
    (integrable_exp_abs_sub_sinh_abs _ hε)
    (Eventually.of_forall fun t z _ => by
      have := ((((hasDerivAt_id z).const_mul I).mul_const (Real.cosh t : ℂ)).sub_const
        (ν * t)).cexp
      exact this.congr_deriv (by simp [id]; ring))
  exact hd.2.differentiableAt.differentiableWithinAt

theorem analyticOnNhd_hankelH1 (ν : ℂ) : AnalyticOnNhd ℂ (hankelH1 ν) slitPlane :=
  (isODESolution_hankelH1 ν).analyticOnNhd isOpen_slitPlane

/-- **DLMF 10.9.10**: for `0 < ph z < π`,
`H^{(1)}_ν(z) = e^{−νπi/2}/(πi) ∫_{−∞}^{∞} e^{iz cosh t − νt} dt`. -/
theorem dlmf_10_9_10 (ν : ℂ) {z : ℂ} (hz : 0 < z.im) :
    hankelH1 ν z = cexp (-(ν * π * I / 2)) / (π * I) *
      ∫ t : ℝ, cexp (I * z * Real.cosh t - ν * t) := by
  have hπI : (π * I : ℂ) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  -- the first quadrant
  have hQ : ∀ w : ℂ, 0 < w.re → 0 < w.im → hankelH1 ν w = cexp (-(ν * π * I / 2)) / (π * I) *
      ∫ t : ℝ, cexp (I * w * Real.cosh t - ν * t) := fun w hre him => by
    have h1 := tendsto_integral_hankelH1 ν hre him.le (Or.inl him)
    have h2 := intervalIntegral_tendsto_integral (integrable_hankel ν him)
      (tendsto_neg_atTop_atBot) tendsto_id
    have h := tendsto_nhds_unique h2 h1
    rw [h]
    field_simp
    rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  set U : Set ℂ := {w | 0 < w.im}
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_im
  have hUc : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  have hf : AnalyticOnNhd ℂ (hankelH1 ν) U := fun w hw =>
    analyticOnNhd_hankelH1 ν w (by rw [mem_slitPlane_iff]; right; exact (ne_of_gt hw))
  have hg : AnalyticOnNhd ℂ (fun w => cexp (-(ν * π * I / 2)) / (π * I) *
      ∫ t : ℝ, cexp (I * w * Real.cosh t - ν * t)) U :=
    ((differentiableOn_hankelInt ν).const_mul _).analyticOnNhd hUo
  have h0 : (1 + I : ℂ) ∈ U := by simp [U]
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg hUc h0 ?_ hz
  have hopen : IsOpen {w : ℂ | 0 < w.re ∧ 0 < w.im} :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const continuous_im)
  filter_upwards [hopen.mem_nhds (show (1 + I : ℂ) ∈ {w : ℂ | 0 < w.re ∧ 0 < w.im} by simp)]
    with w hw
  exact hQ w hw.1 hw.2


/-! ### Conjugation, 10.9.11 -/

open ComplexConjugate in
/-- `Y_{ν̄}(z̄) = conj Y_ν(z)` off the negative real axis (any complex `ν`). -/
theorem besselY_conj_general (ν : ℂ) {z : ℂ} (hz : z.arg ≠ π) (hz0 : z ≠ 0) :
    besselY (conj ν) (conj z) = conj (besselY ν z) := by
  by_cases hi : ∃ n : ℤ, ν = n
  · obtain ⟨n, rfl⟩ := hi
    have := besselY_conj hz hz0 (n : ℝ)
    push_cast at this
    rw [map_intCast]; exact this
  · push Not at hi
    have hi' : ∀ n : ℤ, conj ν ≠ n := fun n h => hi n (by
      rw [← conj_conj ν, h, map_intCast])
    have hp : conj ν * π = conj (ν * π) := by rw [map_mul, conj_ofReal]
    rw [dlmf_10_2_3 hi', dlmf_10_2_3 hi, besselJ_conj hz, ← map_neg, besselJ_conj hz, hp,
      cos_conj, sin_conj]
    simp only [map_div₀, map_sub, map_mul]

open ComplexConjugate in
theorem hankelH1_conj_general (ν : ℂ) {z : ℂ} (hz : z.arg ≠ π) (hz0 : z ≠ 0) :
    hankelH1 (conj ν) (conj z) = conj (hankelH2 ν z) := by
  rw [hankelH1, hankelH2, besselJ_conj hz, besselY_conj_general ν hz hz0, map_sub, map_mul,
    conj_I]
  ring

theorem arg_ne_pi_of_im_ne {z : ℂ} (h : z.im ≠ 0) : z.arg ≠ π := fun ha =>
  h (arg_eq_pi_iff.1 ha).2

open ComplexConjugate in
/-- **DLMF 10.9.11**: for `−π < ph z < 0`,
`H^{(2)}_ν(z) = −e^{νπi/2}/(πi) ∫_{−∞}^{∞} e^{−iz cosh t − νt} dt`. -/
theorem dlmf_10_9_11 (ν : ℂ) {z : ℂ} (hz : z.im < 0) :
    hankelH2 ν z = -(cexp (ν * π * I / 2) / (π * I)) *
      ∫ t : ℝ, cexp (-(I * z * Real.cosh t) - ν * t) := by
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_im] at hz; exact lt_irrefl 0 hz
  have h := dlmf_10_9_10 (conj ν) (z := conj z) (by rw [conj_im]; linarith)
  rw [hankelH1_conj_general ν (arg_ne_pi_of_im_ne hz.ne) hz0] at h
  have h2 := congrArg conj h
  rw [conj_conj] at h2
  rw [h2, map_mul, map_div₀, ← integral_conj, ← Complex.exp_conj, map_mul, conj_I, conj_ofReal]
  simp only [map_neg, map_div₀, map_mul, conj_conj, conj_I, conj_ofReal, map_ofNat]
  have e : ∀ t : ℝ, conj (cexp (I * conj z * Real.cosh t - conj ν * t)) =
      cexp (-(I * z * Real.cosh t) - ν * t) := fun t => by
    rw [← Complex.exp_conj]; congr 1
    simp only [map_sub, map_mul, conj_I, conj_conj, conj_ofReal]; ring
  simp_rw [e]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp

/-! ### Mehler–Sonine: 10.9.8, 10.9.9 -/

open ComplexConjugate in
/-- The truncated integral for `H^{(2)}`: for `x > 0`, `|ℜν| < 1`,
`∫_{−R}^{R} e^{−ix cosh t − νt} dt → −πi e^{−νπi/2} H^{(2)}_ν(x)`. -/
theorem tendsto_integral_hankelH2_real (ν : ℂ) {x : ℝ} (hx : 0 < x) (hν : |ν.re| < 1) :
    Tendsto (fun R : ℝ => ∫ t in (-R)..R, cexp (-(I * x * Real.cosh t) - ν * t)) atTop
      (𝓝 (-(π * I) * cexp (-(ν * π * I / 2)) * hankelH2 ν x)) := by
  have h := tendsto_integral_hankelH1 (conj ν) (z := x) (by simpa using hx) (by simp)
    (Or.inr (by simpa using hν))
  have h2 := (Complex.continuous_conj.tendsto _).comp h
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have harg : (x : ℂ).arg ≠ π := by
    rw [arg_ofReal_of_nonneg hx.le]; exact Real.pi_ne_zero.symm
  have hH : hankelH1 (conj ν) x = conj (hankelH2 ν x) := by
    have := hankelH1_conj_general ν harg hx0
    rwa [conj_ofReal] at this
  rw [hH] at h2
  have e : ∀ R : ℝ, conj (∫ t in (-R)..R, cexp (I * x * Real.cosh t - conj ν * t)) =
      ∫ t in (-R)..R, cexp (-(I * x * Real.cosh t) - ν * t) := fun R => by
    rw [← intervalIntegral_conj']
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [← Complex.exp_conj]; congr 1
    simp only [map_sub, map_mul, conj_I, conj_conj, conj_ofReal]; ring
  refine (h2.congr fun R => e R).trans ?_
  simp only [map_mul, conj_conj, conj_I, conj_ofReal, ← Complex.exp_conj,
    map_div₀, map_ofNat]
  apply le_of_eq; congr 1; ring_nf


/-- Folding an even factor: `∫_{−R}^{R} F(t) e^{−νt} dt = 2 ∫₀^R F(t) cosh(νt) dt`. -/
theorem intervalIntegral_even_mul_cexp (F : ℝ → ℂ) (hF : Continuous F) (hev : ∀ t, F (-t) = F t)
    (ν : ℂ) (R : ℝ) :
    ∫ t in (-R)..R, F t * cexp (-(ν * t)) = 2 * ∫ t in (0 : ℝ)..R, F t * Complex.cosh (ν * t) := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => F t * cexp (-(ν * t))) volume a b :=
    fun a b => by apply Continuous.intervalIntegrable; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-R) 0) (hi 0 R)]
  have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R)
    (fun t : ℝ => F t * cexp (-(ν * t)))
  rw [neg_zero] at hneg
  rw [← hneg, ← intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (hi 0 R), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [hev, ← mul_assoc, mul_comm 2 (F t), mul_assoc, Complex.two_cosh]
  push_cast; ring_nf

theorem sin_mul_exp_split (ν x ch t : ℂ) :
    Complex.sin (x * ch - ν * π / 2) * cexp (-(ν * t)) =
      I / 2 * (cexp (ν * π * I / 2) * cexp (-(I * x * ch) - ν * t) -
        cexp (-(ν * π * I / 2)) * cexp (I * x * ch - ν * t)) := by
  rw [Complex.sin, ← Complex.exp_add, ← Complex.exp_add,
    show ν * π * I / 2 + (-(I * x * ch) - ν * t) = -(x * ch - ν * π / 2) * I + -(ν * t) by ring,
    show -(ν * π * I / 2) + (I * x * ch - ν * t) = (x * ch - ν * π / 2) * I + -(ν * t) by ring,
    Complex.exp_add, Complex.exp_add]
  ring

theorem cos_mul_exp_split (ν x ch t : ℂ) :
    Complex.cos (x * ch - ν * π / 2) * cexp (-(ν * t)) =
      1 / 2 * (cexp (ν * π * I / 2) * cexp (-(I * x * ch) - ν * t) +
        cexp (-(ν * π * I / 2)) * cexp (I * x * ch - ν * t)) := by
  rw [Complex.cos, ← Complex.exp_add, ← Complex.exp_add,
    show ν * π * I / 2 + (-(I * x * ch) - ν * t) = -(x * ch - ν * π / 2) * I + -(ν * t) by ring,
    show -(ν * π * I / 2) + (I * x * ch - ν * t) = (x * ch - ν * π / 2) * I + -(ν * t) by ring,
    Complex.exp_add, Complex.exp_add]
  ring

/-- The two truncated Hankel integrals at `x > 0`, `|ℜν| < 1`. -/
theorem tendsto_hankel_pair (ν : ℂ) {x : ℝ} (hx : 0 < x) (hν : |ν.re| < 1) :
    Tendsto (fun R : ℝ => (∫ t in (-R)..R, cexp (I * x * Real.cosh t - ν * t),
      ∫ t in (-R)..R, cexp (-(I * x * Real.cosh t) - ν * t))) atTop
      (𝓝 (π * I * cexp (ν * π * I / 2) * hankelH1 ν x,
        -(π * I) * cexp (-(ν * π * I / 2)) * hankelH2 ν x)) :=
  (tendsto_integral_hankelH1 ν (z := x) (by simpa using hx) (by simp) (Or.inr hν)).prodMk_nhds
    (tendsto_integral_hankelH2_real ν hx hν)

/-- The combination `(2/π)∫₀^R φ(x cosh t − νπ/2) cosh(νt) dt` in terms of the two Hankel
integrals. -/
theorem mehler_split (ν : ℂ) (x R : ℝ) (φ : ℂ → ℂ) (hφ : Continuous φ) (c₁ c₂ : ℂ)
    (hsplit : ∀ t : ℝ, φ (x * Real.cosh t - ν * π / 2) * cexp (-(ν * t)) =
      c₁ * (cexp (ν * π * I / 2) * cexp (-(I * x * Real.cosh t) - ν * t)) +
        c₂ * (cexp (-(ν * π * I / 2)) * cexp (I * x * Real.cosh t - ν * t))) :
    2 / π * ∫ t in (0 : ℝ)..R, φ (x * Real.cosh t - ν * π / 2) * Complex.cosh (ν * t) =
      1 / π * (c₁ * cexp (ν * π * I / 2) * ∫ t in (-R)..R, cexp (-(I * x * Real.cosh t) - ν * t)) +
        1 / π * (c₂ * cexp (-(ν * π * I / 2)) * ∫ t in (-R)..R, cexp (I * x * Real.cosh t - ν * t)) := by
  have he := intervalIntegral_even_mul_cexp (fun t : ℝ => φ (x * Real.cosh t - ν * π / 2))
    (by fun_prop) (fun t => by rw [Real.cosh_neg]) ν R
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have e2 : 2 / π * ∫ t in (0 : ℝ)..R, φ (x * Real.cosh t - ν * π / 2) * Complex.cosh (ν * t) =
      1 / π * ∫ t in (-R)..R, φ (x * Real.cosh t - ν * π / 2) * cexp (-(ν * t)) := by
    rw [he]; field_simp
  rw [e2, intervalIntegral.integral_congr (fun t _ => hsplit t), intervalIntegral.integral_add
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring

/-- **DLMF 10.9.8** (Mehler–Sonine, first line): for `|ℜν| < 1`, `x > 0`,
`J_ν(x) = (2/π) ∫₀^∞ sin(x cosh t − ½νπ) cosh(νt) dt` (an improper integral). -/
theorem dlmf_10_9_8_J (ν : ℂ) {x : ℝ} (hx : 0 < x) (hν : |ν.re| < 1) :
    Tendsto (fun R : ℝ => 2 / π * ∫ t in (0 : ℝ)..R,
      Complex.sin (x * Real.cosh t - ν * π / 2) * Complex.cosh (ν * t)) atTop
      (𝓝 (besselJ ν x)) := by
  have hs := fun R => mehler_split ν x R Complex.sin Complex.continuous_sin (I / 2) (-(I / 2))
    (fun t => by rw [sin_mul_exp_split]; ring)
  simp_rw [hs]
  have h1 := tendsto_integral_hankelH1 ν (z := x) (by simpa using hx) (by simp) (Or.inr hν)
  have h2 := tendsto_integral_hankelH2_real ν hx hν
  have := (h2.const_mul (1 / π * (I / 2 * cexp (ν * π * I / 2)))).add
    (h1.const_mul (1 / π * (-(I / 2) * cexp (-(ν * π * I / 2)))))
  convert this using 1
  · funext R; ring
  · have hee : cexp (ν * π * I / 2) * cexp (-(ν * π * I / 2)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [hankelH1, hankelH2]
    congr 1
    generalize cexp (ν * π * I / 2) = e at hee ⊢
    generalize cexp (-(ν * π * I / 2)) = e' at hee ⊢
    field_simp
    linear_combination (-2 * besselJ ν x) * hee + (2 * e * e' * besselJ ν x) * I_sq


/-- **DLMF 10.9.8** (Mehler–Sonine, second line): for `|ℜν| < 1`, `x > 0`,
`Y_ν(x) = −(2/π) ∫₀^∞ cos(x cosh t − ½νπ) cosh(νt) dt` (an improper integral). -/
theorem dlmf_10_9_8_Y (ν : ℂ) {x : ℝ} (hx : 0 < x) (hν : |ν.re| < 1) :
    Tendsto (fun R : ℝ => -(2 / π * ∫ t in (0 : ℝ)..R,
      Complex.cos (x * Real.cosh t - ν * π / 2) * Complex.cosh (ν * t))) atTop
      (𝓝 (besselY ν x)) := by
  have hs := fun R => mehler_split ν x R Complex.cos Complex.continuous_cos (1 / 2) (1 / 2)
    (fun t => by rw [cos_mul_exp_split]; ring)
  simp_rw [hs]
  have h1 := tendsto_integral_hankelH1 ν (z := x) (by simpa using hx) (by simp) (Or.inr hν)
  have h2 := tendsto_integral_hankelH2_real ν hx hν
  have := ((h2.const_mul (1 / π * (1 / 2 * cexp (ν * π * I / 2)))).add
    (h1.const_mul (1 / π * (1 / 2 * cexp (-(ν * π * I / 2)))))).neg
  convert this using 1
  · funext R; ring
  · have hee : cexp (ν * π * I / 2) * cexp (-(ν * π * I / 2)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [hankelH1, hankelH2]
    congr 1
    generalize cexp (ν * π * I / 2) = e at hee ⊢
    generalize cexp (-(ν * π * I / 2)) = e' at hee ⊢
    field_simp
    linear_combination (-2 * besselY ν x) * hee + (2 * e * e' * besselY ν x) * I_sq


/-- **DLMF 10.9.9**, first line: `J₀(x) = (2/π) ∫₀^∞ sin(x cosh t) dt`, `x > 0`. -/
theorem dlmf_10_9_9_J {x : ℝ} (hx : 0 < x) :
    Tendsto (fun R : ℝ => 2 / π * ∫ t in (0 : ℝ)..R, Complex.sin (x * Real.cosh t)) atTop
      (𝓝 (besselJ 0 x)) := by
  have := dlmf_10_9_8_J 0 hx (by simp)
  simpa using this

/-- **DLMF 10.9.9**, second line: `Y₀(x) = −(2/π) ∫₀^∞ cos(x cosh t) dt`, `x > 0`. -/
theorem dlmf_10_9_9_Y {x : ℝ} (hx : 0 < x) :
    Tendsto (fun R : ℝ => -(2 / π * ∫ t in (0 : ℝ)..R, Complex.cos (x * Real.cosh t))) atTop
      (𝓝 (besselY 0 x)) := by
  have := dlmf_10_9_8_Y 0 hx (by simp)
  simpa using this


/-! ### 10.9.15–10.9.16: the `ζ`-generalized Hankel integrals -/

/-- 10.9.10 solved for the integral (`ℑz > 0`). -/
theorem integral_hankel_eq (ν : ℂ) {z : ℂ} (hz : 0 < z.im) :
    ∫ t : ℝ, cexp (I * z * Real.cosh t - ν * t) = π * I * cexp (ν * π * I / 2) * hankelH1 ν z := by
  have hπI : (π * I : ℂ) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  have hee : cexp (ν * π * I / 2) * cexp (-(ν * π * I / 2)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [dlmf_10_9_10 ν hz, ← mul_assoc, show π * I * cexp (ν * π * I / 2) *
    (cexp (-(ν * π * I / 2)) / (π * I)) = 1 by rw [← hee]; field_simp, one_mul]

/-- The integrand in the variables `a = z + ζ`, `b = z − ζ`. -/
noncomputable def hankelAB (ν a b : ℂ) (t : ℝ) : ℂ :=
  cexp (I / 2 * (a * Real.exp t + b * Real.exp (-t)) - ν * t)

theorem norm_hankelAB (ν a b : ℂ) (t : ℝ) :
    ‖hankelAB ν a b t‖ = Real.exp (-(a.im * Real.exp t + b.im * Real.exp (-t)) / 2 - ν.re * t) := by
  rw [hankelAB, Complex.norm_exp]; congr 1
  simp only [sub_re, mul_re, add_re, div_re, I_re, I_im, ofReal_re, ofReal_im, mul_im, add_im,
    div_im]
  norm_num; ring

theorem norm_hankelAB_le (ν a b : ℂ) {δ : ℝ} (hδ : 0 ≤ δ) (ha : δ ≤ a.im) (hb : δ ≤ b.im)
    (t : ℝ) : ‖hankelAB ν a b t‖ ≤ Real.exp (|ν.re| * |t| - δ * Real.sinh |t|) := by
  rw [norm_hankelAB]
  apply Real.exp_le_exp.2
  have e1 := Real.exp_pos t
  have e2 := Real.exp_pos (-t)
  have hc : Real.sinh |t| ≤ (Real.exp t + Real.exp (-t)) / 2 := by
    rw [← Real.cosh_eq, ← Real.cosh_abs]; exact (Real.sinh_lt_cosh _).le
  have h2 : -(ν.re * t) ≤ |ν.re| * |t| := by rw [← abs_mul]; exact neg_le_abs _
  nlinarith [mul_le_mul_of_nonneg_right ha e1.le, mul_le_mul_of_nonneg_right hb e2.le,
    mul_le_mul_of_nonneg_left hc hδ]

theorem integrable_hankelAB (ν : ℂ) {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im) :
    Integrable (hankelAB ν a b) :=
  (integrable_exp_abs_sub_sinh_abs |ν.re| (lt_min ha hb)).mono'
    ((by unfold hankelAB; fun_prop : Continuous (hankelAB ν a b)).aestronglyMeasurable)
    (Eventually.of_forall fun t => norm_hankelAB_le ν a b (lt_min ha hb).le (min_le_left _ _)
      (min_le_right _ _) t)

theorem differentiableOn_hankelAB (ν : ℂ) {b : ℂ} (hb : 0 < b.im) :
    DifferentiableOn ℂ (fun a => ∫ t : ℝ, hankelAB ν a b t) {a | 0 < a.im} := by
  intro a₀ ha₀
  have ha₀' : 0 < a₀.im := ha₀
  set δ := min (a₀.im / 2) b.im
  have hδ : 0 < δ := lt_min (by positivity) hb
  have him : ∀ a ∈ Metric.ball a₀ (a₀.im / 2), δ ≤ a.im := fun a ha => by
    have := (Complex.abs_im_le_norm (a - a₀)).trans_lt (by rwa [← dist_eq_norm])
    rw [sub_im, abs_lt] at this
    exact (min_le_left _ _).trans (by linarith [this.1])
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun a t => hankelAB ν a b t)
    (F' := fun a t => I / 2 * Real.exp t * hankelAB ν a b t)
    (bound := fun t => Real.exp ((|ν.re| + 1) * |t| - δ * Real.sinh |t|))
    (Metric.ball_mem_nhds a₀ (by positivity : 0 < a₀.im / 2))
    (Eventually.of_forall fun a => (by unfold hankelAB; fun_prop :
      Continuous (hankelAB ν a b)).aestronglyMeasurable)
    (integrable_hankelAB ν ha₀' hb)
    ((by unfold hankelAB; fun_prop : Continuous fun t : ℝ =>
      I / 2 * Real.exp t * hankelAB ν a₀ b t).aestronglyMeasurable)
    (Eventually.of_forall fun t a ha => by
      rw [norm_mul, norm_mul, norm_div, norm_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos t), RCLike.norm_ofNat]
      have hB := norm_hankelAB_le ν a b hδ.le (him a ha) (min_le_right _ _) t
      have hc : Real.exp t ≤ Real.exp |t| := Real.exp_le_exp.2 (le_abs_self t)
      calc 1 / 2 * Real.exp t * ‖hankelAB ν a b t‖
          ≤ 1 * Real.exp |t| * Real.exp (|ν.re| * |t| - δ * Real.sinh |t|) := by
            gcongr; norm_num
        _ = _ := by rw [one_mul, ← Real.exp_add]; ring_nf)
    (integrable_exp_abs_sub_sinh_abs _ hδ)
    (Eventually.of_forall fun t a _ => by
      have := ((((hasDerivAt_id a).mul_const (Real.exp t : ℂ)).add_const
        (b * Real.exp (-t))).const_mul (I / 2)).sub_const (ν * t) |>.cexp
      exact this.congr_deriv (by simp only [id, hankelAB]; ring))
  exact hd.2.differentiableAt.differentiableWithinAt

theorem cpow_half_re_im_pos {a : ℂ} (ha : 0 < a.im) :
    0 < (a ^ (1 / 2 : ℂ)).re ∧ 0 < (a ^ (1 / 2 : ℂ)).im := by
  have ha0 : a ≠ 0 := fun h => by rw [h, zero_im] at ha; exact lt_irrefl 0 ha
  have h1 : 0 < a.arg := lt_of_le_of_ne (arg_nonneg_iff.2 ha.le)
    (fun h => by have := (arg_eq_zero_iff.1 h.symm).2; linarith)
  have h2 : a.arg < π := lt_of_le_of_ne (arg_le_pi a)
    (fun h => by have := (arg_eq_pi_iff.1 h).2; linarith)
  have him : (log a * (1 / 2)).im = a.arg / 2 := by
    simp [log_im]; ring
  rw [cpow_def_of_ne_zero ha0, Complex.exp_re, Complex.exp_im, him]
  constructor
  · exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  · exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

theorem im_cpow_half_mul_pos {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im) :
    0 < (a ^ (1 / 2 : ℂ) * b ^ (1 / 2 : ℂ)).im := by
  obtain ⟨h1, h2⟩ := cpow_half_re_im_pos ha
  obtain ⟨h3, h4⟩ := cpow_half_re_im_pos hb
  rw [mul_im]; positivity

theorem div_mem_slitPlane_of_im_pos {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im) : a / b ∈ slitPlane := by
  rw [mem_slitPlane_iff_not_le_zero]
  intro h
  have hb0 : b ≠ 0 := fun h => by rw [h, zero_im] at hb; exact lt_irrefl 0 hb
  obtain ⟨s, hs, hse⟩ : ∃ s : ℝ, s ≤ 0 ∧ a / b = s := ⟨(a / b).re, by
    have := (Complex.le_def.1 h).1; simpa using this, by
    apply Complex.ext
    · simp
    · simpa using (Complex.le_def.1 h).2⟩
  rw [div_eq_iff hb0] at hse
  have : a.im = s * b.im := by rw [hse]; simp
  nlinarith

/-- The integral along the ray `a = r b`, `r > 0`: a real translation `t ↦ t + ½ ln r`. -/
theorem integral_hankelAB_ray (ν : ℂ) {b : ℂ} (hb : 0 < b.im) {r : ℝ} (hr : 0 < r) :
    ∫ t : ℝ, hankelAB ν (r * b) b t = π * I * cexp (ν * π * I / 2) *
      ((r * b / b) ^ (ν / 2) * hankelH1 ν ((r * b) ^ (1 / 2 : ℂ) * b ^ (1 / 2 : ℂ))) := by
  have hb0 : b ≠ 0 := fun h => by rw [h, zero_im] at hb; exact lt_irrefl 0 hb
  set α := Real.log r / 2
  have hα : Real.exp (2 * α) = r := by
    rw [show 2 * α = Real.log r by ring, Real.exp_log hr]
  set w : ℂ := Real.exp α * b
  have hw : 0 < w.im := by
    simp only [w, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]; positivity
  have hpt : ∀ t : ℝ, hankelAB ν (r * b) b t =
      cexp (ν * α) * cexp (I * w * Real.cosh (t + α) - ν * ((t + α : ℝ) : ℂ)) := fun t => by
    rw [hankelAB, ← Complex.exp_add]; congr 1
    rw [← hα, Real.cosh_eq]
    simp only [w]; push_cast
    rw [show (2 : ℂ) * α = α + α by ring, Complex.exp_add, show -(t + α : ℂ) = -t + -α by ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_neg (α : ℂ)]
    field_simp
    ring
  simp_rw [hpt]
  rw [MeasureTheory.integral_const_mul, integral_add_right_eq_self (fun s : ℝ =>
    cexp (I * w * Real.cosh s - ν * s)), integral_hankel_eq ν hw]
  have h1 : (r * b / b : ℂ) ^ (ν / 2) = cexp (ν * α) := by
    rw [mul_div_assoc, div_self hb0, mul_one, cpow_def_of_ne_zero (ofReal_ne_zero.2 hr.ne'),
      ← ofReal_log hr.le]
    congr 1; simp only [α]; push_cast; ring
  have h2 : ((r : ℂ) * b) ^ (1 / 2 : ℂ) * b ^ (1 / 2 : ℂ) = w := by
    rw [cpow_def_of_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hr.ne') hb0), log_ofReal_mul hr hb0,
      cpow_def_of_ne_zero hb0, ← Complex.exp_add,
      show (↑(Real.log r) + log b) * (1 / 2) + log b * (1 / 2) = (α : ℂ) + log b by
        simp only [α]; push_cast; ring,
      Complex.exp_add, Complex.exp_log hb0, ← ofReal_exp]
  rw [h1, h2]; ring

/-- The `(a, b)` form of 10.9.15: for `ℑa, ℑb > 0`,
`∫ e^{(i/2)(a eᵗ + b e⁻ᵗ) − νt} dt = πi e^{νπi/2} (a/b)^{ν/2} H^{(1)}_ν(a^{1/2} b^{1/2})`. -/
theorem integral_hankelAB_eq (ν : ℂ) {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im) :
    ∫ t : ℝ, hankelAB ν a b t = π * I * cexp (ν * π * I / 2) *
      ((a / b) ^ (ν / 2) * hankelH1 ν (a ^ (1 / 2 : ℂ) * b ^ (1 / 2 : ℂ))) := by
  have hb0 : b ≠ 0 := fun h => by rw [h, zero_im] at hb; exact lt_irrefl 0 hb
  set U : Set ℂ := {a | 0 < a.im}
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_im
  have hUc : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  have hsl : ∀ a ∈ U, a ∈ slitPlane := fun a ha => by
    rw [mem_slitPlane_iff]; right; exact ne_of_gt ha
  have hg : AnalyticOnNhd ℂ (fun a => ∫ t : ℝ, hankelAB ν a b t) U :=
    (differentiableOn_hankelAB ν hb).analyticOnNhd hUo
  have hf : AnalyticOnNhd ℂ (fun a => π * I * cexp (ν * π * I / 2) *
      ((a / b) ^ (ν / 2) * hankelH1 ν (a ^ (1 / 2 : ℂ) * b ^ (1 / 2 : ℂ)))) U := by
    intro a haU
    have ha' : 0 < a.im := haU
    refine analyticAt_const.mul (AnalyticAt.mul ?_ ?_)
    · have hd : AnalyticAt ℂ (fun x : ℂ => x / b) a := analyticAt_id.div analyticAt_const hb0
      have : AnalyticAt ℂ (fun x : ℂ => (x / b) ^ (ν / 2)) a :=
        hd.cpow analyticAt_const (div_mem_slitPlane_of_im_pos ha' hb)
      exact this
    · have hin : a ^ (1 / 2 : ℂ) * b ^ (1 / 2 : ℂ) ∈ slitPlane := by
        rw [mem_slitPlane_iff]; right; exact ne_of_gt (im_cpow_half_mul_pos ha' hb)
      have hi : AnalyticAt ℂ (fun x : ℂ => x ^ (1 / 2 : ℂ) * b ^ (1 / 2 : ℂ)) a :=
        (analyticAt_id.cpow analyticAt_const (hsl a haU)).mul analyticAt_const
      exact AnalyticAt.comp (g := hankelH1 ν) (f := fun x : ℂ => x ^ (1 / 2 : ℂ) * b ^ (1 / 2 : ℂ))
        (analyticOnNhd_hankelH1 ν _ hin) hi
  have hφ : Tendsto (fun r : ℝ => (r : ℂ) * b) (𝓝[≠] 1) (𝓝[≠] b) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous fun r : ℝ => (r : ℂ) * b := continuous_ofReal.mul continuous_const
      exact (hc.tendsto' 1 b (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      intro h
      apply hr
      have : ((r : ℂ) - 1) * b = 0 := by rw [sub_mul, h, one_mul, sub_self]
      have := (mul_eq_zero.1 this).resolve_right hb0
      exact_mod_cast sub_eq_zero.1 this
  have hfreq : ∃ᶠ a in 𝓝[≠] b, (fun a => ∫ t : ℝ, hankelAB ν a b t) a =
      (fun a => π * I * cexp (ν * π * I / 2) *
        ((a / b) ^ (ν / 2) * hankelH1 ν (a ^ (1 / 2 : ℂ) * b ^ (1 / 2 : ℂ)))) a := by
    refine hφ.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr
    exact integral_hankelAB_ray ν hb hr
  exact hg.eqOn_of_preconnected_of_frequently_eq hf hUc hb hfreq ha


theorem hankelAB_eq_zeta (ν z ζ : ℂ) (t : ℝ) :
    hankelAB ν (z + ζ) (z - ζ) t = cexp (I * z * Real.cosh t + I * ζ * Real.sinh t - ν * t) := by
  rw [hankelAB, Real.cosh_eq, Real.sinh_eq]; push_cast; ring_nf

/-- **DLMF 10.9.15**: for `ℑ(z ± ζ) > 0`,
`((z+ζ)/(z−ζ))^{ν/2} H^{(1)}_ν((z²−ζ²)^{1/2}) = e^{−νπi/2}/(πi) ∫_{−∞}^{∞} e^{iz cosh t + iζ sinh t − νt} dt`.
Here `(z²−ζ²)^{1/2}` is the branch `(z+ζ)^{1/2}(z−ζ)^{1/2}` (continuous on the region, with
positive imaginary part); the principal branch of `(z²−ζ²)^{1/2}` makes the formula false,
e.g. `ζ = 0`, `z = −1 + i`. -/
theorem dlmf_10_9_15 (ν z ζ : ℂ) (h₁ : 0 < (z + ζ).im) (h₂ : 0 < (z - ζ).im) :
    ((z + ζ) / (z - ζ)) ^ (ν / 2) * hankelH1 ν ((z + ζ) ^ (1 / 2 : ℂ) * (z - ζ) ^ (1 / 2 : ℂ)) =
      cexp (-(ν * π * I / 2)) / (π * I) *
        ∫ t : ℝ, cexp (I * z * Real.cosh t + I * ζ * Real.sinh t - ν * t) := by
  have hπI : (π * I : ℂ) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  have hee : cexp (ν * π * I / 2) * cexp (-(ν * π * I / 2)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  simp_rw [← hankelAB_eq_zeta]
  rw [integral_hankelAB_eq ν h₁ h₂]
  generalize ((z + ζ) / (z - ζ)) ^ (ν / 2) *
    hankelH1 ν ((z + ζ) ^ (1 / 2 : ℂ) * (z - ζ) ^ (1 / 2 : ℂ)) = X
  generalize cexp (ν * π * I / 2) = e at hee ⊢
  generalize cexp (-(ν * π * I / 2)) = e' at hee ⊢
  field_simp
  linear_combination (-X) * hee

open ComplexConjugate in
/-- **DLMF 10.9.16**: for `ℑ(z ± ζ) < 0`,
`((z+ζ)/(z−ζ))^{ν/2} H^{(2)}_ν((z²−ζ²)^{1/2}) = −e^{νπi/2}/(πi) ∫_{−∞}^{∞} e^{−iz cosh t − iζ sinh t − νt} dt`,
with `(z²−ζ²)^{1/2} = (z+ζ)^{1/2}(z−ζ)^{1/2}` as in 10.9.15. -/
theorem dlmf_10_9_16 (ν z ζ : ℂ) (h₁ : (z + ζ).im < 0) (h₂ : (z - ζ).im < 0) :
    ((z + ζ) / (z - ζ)) ^ (ν / 2) * hankelH2 ν ((z + ζ) ^ (1 / 2 : ℂ) * (z - ζ) ^ (1 / 2 : ℂ)) =
      -(cexp (ν * π * I / 2) / (π * I)) *
        ∫ t : ℝ, cexp (-(I * z * Real.cosh t) - I * ζ * Real.sinh t - ν * t) := by
  have c₁ : 0 < (conj z + conj ζ).im := by rw [← map_add, conj_im]; linarith
  have c₂ : 0 < (conj z - conj ζ).im := by rw [← map_sub, conj_im]; linarith
  have h := dlmf_10_9_15 (conj ν) (conj z) (conj ζ) c₁ c₂
  have hpi : ∀ q : ℂ, q.im ≠ 0 → q.arg ≠ π := fun q hq => arg_ne_pi_of_im_ne hq
  have hhalf : conj (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
  have hq : ((z + ζ) / (z - ζ)).arg ≠ π := by
    have := div_mem_slitPlane_of_im_pos c₁ c₂
    rw [← map_add, ← map_sub, ← map_div₀] at this
    intro hc
    rw [mem_slitPlane_iff_arg] at this
    exact this.1 (by rw [arg_conj]; simp [hc])
  have hw : ((z + ζ) ^ (1 / 2 : ℂ) * (z - ζ) ^ (1 / 2 : ℂ)).im < 0 := by
    have := im_cpow_half_mul_pos c₁ c₂
    rw [← map_add, ← map_sub, conj_cpow _ _ (hpi _ h₁.ne), conj_cpow _ _ (hpi _ h₂.ne), hhalf,
      ← map_mul, conj_im] at this
    linarith
  have hw0 : (z + ζ) ^ (1 / 2 : ℂ) * (z - ζ) ^ (1 / 2 : ℂ) ≠ 0 := fun h0 => by
    rw [h0, zero_im] at hw; exact lt_irrefl 0 hw
  rw [← map_add, ← map_sub, ← map_div₀, show conj ν / 2 = conj (ν / 2) by rw [map_div₀, map_ofNat],
    conj_cpow _ _ hq, conj_conj, conj_cpow _ _ (hpi _ h₁.ne), conj_cpow _ _ (hpi _ h₂.ne), hhalf,
    ← map_mul, hankelH1_conj_general ν (hpi _ hw.ne) hw0, ← map_mul] at h
  have h2 := congrArg conj h
  rw [conj_conj] at h2
  rw [h2, map_mul, ← integral_conj]
  have e : ∀ t : ℝ, conj (cexp (I * conj z * Real.cosh t + I * conj ζ * Real.sinh t -
      conj ν * t)) = cexp (-(I * z * Real.cosh t) - I * ζ * Real.sinh t - ν * t) := fun t => by
    rw [← Complex.exp_conj]; congr 1
    simp only [map_sub, map_add, map_mul, conj_I, conj_conj, conj_ofReal]; ring
  simp_rw [e]
  congr 1
  rw [map_div₀, ← Complex.exp_conj]
  simp only [map_neg, map_div₀, map_mul, conj_I, conj_ofReal, map_ofNat, conj_conj]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp

end Azurite.DLMF
