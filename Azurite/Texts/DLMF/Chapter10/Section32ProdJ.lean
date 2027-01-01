/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section22OrthInf
public import Azurite.Texts.DLMF.Chapter10.Section22Cauchy
public import Azurite.Texts.DLMF.Chapter10.Section9Contour
public import Azurite.Texts.DLMF.Chapter10.Section29
public import Azurite.Texts.DLMF.Chapter10.Section32Prod

@[expose] public section

/-!
# DLMF 10.32.16: `I_μ(x)K_ν(x) = ∫₀^∞ J_{μ±ν}(2x sinh t)e^{(−μ±ν)t} dt`

With `Ψ(s) = e^{x cosh s − μs}`, `k(r) = e^{−x cosh r − νr}` and the loop `L` of 10.32.12 (from `∞ − πi` to
`∞ + πi`), `2πi J_{μ+ν}(2x sinh b)e^{−(μ−ν)b} = ∫_L Ψ(s)k(s − 2b) ds` by 10.9.17, since
`cosh s − cosh(s − 2b) = 2 sinh b sinh(s − b)`. Hence
`2πi∫₀^B J e^{−(μ−ν)b} db = ½∫_L Ψ(s)∫_{s−2B}^{s} k(r) dr ds`, and `∫_{s−2B}^s k` differs from
`∫_ℝ k = 2K_ν(x)` by two tails (`macKQ`, `macKR`). On the loop with vertex at `ℜs = B` their contribution is
`O(e^{−(ℜμ−|ℜν|)B})` (`norm_macKQ_le`, `norm_macKR_le`), which gives the formula for `ℜμ > |ℜν|`
(`besselI_mul_besselK_aux`). DLMF's range `ℜ(μ−ν) > −½`, `ℜ(μ+ν) > −1` follows from the values at `μ + 1` and
`μ + 2` by the recurrence `I_μ − I_{μ+2} = (2(μ+1)/x)I_{μ+1}` and the corresponding one for the integrals
(`hasDerivAt_macJ`, by parts).
-/

open Complex Set Filter Topology MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### The tails of `∫_ℝ k` -/

theorem integral_Ioi_comp_add_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E)
    (a d : ℝ) : ∫ t in Ioi a, f (t + d) = ∫ t in Ioi (a + d), f t := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self ((Ioi (a + d)).indicator f) d]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [indicator, mem_Ioi, add_lt_add_iff_right]

/-- `k(s) = e^{−x cosh s − νs}` for complex `s`. -/
noncomputable def macK (x : ℝ) (ν s : ℂ) : ℂ := cexp (-(x * Complex.cosh s) - ν * s)

theorem differentiable_macK (x : ℝ) (ν : ℂ) : Differentiable ℂ (macK x ν) := by unfold macK; fun_prop

theorem continuous_macK (x : ℝ) (ν : ℂ) : Continuous (macK x ν) := (differentiable_macK x ν).continuous

theorem macK_ofReal (x : ℝ) (ν : ℂ) (t : ℝ) : macK x ν t = besselKf x ν t := by
  rw [macK, besselKf, ofReal_cosh]

theorem cosh_add_mul_I_re (t θ : ℝ) : (Complex.cosh (t + θ * I)).re = Real.cosh t * Real.cos θ := by
  rw [Complex.cosh_add, cosh_mul_I, sinh_mul_I, ← ofReal_cosh, ← ofReal_sinh, ← ofReal_cos, ← ofReal_sin]
  simp only [add_re, mul_re, ofReal_re, ofReal_im, mul_im, I_re, I_im, mul_zero, mul_one, zero_mul, sub_zero,
    add_zero, sub_self]

theorem norm_macK (x : ℝ) (ν : ℂ) (t θ : ℝ) : ‖macK x ν (t + θ * I)‖ =
    Real.exp (-(x * (Real.cosh t * Real.cos θ)) - ν.re * t + ν.im * θ) := by
  rw [macK, norm_exp]; congr 1
  rw [sub_re, neg_re, re_ofReal_mul, cosh_add_mul_I_re]
  simp only [mul_re, add_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
    add_im, mul_im, zero_add]
  ring

/-- `∫_s^∞ k`, `s = t + iθ`, along `s → t → ∞`. -/
noncomputable def macKQ (x : ℝ) (ν : ℂ) (t θ : ℝ) : ℂ :=
  (∫ r in Ioi t, macK x ν r) - I * ∫ φ in (0 : ℝ)..θ, macK x ν (t + φ * I)

/-- `∫_{−∞}^s k`, `s = t + iθ`, along `−∞ → t → s`. -/
noncomputable def macKR (x : ℝ) (ν : ℂ) (t θ : ℝ) : ℂ :=
  (∫ r in Iic t, macK x ν r) + I * ∫ φ in (0 : ℝ)..θ, macK x ν (t + φ * I)

theorem integrable_macK {x : ℝ} (hx : 0 < x) (ν : ℂ) : Integrable fun r : ℝ => macK x ν r := by
  simp only [macK_ofReal]; exact integrable_besselKf (by simpa using hx) ν

theorem integral_macK {x : ℝ} (hx : 0 < x) (ν : ℂ) : ∫ r : ℝ, macK x ν r = 2 * besselK ν x := by
  simp only [macK_ofReal]; exact integral_besselKf (by simpa using hx) ν

theorem macKQ_add_macKR {x : ℝ} (hx : 0 < x) (ν : ℂ) (t θ : ℝ) :
    macKQ x ν t θ + macKR x ν t θ = 2 * besselK ν x := by
  have h := intervalIntegral.integral_Iic_add_Ioi (integrable_macK hx ν).integrableOn
    (integrable_macK hx ν).integrableOn (b := t)
  rw [← integral_macK hx, ← h, macKQ, macKR]; ring

theorem macK_neg (x : ℝ) (ν s : ℂ) : macK x ν (-s) = macK x (-ν) s := by
  rw [macK, macK, Complex.cosh_neg]; ring_nf

theorem macKR_eq (x : ℝ) (ν : ℂ) (t θ : ℝ) : macKR x ν t θ = macKQ x (-ν) (-t) (-θ) := by
  have h1 : ∫ r in Iic t, macK x ν r = ∫ r in Ioi (-t), macK x (-ν) r := by
    have h := integral_comp_neg_Ioi (-t) (fun r : ℝ => macK x ν r)
    rw [neg_neg] at h
    rw [← h]
    exact integral_congr_ae (Eventually.of_forall fun r => by simp only [ofReal_neg, macK_neg])
  have h2 : ∫ φ in (0 : ℝ)..(-θ), macK x (-ν) (((-t : ℝ) : ℂ) + φ * I) =
      -∫ φ in (0 : ℝ)..θ, macK x ν (t + φ * I) := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := -θ)
      (fun φ : ℝ => macK x ν (t + φ * I))
    rw [neg_neg, neg_zero] at h
    rw [intervalIntegral.integral_symm (a := (0 : ℝ)) (b := θ)] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    rw [← macK_neg]; congr 1; push_cast; ring
  rw [macKR, macKQ, h1, h2]; ring

/-- `∫_{t−2B}^t k(r + iθ) dr = ∫_ℝ k` minus the two tails. -/
theorem integral_macK_seg {x : ℝ} (hx : 0 < x) (ν : ℂ) (t θ B : ℝ) :
    ∫ b in (0 : ℝ)..B, macK x ν (t + θ * I - 2 * b) =
      1 / 2 * (2 * besselK ν x - macKQ x ν t θ - macKR x ν (t - 2 * B) θ) := by
  have h1 := intervalIntegral.integral_comp_sub_mul (a := (0 : ℝ)) (b := B)
    (fun r : ℝ => macK x ν (r + θ * I)) (two_ne_zero (α := ℝ)) t
  rw [mul_zero, sub_zero, real_smul] at h1
  have e : ∀ b : ℝ, macK x ν (((t - 2 * b : ℝ) : ℂ) + θ * I) = macK x ν (t + θ * I - 2 * b) := fun b => by
    congr 1; push_cast; ring
  simp only [e] at h1
  have hC := integral_boundary_rect_eq_zero_of_differentiableOn (macK x ν)
    ((t - 2 * B : ℝ) : ℂ) ((t : ℂ) + (θ : ℂ) * I) (differentiable_macK x ν).differentiableOn
  simp only [ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, add_re, add_im, mul_zero,
    zero_mul, sub_zero, mul_one, add_zero, zero_add, ofReal_zero, smul_eq_mul] at hC
  have h2 := intervalIntegral.integral_Iic_sub_Iic (μ := volume)
    (integrable_macK hx ν).integrableOn (integrable_macK hx ν).integrableOn (a := t - 2 * B) (b := t)
  have h3 := macKQ_add_macKR hx ν t θ
  rw [macKR] at h3
  rw [h1, macKR, show ((2⁻¹ : ℝ) : ℂ) = 1 / 2 by push_cast; ring]
  linear_combination (-1 / 2 : ℂ) * hC - (1 / 2 : ℂ) * h2 + (1 / 2 : ℂ) * h3

/-- The bound for the tail: `‖e^{x cosh s}∫_s^∞ k‖ ≤ C e^{|ℜν||t|}`, `s = t + iθ`, `|θ| ≤ π`, for `t ≥ 0` or
`cos θ ≤ 0`. -/
theorem norm_macKQ_le {x : ℝ} (hx : 0 < x) (ν : ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t θ : ℝ, |θ| ≤ π →
    (0 ≤ t ∨ Real.cos θ ≤ 0) →
    Real.exp (x * (Real.cosh t * Real.cos θ)) * ‖macKQ x ν t θ‖ ≤ C * Real.exp (|ν.re| * |t|) := by
  have hπ := Real.pi_pos
  set N := ∫ r : ℝ, ‖macK x ν r‖ with hN
  have hNi := (integrable_macK hx ν).norm
  have hN0 : 0 ≤ N := integral_nonneg fun _ => norm_nonneg _
  have hn : ∀ r : ℝ, ‖macK x ν r‖ = Real.exp (-(x * Real.cosh r) - ν.re * r) := fun r => by
    have := norm_macK x ν r 0; simpa using this
  refine ⟨Real.exp x * N + π * Real.exp (|ν.im| * π), by positivity, fun t θ hθ hc => ?_⟩
  set P := Real.exp (|ν.re| * |t|) with hP
  have hP1 : 1 ≤ P := Real.one_le_exp (by positivity)
  have hνt : -(ν.re * t) ≤ |ν.re| * |t| := by rw [← abs_mul]; exact neg_le_abs _
  set E := Real.exp (x * (Real.cosh t * Real.cos θ)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  -- the horizontal part
  have b1 : E * ‖∫ r in Ioi t, macK x ν r‖ ≤ Real.exp x * N * P := by
    rcases le_or_gt (Real.cos θ) 0 with h | h
    · have e1 : E ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hx.le
        (mul_nonpos_of_nonneg_of_nonpos (Real.cosh_pos t).le h))
      have e2 : ‖∫ r in Ioi t, macK x ν r‖ ≤ N :=
        (norm_integral_le_integral_norm _).trans
          (setIntegral_le_integral hNi (Eventually.of_forall fun _ => norm_nonneg _))
      have e3 : 1 ≤ Real.exp x := Real.one_le_exp hx.le
      calc _ ≤ 1 * N := mul_le_mul e1 e2 (norm_nonneg _) zero_le_one
        _ ≤ Real.exp x * N * 1 := by rw [mul_one]; exact mul_le_mul_of_nonneg_right e3 hN0
        _ ≤ _ := mul_le_mul_of_nonneg_left hP1 (by positivity)
    · have ht : 0 ≤ t := hc.resolve_right (not_le.2 h)
      have e1 : ‖∫ r in Ioi t, macK x ν r‖ ≤ ∫ v in Ioi (0 : ℝ), ‖macK x ν ((v + t : ℝ) : ℂ)‖ := by
        refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
        have := integral_Ioi_comp_add_real (fun r : ℝ => ‖macK x ν r‖) 0 t
        rw [zero_add] at this; exact this.symm
      have e2 : ∀ v ∈ Ioi (0 : ℝ), E * ‖macK x ν ((v + t : ℝ) : ℂ)‖ ≤ Real.exp x * P * ‖macK x ν v‖ :=
        fun v hv => by
          have hv' : (0 : ℝ) < v := hv
          rw [hn, hn, hE, hP, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have c1 : Real.cosh t * Real.cos θ ≤ Real.cosh t :=
            mul_le_of_le_one_right (Real.cosh_pos t).le (Real.cos_le_one θ)
          have c2 : Real.cosh t + Real.cosh v - 1 ≤ Real.cosh (v + t) := by
            rw [Real.cosh_add]
            have s1 := mul_nonneg (Real.sinh_nonneg_iff.2 hv'.le) (Real.sinh_nonneg_iff.2 ht)
            nlinarith [Real.one_le_cosh t, Real.one_le_cosh v]
          have c3 := mul_le_mul_of_nonneg_left c1 hx.le
          have c4 := mul_le_mul_of_nonneg_left c2 hx.le
          nlinarith
      have i1 : IntegrableOn (fun v : ℝ => ‖macK x ν ((v + t : ℝ) : ℂ)‖) (Ioi 0) :=
        (hNi.comp_add_right t).integrableOn
      calc _ ≤ E * ∫ v in Ioi (0 : ℝ), ‖macK x ν ((v + t : ℝ) : ℂ)‖ := mul_le_mul_of_nonneg_left e1 hE0.le
        _ = ∫ v in Ioi (0 : ℝ), E * ‖macK x ν ((v + t : ℝ) : ℂ)‖ := (integral_const_mul _ _).symm
        _ ≤ ∫ v in Ioi (0 : ℝ), Real.exp x * P * ‖macK x ν v‖ :=
            setIntegral_mono_on (i1.const_mul _) (hNi.integrableOn.const_mul _) measurableSet_Ioi e2
        _ = Real.exp x * P * ∫ v in Ioi (0 : ℝ), ‖macK x ν v‖ := integral_const_mul _ _
        _ ≤ Real.exp x * P * N := mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hNi (Eventually.of_forall fun _ => norm_nonneg _)) (by positivity)
        _ = _ := by ring
  -- the vertical part
  have b2 : E * ‖∫ φ in (0 : ℝ)..θ, macK x ν (t + φ * I)‖ ≤ π * Real.exp (|ν.im| * π) * P := by
    have h1 : ‖∫ φ in (0 : ℝ)..θ, macK x ν (t + φ * I)‖ ≤ E⁻¹ * (Real.exp (|ν.im| * π) * P) * |θ - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun φ hφ => ?_
      have hφθ : |φ| ≤ |θ| := by
        rcases le_total 0 θ with h | h
        · rw [uIoc_of_le h] at hφ; rw [abs_of_pos hφ.1, abs_of_nonneg h]; exact hφ.2
        · rw [uIoc_of_ge h] at hφ; rw [abs_of_nonpos hφ.2, abs_of_nonpos h]; linarith [hφ.1]
      have hcos : Real.cos θ ≤ Real.cos φ := by
        rw [← Real.cos_abs θ, ← Real.cos_abs φ]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hθ hφθ
      rw [norm_macK, hE, ← Real.exp_neg, hP, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have c1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcos (Real.cosh_pos t).le) hx.le
      have c2 : ν.im * φ ≤ |ν.im| * π := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hφθ.trans hθ) (abs_nonneg _)
      linarith
    rw [sub_zero] at h1
    calc _ ≤ E * (E⁻¹ * (Real.exp (|ν.im| * π) * P) * |θ|) := mul_le_mul_of_nonneg_left h1 hE0.le
      _ = Real.exp (|ν.im| * π) * P * |θ| := by field_simp
      _ ≤ Real.exp (|ν.im| * π) * P * π := mul_le_mul_of_nonneg_left hθ (by positivity)
      _ = _ := by ring
  rw [macKQ]
  calc _ ≤ E * (‖∫ r in Ioi t, macK x ν r‖ + ‖∫ φ in (0 : ℝ)..θ, macK x ν (t + φ * I)‖) := by
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (le_of_eq ?_)) hE0.le
        rw [norm_mul, norm_I, one_mul]
    _ ≤ Real.exp x * N * P + π * Real.exp (|ν.im| * π) * P := by rw [mul_add]; exact add_le_add b1 b2
    _ = _ := by ring

theorem norm_macKR_le {x : ℝ} (hx : 0 < x) (ν : ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t θ : ℝ, |θ| ≤ π →
    (t ≤ 0 ∨ Real.cos θ ≤ 0) →
    Real.exp (x * (Real.cosh t * Real.cos θ)) * ‖macKR x ν t θ‖ ≤ C * Real.exp (|ν.re| * |t|) := by
  obtain ⟨C, hC, h⟩ := norm_macKQ_le hx (-ν)
  refine ⟨C, hC, fun t θ hθ hc => ?_⟩
  have := h (-t) (-θ) (by rwa [abs_neg]) (by rw [Real.cos_neg]; exact hc.imp_left fun h => by linarith)
  rwa [Real.cosh_neg, Real.cos_neg, neg_re, abs_neg, abs_neg, ← macKR_eq] at this

/-! ### The loop integrals -/

/-- `Ψ(s) = e^{x cosh s − μs}`. -/
noncomputable def macPsi (x : ℝ) (μ s : ℂ) : ℂ := cexp (x * Complex.cosh s - μ * s)

theorem continuous_macPsi (x : ℝ) (μ : ℂ) : Continuous (macPsi x μ) := by unfold macPsi; fun_prop

theorem norm_macPsi (x : ℝ) (μ : ℂ) (t θ : ℝ) : ‖macPsi x μ (t + θ * I)‖ =
    Real.exp (x * (Real.cosh t * Real.cos θ)) * Real.exp (-(μ.re * t) + μ.im * θ) := by
  rw [macPsi, norm_exp, ← Real.exp_add]; congr 1
  rw [sub_re, re_ofReal_mul, cosh_add_mul_I_re]
  simp only [mul_re, add_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
    add_im, mul_im, zero_add]
  ring

/-- The loop `∞ − πi → α − πi → α + πi → ∞ + πi`. -/
noncomputable def macLoop (h : ℂ → ℂ) (α : ℝ) : ℂ :=
  I * (∫ θ in (-π)..π, h (α + θ * I)) + ∫ t in Ioi α, (h (t + π * I) - h (t - π * I))

theorem macLoop_psi {x : ℝ} (hx : 0 < x) (μ : ℂ) (α : ℝ) :
    macLoop (macPsi x μ) α = 2 * π * I * besselI μ x := by
  have h0 : (2 * π * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) I_ne_zero
  have h := dlmf_10_32_12 μ (z := x) (by simpa using hx) α
  rw [h, one_div, mul_inv_cancel_left₀ h0]; rfl

theorem macPsi_mul_macK (x : ℝ) (μ ν s : ℂ) (b : ℝ) : macPsi x μ s * macK x ν (s - 2 * b) =
    cexp (-((μ - ν) * b)) * cexp (((2 * x * Real.sinh b : ℝ) : ℂ) * Complex.sinh (s - b) - (μ + ν) * (s - b)) := by
  rw [macPsi, macK, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have h1 : Complex.cosh s = Complex.cosh (s - b) * Complex.cosh b + Complex.sinh (s - b) * Complex.sinh b := by
    rw [← Complex.cosh_add]; congr 1; ring
  have h2 : Complex.cosh (s - 2 * b) =
      Complex.cosh (s - b) * Complex.cosh b - Complex.sinh (s - b) * Complex.sinh b := by
    rw [← Complex.cosh_sub]; congr 1; ring
  rw [h1, h2]; push_cast; ring

theorem macLoop_mul {x : ℝ} (hx : 0 < x) (μ ν : ℂ) {b : ℝ} (hb : 0 < b) (B : ℝ) :
    macLoop (fun s => macPsi x μ s * macK x ν (s - 2 * b)) B =
      2 * π * I * (besselJ (μ + ν) ((2 * x * Real.sinh b : ℝ) : ℂ) * cexp (-((μ - ν) * b))) := by
  have h0 : (2 * π * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) I_ne_zero
  have hy : 0 < 2 * x * Real.sinh b := by have := Real.sinh_pos_iff.2 hb; positivity
  have h := dlmf_10_9_17 (μ + ν) (z := ((2 * x * Real.sinh b : ℝ) : ℂ)) (by rw [ofReal_re]; exact hy) (B - b)
  set j : ℂ → ℂ := fun a => cexp (((2 * x * Real.sinh b : ℝ) : ℂ) * Complex.sinh a - (μ + ν) * a) with hj
  have e1 : (fun s => macPsi x μ s * macK x ν (s - 2 * b)) = fun s => cexp (-((μ - ν) * b)) * j (s - b) :=
    funext fun s => macPsi_mul_macK x μ ν s b
  have hshift : macLoop (fun s => j (s - b)) B = macLoop j (B - b) := by
    rw [macLoop, macLoop]
    congr 1
    · congr 1
      refine intervalIntegral.integral_congr fun θ _ => ?_
      congr 1; push_cast; ring
    · have := integral_Ioi_comp_add_real (fun t : ℝ => j (t + π * I) - j (t - π * I)) B (-b)
      rw [← sub_eq_add_neg] at this
      rw [← this]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      congr 2 <;> push_cast <;> ring
  have hc : macLoop (fun s => cexp (-((μ - ν) * b)) * j (s - b)) B =
      cexp (-((μ - ν) * b)) * macLoop (fun s => j (s - b)) B := by
    rw [macLoop, macLoop, intervalIntegral.integral_const_mul]
    simp only [← mul_sub]
    rw [integral_const_mul]; ring
  have hJ : macLoop j (B - b) = 2 * π * I * besselJ (μ + ν) ((2 * x * Real.sinh b : ℝ) : ℂ) := by
    rw [h, one_div, mul_inv_cancel_left₀ h0]; rfl
  rw [e1, hc, hshift, hJ]; ring

/-! ### The case `ℜμ > |ℜν|` -/

theorem cosh_le_cosh_of_le {t b : ℝ} (hb : 0 ≤ b) (hbt : b ≤ t) : Real.cosh (t - 2 * b) ≤ Real.cosh t :=
  Real.cosh_le_cosh.2 (abs_le_abs_of_nonneg' hb hbt)
where
  abs_le_abs_of_nonneg' {t b : ℝ} (hb : 0 ≤ b) (hbt : b ≤ t) : |t - 2 * b| ≤ |t| := by
    rw [abs_of_nonneg (hb.trans hbt), abs_le]; constructor <;> linarith

/-- On the rays `s = t ± iπ`, `t ≥ B ≥ b ≥ 0`: `‖Ψ(s)k(s − 2b)‖ ≤ C e^{−(ℜμ−|ℜν|)t}`. -/
theorem norm_macPsi_mul_ray {x : ℝ} (hx : 0 < x) (μ ν : ℂ) {t b θ : ℝ} (hθ : |θ| = π) (hb : 0 ≤ b)
    (hbt : b ≤ t) : ‖macPsi x μ (t + θ * I) * macK x ν (t + θ * I - 2 * b)‖ ≤
      Real.exp ((|μ.im| + |ν.im|) * π) * Real.exp (-((μ.re - |ν.re|) * t)) := by
  have hcos : Real.cos θ = -1 := by rw [← Real.cos_abs, hθ, Real.cos_pi]
  have e : (t : ℂ) + θ * I - 2 * b = ((t - 2 * b : ℝ) : ℂ) + θ * I := by push_cast; ring
  rw [norm_mul, e, norm_macPsi, norm_macK, hcos, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := mul_le_mul_of_nonneg_left (cosh_le_cosh_of_le hb hbt) hx.le
  have h2 : μ.im * θ ≤ |μ.im| * π := by rw [← hθ, ← abs_mul]; exact le_abs_self _
  have h3 : ν.im * θ ≤ |ν.im| * π := by rw [← hθ, ← abs_mul]; exact le_abs_self _
  have h4 : -(ν.re * (t - 2 * b)) ≤ |ν.re| * t := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_le]; constructor <;> linarith
  nlinarith

theorem integrableOn_macRay {x : ℝ} (hx : 0 < x) {μ ν : ℂ} (hκ : |ν.re| < μ.re) {B : ℝ} (_hB : 0 ≤ B)
    {θ : ℝ} (hθ : |θ| = π) :
    Integrable (Function.uncurry fun b t : ℝ => macPsi x μ (t + θ * I) * macK x ν (t + θ * I - 2 * b))
      ((volume.restrict (Ioc 0 B)).prod (volume.restrict (Ioi B))) := by
  have hc : Continuous (Function.uncurry fun b t : ℝ =>
      macPsi x μ (t + θ * I) * macK x ν (t + θ * I - 2 * b)) := by
    have h1 := continuous_macPsi x μ
    have h2 := continuous_macK x ν
    unfold Function.uncurry; fun_prop
  have hg1 : IntegrableOn (fun _ : ℝ => Real.exp ((|μ.im| + |ν.im|) * π)) (Ioc 0 B) :=
    integrableOn_const (by simp)
  have hg2 : IntegrableOn (fun t : ℝ => Real.exp (-(μ.re - |ν.re|) * t)) (Ioi B) :=
    integrableOn_exp_mul_Ioi (by linarith) B
  refine (hg1.mul_prod hg2).mono' hc.aestronglyMeasurable ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with p hp
  have h := norm_macPsi_mul_ray hx μ ν hθ hp.1.1.le (hp.1.2.trans (le_of_lt hp.2))
  simp only [Function.uncurry]
  rwa [neg_mul]

theorem integrableOn_macVert (x : ℝ) (μ ν : ℂ) (B : ℝ) :
    Integrable (Function.uncurry fun b θ : ℝ => macPsi x μ (B + θ * I) * macK x ν (B + θ * I - 2 * b))
      ((volume.restrict (Ioc 0 B)).prod (volume.restrict (Ioc (-π) π))) := by
  have hc : Continuous (Function.uncurry fun b θ : ℝ =>
      macPsi x μ (B + θ * I) * macK x ν (B + θ * I - 2 * b)) := by
    have h1 := continuous_macPsi x μ
    have h2 := continuous_macK x ν
    unfold Function.uncurry; fun_prop
  rw [Measure.prod_restrict]
  exact (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

/-- The contribution of the tails. -/
noncomputable def macE (x : ℝ) (μ ν : ℂ) (B : ℝ) : ℂ :=
  I * (∫ θ in (-π)..π, macPsi x μ (B + θ * I) * (macKQ x ν B θ + macKR x ν (B - 2 * B) θ)) +
    ((∫ t in Ioi B, macPsi x μ (t + (π : ℝ) * I) * (macKQ x ν t π + macKR x ν (t - 2 * B) π)) -
      ∫ t in Ioi B, macPsi x μ (t + (-π : ℝ) * I) * (macKQ x ν t (-π) + macKR x ν (t - 2 * B) (-π)))

theorem integrableOn_macPsi_ray {x : ℝ} (hx : 0 < x) {μ : ℂ} (hμ : 0 < μ.re) {B : ℝ}
    {θ : ℝ} (hθ : |θ| = π) : IntegrableOn (fun t : ℝ => macPsi x μ (t + θ * I)) (Ioi B) := by
  have h1 := continuous_macPsi x μ
  have hcos : Real.cos θ = -1 := by rw [← Real.cos_abs, hθ, Real.cos_pi]
  refine ((integrableOn_exp_mul_Ioi (a := -μ.re) (by linarith) B).const_mul (Real.exp (|μ.im| * π))).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun t => ?_)
  rw [norm_macPsi, hcos, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h2 : μ.im * θ ≤ |μ.im| * π := by rw [← hθ, ← abs_mul]; exact le_abs_self _
  have h3 : 0 ≤ x * Real.cosh t := by have := Real.cosh_pos t; positivity
  nlinarith

theorem integral_macJ_eq {x : ℝ} (hx : 0 < x) {μ ν : ℂ} (hκ : |ν.re| < μ.re) {B : ℝ} (hB : 0 < B) :
    2 * π * I * ∫ b in (0 : ℝ)..B, besselJ (μ + ν) ((2 * x * Real.sinh b : ℝ) : ℂ) * cexp (-((μ - ν) * b)) =
      2 * π * I * (besselI μ x * besselK ν x) - 1 / 2 * macE x μ ν B := by
  have hπ := Real.pi_pos
  have hμ : 0 < μ.re := (abs_nonneg _).trans_lt hκ
  have hp : |π| = π := abs_of_pos hπ
  have hm : |-π| = π := by rw [abs_neg, hp]
  set f : ℝ → ℝ → ℝ → ℂ := fun θ b t => macPsi x μ (t + θ * I) * macK x ν (t + θ * I - 2 * b) with hf
  have hray : ∀ {θ : ℝ}, |θ| = π → (∫ b in Ioc 0 B, ∫ t in Ioi B, f θ b t) =
      1 / 2 * (2 * besselK ν x * (∫ t in Ioi B, macPsi x μ (t + θ * I)) -
        ∫ t in Ioi B, macPsi x μ (t + θ * I) * (macKQ x ν t θ + macKR x ν (t - 2 * B) θ)) := fun {θ} hθ => by
    have hi := integrableOn_macRay hx hκ hB.le hθ
    have hin : ∀ t : ℝ, ∫ b in Ioc 0 B, f θ b t = 1 / 2 * (2 * besselK ν x * macPsi x μ (t + θ * I) -
        macPsi x μ (t + θ * I) * (macKQ x ν t θ + macKR x ν (t - 2 * B) θ)) := fun t => by
      simp only [hf]
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hB.le, integral_macK_seg hx]; ring
    have hi2 := hi.integral_prod_right
    have hi3 : IntegrableOn (fun t : ℝ => macPsi x μ (t + θ * I) *
        (macKQ x ν t θ + macKR x ν (t - 2 * B) θ)) (Ioi B) := by
      have := ((integrableOn_macPsi_ray hx hμ (B := B) hθ).const_mul (2 * besselK ν x)).sub (hi2.const_mul 2)
      refine this.congr (Eventually.of_forall fun t => ?_)
      have e := hin t
      simp only [hf] at e
      simp only [Pi.sub_apply, Function.uncurry]
      rw [e]; ring
    rw [integral_integral_swap hi]
    refine (integral_congr_ae (Eventually.of_forall hin)).trans ?_
    rw [integral_const_mul, integral_sub ((integrableOn_macPsi_ray hx hμ hθ).const_mul _) hi3,
      integral_const_mul]
  have hvert : (∫ b in Ioc 0 B, ∫ θ in Ioc (-π) π, macPsi x μ (B + θ * I) * macK x ν (B + θ * I - 2 * b)) =
      1 / 2 * (2 * besselK ν x * (∫ θ in Ioc (-π) π, macPsi x μ (B + θ * I)) -
        ∫ θ in Ioc (-π) π, macPsi x μ (B + θ * I) * (macKQ x ν B θ + macKR x ν (B - 2 * B) θ)) := by
    have hi := integrableOn_macVert x μ ν B
    have hin : ∀ θ : ℝ, ∫ b in Ioc 0 B, macPsi x μ (B + θ * I) * macK x ν (B + θ * I - 2 * b) =
        1 / 2 * (2 * besselK ν x * macPsi x μ (B + θ * I) -
          macPsi x μ (B + θ * I) * (macKQ x ν B θ + macKR x ν (B - 2 * B) θ)) := fun θ => by
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hB.le, integral_macK_seg hx]; ring
    have hψ : IntegrableOn (fun θ : ℝ => macPsi x μ (B + θ * I)) (Ioc (-π) π) := by
      have h1 := continuous_macPsi x μ
      exact ((by fun_prop : Continuous fun θ : ℝ => macPsi x μ (B + θ * I)).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    have hi2 := hi.integral_prod_right
    have hi3 : IntegrableOn (fun θ : ℝ => macPsi x μ (B + θ * I) *
        (macKQ x ν B θ + macKR x ν (B - 2 * B) θ)) (Ioc (-π) π) := by
      have := (hψ.const_mul (2 * besselK ν x)).sub (hi2.const_mul 2)
      refine this.congr (Eventually.of_forall fun θ => ?_)
      have e := hin θ
      simp only [Pi.sub_apply, Function.uncurry]
      rw [e]; ring
    rw [integral_integral_swap hi]
    refine (integral_congr_ae (Eventually.of_forall hin)).trans ?_
    rw [integral_const_mul, integral_sub (hψ.const_mul _) hi3, integral_const_mul]
  -- assemble
  have hloop : ∀ b ∈ Ioc 0 B, 2 * π * I * (besselJ (μ + ν) ((2 * x * Real.sinh b : ℝ) : ℂ) *
      cexp (-((μ - ν) * b))) = I * (∫ θ in Ioc (-π) π, macPsi x μ (B + θ * I) * macK x ν (B + θ * I - 2 * b)) +
        ((∫ t in Ioi B, f π b t) - ∫ t in Ioi B, f (-π) b t) := fun b hb => by
    have hr : ∀ {θ : ℝ}, |θ| = π → IntegrableOn (f θ b) (Ioi B) := fun {θ} hθ => by
      have h1 := continuous_macPsi x μ
      have h2 := continuous_macK x ν
      refine ((integrableOn_exp_mul_Ioi (a := -(μ.re - |ν.re|)) (by linarith) B).const_mul
        (Real.exp ((|μ.im| + |ν.im|) * π))).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have := norm_macPsi_mul_ray hx μ ν hθ hb.1.le (hb.2.trans (le_of_lt ht))
      rwa [neg_mul]
    rw [← macLoop_mul hx μ ν hb.1 B, macLoop, intervalIntegral.integral_of_le (by linarith),
      ← integral_sub (hr hp) (hr hm)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [hf, ofReal_neg, neg_mul, ← sub_eq_add_neg]
  have iv := (integrableOn_macVert x μ ν B).integral_prod_left
  have ip := (integrableOn_macRay hx hκ hB.le hp).integral_prod_left
  have im := (integrableOn_macRay hx hκ hB.le hm).integral_prod_left
  have hΨ := macLoop_psi hx μ B
  rw [macLoop, intervalIntegral.integral_of_le (by linarith)] at hΨ
  have hΨ2 : ∫ t in Ioi B, (macPsi x μ (t + π * I) - macPsi x μ (t - π * I)) =
      (∫ t in Ioi B, macPsi x μ (t + (π : ℝ) * I)) - ∫ t in Ioi B, macPsi x μ (t + (-π : ℝ) * I) := by
    rw [← integral_sub (integrableOn_macPsi_ray hx hμ hp) (integrableOn_macPsi_ray hx hμ hm)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [ofReal_neg, neg_mul, ← sub_eq_add_neg]
  rw [hΨ2] at hΨ
  rw [intervalIntegral.integral_of_le hB.le, ← integral_const_mul,
    setIntegral_congr_fun measurableSet_Ioc hloop]
  have e1 := integral_add (iv.const_mul I) (ip.sub im)
  have e2 := integral_sub ip im
  simp only [Function.uncurry, Pi.sub_apply] at e1 e2
  rw [e1, e2, integral_const_mul, hvert]
  have r1 := hray hp
  have r2 := hray hm
  simp only [hf] at r1 r2
  rw [r1, r2, macE, intervalIntegral.integral_of_le (by linarith : -π ≤ π)]
  linear_combination besselK ν x * hΨ

theorem norm_macE_le {x : ℝ} (hx : 0 < x) {μ ν : ℂ} (hκ : |ν.re| < μ.re) : ∃ C : ℝ, ∀ B : ℝ, 0 < B →
    ‖macE x μ ν B‖ ≤ C * Real.exp (-((μ.re - |ν.re|) * B)) := by
  have hπ := Real.pi_pos
  obtain ⟨C₁, hC₁, h₁⟩ := norm_macKQ_le hx ν
  obtain ⟨C₂, hC₂, h₂⟩ := norm_macKR_le hx ν
  set κ := μ.re - |ν.re| with hκd
  have hκ0 : 0 < κ := by rw [hκd]; linarith
  set M := Real.exp (|μ.im| * π) with hM
  -- the pointwise bound
  have key : ∀ B t θ : ℝ, 0 < B → B ≤ t → |θ| ≤ π → (t = B ∨ Real.cos θ ≤ 0) →
      ‖macPsi x μ (t + θ * I) * (macKQ x ν t θ + macKR x ν (t - 2 * B) θ)‖ ≤
        M * (C₁ + C₂) * Real.exp (-κ * t) := fun B t θ hB hBt hθ hc => by
    have ht0 : 0 ≤ t := hB.le.trans hBt
    have habs : |t - 2 * B| ≤ t := abs_le.2 ⟨by linarith, by linarith⟩
    have q1 := h₁ t θ hθ (Or.inl ht0)
    have q2 := h₂ (t - 2 * B) θ hθ (hc.imp_left fun h => by linarith)
    have hE : Real.exp (x * (Real.cosh t * Real.cos θ)) ≤
        Real.exp (x * (Real.cosh (t - 2 * B) * Real.cos θ)) := by
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hx.le)
      rcases hc with h | h
      · rw [h, show B - 2 * B = -B by ring, Real.cosh_neg]
      · exact mul_le_mul_of_nonpos_right (cosh_le_cosh_of_le hB.le hBt) h
    have hP : Real.exp (|ν.re| * |t - 2 * B|) ≤ Real.exp (|ν.re| * t) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left habs (abs_nonneg _))
    rw [abs_of_nonneg ht0] at q1
    have q3 : Real.exp (x * (Real.cosh t * Real.cos θ)) * ‖macKR x ν (t - 2 * B) θ‖ ≤
        C₂ * Real.exp (|ν.re| * t) :=
      (mul_le_mul_of_nonneg_right hE (norm_nonneg _)).trans (q2.trans (mul_le_mul_of_nonneg_left hP hC₂))
    have hμθ : Real.exp (-(μ.re * t) + μ.im * θ) ≤ M * Real.exp (-(μ.re * t)) := by
      rw [hM, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : μ.im * θ ≤ |μ.im| * π := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hθ (abs_nonneg _)
      linarith
    rw [norm_mul, norm_macPsi]
    set E := Real.exp (x * (Real.cosh t * Real.cos θ))
    calc _ ≤ E * Real.exp (-(μ.re * t) + μ.im * θ) * (‖macKQ x ν t θ‖ + ‖macKR x ν (t - 2 * B) θ‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ = Real.exp (-(μ.re * t) + μ.im * θ) * (E * ‖macKQ x ν t θ‖ + E * ‖macKR x ν (t - 2 * B) θ‖) := by ring
      _ ≤ (M * Real.exp (-(μ.re * t))) * (C₁ * Real.exp (|ν.re| * t) + C₂ * Real.exp (|ν.re| * t)) :=
          mul_le_mul hμθ (add_le_add q1 q3) (by positivity) (by positivity)
      _ = M * (C₁ + C₂) * (Real.exp (-(μ.re * t)) * Real.exp (|ν.re| * t)) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; rw [hκd]; ring
  have hray : ∀ B : ℝ, 0 < B → ∀ θ : ℝ, |θ| = π →
      ‖∫ t in Ioi B, macPsi x μ (t + θ * I) * (macKQ x ν t θ + macKR x ν (t - 2 * B) θ)‖ ≤
        M * (C₁ + C₂) * (Real.exp (-κ * B) / κ) := fun B hB θ hθ => by
    have hcos : Real.cos θ ≤ 0 := by rw [← Real.cos_abs, hθ, Real.cos_pi]; norm_num
    refine (norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi (a := -κ) (by linarith) B).const_mul
      (M * (C₁ + C₂))) ?_).trans (le_of_eq ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact key B t θ hB (le_of_lt ht) hθ.le (Or.inr hcos)
    · rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) B, neg_div_neg_eq]
  refine ⟨M * (C₁ + C₂) * (2 * π) + 2 * (M * (C₁ + C₂) / κ), fun B hB => ?_⟩
  have v : ‖∫ θ in (-π)..π, macPsi x μ (B + θ * I) * (macKQ x ν B θ + macKR x ν (B - 2 * B) θ)‖ ≤
      M * (C₁ + C₂) * Real.exp (-κ * B) * |π - -π| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => ?_
    rw [uIoc_of_le (by linarith)] at hθ
    exact key B B θ hB le_rfl (abs_le.2 ⟨hθ.1.le, hθ.2⟩) (Or.inl rfl)
  rw [show |π - -π| = 2 * π by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]] at v
  have r1 := hray B hB π (abs_of_pos hπ)
  have r2 := hray B hB (-π) (by rw [abs_neg, abs_of_pos hπ])
  rw [macE]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_I, one_mul]
  have r3 := norm_sub_le (∫ t in Ioi B, macPsi x μ (t + (π : ℝ) * I) * (macKQ x ν t π + macKR x ν (t - 2 * B) π))
    (∫ t in Ioi B, macPsi x μ (t + (-π : ℝ) * I) * (macKQ x ν t (-π) + macKR x ν (t - 2 * B) (-π)))
  rw [show -(κ * B) = -κ * B by ring]
  calc _ ≤ M * (C₁ + C₂) * Real.exp (-κ * B) * (2 * π) + (M * (C₁ + C₂) * (Real.exp (-κ * B) / κ) +
        M * (C₁ + C₂) * (Real.exp (-κ * B) / κ)) := add_le_add v (r3.trans (add_le_add r1 r2))
    _ = _ := by ring

/-! ### Convergence -/

/-- The integrand of 10.32.16. -/
noncomputable def macJ (x : ℝ) (μ ν : ℂ) (t : ℝ) : ℂ :=
  besselJ (μ + ν) ((2 * x * Real.sinh t : ℝ) : ℂ) * cexp (-((μ - ν) * t))

theorem continuousOn_macJ {x : ℝ} (hx : 0 < x) (μ ν : ℂ) : ContinuousOn (macJ x μ ν) (Ioi 0) := fun t ht => by
  have hs : 0 < 2 * x * Real.sinh t := by
    have := Real.sinh_pos_iff.2 (show 0 < t from ht); positivity
  have h1 : ContinuousAt (besselJ (μ + ν)) ((2 * x * Real.sinh t : ℝ) : ℂ) :=
    (dlmf_10_2_2_analytic (μ + ν) _ (Complex.ofReal_mem_slitPlane.2 hs)).continuousAt
  have h2 : ContinuousAt (fun t : ℝ => ((2 * x * Real.sinh t : ℝ) : ℂ)) t := by
    have := Real.continuous_sinh; fun_prop
  exact ((ContinuousAt.comp (f := fun t : ℝ => ((2 * x * Real.sinh t : ℝ) : ℂ)) (g := besselJ (μ + ν)) h1 h2).mul (by fun_prop)).continuousWithinAt

/-- `‖J_λ(y)‖ ≤ A y^{ℜλ}` for `y ≤ 1` and `≤ K y^{−1/2}`
for `y ≥ 1`. -/
theorem exists_norm_besselJ_two (l : ℂ) : ∃ A : ℝ, 0 ≤ A ∧
    (∀ y : ℝ, 0 < y → y ≤ 1 → ‖besselJ l (y : ℂ)‖ ≤ A * y ^ l.re) ∧
    ∀ y : ℝ, 1 ≤ y → ‖besselJ l (y : ℂ)‖ ≤ A * y ^ (-(1 / 2) : ℝ) := by
  obtain ⟨A, hA, h1⟩ := exists_norm_besselJ_disk_le (ρ := ‖l‖) (norm_nonneg _)
  obtain ⟨K, hK, h2⟩ := exists_norm_besselJ_le_rpow l
  refine ⟨A + K, by positivity, fun y hy hy1 => ?_, fun y hy => ?_⟩
  · have := h1 l le_rfl (y : ℂ) (ofReal_ne_zero.2 hy.ne') (by rwa [norm_real, Real.norm_of_nonneg hy.le])
    rw [norm_real, Real.norm_of_nonneg hy.le] at this
    refine this.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · exact (h2 y hy).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem sinh_ge_self {t : ℝ} (ht : 0 ≤ t) : t ≤ Real.sinh t := Real.self_le_sinh_iff.2 ht

/-- The large-`t` bound: `‖J_λ(2x sinh t)‖ ≤ C e^{−t/2}`, `t ≥ 1`, `ℜλ ≥ −1`. -/
theorem exists_norm_macJ_large {x : ℝ} (hx : 0 < x) {l : ℂ} (hl : -1 ≤ l.re) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t : ℝ, 1 ≤ t → ‖besselJ l ((2 * x * Real.sinh t : ℝ) : ℂ)‖ ≤ C * Real.exp (-(t / 2)) := by
  obtain ⟨A, hA, h1, h2⟩ := exists_norm_besselJ_two l
  set q := x / 2 with hq
  have hq0 : 0 < q := by positivity
  refine ⟨A * (q ^ (-(1 / 2) : ℝ) + q ^ (-1 : ℝ)), by positivity, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  have hs : 0 < Real.sinh t := Real.sinh_pos_iff.2 ht0
  have hy : 0 < 2 * x * Real.sinh t := by positivity
  have hlow : q * Real.exp t ≤ 2 * x * Real.sinh t := by
    have := sinh_ge_exp_div_four ht
    rw [hq]; nlinarith
  have hE : 1 ≤ Real.exp t := Real.one_le_exp ht0.le
  have hqE : 0 < q * Real.exp t := by positivity
  have p1 : (q * Real.exp t) ^ (-(1 / 2) : ℝ) = q ^ (-(1 / 2) : ℝ) * Real.exp (-(t / 2)) := by
    rw [Real.mul_rpow hq0.le (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring
  have p2 : (q * Real.exp t) ^ (-1 : ℝ) ≤ q ^ (-1 : ℝ) * Real.exp (-(t / 2)) := by
    rw [Real.mul_rpow hq0.le (Real.exp_pos _).le, ← Real.exp_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
  have hX : 0 ≤ q ^ (-(1 / 2) : ℝ) * Real.exp (-(t / 2)) := by positivity
  have hY : 0 ≤ q ^ (-1 : ℝ) * Real.exp (-(t / 2)) := by positivity
  rcases le_total (2 * x * Real.sinh t) 1 with h | h
  · refine (h1 _ hy h).trans ?_
    rw [mul_assoc A]
    refine mul_le_mul_of_nonneg_left ?_ hA
    calc (2 * x * Real.sinh t) ^ l.re ≤ (2 * x * Real.sinh t) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hy h hl
      _ ≤ (q * Real.exp t) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_nonpos hqE hlow (by norm_num)
      _ ≤ _ := by rw [add_mul]; linarith
  · refine (h2 _ h).trans ?_
    rw [mul_assoc A]
    refine mul_le_mul_of_nonneg_left ?_ hA
    calc (2 * x * Real.sinh t) ^ (-(1 / 2) : ℝ) ≤ (q * Real.exp t) ^ (-(1 / 2) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos hqE hlow (by norm_num)
      _ ≤ _ := by rw [p1, add_mul]; linarith

theorem norm_cexp_neg_sub_mul (μ ν : ℂ) (t : ℝ) :
    ‖cexp (-((μ - ν) * t))‖ = Real.exp (-((μ - ν).re * t)) := by
  rw [norm_exp, neg_re, re_mul_ofReal]

/-- The integral 10.32.16 converges absolutely for `ℜ(μ + ν) > −1`, `ℜ(μ − ν) > −½`. -/
theorem integrableOn_macJ {x : ℝ} (hx : 0 < x) {μ ν : ℂ} (h1 : -1 < (μ + ν).re) (h2 : -1 / 2 < (μ - ν).re) :
    IntegrableOn (macJ x μ ν) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one (α := ℝ))]
  have hm := (continuousOn_macJ hx μ ν).aestronglyMeasurable measurableSet_Ioi (μ := volume)
  refine IntegrableOn.union ?_ ?_
  · obtain ⟨A, hA, a1, a2⟩ := exists_norm_besselJ_two (μ + ν)
    set σ := min (μ + ν).re 0 with hσ
    have hσ1 : -1 < σ := lt_min h1 (by norm_num)
    have hσ0 : σ ≤ 0 := min_le_right _ _
    set D := Real.exp |(μ - ν).re| with hD
    have hg : IntegrableOn (fun t : ℝ => A * ((2 * x) ^ σ * t ^ σ + 1) * D) (Ioc 0 1) := by
      have : IntegrableOn (fun t : ℝ => t ^ σ) (Ioc 0 1) :=
        (intervalIntegral.intervalIntegrable_rpow' hσ1).1
      exact (((this.const_mul _).add (integrableOn_const (by simp))).const_mul A).mul_const D
    refine hg.mono' (hm.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    have hy : 0 < 2 * x * Real.sinh t := by have := Real.sinh_pos_iff.2 ht0; positivity
    have hlow : 2 * x * t ≤ 2 * x * Real.sinh t :=
      mul_le_mul_of_nonneg_left (sinh_ge_self ht0.le) (by positivity)
    have hJ : ‖besselJ (μ + ν) ((2 * x * Real.sinh t : ℝ) : ℂ)‖ ≤ A * ((2 * x) ^ σ * t ^ σ + 1) := by
      have hpos : 0 ≤ (2 * x) ^ σ * t ^ σ := by positivity
      rcases le_total (2 * x * Real.sinh t) 1 with h | h
      · refine (a1 _ hy h).trans (mul_le_mul_of_nonneg_left ?_ hA)
        calc (2 * x * Real.sinh t) ^ (μ + ν).re ≤ (2 * x * Real.sinh t) ^ σ :=
              Real.rpow_le_rpow_of_exponent_ge hy h (min_le_left _ _)
          _ ≤ (2 * x * t) ^ σ := Real.rpow_le_rpow_of_nonpos (by positivity) hlow hσ0
          _ = (2 * x) ^ σ * t ^ σ := Real.mul_rpow (by positivity) ht0.le
          _ ≤ _ := by linarith
      · refine (a2 _ h).trans (mul_le_mul_of_nonneg_left ?_ hA)
        have := Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num : (-(1 / 2) : ℝ) ≤ 0)
        linarith
    rw [macJ, norm_mul, norm_cexp_neg_sub_mul]
    refine mul_le_mul hJ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, abs_of_pos ht0]; exact mul_le_of_le_one_right (abs_nonneg _) ht.2
  · obtain ⟨C, hC, h⟩ := exists_norm_macJ_large hx h1.le
    refine ((integrableOn_exp_mul_Ioi (a := -((μ - ν).re + 1 / 2)) (by linarith) 1).const_mul C).mono'
      (hm.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [macJ, norm_mul, norm_cexp_neg_sub_mul]
    calc _ ≤ C * Real.exp (-(t / 2)) * Real.exp (-((μ - ν).re * t)) :=
          mul_le_mul_of_nonneg_right (h t (le_of_lt ht)) (Real.exp_pos _).le
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- 10.32.16 for `ℜμ > |ℜν|`. -/
theorem besselI_mul_besselK_aux {x : ℝ} (hx : 0 < x) {μ ν : ℂ} (hκ : |ν.re| < μ.re) :
    besselI μ x * besselK ν x = ∫ t in Ioi (0 : ℝ), macJ x μ ν t := by
  have h0 : (2 * π * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)) I_ne_zero
  have hab := abs_lt.1 hκ
  have hi := integrableOn_macJ hx (μ := μ) (ν := ν) (by rw [add_re]; linarith) (by rw [sub_re]; linarith)
  have t1 := (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id).const_mul (2 * π * I)
  obtain ⟨C, hC⟩ := norm_macE_le hx hκ
  have t2 : Tendsto (macE x μ ν) atTop (𝓝 0) := by
    have h1 : Tendsto (fun B : ℝ => (μ.re - |ν.re|) * B) atTop atTop :=
      tendsto_id.const_mul_atTop (by linarith)
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C
    rw [mul_zero] at h2
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_gt_atTop 0] with B hB using hC B hB
  have t3 := (t2.const_mul (1 / 2 : ℂ)).const_sub (2 * π * I * (besselI μ x * besselK ν x))
  rw [mul_zero, sub_zero] at t3
  refine mul_left_cancel₀ h0 (tendsto_nhds_unique (t3.congr' ?_) t1)
  filter_upwards [eventually_gt_atTop 0] with B hB
  exact (integral_macJ_eq hx hκ hB).symm

/-! ### The recurrence -/

/-- `d/dt [J_{μ+ν+1}(2x sinh t)e^{−(μ−ν+1)t}]`. -/
theorem hasDerivAt_macJ {x : ℝ} (hx : 0 < x) (μ ν : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (macJ x (μ + 1) ν) (x * macJ x μ ν t - x * macJ x (μ + 2) ν t -
      2 * (μ + 1) * macJ x (μ + 1) ν t) t := by
  set y : ℝ := 2 * x * Real.sinh t with hy
  have hy0 : 0 < y := by have := Real.sinh_pos_iff.2 ht; positivity
  have hyc : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy0.ne'
  have hys : (y : ℂ) ∈ slitPlane := Complex.ofReal_mem_slitPlane.2 hy0
  set l : ℂ := μ + ν with hl
  have d1 := besselJ_deriv_add (l + 1) hys
  have hrec := besselJ_rec (l + 1) hyc
  rw [add_sub_cancel_right, show l + 1 + 1 = l + 2 by ring] at hrec
  rw [show l + 1 + 1 = l + 2 by ring] at d1
  have hJ : HasDerivAt (besselJ (l + 1)) (deriv (besselJ (l + 1)) y) (y : ℂ) :=
    (dlmf_10_2_2_analytic (l + 1) _ hys).differentiableAt.hasDerivAt
  have hin : HasDerivAt (fun t : ℝ => ((2 * x * Real.sinh t : ℝ) : ℂ)) ((2 * x * Real.cosh t : ℝ) : ℂ) t :=
    ((Real.hasDerivAt_sinh t).const_mul (2 * x)).ofReal_comp
  have hcomp := HasDerivAt.comp t (h₂ := besselJ (l + 1)) hJ hin
  have hexp : HasDerivAt (fun t : ℝ => cexp (-((μ + 1 - ν) * t)))
      (cexp (-((μ + 1 - ν) * t)) * -(μ + 1 - ν)) t := by
    have : HasDerivAt (fun w : ℂ => cexp (-((μ + 1 - ν) * w)))
        (cexp (-((μ + 1 - ν) * t)) * -(μ + 1 - ν)) (t : ℂ) := by
      have := (((hasDerivAt_id (t : ℂ)).const_mul (μ + 1 - ν)).neg).cexp
      simpa using this
    exact this.comp_ofReal
  have h := hcomp.mul hexp
  have hfun : macJ x (μ + 1) ν = (besselJ (l + 1) ∘ fun t : ℝ => ((2 * x * Real.sinh t : ℝ) : ℂ)) *
      fun t : ℝ => cexp (-((μ + 1 - ν) * t)) := by
    funext s; simp only [macJ, Pi.mul_apply, Function.comp, hl]; congr 2; ring
  rw [hfun]
  refine h.congr_deriv ?_
  simp only [Function.comp, macJ, Pi.mul_apply]
  rw [← hy, d1, show μ + 2 + ν = l + 2 by rw [hl]; ring, ← hl]
  -- exponentials
  set e : ℂ := cexp (-((μ + 1 - ν) * t)) with he
  have e0 : cexp (-((μ - ν) * t)) = e * ((Real.exp t : ℝ) : ℂ) := by
    rw [he, ofReal_exp, ← Complex.exp_add]; congr 1; ring
  have e2 : cexp (-((μ + 2 - ν) * t)) = e * ((Real.exp (-t) : ℝ) : ℂ) := by
    rw [he, ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have hc1 : ((Real.exp t : ℝ) : ℂ) = ((Real.cosh t : ℝ) : ℂ) + ((Real.sinh t : ℝ) : ℂ) := by
    rw [← ofReal_add, Real.cosh_add_sinh]
  have hc2 : ((Real.exp (-t) : ℝ) : ℂ) = ((Real.cosh t : ℝ) : ℂ) - ((Real.sinh t : ℝ) : ℂ) := by
    rw [← ofReal_sub, Real.cosh_sub_sinh]
  rw [e0, e2, hc1, hc2]
  have hyv : (y : ℂ) = 2 * x * ((Real.sinh t : ℝ) : ℂ) := by rw [hy]; push_cast; ring
  have r : 2 * x * ((Real.sinh t : ℝ) : ℂ) * (besselJ l y + besselJ (l + 2) y) =
      2 * (l + 1) * besselJ (l + 1) y := by
    rw [hrec, ← hyv]; field_simp
  have r' : 2 * ((l + 1) / y * besselJ (l + 1) y) = besselJ l y + besselJ (l + 2) y := by
    rw [hrec]; ring
  have hμ : 2 * (μ + 1) = (l + 1) + (μ + 1 - ν) := by rw [hl]; ring
  have hcv : ((2 * x * Real.cosh t : ℝ) : ℂ) = 2 * x * ((Real.cosh t : ℝ) : ℂ) := by
    rw [ofReal_mul, ofReal_mul, ofReal_ofNat]
  rw [hμ, hcv]
  linear_combination (x * ((Real.cosh t : ℝ) : ℂ) * e) * r' - (e / 2) * r

theorem integral_macJ_rec {x : ℝ} (hx : 0 < x) {μ ν : ℂ} (h1 : -1 < (μ + ν).re) (h2 : -1 / 2 < (μ - ν).re) :
    ∫ t in Ioi (0 : ℝ), macJ x μ ν t = (∫ t in Ioi (0 : ℝ), macJ x (μ + 2) ν t) +
      2 * (μ + 1) / x * ∫ t in Ioi (0 : ℝ), macJ x (μ + 1) ν t := by
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have r1 : (μ + 1 + ν).re = (μ + ν).re + 1 := by simp; ring
  have r2 : (μ + 1 - ν).re = (μ - ν).re + 1 := by simp; ring
  have r3 : (μ + 2 + ν).re = (μ + ν).re + 2 := by simp; ring
  have r4 : (μ + 2 - ν).re = (μ - ν).re + 2 := by simp; ring
  have i0 := integrableOn_macJ hx h1 h2
  have i1 := integrableOn_macJ hx (μ := μ + 1) (ν := ν) (by rw [r1]; linarith) (by rw [r2]; linarith)
  have i2 := integrableOn_macJ hx (μ := μ + 2) (ν := ν) (by rw [r3]; linarith) (by rw [r4]; linarith)
  -- the boundary values
  obtain ⟨A, hA, a1, -⟩ := exists_norm_besselJ_two (μ + 1 + ν)
  have hz : macJ x (μ + 1) ν 0 = 0 := by
    have : μ + 1 + ν ≠ 0 := fun h => by
      have := congrArg Complex.re h; rw [r1, zero_re] at this; linarith
    simp [macJ, besselJ, zero_cpow this]
  have hcont : ContinuousWithinAt (macJ x (μ + 1) ν) (Ici 0) 0 := by
    rw [← insert_Ioi, continuousWithinAt_insert_self, ContinuousWithinAt, hz]
    have hin : Tendsto (fun t : ℝ => 2 * x * Real.sinh t) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℝ => 2 * x * Real.sinh t) (𝓝 0) (𝓝 (2 * x * Real.sinh 0)) :=
        (Real.continuous_sinh.const_mul (2 * x)).tendsto 0
      rw [Real.sinh_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hp : Tendsto (fun t : ℝ => A * (2 * x * Real.sinh t) ^ (μ + 1 + ν).re *
        Real.exp (-((μ + 1 - ν).re * t))) (𝓝[>] 0) (𝓝 0) := by
      have p1 := ((Real.continuousAt_rpow_const 0 (μ + 1 + ν).re (Or.inr (by rw [r1]; linarith))).tendsto.comp
        hin).const_mul A
      rw [Real.zero_rpow (by rw [r1]; linarith), mul_zero] at p1
      have p2 : Tendsto (fun t : ℝ => Real.exp (-((μ + 1 - ν).re * t))) (𝓝[>] 0)
          (𝓝 (Real.exp (-((μ + 1 - ν).re * 0)))) :=
        ((by fun_prop : Continuous fun t : ℝ => Real.exp (-((μ + 1 - ν).re * t))).tendsto 0).mono_left
          nhdsWithin_le_nhds
      have := p1.mul p2
      rwa [zero_mul] at this
    refine squeeze_zero_norm' ?_ hp
    filter_upwards [self_mem_nhdsWithin, hin.eventually (gt_mem_nhds one_pos)] with t ht ht1
    have hs : 0 < 2 * x * Real.sinh t := by
      have := Real.sinh_pos_iff.2 (show 0 < t from ht); positivity
    rw [macJ, norm_mul, norm_cexp_neg_sub_mul]
    exact mul_le_mul_of_nonneg_right (a1 _ hs ht1.le) (Real.exp_pos _).le
  have htop : Tendsto (macJ x (μ + 1) ν) atTop (𝓝 0) := by
    obtain ⟨C, hC, h⟩ := exists_norm_macJ_large hx (l := μ + 1 + ν) (by rw [r1]; linarith)
    have q1 : Tendsto (fun t : ℝ => ((μ + 1 - ν).re + 1 / 2) * t) atTop atTop :=
      tendsto_id.const_mul_atTop (by rw [r2]; linarith)
    have q2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp q1).const_mul C
    rw [mul_zero] at q2
    refine squeeze_zero_norm' ?_ q2
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [macJ, norm_mul, norm_cexp_neg_sub_mul]
    calc _ ≤ C * Real.exp (-(t / 2)) * Real.exp (-((μ + 1 - ν).re * t)) :=
          mul_le_mul_of_nonneg_right (h t ht) (Real.exp_pos _).le
      _ = _ := by simp only [Function.comp]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hF := integral_Ioi_of_hasDerivAt_of_tendsto hcont (fun t ht => hasDerivAt_macJ hx μ ν ht)
    (((i0.const_mul (x : ℂ)).sub (i2.const_mul (x : ℂ))).sub (i1.const_mul (2 * (μ + 1)))) htop
  have s1 := integral_sub ((i0.const_mul (x : ℂ)).sub (i2.const_mul (x : ℂ))) (i1.const_mul (2 * (μ + 1)))
  have s2 := integral_sub (i0.const_mul (x : ℂ)) (i2.const_mul (x : ℂ))
  simp only [Pi.sub_apply] at s1
  rw [s1, s2, integral_const_mul, integral_const_mul, integral_const_mul, hz, sub_zero] at hF
  field_simp
  linear_combination hF

/-- 10.32.16 with the upper signs. -/
theorem dlmf_10_32_16_upper {x : ℝ} (hx : 0 < x) {μ ν : ℂ} (h1 : -1 / 2 < (μ - ν).re)
    (h2 : -1 < (μ + ν).re) : besselI μ x * besselK ν x = ∫ t in Ioi (0 : ℝ), macJ x μ ν t := by
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have h1' := h1
  have h2' := h2
  rw [sub_re] at h1'
  rw [add_re] at h2'
  have e1 := besselI_mul_besselK_aux hx (μ := μ + 1) (ν := ν) (by
    rw [add_re, one_re, abs_lt]; constructor <;> linarith)
  have e2 := besselI_mul_besselK_aux hx (μ := μ + 2) (ν := ν) (by
    rw [add_re, show (2 : ℂ).re = 2 from rfl, abs_lt]; constructor <;> linarith)
  have hr := besselI_rec (μ + 1) hxc
  rw [add_sub_cancel_right, show μ + 1 + 1 = μ + 2 by ring] at hr
  rw [integral_macJ_rec hx h2 h1, ← e1, ← e2]
  linear_combination besselK ν x * hr

/-- **DLMF 10.32.16**: for `x > 0`, `ℜ(μ∓ν) > −½`, `ℜ(μ±ν) > −1`,
`I_μ(x)K_ν(x) = ∫₀^∞ J_{μ±ν}(2x sinh t)e^{(−μ±ν)t} dt`. -/
theorem dlmf_10_32_16 {x : ℝ} (hx : 0 < x) (μ ν : ℂ) :
    (-1 / 2 < (μ - ν).re → -1 < (μ + ν).re → besselI μ x * besselK ν x =
      ∫ t in Ioi (0 : ℝ), besselJ (μ + ν) (2 * x * Real.sinh t) * cexp ((-μ + ν) * t)) ∧
    (-1 / 2 < (μ + ν).re → -1 < (μ - ν).re → besselI μ x * besselK ν x =
      ∫ t in Ioi (0 : ℝ), besselJ (μ - ν) (2 * x * Real.sinh t) * cexp ((-μ - ν) * t)) := by
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  constructor <;> intro h1 h2
  · rw [dlmf_10_32_16_upper hx h1 h2]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [macJ]; push_cast; ring_nf
  · have h := dlmf_10_32_16_upper hx (μ := μ) (ν := -ν) (by rwa [sub_neg_eq_add])
      (by rwa [← sub_eq_add_neg])
    rw [dlmf_10_27_3 ν hxc] at h
    rw [h]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [macJ]; push_cast; ring_nf

end Azurite.DLMF
