/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section11Mellin
public import Azurite.Texts.DLMF.Chapter1.Section14TableHyperbolic
public import Mathlib.Analysis.MellinInversion

@[expose] public section

/-!
# DLMF 9.11.18

`∫_0^∞ Ai⁴(t) dt = ln 3/(24π²)`.

Method (Mellin–Parseval). With `f = Ai²` and `M(α) = 𝓜f(α)` given by 9.11.15, Mellin inversion
(`mellinInv_mellin_eq`, on `ℜα = 1/2`) and Fubini give
`∫_0^∞ f² = (2π)^{−1} ∫_ℝ M(½ + iy) M(½ − iy) dy`. By the reflection formula,
`Γ(½ + iy)Γ(½ − iy) = π/cosh πy` and `Γ(1 + iy/3)Γ(1 − iy/3) = (πy/3)/sinh(πy/3)`, so
`M(½ + iy)M(½ − iy) = sinh(πy/3)/(12π y cosh πy)`. Finally
`∫_ℝ sinh(πy/3)/(y cosh πy) dy = ∫_0^{π/3} ∫_ℝ cosh(sy)/cosh(πy) dy ds`
`= ∫_0^{π/3} sec(s/2) ds = ln 3`
(Table 1.14.1, row 7 at `x = 0`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-! ### `∫_ℝ sinh(πy/3)/(y cosh πy) dy = ln 3` -/

theorem integrable_rexp_neg_mul_abs {b : ℝ} (hb : 0 < b) :
    Integrable fun t : ℝ => Real.exp (-b * |t|) := by
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-b * |t|)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hb).congr_fun (fun t ht => by
      simp only; rw [abs_of_pos ht]) measurableSet_Ioi
  have h2 : IntegrableOn (fun t : ℝ => Real.exp (-b * |t|)) (Iic 0) := by
    have h1' : IntegrableOn (fun t : ℝ => Real.exp (-b * |t|)) (Ici (-(0 : ℝ))) := by
      rw [neg_zero]; exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr h1
    have := h1'.comp_neg_Iic
    simpa using this
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact h2.union h1

theorem cosh_div_cosh_le {s t : ℝ} (hs : |s| ≤ π / 3) :
    Real.cosh (s * t) / Real.cosh (π * t) ≤ 2 * Real.exp (-(2 * π / 3) * |t|) := by
  have hc := Real.cosh_pos (π * t)
  rw [div_le_iff₀ hc]
  have h1 : Real.cosh (s * t) ≤ Real.exp (π / 3 * |t|) := by
    have e : Real.cosh (s * t) ≤ Real.exp |s * t| := by
      rw [Real.cosh_eq]
      have := Real.exp_le_exp.2 (le_abs_self (s * t))
      have := Real.exp_le_exp.2 (neg_le_abs (s * t))
      linarith
    refine e.trans (Real.exp_le_exp.2 ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hs (abs_nonneg t)
  have h2 : Real.exp (π * |t|) ≤ 2 * Real.cosh (π * t) := by
    rw [Real.cosh_eq]
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]; nlinarith [Real.exp_pos (-(π * t))]
    · rw [abs_of_neg ht, show π * -t = -(π * t) by ring]; nlinarith [Real.exp_pos (π * t)]
  calc Real.cosh (s * t) ≤ Real.exp (π / 3 * |t|) := h1
    _ = Real.exp (-(2 * π / 3) * |t|) * Real.exp (π * |t|) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(2 * π / 3) * |t|) * (2 * Real.cosh (π * t)) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = _ := by ring

/-- The sech integral: `∫_ℝ cosh(at)/cosh(πt) dt = sec(a/2)` (Table 1.14.1, row 7, at `x = 0`). -/
theorem integral_cosh_div_cosh {a : ℝ} (ha1 : -π < a) (ha2 : a < π) :
    ∫ t, Real.cosh (a * t) / Real.cosh (π * t) = 1 / Real.cos (a / 2) := by
  have h := dlmf_table_1_14_1_r7 ha1 ha2 0
  simp only [dlmfFourier, ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
    Real.cosh_zero, zero_div] at h
  rw [integral_complex_ofReal] at h
  have hc2 : 0 < Real.cos (a / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hca : 1 + Real.cos a = 2 * Real.cos (a / 2) ^ 2 := by
    rw [show a = 2 * (a / 2) by ring, Real.cos_two_mul]; ring_nf
  have hs : √(2 * π) * √(2 / π) = 2 := by
    rw [← Real.sqrt_mul (by positivity), show 2 * π * (2 / π) = 2 ^ 2 by
      field_simp, Real.sqrt_sq (by norm_num)]
  have hs0 : (√(2 * π) : ℝ) ≠ 0 := by positivity
  have h' : ∫ t, Real.cosh (a * t) / Real.cosh (π * t) =
      √(2 * π) * (√(2 / π) * (Real.cos (a / 2) / (1 + Real.cos a))) := by
    have := congrArg (fun z : ℂ => ((√(2 * π) : ℝ) : ℂ) * z) h
    rw [← mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero.2 hs0), one_mul] at this
    exact_mod_cast this
  rw [h', hca]
  field_simp
  linear_combination hs

theorem sinh_div_eq_integral {a t : ℝ} (ht : t ≠ 0) :
    Real.sinh (a * t) / t = ∫ s in (0 : ℝ)..a, Real.cosh (s * t) := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) a,
      HasDerivAt (fun s => Real.sinh (s * t) / t) (Real.cosh (s * t)) s :=
    fun s _ => by
      have := ((Real.hasDerivAt_sinh (s * t)).comp s ((hasDerivAt_id s).mul_const t)).div_const t
      refine this.congr_deriv ?_
      simp only [one_mul]
      field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_cosh.comp (continuous_id.mul continuous_const)).intervalIntegrable _ _)]
  simp

/-- `∫_0^{a} sec(s/2) ds = 2 ln((1 + sin(a/2))/cos(a/2))`, `|a| < π`. -/
theorem integral_sec_half {a : ℝ} (ha1 : -π < a) (ha2 : a < π) :
    ∫ s in (0 : ℝ)..a, 1 / Real.cos (s / 2) =
      2 * Real.log ((1 + Real.sin (a / 2)) / Real.cos (a / 2)) := by
  have hcos : ∀ s ∈ uIcc (0 : ℝ) a, 0 < Real.cos (s / 2) := fun s hs => by
    rcases le_total 0 a with h | h
    · rw [uIcc_of_le h] at hs
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · rw [uIcc_of_ge h] at hs
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsin : ∀ s ∈ uIcc (0 : ℝ) a, 0 < 1 + Real.sin (s / 2) := fun s hs => by
    have h1 := Real.neg_one_le_sin (s / 2)
    have h2 := hcos s hs
    rcases h1.lt_or_eq with h | h
    · linarith
    · have := Real.sin_sq_add_cos_sq (s / 2)
      rw [← h] at this
      nlinarith
  have hd : ∀ s ∈ uIcc (0 : ℝ) a, HasDerivAt
      (fun s => 2 * Real.log ((1 + Real.sin (s / 2)) / Real.cos (s / 2)))
      (1 / Real.cos (s / 2)) s :=
    fun s hs => by
      have hc := hcos s hs
      have hp := hsin s hs
      have h1 : HasDerivAt (fun s => Real.sin (s / 2)) (Real.cos (s / 2) * (1 / 2)) s :=
        ((hasDerivAt_id' s).div_const 2).sin
      have h2 : HasDerivAt (fun s => Real.cos (s / 2)) (-Real.sin (s / 2) * (1 / 2)) s :=
        ((hasDerivAt_id' s).div_const 2).cos
      have := (((h1.const_add 1).div h2 hc.ne').log (div_pos hp hc).ne').const_mul 2
      refine this.congr_deriv ?_
      simp only [Pi.div_apply]
      have hsc := Real.sin_sq_add_cos_sq (s / 2)
      field_simp
      linear_combination hsc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (ContinuousOn.intervalIntegrable
    (fun s hs => (continuousAt_const.div
      (Real.continuous_cos.comp (continuous_id.div_const 2)).continuousAt
      (hcos s hs).ne').continuousWithinAt))]
  simp

/-- **`∫_ℝ sinh(πy/3)/(y cosh πy) dy = ln 3`**. -/
theorem integral_sinh_div_mul_cosh :
    ∫ y, Real.sinh (π / 3 * y) / (y * Real.cosh (π * y)) = Real.log 3 := by
  set ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (π / 3))
  set F : ℝ → ℝ → ℝ := fun y s => Real.cosh (s * y) / Real.cosh (π * y)
  have hmeas : (volume : Measure ℝ).prod ν =
      ((volume : Measure ℝ).prod volume).restrict (univ ×ˢ Ioc (0 : ℝ) (π / 3)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hint : Integrable (Function.uncurry F) ((volume : Measure ℝ).prod ν) := by
    have hb : Integrable (fun z : ℝ × ℝ => 2 * Real.exp (-(2 * π / 3) * |z.1|) * 1)
        ((volume : Measure ℝ).prod ν) :=
      ((integrable_rexp_neg_mul_abs (by positivity : (0 : ℝ) < 2 * π / 3)).const_mul 2).mul_prod
        (integrable_const (1 : ℝ))
    refine hb.mono' (Continuous.aestronglyMeasurable (by
      unfold Function.uncurry F
      exact (Real.continuous_cosh.comp (by fun_prop)).div
        (Real.continuous_cosh.comp (by fun_prop)) fun z => (Real.cosh_pos _).ne')) ?_
    rw [hmeas]
    refine (ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioc)).2
      (Eventually.of_forall fun z hz => ?_)
    obtain ⟨-, hz⟩ := hz
    have hs : |z.2| ≤ π / 3 := abs_le.2 ⟨by linarith [hz.1, Real.pi_pos], hz.2⟩
    simp only [Function.uncurry, F, mul_one]
    rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.cosh_pos _) (Real.cosh_pos _))]
    exact cosh_div_cosh_le hs
  have e1 : ∫ y, Real.sinh (π / 3 * y) / (y * Real.cosh (π * y)) = ∫ y, ∫ s, F y s ∂ν := by
    refine integral_congr_ae ((Measure.ae_ne volume 0).mono fun y hy => ?_)
    simp only [F, ν]
    rw [integral_div, ← intervalIntegral.integral_of_le (by positivity),
      ← sinh_div_eq_integral hy, div_div]
  rw [e1, integral_integral_swap hint]
  have e2 : ∫ s, ∫ y, F y s ∂volume ∂ν = ∫ s in (0 : ℝ)..π / 3, 1 / Real.cos (s / 2) := by
    rw [intervalIntegral.integral_of_le (by positivity)]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    exact integral_cosh_div_cosh (by linarith [hs.1, Real.pi_pos]) (by linarith [hs.2, Real.pi_pos])
  rw [e2, integral_sec_half (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
    show π / 3 / 2 = π / 6 by ring, Real.sin_pi_div_six, Real.cos_pi_div_six]
  have h3 : (1 + 1 / 2 : ℝ) / (√3 / 2) = √3 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have h0 : (√3 : ℝ) ≠ 0 := by positivity
    field_simp
    linarith
  rw [h3, Real.log_sqrt (by norm_num)]
  ring

/-! ### The Mellin transform of `Ai²` on `ℜα = 1/2` -/

/-- The right side of 9.11.15. -/
noncomputable def airySqMellin (α : ℂ) : ℂ :=
  2 * Gamma α / ((Real.sqrt π : ℂ) * (12 : ℂ) ^ ((2 * α + 5) / 6) * Gamma (α / 3 + 5 / 6))

theorem airySqMellin_conj (α : ℂ) : airySqMellin (conj α) = conj (airySqMellin α) := by
  unfold airySqMellin
  have harg : (12 : ℂ).arg ≠ π := by
    rw [show (12 : ℂ) = ((12 : ℝ) : ℂ) by norm_num, arg_ofReal_of_nonneg (by norm_num)]
    exact Real.pi_pos.ne
  have h12 : (12 : ℂ) ^ ((2 * conj α + 5) / 6) = conj ((12 : ℂ) ^ ((2 * α + 5) / 6)) := by
    rw [show (2 * conj α + 5) / 6 = conj ((2 * α + 5) / 6) by
      rw [map_div₀, map_add, map_mul, map_ofNat, map_ofNat, map_ofNat],
      cpow_conj _ _ harg, map_ofNat]
  have h3 : conj α / 3 + 5 / 6 = conj (α / 3 + 5 / 6) := by
    rw [map_add, map_div₀, map_div₀, map_ofNat, map_ofNat, map_ofNat]
  rw [h12, Gamma_conj, h3, Gamma_conj, map_div₀, map_mul, map_mul, map_mul, map_ofNat,
    conj_ofReal]

theorem sinh_le_mul_cosh {u : ℝ} (hu : 0 ≤ u) : Real.sinh u ≤ u * Real.cosh u := by
  have hm : MonotoneOn (fun u => u * Real.cosh u - Real.sinh u) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (by fun_prop) fun x hx => ?_
    rw [interior_Ici] at hx
    have hd : HasDerivAt (fun u => u * Real.cosh u - Real.sinh u) (x * Real.sinh x) x := by
      have := ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
      refine this.congr_deriv ?_
      simp only [id_eq]; ring
    rw [hd.deriv]
    exact mul_nonneg (le_of_lt hx) (Real.sinh_nonneg_iff.2 (le_of_lt hx))
  have := hm (le_refl (0 : ℝ)) hu hu
  simp at this
  linarith

theorem abs_sinh_div_le {a y : ℝ} (ha : 0 < a) (hy : y ≠ 0) :
    |Real.sinh (a * y) / y| ≤ a * Real.cosh (a * y) := by
  rcases lt_or_gt_of_ne hy with h | h
  · have h1 := sinh_le_mul_cosh (u := a * -y) (by nlinarith)
    rw [abs_div, abs_of_neg h, mul_neg, Real.sinh_neg, Real.cosh_neg] at *
    rw [abs_of_neg (Real.sinh_neg_iff.2 (by nlinarith)), div_le_iff₀ (by linarith)]
    nlinarith [Real.cosh_pos (a * y)]
  · have h1 := sinh_le_mul_cosh (u := a * y) (by positivity)
    rw [abs_div, abs_of_pos h, abs_of_pos (Real.sinh_pos_iff.2 (by positivity)),
      div_le_iff₀ h]
    nlinarith [Real.cosh_pos (a * y)]

/-- `M(½ + iy) M(½ − iy) = sinh(πy/3)/(12π y cosh πy)`, `y ≠ 0`. -/
theorem airySqMellin_mul_conj {y : ℝ} (hy : y ≠ 0) :
    airySqMellin (1 / 2 + y * I) * airySqMellin (1 / 2 - y * I) =
      ((Real.sinh (π / 3 * y) / (12 * π * y * Real.cosh (π * y)) : ℝ) : ℂ) := by
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy
  -- `Γ(½ + iy)Γ(½ − iy) = π/cosh πy`
  have g1 : Gamma (1 / 2 + y * I) * Gamma (1 / 2 - y * I) = π / Real.cosh (π * y) := by
    have := Complex.Gamma_mul_Gamma_one_sub (1 / 2 + y * I)
    rw [show 1 - (1 / 2 + y * I) = 1 / 2 - y * I by ring] at this
    rw [this, show (π : ℂ) * (1 / 2 + y * I) = (π * y : ℝ) * I + π / 2 by push_cast; ring,
      Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two, Complex.cos_mul_I,
      ← ofReal_cosh]
    ring
  -- `Γ(1 + iu)Γ(1 − iu) = πu/sinh πu`, `u = y/3`
  have g3 : Gamma ((1 / 2 + y * I) / 3 + 5 / 6) * Gamma ((1 / 2 - y * I) / 3 + 5 / 6) =
      π * (y / 3) / Real.sinh (π / 3 * y) := by
    set u : ℂ := (y / 3 : ℝ) * I
    have hu : u ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 (by positivity)) I_ne_zero
    rw [show (1 / 2 + y * I) / 3 + 5 / 6 = u + 1 by simp only [u]; push_cast; ring,
      show (1 / 2 - y * I) / 3 + 5 / 6 = 1 - u by simp only [u]; push_cast; ring,
      Complex.Gamma_add_one _ hu, mul_assoc, Complex.Gamma_mul_Gamma_one_sub,
      show (π : ℂ) * u = (π * (y / 3) : ℝ) * I by simp only [u]; push_cast; ring,
      Complex.sin_mul_I, ← ofReal_sinh, show π * (y / 3) = π / 3 * y by ring]
    have hs : (Real.sinh (π / 3 * y) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by
      rcases lt_or_gt_of_ne hy with h | h
      · exact (Real.sinh_neg_iff.2 (by nlinarith [Real.pi_pos])).ne
      · exact (Real.sinh_pos_iff.2 (by positivity)).ne')
    simp only [u]
    field_simp
    push_cast
    ring
  have g12 : (12 : ℂ) ^ ((2 * (1 / 2 + y * I) + 5) / 6) * (12 : ℂ) ^ ((2 * (1 / 2 - y * I) + 5) / 6)
      = 144 := by
    rw [← cpow_add _ _ (by norm_num), show (2 * (1 / 2 + y * I) + 5) / 6 +
      (2 * (1 / 2 - y * I) + 5) / 6 = 2 by ring, cpow_two]
    norm_num
  have hG1 := Complex.Gamma_ne_zero_of_re_pos (s := 1 / 2 + y * I) (by simp)
  have hG2 := Complex.Gamma_ne_zero_of_re_pos (s := 1 / 2 - y * I) (by simp)
  have hG3 := Complex.Gamma_ne_zero_of_re_pos (s := (1 / 2 + y * I) / 3 + 5 / 6) (by simp; norm_num)
  have hG4 := Complex.Gamma_ne_zero_of_re_pos (s := (1 / 2 - y * I) / 3 + 5 / 6) (by simp; norm_num)
  have hsp : ((Real.sqrt π : ℝ) : ℂ) ^ 2 = π := by rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have hsp0 : ((Real.sqrt π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  have hc : (Real.cosh (π * y) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.cosh_pos _).ne'
  have h12a := (cpow_ne_zero_iff (x := (12 : ℂ)) (y := (2 * (1 / 2 + y * I) + 5) / 6)).2
    (Or.inl (by norm_num))
  have h12b := (cpow_ne_zero_iff (x := (12 : ℂ)) (y := (2 * (1 / 2 - y * I) + 5) / 6)).2
    (Or.inl (by norm_num))
  unfold airySqMellin
  have key : 2 * Gamma (1 / 2 + y * I) / (((Real.sqrt π : ℝ) : ℂ) *
      (12 : ℂ) ^ ((2 * (1 / 2 + y * I) + 5) / 6) * Gamma ((1 / 2 + y * I) / 3 + 5 / 6)) *
      (2 * Gamma (1 / 2 - y * I) / (((Real.sqrt π : ℝ) : ℂ) *
      (12 : ℂ) ^ ((2 * (1 / 2 - y * I) + 5) / 6) * Gamma ((1 / 2 - y * I) / 3 + 5 / 6))) =
      4 * (Gamma (1 / 2 + y * I) * Gamma (1 / 2 - y * I)) / (((Real.sqrt π : ℝ) : ℂ) ^ 2 *
        ((12 : ℂ) ^ ((2 * (1 / 2 + y * I) + 5) / 6) * (12 : ℂ) ^ ((2 * (1 / 2 - y * I) + 5) / 6)) *
        (Gamma ((1 / 2 + y * I) / 3 + 5 / 6) * Gamma ((1 / 2 - y * I) / 3 + 5 / 6))) := by
    field_simp
    ring
  rw [key, g1, g3, g12, hsp]
  have hs : (Real.sinh (π / 3 * y) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by
    rcases lt_or_gt_of_ne hy with h | h
    · exact (Real.sinh_neg_iff.2 (by nlinarith [Real.pi_pos])).ne
    · exact (Real.sinh_pos_iff.2 (by positivity)).ne')
  push_cast
  field_simp
  ring

theorem norm_airySqMellin_le {y : ℝ} (hy : y ≠ 0) :
    ‖airySqMellin (1 / 2 + y * I)‖ ≤ Real.exp (-(π / 3) * |y|) := by
  have hc : conj (1 / 2 + (y : ℂ) * I) = 1 / 2 - y * I := by
    rw [map_add, map_mul, conj_ofReal, conj_I, map_div₀, map_one, map_ofNat]; ring
  have h2 : ‖airySqMellin (1 / 2 + y * I)‖ ^ 2 =
      |Real.sinh (π / 3 * y) / (12 * π * y * Real.cosh (π * y))| := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← airySqMellin_mul_conj hy, ← hc,
      airySqMellin_conj, norm_mul, RCLike.norm_conj, sq]
  have hb := abs_sinh_div_le (a := π / 3) (by positivity) hy
  have hcc := cosh_div_cosh_le (s := π / 3) (t := y) (by rw [abs_of_pos (by positivity)])
  have hcp := Real.cosh_pos (π * y)
  have e1 : |Real.sinh (π / 3 * y) / (12 * π * y * Real.cosh (π * y))| =
      |Real.sinh (π / 3 * y) / y| / (12 * π * Real.cosh (π * y)) := by
    rw [abs_div, abs_div, abs_mul, abs_mul, abs_of_pos hcp,
      abs_of_pos (by positivity : (0 : ℝ) < 12 * π)]
    field_simp
  have h3 : ‖airySqMellin (1 / 2 + y * I)‖ ^ 2 ≤ Real.exp (-(π / 3) * |y|) ^ 2 := by
    rw [h2, e1, div_le_iff₀ (by positivity), ← Real.exp_natCast_mul]
    have e2 : Real.exp (((2 : ℕ) : ℝ) * (-(π / 3) * |y|)) = Real.exp (-(2 * π / 3) * |y|) := by
      congr 1; push_cast; ring
    rw [e2]
    have h4 : Real.cosh (π / 3 * y) ≤ 2 * Real.exp (-(2 * π / 3) * |y|) * Real.cosh (π * y) :=
      (div_le_iff₀ hcp).1 hcc
    have h5 : π / 3 * Real.cosh (π / 3 * y) ≤
        Real.exp (-(2 * π / 3) * |y|) * (12 * π * Real.cosh (π * y)) := by
      have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ π / 3)
      have hpos : 0 ≤ Real.exp (-(2 * π / 3) * |y|) * Real.cosh (π * y) * π := by positivity
      nlinarith
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos _).le (by norm_num)).1 h3

theorem continuous_airySqMellin_line : Continuous fun y : ℝ => airySqMellin (1 / 2 + y * I) := by
  have hG : ∀ s : ℂ, 0 < s.re → ContinuousAt Gamma s := fun s hs =>
    (Complex.differentiableAt_Gamma s fun m h => by
      have := congrArg re h; simp at this; linarith [m.cast_nonneg (α := ℝ)]).continuousAt
  unfold airySqMellin
  refine continuous_iff_continuousAt.2 fun y => ?_
  have hl : Continuous fun y : ℝ => (1 / 2 : ℂ) + y * I := by fun_prop
  refine ContinuousAt.div (continuousAt_const.mul ((hG _ (by simp)).comp hl.continuousAt))
    ((continuousAt_const.mul (continuousAt_const.cpow (by fun_prop) (Or.inl (by norm_num)))).mul
      ((hG _ (by simp; norm_num)).comp (by fun_prop))) ?_
  refine mul_ne_zero (mul_ne_zero (ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne')
    ((cpow_ne_zero_iff).2 (Or.inl (by norm_num)))) (Complex.Gamma_ne_zero_of_re_pos ?_)
  simp; norm_num

theorem integrable_airySqMellin_line : Integrable fun y : ℝ => airySqMellin (1 / 2 + y * I) := by
  refine (integrable_rexp_neg_mul_abs (by positivity : (0 : ℝ) < π / 3)).mono'
    continuous_airySqMellin_line.aestronglyMeasurable
    ((Measure.ae_ne volume 0).mono fun y hy => norm_airySqMellin_le hy)

/-! ### 9.11.18 -/

theorem expDecay_airyAi_sq : ExpDecay fun u => Airy.Ai u ^ 2 := by
  refine ⟨continuous_airyAiReal.pow 2, 1, 1, fun u hu => ?_⟩
  have h := abs_airyAi_le_exp hu
  have h1 : Real.exp (-(2 / 3) * u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rw [abs_pow, one_mul]
  calc |Airy.Ai u| ^ 2 ≤ Real.exp (-(2 / 3) * u) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ ≤ Real.exp (-(2 / 3) * u) := by nlinarith [Real.exp_pos (-(2 / 3) * u)]
    _ ≤ Real.exp (-u / 2) := Real.exp_le_exp.2 (by linarith)

/-- **DLMF 9.11.18**: `∫_0^∞ Ai⁴(t) dt = ln 3/(24π²)`. -/
theorem dlmf_9_11_18 : ∫ t in Ioi (0 : ℝ), Airy.Ai t ^ 4 = Real.log 3 / (24 * π ^ 2) := by
  set f : ℝ → ℂ := fun t => (Airy.Ai t : ℂ) ^ 2 with hfdef
  set M : ℝ → ℂ := fun y => airySqMellin (1 / 2 + y * I) with hMdef
  have hmel : ∀ s : ℂ, 0 < s.re → mellin f s = airySqMellin s := fun s hs => by
    simp only [mellin, smul_eq_mul, f]; exact dlmf_9_11_15 hs
  have i1 : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2) : ℝ) * Airy.Ai x ^ 2) (Ioi 0) :=
    integrableOn_rpow_mul_of_expDecay (by norm_num) expDecay_airyAi_sq
  have hconv : MellinConvergent f ((1 / 2 : ℝ) : ℂ) := by
    refine (i1.ofReal (𝕜 := ℂ)).congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht : (0 : ℝ) < t := ht
    simp only [f, smul_eq_mul]
    rw [show ((1 / 2 : ℝ) : ℂ) - 1 = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow ht.le]
    norm_cast
  have hvert : VerticalIntegrable (mellin f) (1 / 2 : ℝ) := by
    refine integrable_airySqMellin_line.congr (Eventually.of_forall fun y => ?_)
    simp only
    rw [hmel _ (by simp)]
    push_cast
    ring_nf
  have hfc : Continuous f := by
    simp only [f]; exact (continuous_ofReal.comp continuous_airyAiReal).pow 2
  have hinv : ∀ x ∈ Ioi (0 : ℝ), f x =
      (1 / (2 * π) : ℂ) * ∫ y : ℝ, (x : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + y * I)) * M y := by
    intro x hx
    rw [← mellinInv_mellin_eq (1 / 2) f hx hconv hvert hfc.continuousAt, mellinInv]
    rw [Complex.real_smul]
    push_cast
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [M, smul_eq_mul]
    rw [hmel _ (by simp)]
  set G : ℝ → ℝ → ℂ := fun x y => f x * ((x : ℂ) ^ (-(((1 / 2 : ℝ) : ℂ) + y * I)) * M y)
  have hGint : Integrable (Function.uncurry G) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    have hb := i1.mul_prod (integrable_airySqMellin_line.norm)
    have hmeas : ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ) =
        ((volume : Measure ℝ).prod volume).restrict (Ioi (0 : ℝ) ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hmeas] at hb ⊢
    refine hb.mono' ?_ ((ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ)).2
      (Eventually.of_forall fun z hz => ?_))
    · refine ContinuousOn.aestronglyMeasurable (fun z hz => ?_)
        (measurableSet_Ioi.prod MeasurableSet.univ)
      have hz1 : (0 : ℝ) < z.1 := hz.1
      refine ContinuousAt.continuousWithinAt ?_
      simp only [G]
      refine (hfc.continuousAt.comp continuousAt_fst).mul (ContinuousAt.mul ?_
        (continuous_airySqMellin_line.continuousAt.comp continuousAt_snd))
      exact ContinuousAt.cpow (continuous_ofReal.continuousAt.comp continuousAt_fst) (by fun_prop)
        (Or.inl (by simpa using hz1))
    · have hz1 : (0 : ℝ) < z.1 := hz.1
      simp only [Function.uncurry, G, f, M]
      rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hz1, norm_pow, norm_real,
        Real.norm_eq_abs, sq_abs]
      simp only [neg_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
        sub_zero, add_zero]
      ring_nf
      exact le_rfl
  have e1 : ∫ x in Ioi (0 : ℝ), f x * f x =
      (1 / (2 * π) : ℂ) * ∫ y, ∫ x in Ioi (0 : ℝ), G x y := by
    rw [← integral_integral_swap hGint, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    nth_rewrite 2 [hinv x hx]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    congr 1
    funext a
    simp only [G]
    ring
  have e2 : ∀ y : ℝ, ∫ x in Ioi (0 : ℝ), G x y = M y * airySqMellin (1 / 2 - y * I) := by
    intro y
    rw [← hmel _ (by simp), mellin, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [G, smul_eq_mul]
    rw [show -(((1 / 2 : ℝ) : ℂ) + y * I) = 1 / 2 - y * I - 1 by push_cast; ring]
    ring
  have e3 : ∫ y : ℝ, M y * airySqMellin (1 / 2 - y * I) =
      ((Real.log 3 / (12 * π) : ℝ) : ℂ) := by
    rw [integral_congr_ae ((Measure.ae_ne volume 0).mono fun y hy => airySqMellin_mul_conj hy),
      integral_complex_ofReal, ← integral_sinh_div_mul_cosh, ← integral_div]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    ring
  have hR : ((∫ t in Ioi (0 : ℝ), Airy.Ai t ^ 4 : ℝ) : ℂ) = ∫ x in Ioi (0 : ℝ), f x * f x := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [f]
    push_cast
    ring
  have hfin := hR.trans e1
  simp_rw [e2, e3] at hfin
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  have : ((∫ t in Ioi (0 : ℝ), Airy.Ai t ^ 4 : ℝ) : ℂ) = ((Real.log 3 / (24 * π ^ 2) : ℝ) : ℂ) := by
    rw [hfin]
    push_cast
    field_simp
    ring
  exact_mod_cast this

end Azurite.DLMF
