/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section9Gauss

@[expose] public section

/-!
# §8.10: inequalities

For real `a` and `x > 0` the functions are real: `incGammaUpperR a x = Γ(a, x)`
(`incGammaUpper_ofReal`), `incGammaLowerR a x = γ(a, x)` (`incGammaLower_ofReal`).

* `R(a, x) = x^{1−a} e^x Γ(a, x) = x ∫₀^∞ e^{−xt}(1 + t)^{a−1} dt` (8.6.5, `incGammaRatio_eq`).
  This gives 8.10.1 and positivity.
* The recurrence 8.8.2 is `R(a, x) = 1 + ((a − 1)/x) R(a − 1, x)`. So DLMF's `ϑ` of 8.10.3 is
  `R(a − 1, x)`, and 8.10.4 is 8.10.1 at `a − 1`. `ϑ → 1` because every `R(b, ·)` is eventually
  bounded (induction on `b`, `incGammaRatio_bounded`).
* 8.10.2, the Padé bounds 8.10.5–8.10.6 (`n = 1, 2`) and 8.10.8 by comparison with the
  differential equations `R′ = (1 + (1 − a)/x) R − 1` and `xK′ = a − (x + a) K`. For a rational
  bound `Y`, `μ(Y − R)` (`μ = x^{a−1} e^{−x}`) has derivative `μ E(Y)` and tends to `0` at `∞`, so
  the sign of `E(Y)`, a polynomial, decides the side (`pos_of_deriv_neg_tendsto_atTop`, and at
  `0⁺` for `K`).

**Deferred.** 8.10.10–8.10.13 (with 8.10.9, 8.10.12): Gautschi's, Alzer's and Vietoris's
inequalities (the last a Ramanujan-type median inequality for `Γ(n, n)`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Real forms -/

/-- `Γ(a, x)` for real `a` and `x > 0`: `∫₀^∞ (x + s)^{a−1} e^{−(x+s)} ds`. -/
noncomputable def incGammaUpperR (a x : ℝ) : ℝ := ∫ s in Ioi (0 : ℝ), (x + s) ^ (a - 1) * Real.exp (-(x + s))

theorem incGammaUpper_ofReal (a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    incGammaUpper a x = incGammaUpperR a x := by
  rw [incGammaUpper, incGammaUpperR, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs0 : 0 ≤ x + s := by have : (0 : ℝ) < s := hs; linarith
  push_cast
  rw [← Complex.ofReal_add, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← ofReal_cpow hs0]

/-- The real form of `L(a, x) = ∫₀^∞ e^{−xt} (1 + t)^{a−1} dt`. -/
noncomputable def incGammaRayR (a x : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) * (1 + t) ^ (a - 1)

theorem incGammaRayIntegral_ofReal (a x : ℝ) :
    incGammaRayIntegral a x = incGammaRayR a x := by
  rw [incGammaRayIntegral, incGammaRayR, ← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 ≤ 1 + t := by have : (0 : ℝ) < t := ht; linarith
  rw [Complex.ofReal_mul, ofReal_cpow ht0]
  push_cast
  ring_nf

/-- `Γ(a, x) = x^a e^{−x} L(a, x)` in real form (8.6.5). -/
theorem incGammaUpperR_eq_ray (a : ℝ) {x : ℝ} (hx : 0 < x) :
    incGammaUpperR a x = x ^ a * Real.exp (-x) * incGammaRayR a x := by
  have h := incGammaUpper_ofReal_eq_ray (a : ℂ) hx
  rw [incGammaUpper_ofReal a hx.le, incGammaRayIntegral_ofReal, ← ofReal_cpow hx.le,
    ← Complex.ofReal_neg, ← Complex.ofReal_exp] at h
  exact_mod_cast h

/-- `R(a, x) = x^{1−a} e^x Γ(a, x)`. -/
noncomputable def incGammaRatio (a x : ℝ) : ℝ := x ^ (1 - a) * Real.exp x * incGammaUpperR a x

theorem incGammaRatio_eq (a : ℝ) {x : ℝ} (hx : 0 < x) :
    incGammaRatio a x = x * incGammaRayR a x := by
  rw [incGammaRatio, incGammaUpperR_eq_ray a hx]
  have h1 : x ^ (1 - a) * x ^ a = x := by
    rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc x ^ (1 - a) * Real.exp x * (x ^ a * Real.exp (-x) * incGammaRayR a x)
      = (x ^ (1 - a) * x ^ a) * (Real.exp x * Real.exp (-x)) * incGammaRayR a x := by ring
    _ = x * incGammaRayR a x := by rw [h1, h2, mul_one]

theorem integrableOn_ray_real (a : ℝ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.exp (-(x * t)) * (1 + t) ^ (a - 1)) (Ioi 0) := by
  have h := integrableOn_one_add_rpow_mul_exp_neg_mul (a - 1) hx
  exact h.congr_fun (fun t _ => by ring) measurableSet_Ioi

theorem integral_exp_neg_mul_Ioi {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) = 1 / x := by
  have h := integral_exp_mul_Ioi (a := -x) (by linarith) 0
  simp only [mul_zero, Real.exp_zero] at h
  rw [show (fun t : ℝ => Real.exp (-(x * t))) = fun t => Real.exp (-x * t) by
    funext t; ring_nf, h]
  field_simp

theorem integrableOn_exp_neg_mul_Ioi {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => Real.exp (-(x * t))) (Ioi 0) := by
  have := exp_neg_integrableOn_Ioi 0 hx
  exact this.congr_fun (fun t _ => by ring_nf) measurableSet_Ioi

/-! ### 8.10.1 -/

/-- `R(a, x) ≤ 1` for `a ≤ 1` (and `≥ 1` for `a ≥ 1`). -/
theorem incGammaRatio_le_one {a : ℝ} (ha : a ≤ 1) {x : ℝ} (hx : 0 < x) :
    incGammaRatio a x ≤ 1 := by
  rw [incGammaRatio_eq a hx]
  have hle : incGammaRayR a x ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) := by
    refine setIntegral_mono_on (integrableOn_ray_real a hx) (integrableOn_exp_neg_mul_Ioi hx)
      measurableSet_Ioi fun t ht => ?_
    have ht0 : (1 : ℝ) ≤ 1 + t := by have : (0 : ℝ) < t := ht; linarith
    have : (1 + t) ^ (a - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht0 (by linarith)
    calc Real.exp (-(x * t)) * (1 + t) ^ (a - 1) ≤ Real.exp (-(x * t)) * 1 :=
          mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
      _ = _ := mul_one _
  rw [integral_exp_neg_mul_Ioi hx] at hle
  calc x * incGammaRayR a x ≤ x * (1 / x) := mul_le_mul_of_nonneg_left hle hx.le
    _ = 1 := by field_simp

theorem one_le_incGammaRatio {a : ℝ} (ha : 1 ≤ a) {x : ℝ} (hx : 0 < x) :
    1 ≤ incGammaRatio a x := by
  rw [incGammaRatio_eq a hx]
  have hle : ∫ t in Ioi (0 : ℝ), Real.exp (-(x * t)) ≤ incGammaRayR a x := by
    refine setIntegral_mono_on (integrableOn_exp_neg_mul_Ioi hx) (integrableOn_ray_real a hx)
      measurableSet_Ioi fun t ht => ?_
    have ht0 : (1 : ℝ) ≤ 1 + t := by have : (0 : ℝ) < t := ht; linarith
    have : 1 ≤ (1 + t) ^ (a - 1) := Real.one_le_rpow ht0 (by linarith)
    calc Real.exp (-(x * t)) = Real.exp (-(x * t)) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
  rw [integral_exp_neg_mul_Ioi hx] at hle
  calc (1 : ℝ) = x * (1 / x) := by field_simp
    _ ≤ x * incGammaRayR a x := mul_le_mul_of_nonneg_left hle hx.le

theorem incGammaRatio_pos (a : ℝ) {x : ℝ} (hx : 0 < x) : 0 < incGammaRatio a x := by
  rw [incGammaRatio_eq a hx]
  refine mul_pos hx ?_
  rw [incGammaRayR, setIntegral_pos_iff_support_of_nonneg_ae ?_ (integrableOn_ray_real a hx)]
  · have hsub : Ioi (0 : ℝ) ⊆ Function.support
        (fun t : ℝ => Real.exp (-(x * t)) * (1 + t) ^ (a - 1)) ∩ Ioi 0 := by
      intro t ht
      have ht0 : (0 : ℝ) < 1 + t := by have : (0 : ℝ) < t := ht; linarith
      exact ⟨(mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos ht0 _)).ne', ht⟩
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < 1 + t := by have : (0 : ℝ) < t := ht; linarith
    exact (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos ht0 _)).le

/-- **DLMF 8.10.1**: `x^{1−a} e^x Γ(a, x) ≤ 1`, `x > 0`, `0 < a ≤ 1`. -/
theorem dlmf_8_10_1 {a : ℝ} (_ha0 : 0 < a) (ha : a ≤ 1) {x : ℝ} (hx : 0 < x) :
    x ^ (1 - a) * Real.exp x * incGammaUpperR a x ≤ 1 :=
  incGammaRatio_le_one ha hx

/-- **DLMF 8.10.1** reversed for `a ≥ 1`. -/
theorem dlmf_8_10_1_rev {a : ℝ} (ha : 1 ≤ a) {x : ℝ} (hx : 0 < x) :
    1 ≤ x ^ (1 - a) * Real.exp x * incGammaUpperR a x :=
  one_le_incGammaRatio ha hx

/-! ### 8.10.3 and 8.10.4 -/

/-- The recurrence 8.8.2 in real form. -/
theorem incGammaUpperR_add_one (a : ℝ) {x : ℝ} (hx : 0 < x) :
    incGammaUpperR (a + 1) x = a * incGammaUpperR a x + x ^ a * Real.exp (-x) := by
  have h := incGammaUpper_add_one (a : ℂ) (ofReal_mem_slitPlane.2 hx)
  rw [show (a : ℂ) + 1 = ((a + 1 : ℝ) : ℂ) by push_cast; ring, incGammaUpper_ofReal _ hx.le,
    incGammaUpper_ofReal _ hx.le, ← ofReal_cpow hx.le, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp] at h
  exact_mod_cast h

/-- `R(a, x) = 1 + ((a − 1)/x) R(a − 1, x)`. -/
theorem incGammaRatio_rec (a : ℝ) {x : ℝ} (hx : 0 < x) :
    incGammaRatio a x = 1 + (a - 1) / x * incGammaRatio (a - 1) x := by
  have h := incGammaUpperR_add_one (a - 1) hx
  rw [sub_add_cancel] at h
  rw [incGammaRatio, incGammaRatio, h]
  have h1 : x ^ (1 - a) * x ^ (a - 1) = 1 := by
    rw [← Real.rpow_add hx]; simp
  have h2 : x ^ (1 - (a - 1)) = x * x ^ (1 - a) := by
    rw [show 1 - (a - 1) = 1 + (1 - a) by ring, Real.rpow_add hx, Real.rpow_one]
  have h3 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [h2]
  field_simp
  linear_combination x ^ (1 - a) * x ^ (a - 1) * h3 + h1

/-- Every `R(b, ·)` is bounded on `[1, ∞)`. -/
theorem incGammaRatio_bounded : ∀ (n : ℕ) (b : ℝ), b ≤ n + 1 →
    ∃ C, ∀ x, 1 ≤ x → |incGammaRatio b x| ≤ C
  | 0, b, hb => ⟨1, fun x hx => by
      have hx0 : 0 < x := by linarith
      rw [abs_of_pos (incGammaRatio_pos b hx0)]
      exact incGammaRatio_le_one (by simpa using hb) hx0⟩
  | n + 1, b, hb => by
    by_cases hb1 : b ≤ 1
    · exact ⟨1, fun x hx => by
        have hx0 : 0 < x := by linarith
        rw [abs_of_pos (incGammaRatio_pos b hx0)]
        exact incGammaRatio_le_one hb1 hx0⟩
    obtain ⟨C, hC⟩ := incGammaRatio_bounded n (b - 1) (by push_cast at hb; linarith)
    refine ⟨1 + (b - 1) * C, fun x hx => ?_⟩
    have hx0 : 0 < x := by linarith
    rw [incGammaRatio_rec b hx0]
    have h1 : (b - 1) / x ≤ b - 1 := div_le_self (by linarith) hx
    have h2 : 0 ≤ (b - 1) / x := div_nonneg (by linarith) hx0.le
    have hc := hC x hx
    calc |1 + (b - 1) / x * incGammaRatio (b - 1) x|
        ≤ 1 + (b - 1) / x * |incGammaRatio (b - 1) x| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_one, abs_mul, abs_of_nonneg h2]
      _ ≤ 1 + (b - 1) * C := by
          have : 0 ≤ C := (abs_nonneg _).trans hc
          have : 0 ≤ b - 1 := by linarith
          gcongr

/-- DLMF's `ϑ` of 8.10.3: `ϑ = R(a − 1, x)`. -/
noncomputable def incGammaTheta (a x : ℝ) : ℝ := incGammaRatio (a - 1) x

/-- **DLMF 8.10.3**: `x^{1−a} e^x Γ(a, x) = 1 + ((a − 1)/x) ϑ`, with `ϑ = R(a − 1, x)`. -/
theorem dlmf_8_10_3 (a : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ (1 - a) * Real.exp x * incGammaUpperR a x = 1 + (a - 1) / x * incGammaTheta a x :=
  incGammaRatio_rec a hx

/-- **DLMF 8.10.3**: `ϑ → 1` as `x → ∞`, every `a`. -/
theorem dlmf_8_10_3_tendsto (a : ℝ) : Tendsto (incGammaTheta a) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := incGammaRatio_bounded ⌈a⌉₊ (a - 2) (by
    have := Nat.le_ceil a; linarith)
  have hrec : ∀ᶠ x in atTop, incGammaTheta a x = 1 + (a - 2) / x * incGammaRatio (a - 2) x := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [incGammaTheta, incGammaRatio_rec (a - 1) hx]
    ring_nf
  have h0 : Tendsto (fun x : ℝ => (a - 2) / x * incGammaRatio (a - 2) x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun x : ℝ => |a - 2| * C / id x) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop 1] with x hx
    have hx0 : 0 < x := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hx0, id]
    have hc := hC x hx
    calc |a - 2| / x * |incGammaRatio (a - 2) x| ≤ |a - 2| / x * C :=
          mul_le_mul_of_nonneg_left hc (div_nonneg (abs_nonneg _) hx0.le)
      _ = |a - 2| * C / x := by ring
  refine (tendsto_congr' hrec).mpr ?_
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0

/-- **DLMF 8.10.4**: `0 < ϑ ≤ 1` for `x > 0`, `a ≤ 2`. -/
theorem dlmf_8_10_4 {a : ℝ} (ha : a ≤ 2) {x : ℝ} (hx : 0 < x) :
    0 < incGammaTheta a x ∧ incGammaTheta a x ≤ 1 :=
  ⟨incGammaRatio_pos _ hx, incGammaRatio_le_one (by linarith) hx⟩

/-! ### Comparison lemmas -/

theorem pos_of_deriv_neg_tendsto_atTop {g gd : ℝ → ℝ} (hd : ∀ x, 0 < x → HasDerivAt g (gd x) x)
    (hneg : ∀ x, 0 < x → gd x < 0) (hlim : Tendsto g atTop (𝓝 0)) {x : ℝ} (hx : 0 < x) :
    0 < g x := by
  have hcont : ContinuousOn g (Ioi 0) := fun y hy => (hd y hy).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn g (Ioi 0) := strictAntiOn_of_deriv_neg (convex_Ioi 0) hcont
    (fun y hy => by rw [interior_Ioi] at hy; rw [(hd y hy).deriv]; exact hneg y hy)
  have hx1 : x + 1 ∈ Ioi (0 : ℝ) := by show (0 : ℝ) < x + 1; linarith
  have h1 : 0 ≤ g (x + 1) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_gt_atTop (x + 1)] with y hy
    exact (hanti hx1 (show (0 : ℝ) < y by linarith) hy).le
  exact lt_of_le_of_lt h1 (hanti hx hx1 (by linarith))

theorem neg_of_deriv_pos_tendsto_atTop {g gd : ℝ → ℝ} (hd : ∀ x, 0 < x → HasDerivAt g (gd x) x)
    (hpos : ∀ x, 0 < x → 0 < gd x) (hlim : Tendsto g atTop (𝓝 0)) {x : ℝ} (hx : 0 < x) :
    g x < 0 := by
  have := pos_of_deriv_neg_tendsto_atTop (g := fun y => -g y) (gd := fun y => -gd y)
    (fun y hy => (hd y hy).neg) (fun y hy => by linarith [hpos y hy])
    (by simpa using hlim.neg) hx
  linarith

theorem pos_of_deriv_pos_tendsto_zero {g gd : ℝ → ℝ} (hd : ∀ x, 0 < x → HasDerivAt g (gd x) x)
    (hpos : ∀ x, 0 < x → 0 < gd x) (hlim : Tendsto g (𝓝[>] 0) (𝓝 0)) {x : ℝ} (hx : 0 < x) :
    0 < g x := by
  have hcont : ContinuousOn g (Ioi 0) := fun y hy => (hd y hy).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn g (Ioi 0) := strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont
    (fun y hy => by rw [interior_Ioi] at hy; rw [(hd y hy).deriv]; exact hpos y hy)
  have hx2 : x / 2 ∈ Ioi (0 : ℝ) := half_pos hx
  have h1 : 0 ≤ g (x / 2) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hx2] with y hy
    exact (hmono hy.1 hx2 hy.2).le
  exact lt_of_le_of_lt h1 (hmono hx2 hx (by linarith))

theorem neg_of_deriv_neg_tendsto_zero {g gd : ℝ → ℝ} (hd : ∀ x, 0 < x → HasDerivAt g (gd x) x)
    (hneg : ∀ x, 0 < x → gd x < 0) (hlim : Tendsto g (𝓝[>] 0) (𝓝 0)) {x : ℝ} (hx : 0 < x) :
    g x < 0 := by
  have := pos_of_deriv_pos_tendsto_zero (g := fun y => -g y) (gd := fun y => -gd y)
    (fun y hy => (hd y hy).neg) (fun y hy => by linarith [hneg y hy])
    (by simpa using hlim.neg) hx
  linarith

theorem nonneg_of_deriv_nonneg_tendsto_zero {g gd : ℝ → ℝ}
    (hd : ∀ x, 0 < x → HasDerivAt g (gd x) x) (hnn : ∀ x, 0 < x → 0 ≤ gd x)
    (hlim : Tendsto g (𝓝[>] 0) (𝓝 0)) {x : ℝ} (hx : 0 < x) : 0 ≤ g x := by
  have hcont : ContinuousOn g (Ioi 0) := fun y hy => (hd y hy).continuousAt.continuousWithinAt
  have hmono : MonotoneOn g (Ioi 0) := monotoneOn_of_deriv_nonneg (convex_Ioi 0) hcont
    (fun y hy => by rw [interior_Ioi] at hy; exact (hd y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => by rw [interior_Ioi] at hy; rw [(hd y hy).deriv]; exact hnn y hy)
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hx] with y hy
  exact hmono hy.1 (show (0 : ℝ) < x from hx) hy.2.le

theorem nonpos_of_deriv_nonpos_tendsto_zero {g gd : ℝ → ℝ}
    (hd : ∀ x, 0 < x → HasDerivAt g (gd x) x) (hnp : ∀ x, 0 < x → gd x ≤ 0)
    (hlim : Tendsto g (𝓝[>] 0) (𝓝 0)) {x : ℝ} (hx : 0 < x) : g x ≤ 0 := by
  have := nonneg_of_deriv_nonneg_tendsto_zero (g := fun y => -g y) (gd := fun y => -gd y)
    (fun y hy => (hd y hy).neg) (fun y hy => by linarith [hnp y hy]) (by simpa using hlim.neg) hx
  linarith

/-! ### The differential equation of `R(a, x)` and the comparison bounds -/

theorem hasDerivAt_incGammaUpperR (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (incGammaUpperR a) (-(x ^ (a - 1) * Real.exp (-x))) x := by
  have h := (hasDerivAt_incGammaUpper (a : ℂ) (ofReal_mem_slitPlane.2 hx)).real_of_complex
  have hval : (-((x : ℂ) ^ ((a : ℂ) - 1) * cexp (-(x : ℂ)))).re = -(x ^ (a - 1) * Real.exp (-x)) := by
    rw [show (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hx.le,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
      Complex.ofReal_re]
  rw [hval] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  rw [incGammaUpper_ofReal a hy.le, Complex.ofReal_re]

theorem incGammaUpperR_eq_mul_ratio (a : ℝ) {x : ℝ} (hx : 0 < x) :
    incGammaUpperR a x = x ^ (a - 1) * Real.exp (-x) * incGammaRatio a x := by
  rw [incGammaRatio]
  have h1 : x ^ (a - 1) * x ^ (1 - a) = 1 := by rw [← Real.rpow_add hx]; simp
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc incGammaUpperR a x = (x ^ (a - 1) * x ^ (1 - a)) * (Real.exp (-x) * Real.exp x) *
        incGammaUpperR a x := by rw [h1, h2]; ring
    _ = _ := by ring

theorem tendsto_rpow_mul_exp_neg_bound {a : ℝ} (ha : a < 1) {g : ℝ → ℝ} {C : ℝ}
    (hg : ∀ y, 1 ≤ y → |g y| ≤ C * (y ^ (a - 1) * Real.exp (-y))) : Tendsto g atTop (𝓝 0) := by
  have hC : Tendsto (fun y : ℝ => C * Real.exp (-y)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  refine squeeze_zero_norm' ?_ hC
  filter_upwards [eventually_ge_atTop 1] with y hy
  rw [Real.norm_eq_abs]
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hg y hy)
    exact nonneg_of_mul_nonneg_left this
      (mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.exp_pos _))
  refine (hg y hy).trans ?_
  have : y ^ (a - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy (by linarith)
  have he := Real.exp_pos (-y)
  calc C * (y ^ (a - 1) * Real.exp (-y)) ≤ C * (1 * Real.exp (-y)) := by gcongr
    _ = C * Real.exp (-y) := by ring

/-- The comparison function `μ (Y − R) = x^{a−1} e^{−x} Y − Γ(a, x)` and its derivative
`μ E(Y)`, `E(Y) = Y′ − (1 + (1 − a)/x) Y + 1`. -/
theorem hasDerivAt_ratio_comparison (a : ℝ) {Y Y' : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hY : HasDerivAt Y (Y' x) x) :
    HasDerivAt (fun y => y ^ (a - 1) * Real.exp (-y) * Y y - incGammaUpperR a y)
      (x ^ (a - 1) * Real.exp (-x) * (Y' x - (1 + (1 - a) / x) * Y x + 1)) x := by
  have hp := Real.hasDerivAt_rpow_const (x := x) (p := a - 1) (Or.inl hx.ne')
  have he := (hasDerivAt_neg x).exp
  have h := ((hp.mul he).mul hY).sub (hasDerivAt_incGammaUpperR a hx)
  refine h.congr_deriv ?_
  have hsub : x ^ (a - 1 - 1) = x ^ (a - 1) / x := by
    rw [Real.rpow_sub hx, Real.rpow_one]
  rw [hsub]
  simp only [Pi.mul_apply]
  field_simp
  ring

/-- **Upper bounds for `R(a, x)` from `E(Y) < 0`** (`a < 1`, `|Y| ≤ 1`). -/
theorem incGammaRatio_lt_of_E_neg {a : ℝ} (ha : a < 1) {Y Y' : ℝ → ℝ}
    (hY : ∀ x, 0 < x → HasDerivAt Y (Y' x) x) (hYb : ∀ x, 0 < x → |Y x| ≤ 1)
    (hE : ∀ x, 0 < x → Y' x - (1 + (1 - a) / x) * Y x + 1 < 0) {x : ℝ} (hx : 0 < x) :
    incGammaRatio a x < Y x := by
  have hg := pos_of_deriv_neg_tendsto_atTop (g := fun y => y ^ (a - 1) * Real.exp (-y) * Y y -
    incGammaUpperR a y) (fun y hy => hasDerivAt_ratio_comparison a hy (hY y hy))
    (fun y hy => mul_neg_of_pos_of_neg (mul_pos (Real.rpow_pos_of_pos hy _) (Real.exp_pos _))
      (hE y hy)) ?_ hx
  · rw [incGammaUpperR_eq_mul_ratio a hx] at hg
    have hμ : 0 < x ^ (a - 1) * Real.exp (-x) := mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _)
    nlinarith
  · refine tendsto_rpow_mul_exp_neg_bound (C := 2) ha fun y hy => ?_
    have hy0 : 0 < y := by linarith
    have hμ : 0 < y ^ (a - 1) * Real.exp (-y) := mul_pos (Real.rpow_pos_of_pos hy0 _) (Real.exp_pos _)
    have hR1 := incGammaRatio_le_one ha.le hy0
    have hR0 := incGammaRatio_pos a hy0
    rw [incGammaUpperR_eq_mul_ratio a hy0]
    have hYy := hYb y hy0
    rw [abs_le] at hYy ⊢
    constructor <;> nlinarith [hYy.1, hYy.2]

/-- **Lower bounds for `R(a, x)` from `E(Y) > 0`** (`a < 1`, `|Y| ≤ 1`). -/
theorem lt_incGammaRatio_of_E_pos {a : ℝ} (ha : a < 1) {Y Y' : ℝ → ℝ}
    (hY : ∀ x, 0 < x → HasDerivAt Y (Y' x) x) (hYb : ∀ x, 0 < x → |Y x| ≤ 1)
    (hE : ∀ x, 0 < x → 0 < Y' x - (1 + (1 - a) / x) * Y x + 1) {x : ℝ} (hx : 0 < x) :
    Y x < incGammaRatio a x := by
  have hg := neg_of_deriv_pos_tendsto_atTop (g := fun y => y ^ (a - 1) * Real.exp (-y) * Y y -
    incGammaUpperR a y) (fun y hy => hasDerivAt_ratio_comparison a hy (hY y hy))
    (fun y hy => mul_pos (mul_pos (Real.rpow_pos_of_pos hy _) (Real.exp_pos _)) (hE y hy)) ?_ hx
  · rw [incGammaUpperR_eq_mul_ratio a hx] at hg
    have hμ : 0 < x ^ (a - 1) * Real.exp (-x) := mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _)
    nlinarith
  · refine tendsto_rpow_mul_exp_neg_bound (C := 2) ha fun y hy => ?_
    have hy0 : 0 < y := by linarith
    have hμ : 0 < y ^ (a - 1) * Real.exp (-y) := mul_pos (Real.rpow_pos_of_pos hy0 _) (Real.exp_pos _)
    have hR1 := incGammaRatio_le_one ha.le hy0
    have hR0 := incGammaRatio_pos a hy0
    rw [incGammaUpperR_eq_mul_ratio a hy0]
    have hYy := hYb y hy0
    rw [abs_le] at hYy ⊢
    constructor <;> nlinarith [hYy.1, hYy.2]

/-! ### 8.10.5, 8.10.6: the Padé bounds -/

/-- **DLMF 8.10.6**: `A₁ = x/(x + 1 − a)`. -/
noncomputable def padeA1 (a x : ℝ) : ℝ := x / (x + 1 - a)
/-- **DLMF 8.10.6**: `B₁ = (x + 1)/(x + 2 − a)`. -/
noncomputable def padeB1 (a x : ℝ) : ℝ := (x + 1) / (x + 2 - a)
/-- **DLMF 8.10.6**: `A₂ = x(x + 3 − a)/(x² + 2(2 − a)x + (1 − a)(2 − a))`. -/
noncomputable def padeA2 (a x : ℝ) : ℝ :=
  x * (x + 3 - a) / (x ^ 2 + 2 * (2 - a) * x + (1 - a) * (2 - a))
/-- **DLMF 8.10.6**: `B₂ = (x² + (5 − a)x + 2)/(x² + 2(3 − a)x + (2 − a)(3 − a))`. -/
noncomputable def padeB2 (a x : ℝ) : ℝ :=
  (x ^ 2 + (5 - a) * x + 2) / (x ^ 2 + 2 * (3 - a) * x + (2 - a) * (3 - a))

theorem abs_div_le_one {n d : ℝ} (hn : 0 ≤ n) (hd : 0 < d) (hnd : n ≤ d) : |n / d| ≤ 1 := by
  rw [abs_of_nonneg (div_nonneg hn hd.le)]; exact (div_le_one hd).mpr hnd

theorem hasDerivAt_quad (p r x : ℝ) : HasDerivAt (fun y => y ^ 2 + p * y + r) (2 * x + p) x := by
  have h := ((hasDerivAt_pow 2 x).add ((hasDerivAt_id x).const_mul p)).add_const r
  refine h.congr_deriv ?_
  norm_num

theorem hasDerivAt_lin (c x : ℝ) : HasDerivAt (fun y => y + c) 1 x :=
  (hasDerivAt_id x).add_const c

/-- **DLMF 8.10.5**, `n = 1`: `A₁ < x^{1−a} e^x Γ(a, x) < B₁`, `x > 0`, `a < 1`. -/
theorem dlmf_8_10_5_one {a : ℝ} (ha : a < 1) {x : ℝ} (hx : 0 < x) :
    padeA1 a x < x ^ (1 - a) * Real.exp x * incGammaUpperR a x ∧
      x ^ (1 - a) * Real.exp x * incGammaUpperR a x < padeB1 a x := by
  constructor
  · have h := lt_incGammaRatio_of_E_pos (Y := fun y => y / (y + (1 - a)))
      (Y' := fun y => (1 * (y + (1 - a)) - y * 1) / (y + (1 - a)) ^ 2) ha
      (fun y hy => (hasDerivAt_id y).div (hasDerivAt_lin (1 - a) y) (by linarith))
      (fun y hy => abs_div_le_one hy.le (by linarith) (by linarith))
      (fun y hy => by
        have hd : y + (1 - a) ≠ 0 := by linarith
        rw [show (1 * (y + (1 - a)) - y * 1) / (y + (1 - a)) ^ 2 -
            (1 + (1 - a) / y) * (y / (y + (1 - a))) + 1 = (1 - a) / (y + (1 - a)) ^ 2 by
          field_simp; ring]
        exact div_pos (by linarith) (by positivity)) hx
    rw [padeA1, show x + 1 - a = x + (1 - a) by ring]
    exact h
  · have h := incGammaRatio_lt_of_E_neg (Y := fun y => (y + 1) / (y + (2 - a)))
      (Y' := fun y => (1 * (y + (2 - a)) - (y + 1) * 1) / (y + (2 - a)) ^ 2) ha
      (fun y hy => (hasDerivAt_lin 1 y).div (hasDerivAt_lin (2 - a) y) (by linarith))
      (fun y hy => abs_div_le_one (by linarith) (by linarith) (by linarith))
      (fun y hy => by
        have hd : y + (2 - a) ≠ 0 := by linarith
        have hy0 : y ≠ 0 := hy.ne'
        rw [show (1 * (y + (2 - a)) - (y + 1) * 1) / (y + (2 - a)) ^ 2 -
            (1 + (1 - a) / y) * ((y + 1) / (y + (2 - a))) + 1 =
            -((1 - a) * (2 - a)) / (y * (y + (2 - a)) ^ 2) by
          field_simp; ring]
        exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)) hx
    rw [padeB1, show x + 2 - a = x + (2 - a) by ring]
    exact h

/-- **DLMF 8.10.5**, `n = 2`: `A₂ < x^{1−a} e^x Γ(a, x) < B₂`, `x > 0`, `a < 1`. -/
theorem dlmf_8_10_5_two {a : ℝ} (ha : a < 1) {x : ℝ} (hx : 0 < x) :
    padeA2 a x < x ^ (1 - a) * Real.exp x * incGammaUpperR a x ∧
      x ^ (1 - a) * Real.exp x * incGammaUpperR a x < padeB2 a x := by
  have hDA : ∀ y, 0 < y → 0 < y ^ 2 + 2 * (2 - a) * y + (1 - a) * (2 - a) := fun y hy => by
    have : 0 < (1 - a) * (2 - a) := by nlinarith
    nlinarith
  have hDB : ∀ y, 0 < y → 0 < y ^ 2 + 2 * (3 - a) * y + (2 - a) * (3 - a) := fun y hy => by
    have : 0 < (2 - a) * (3 - a) := by nlinarith
    nlinarith
  constructor
  · have h := lt_incGammaRatio_of_E_pos
      (Y := fun y => (y ^ 2 + (3 - a) * y + 0) / (y ^ 2 + 2 * (2 - a) * y + (1 - a) * (2 - a)))
      (Y' := fun y => ((2 * y + (3 - a)) * (y ^ 2 + 2 * (2 - a) * y + (1 - a) * (2 - a)) -
        (y ^ 2 + (3 - a) * y + 0) * (2 * y + 2 * (2 - a))) /
          (y ^ 2 + 2 * (2 - a) * y + (1 - a) * (2 - a)) ^ 2) ha
      (fun y hy => (hasDerivAt_quad (3 - a) 0 y).div (hasDerivAt_quad (2 * (2 - a)) _ y)
        (hDA y hy).ne')
      (fun y hy => abs_div_le_one (by nlinarith) (hDA y hy) (by nlinarith))
      (fun y hy => by
        have hd := (hDA y hy).ne'
        have hy0 : y ≠ 0 := hy.ne'
        set D := y ^ 2 + 2 * (2 - a) * y + (1 - a) * (2 - a) with hD
        rw [show ((2 * y + (3 - a)) * D - (y ^ 2 + (3 - a) * y + 0) * (2 * y + 2 * (2 - a))) /
              D ^ 2 - (1 + (1 - a) / y) * ((y ^ 2 + (3 - a) * y + 0) / D) + 1 =
            2 * (1 - a) * (2 - a) / D ^ 2 by
          field_simp
          rw [hD]; ring]
        exact div_pos (by nlinarith) (by positivity)) hx
    rw [padeA2, show x * (x + 3 - a) = x ^ 2 + (3 - a) * x + 0 by ring]
    exact h
  · have h := incGammaRatio_lt_of_E_neg
      (Y := fun y => (y ^ 2 + (5 - a) * y + 2) / (y ^ 2 + 2 * (3 - a) * y + (2 - a) * (3 - a)))
      (Y' := fun y => ((2 * y + (5 - a)) * (y ^ 2 + 2 * (3 - a) * y + (2 - a) * (3 - a)) -
        (y ^ 2 + (5 - a) * y + 2) * (2 * y + 2 * (3 - a))) /
          (y ^ 2 + 2 * (3 - a) * y + (2 - a) * (3 - a)) ^ 2) ha
      (fun y hy => (hasDerivAt_quad (5 - a) 2 y).div (hasDerivAt_quad (2 * (3 - a)) _ y)
        (hDB y hy).ne')
      (fun y hy => abs_div_le_one (by nlinarith) (hDB y hy) (by nlinarith))
      (fun y hy => by
        have hd := (hDB y hy).ne'
        have hy0 : y ≠ 0 := hy.ne'
        have hDpos := hDB y hy
        set D := y ^ 2 + 2 * (3 - a) * y + (2 - a) * (3 - a) with hD
        rw [show ((2 * y + (5 - a)) * D - (y ^ 2 + (5 - a) * y + 2) * (2 * y + 2 * (3 - a))) /
              D ^ 2 - (1 + (1 - a) / y) * ((y ^ 2 + (5 - a) * y + 2) / D) + 1 =
            2 * (a - 1) * (a - 2) * (a - 3) / (y * D ^ 2) by
          field_simp
          rw [hD]; ring]
        have hn : 2 * (a - 1) * (a - 2) * (a - 3) < 0 := by
          have h1 : 0 < (1 - a) * (2 - a) := by nlinarith
          nlinarith
        exact div_neg_of_neg_of_pos hn (by positivity)) hx
    exact h

/-! ### Primitives `∫₀^x t^{a−1} g(t) dt` -/

theorem intervalIntegrable_rpow_mul {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ} (hg : Continuous g)
    (b c : ℝ) : IntervalIntegrable (fun t => t ^ (a - 1) * g t) volume b c :=
  (intervalIntegral.intervalIntegrable_rpow' (r := a - 1) (by linarith)).mul_continuousOn
    hg.continuousOn

theorem hasDerivAt_primitive_rpow {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ} (hg : Continuous g)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u => ∫ t in (0 : ℝ)..u, t ^ (a - 1) * g t) (x ^ (a - 1) * g x) x := by
  have hcont : ContinuousOn (fun t : ℝ => t ^ (a - 1) * g t) (Ioi 0) := fun t ht =>
    ((Real.continuousAt_rpow_const t (a - 1) (Or.inl (ne_of_gt ht))).mul
      hg.continuousAt).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_rpow_mul ha hg 0 x)
    (hcont.stronglyMeasurableAtFilter isOpen_Ioi x hx)
    ((hcont x hx).continuousAt (isOpen_Ioi.mem_nhds hx))

theorem tendsto_primitive_rpow {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun u => ∫ t in (0 : ℝ)..u, t ^ (a - 1) * g t) (𝓝[>] 0) (𝓝 0) := by
  have h := intervalIntegral.continuousOn_primitive_interval' (intervalIntegrable_rpow_mul ha hg 0 1)
    (left_mem_uIcc) 0 left_mem_uIcc
  have h' := h.tendsto
  simp only [intervalIntegral.integral_same] at h'
  refine h'.mono_left (nhdsWithin_le_of_mem ?_)
  rw [uIcc_of_le zero_le_one]
  exact mem_of_superset (Ioo_mem_nhdsGT one_pos) Ioo_subset_Icc_self

/-! ### 8.10.2 -/

/-- `γ(a, x)` for real `a`, `x`: `∫₀^x t^{a−1} e^{−t} dt`. -/
noncomputable def incGammaLowerR (a x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, t ^ (a - 1) * Real.exp (-t)

theorem incGammaLower_ofReal (a : ℝ) {x : ℝ} (hx : 0 < x) :
    incGammaLower a x = incGammaLowerR a x := by
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun t : ℝ => t ^ (a - 1) * Real.exp (-t)) (c := x) hx.ne' (a := 0) (b := 1)
  simp only [mul_zero, mul_one] at hsub
  have hR : ∫ t in (0 : ℝ)..x, t ^ (a - 1) * Real.exp (-t) =
      ∫ s in (0 : ℝ)..1, (x * s) ^ (a - 1) * Real.exp (-(x * s)) * x := by
    rw [intervalIntegral.integral_mul_const, hsub, smul_eq_mul]
    field_simp
  rw [incGammaLower, incGammaLowerR, hR, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  have hxs : 0 ≤ x * s := mul_nonneg hx.le hs.1
  rw [Complex.ofReal_mul, Complex.ofReal_mul, ofReal_cpow hxs, Complex.ofReal_exp]
  push_cast
  ring

theorem hasDerivAt_lowerR_comparison {a : ℝ} (ha0 : 0 < a) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y => incGammaLowerR a y - y ^ (a - 1) / a * (1 - Real.exp (-y)))
      (y ^ (a - 1 - 1) * ((a - 1) / a) * (Real.exp (-y) * (1 + y) - 1)) y := by
  have hy0 : y ≠ 0 := hy.ne'
  have hI : HasDerivAt (incGammaLowerR a) (y ^ (a - 1) * Real.exp (-y)) y :=
    hasDerivAt_primitive_rpow (g := fun t => Real.exp (-t)) ha0
      (Real.continuous_exp.comp continuous_neg) hy
  have hp := Real.hasDerivAt_rpow_const (x := y) (p := a - 1) (Or.inl hy0)
  have he := (hasDerivAt_neg y).exp
  have h2 := hI.sub ((hp.div_const a).mul ((hasDerivAt_const y (1 : ℝ)).sub he))
  refine h2.congr_deriv ?_
  have hsub : y ^ (a - 1 - 1) = y ^ (a - 1) / y := by rw [Real.rpow_sub hy, Real.rpow_one]
  rw [hsub]
  simp only [Pi.sub_apply]
  field_simp
  ring

theorem tendsto_lowerR_comparison {a : ℝ} (ha0 : 0 < a) :
    Tendsto (fun y => incGammaLowerR a y - y ^ (a - 1) / a * (1 - Real.exp (-y))) (𝓝[>] 0)
      (𝓝 0) := by
  have hI := tendsto_primitive_rpow (g := fun t => Real.exp (-t)) ha0
    (Real.continuous_exp.comp continuous_neg)
  have hpow : Tendsto (fun y : ℝ => y ^ a / a) (𝓝[>] 0) (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const 0 a (Or.inr ha0.le)).tendsto
    rw [Real.zero_rpow ha0.ne'] at hc
    simpa using (hc.div_const a).mono_left nhdsWithin_le_nhds
  have hB : Tendsto (fun y : ℝ => y ^ (a - 1) / a * (1 - Real.exp (-y))) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hpow
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    have he1 : 0 ≤ 1 - Real.exp (-y) := by
      have := Real.exp_le_one_iff.mpr (show -y ≤ 0 by linarith); linarith
    have he2 : 1 - Real.exp (-y) ≤ y := by have := Real.add_one_le_exp (-y); linarith
    have hp0 := Real.rpow_pos_of_pos hy (a - 1)
    have hya : y ^ a = y ^ (a - 1) * y := by
      rw [← Real.rpow_add_one hy.ne', sub_add_cancel]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hya]
    calc y ^ (a - 1) / a * (1 - Real.exp (-y)) ≤ y ^ (a - 1) / a * y := by gcongr
      _ = y ^ (a - 1) * y / a := by ring
  simpa [incGammaLowerR] using hI.sub hB


theorem exp_neg_mul_one_add_sub_one_nonpos (y : ℝ) : Real.exp (-y) * (1 + y) - 1 ≤ 0 := by
  have := Real.add_one_le_exp y
  have hm : Real.exp (-y) * Real.exp y = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  nlinarith [Real.exp_pos (-y)]

/-- **DLMF 8.10.2**: `γ(a, x) ≥ (x^{a−1}/a)(1 − e^{−x})`, `x > 0`, `0 < a ≤ 1`. -/
theorem dlmf_8_10_2 {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 1) {x : ℝ} (hx : 0 < x) :
    x ^ (a - 1) / a * (1 - Real.exp (-x)) ≤ incGammaLowerR a x := by
  have h := nonneg_of_deriv_nonneg_tendsto_zero (fun y hy => hasDerivAt_lowerR_comparison ha0 hy)
    (fun y hy => by
      have h1 : (a - 1) / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ha0.le
      rw [mul_assoc]
      exact mul_nonneg (Real.rpow_nonneg hy.le _)
        (mul_nonneg_of_nonpos_of_nonpos h1 (exp_neg_mul_one_add_sub_one_nonpos y)))
    (tendsto_lowerR_comparison ha0) hx
  linarith

/-- **DLMF 8.10.2** reversed for `a ≥ 1`. -/
theorem dlmf_8_10_2_rev {a : ℝ} (ha : 1 ≤ a) {x : ℝ} (hx : 0 < x) :
    incGammaLowerR a x ≤ x ^ (a - 1) / a * (1 - Real.exp (-x)) := by
  have ha0 : 0 < a := by linarith
  have h := nonpos_of_deriv_nonpos_tendsto_zero (fun y hy => hasDerivAt_lowerR_comparison ha0 hy)
    (fun y hy => by
      have h1 : 0 ≤ (a - 1) / a := div_nonneg (by linarith) ha0.le
      rw [mul_assoc]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hy.le _)
        (mul_nonpos_of_nonneg_of_nonpos h1 (exp_neg_mul_one_add_sub_one_nonpos y)))
    (tendsto_lowerR_comparison ha0) hx
  linarith

/-! ### 8.10.7, 8.10.8 -/

/-- **DLMF 8.10.7**: `∫₀^x t^{a−1} e^t dt = Γ(a) x^a γ*(a, −x)`, `ℜa > 0`, `x > 0`. -/
theorem dlmf_8_10_7 {a : ℂ} (ha : 0 < a.re) {x : ℝ} (hx : 0 < x) :
    ∫ t in (0 : ℝ)..x, (t : ℂ) ^ (a - 1) * cexp t = Gamma a * (x : ℂ) ^ a * incGammaStar a (-x) := by
  have hx0 : -(x : ℂ) ≠ 0 := neg_ne_zero.2 (ofReal_ne_zero.2 hx.ne')
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  rw [dlmf_8_2_7 hx0]
  have hG := Complex.Gamma_ne_zero_of_re_pos ha
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun t : ℝ => (t : ℂ) ^ (a - 1) * cexp t) (c := x) hx.ne' (a := 0) (b := 1)
  simp only [mul_zero, mul_one] at hsub
  have hL : ∫ t in (0 : ℝ)..x, (t : ℂ) ^ (a - 1) * cexp t =
      (x : ℂ) * ∫ s in (0 : ℝ)..1, ((x * s : ℝ) : ℂ) ^ (a - 1) * cexp ((x * s : ℝ) : ℂ) := by
    rw [hsub, Complex.real_smul]
    push_cast
    field_simp
  have hJ : ∫ s in (0 : ℝ)..1, ((x * s : ℝ) : ℂ) ^ (a - 1) * cexp ((x * s : ℝ) : ℂ) =
      (x : ℂ) ^ (a - 1) * ∫ s in (0 : ℝ)..1, (s : ℂ) ^ (a - 1) * cexp (-(-(x : ℂ) * s)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx.le hs.1]
    ring_nf
  have hpow : (x : ℂ) * (x : ℂ) ^ (a - 1) = (x : ℂ) ^ a := by
    rw [Complex.cpow_sub _ _ hxc, cpow_one]
    field_simp
  rw [hL, hJ, ← mul_assoc, hpow]
  field_simp

/-- `I(a, x) = ∫₀^x t^{a−1} e^t dt` (real `a > 0`). -/
noncomputable def incGammaI (a x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, t ^ (a - 1) * Real.exp t

/-- `K(a, x) = a x^{−a} e^{−x} I(a, x)`. -/
noncomputable def incGammaK (a x : ℝ) : ℝ := a * x ^ (-a) * Real.exp (-x) * incGammaI a x

theorem mul_incGammaK (a : ℝ) {x : ℝ} (hx : 0 < x) :
    x ^ a * Real.exp x * incGammaK a x = a * incGammaI a x := by
  rw [incGammaK]
  have h1 : x ^ a * x ^ (-a) = 1 := by rw [← Real.rpow_add hx]; simp
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc x ^ a * Real.exp x * (a * x ^ (-a) * Real.exp (-x) * incGammaI a x)
      = (x ^ a * x ^ (-a)) * (Real.exp x * Real.exp (-x)) * (a * incGammaI a x) := by ring
    _ = _ := by rw [h1, h2]; ring

theorem hasDerivAt_K_comparison {a : ℝ} (ha : 0 < a) {Y Y' : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hY : HasDerivAt Y (Y' x) x) :
    HasDerivAt (fun y => y ^ a * Real.exp y * Y y - a * incGammaI a y)
      (x ^ a * Real.exp x * (Y' x + (1 + a / x) * Y x - a / x)) x := by
  have hp := Real.hasDerivAt_rpow_const (x := x) (p := a) (Or.inl hx.ne')
  have hI : HasDerivAt (incGammaI a) (x ^ (a - 1) * Real.exp x) x :=
    hasDerivAt_primitive_rpow ha Real.continuous_exp hx
  have h := ((hp.mul (Real.hasDerivAt_exp x)).mul hY).sub (hI.const_mul a)
  refine h.congr_deriv ?_
  have hsub : x ^ (a - 1) = x ^ a / x := by rw [Real.rpow_sub hx, Real.rpow_one]
  rw [hsub]
  field_simp
  rw [Pi.mul_apply]
  ring

theorem tendsto_K_comparison {a : ℝ} (ha : 0 < a) {Y : ℝ → ℝ} (hYb : ∀ y, 0 < y → |Y y| ≤ 1) :
    Tendsto (fun y => y ^ a * Real.exp y * Y y - a * incGammaI a y) (𝓝[>] 0) (𝓝 0) := by
  have hI := (tendsto_primitive_rpow (g := Real.exp) ha Real.continuous_exp).const_mul a
  rw [mul_zero] at hI
  have hpow : Tendsto (fun y : ℝ => y ^ a * Real.exp 1) (𝓝[>] 0) (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto
    rw [Real.zero_rpow ha.ne'] at hc
    simpa using (hc.mul_const (Real.exp 1)).mono_left nhdsWithin_le_nhds
  have hB : Tendsto (fun y => y ^ a * Real.exp y * Y y) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hpow
    filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy
    have hy0 : 0 < y := hy.1
    have hp0 := Real.rpow_pos_of_pos hy0 a
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hp0, abs_of_pos (Real.exp_pos y)]
    have he : Real.exp y ≤ Real.exp 1 := Real.exp_le_exp.2 hy.2.le
    have hb := hYb y hy0
    calc y ^ a * Real.exp y * |Y y| ≤ y ^ a * Real.exp 1 * 1 := by gcongr
      _ = _ := mul_one _
  have h := hB.sub hI
  rw [sub_zero] at h
  exact h

theorem incGammaK_lt_of_E_pos {a : ℝ} (ha : 0 < a) {Y Y' : ℝ → ℝ}
    (hY : ∀ x, 0 < x → HasDerivAt Y (Y' x) x) (hYb : ∀ x, 0 < x → |Y x| ≤ 1)
    (hE : ∀ x, 0 < x → 0 < Y' x + (1 + a / x) * Y x - a / x) {x : ℝ} (hx : 0 < x) :
    incGammaK a x < Y x := by
  have hg := pos_of_deriv_pos_tendsto_zero (fun y hy => hasDerivAt_K_comparison ha hy (hY y hy))
    (fun y hy => mul_pos (mul_pos (Real.rpow_pos_of_pos hy _) (Real.exp_pos _)) (hE y hy))
    (tendsto_K_comparison ha hYb) hx
  have hK := mul_incGammaK a hx
  have hμ : 0 < x ^ a * Real.exp x := mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _)
  nlinarith

theorem lt_incGammaK_of_E_neg {a : ℝ} (ha : 0 < a) {Y Y' : ℝ → ℝ}
    (hY : ∀ x, 0 < x → HasDerivAt Y (Y' x) x) (hYb : ∀ x, 0 < x → |Y x| ≤ 1)
    (hE : ∀ x, 0 < x → Y' x + (1 + a / x) * Y x - a / x < 0) {x : ℝ} (hx : 0 < x) :
    Y x < incGammaK a x := by
  have hg := neg_of_deriv_neg_tendsto_zero (fun y hy => hasDerivAt_K_comparison ha hy (hY y hy))
    (fun y hy => mul_neg_of_pos_of_neg (mul_pos (Real.rpow_pos_of_pos hy _) (Real.exp_pos _))
      (hE y hy)) (tendsto_K_comparison ha hYb) hx
  have hK := mul_incGammaK a hx
  have hμ : 0 < x ^ a * Real.exp x := mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _)
  nlinarith

/-- **DLMF 8.10.8**: `((a+1)(a+2) − x)/((a+1)(a+2+x)) < a x^{−a} e^{−x} I < (a+1)/(a+1+x)`,
`x > 0`, `a > 0` (DLMF: `a ≥ 0`, with `a I` read as its limit `1 − e^{−x}` at `a = 0`). -/
theorem dlmf_8_10_8 {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : 0 < x) :
    ((a + 1) * (a + 2) - x) / ((a + 1) * (a + 2 + x)) <
        a * x ^ (-a) * Real.exp (-x) * incGammaI a x ∧
      a * x ^ (-a) * Real.exp (-x) * incGammaI a x < (a + 1) / (a + 1 + x) := by
  constructor
  · have h := lt_incGammaK_of_E_neg (Y := fun y => ((a + 1) * (a + 2) - y) / ((a + 1) * (y + (a + 2))))
      (Y' := fun y => ((0 - 1) * ((a + 1) * (y + (a + 2))) - ((a + 1) * (a + 2) - y) * ((a + 1) * 1)) /
        ((a + 1) * (y + (a + 2))) ^ 2) ha
      (fun y hy => ((hasDerivAt_const y ((a + 1) * (a + 2))).sub (hasDerivAt_id' y)).div
        ((hasDerivAt_lin (a + 2) y).const_mul (a + 1)) (by positivity))
      (fun y hy => by
        have hd : 0 < (a + 1) * (y + (a + 2)) := by positivity
        rw [abs_le]
        constructor
        · rw [le_div_iff₀ hd]; nlinarith
        · rw [div_le_iff₀ hd]; nlinarith)
      (fun y hy => by
        have hy0 : y ≠ 0 := hy.ne'
        have hd : (a + 1) * (y + (a + 2)) ≠ 0 := by positivity
        have hd2 : y + (a + 2) ≠ 0 := by positivity
        have ha1 : a + 1 ≠ 0 := by positivity
        rw [show ((0 - 1) * ((a + 1) * (y + (a + 2))) - ((a + 1) * (a + 2) - y) * ((a + 1) * 1)) /
            ((a + 1) * (y + (a + 2))) ^ 2 + (1 + a / y) * (((a + 1) * (a + 2) - y) /
              ((a + 1) * (y + (a + 2)))) - a / y = -(y ^ 2) / ((a + 1) * (y + (a + 2)) ^ 2) by
          field_simp; ring]
        exact div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos hy]) (by positivity)) hx
    rw [show (a + 1) * (a + 2 + x) = (a + 1) * (x + (a + 2)) by ring]
    exact h
  · have h := incGammaK_lt_of_E_pos (Y := fun y => (a + 1) / (y + (a + 1)))
      (Y' := fun y => (0 * (y + (a + 1)) - (a + 1) * 1) / (y + (a + 1)) ^ 2) ha
      (fun y hy => (hasDerivAt_const y (a + 1)).div (hasDerivAt_lin (a + 1) y) (by positivity))
      (fun y hy => abs_div_le_one (by linarith) (by linarith) (by linarith))
      (fun y hy => by
        have hy0 : y ≠ 0 := hy.ne'
        have hd : y + (a + 1) ≠ 0 := by positivity
        rw [show (0 * (y + (a + 1)) - (a + 1) * 1) / (y + (a + 1)) ^ 2 +
            (1 + a / y) * ((a + 1) / (y + (a + 1))) - a / y = y / (y + (a + 1)) ^ 2 by
          field_simp; ring]
        exact div_pos hy (by positivity)) hx
    rw [show a + 1 + x = x + (a + 1) by ring]
    exact h

end Azurite.DLMF
