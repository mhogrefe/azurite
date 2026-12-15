/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section17

@[expose] public section

/-!
# DLMF §8.17(ii): hypergeometric representations of `B_x(a, b)`
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-- `∫₀¹ v^{a−1}(1 − xv)^{b−1} dv = x^{−a} B_x(a, b)` (`0 < x ≤ 1`). -/
theorem integral_rpow_one_sub_mul {a b : ℝ} {x : ℝ} (hx : 0 < x) :
    ∫ v in (0 : ℝ)..1, v ^ (a - 1) * (1 - x * v) ^ (b - 1) = x ^ (-a) * incBeta a b x := by
  have h := intervalIntegral.integral_comp_mul_left
    (fun t : ℝ => t ^ (a - 1) * (1 - t) ^ (b - 1)) (a := 0) (b := 1) hx.ne'
  simp only [mul_zero, mul_one] at h
  have key : ∀ v ∈ uIcc (0 : ℝ) 1, v ^ (a - 1) * (1 - x * v) ^ (b - 1) =
      x ^ (-(a - 1)) * ((x * v) ^ (a - 1) * (1 - x * v) ^ (b - 1)) := by
    intro v hv
    rw [uIcc_of_le zero_le_one] at hv
    rw [Real.mul_rpow hx.le hv.1, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hx, neg_add_cancel,
      Real.rpow_zero, one_mul]
  rw [intervalIntegral.integral_congr key, intervalIntegral.integral_const_mul, h, smul_eq_mul,
    incBeta, ← mul_assoc, show -a = -(a - 1) + -1 by ring, Real.rpow_add hx, Real.rpow_neg_one]

theorem ofReal_rpow_eq_cpow {r : ℝ} (hr : 0 ≤ r) (c : ℝ) : ((r : ℂ) ^ (c : ℂ)) = ((r ^ c : ℝ) : ℂ) :=
  (Complex.ofReal_cpow hr c).symm

/-- `B_x(a, b) = x^a (1 − x)^{b−1}/a · eulerHypF a (1 − b) (x/(x − 1))` (`0 ≤ x < 1`). -/
theorem incBeta_eq_eulerHypF {a b : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    (incBeta a b x : ℂ) = (x : ℂ) ^ (a : ℂ) * ((1 - x : ℝ) : ℂ) ^ ((b : ℂ) - 1) / a *
      eulerHypF a (1 - b) ((x : ℂ) / (x - 1)) := by
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  rcases eq_or_lt_of_le hx.1 with h0 | h0
  · subst h0; simp [incBeta_zero, zero_cpow ha0]
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hint : ∫ v in Ioo (0 : ℝ) 1, (v : ℂ) ^ ((a : ℂ) - 1) *
      (1 - (x : ℂ) / (x - 1) * (1 - v)) ^ (-(1 - (b : ℂ))) =
      (((1 - x) ^ (1 - b) * (x ^ (-a) * incBeta a b x) : ℝ) : ℂ) := by
    rw [← integral_rpow_one_sub_mul h0, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
    have hw : 0 < (1 - x * v) / (1 - x) := div_pos (by nlinarith [hv.2, hx.2]) hx1
    rw [show 1 - (x : ℂ) / (x - 1) * (1 - v) = (((1 - x * v) / (1 - x) : ℝ) : ℂ) by
        have : (x : ℂ) - 1 ≠ 0 := by
          rw [← ofReal_one, ← ofReal_sub]; exact ofReal_ne_zero.2 (by linarith)
        have : (1 : ℂ) - x ≠ 0 := by
          rw [← ofReal_one, ← ofReal_sub]; exact ofReal_ne_zero.2 hx1.ne'
        push_cast; field_simp; ring,
      show -(1 - (b : ℂ)) = ((b - 1 : ℝ) : ℂ) by push_cast; ring,
      show (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) by push_cast; ring,
      ofReal_rpow_eq_cpow hv.1.le, ofReal_rpow_eq_cpow hw.le, ← ofReal_mul,
      Real.div_rpow (by nlinarith [hv.2, hx.2]) hx1.le, show (1 : ℝ) - b = -(b - 1) by ring,
      Real.rpow_neg hx1.le]
    congr 1
    field_simp
  rw [eulerHypF, hint, show ((b : ℂ) - 1) = ((b - 1 : ℝ) : ℂ) by push_cast; ring,
    ofReal_rpow_eq_cpow h0.le, ofReal_rpow_eq_cpow hx1.le]
  rw [show (((x ^ a : ℝ) : ℂ) * (((1 - x) ^ (b - 1) : ℝ) : ℂ) / a * (a * (((1 - x) ^ (1 - b) *
      (x ^ (-a) * incBeta a b x) : ℝ) : ℂ))) = ((x ^ a * (1 - x) ^ (b - 1) * ((1 - x) ^ (1 - b) *
      (x ^ (-a) * incBeta a b x)) : ℝ) : ℂ) by push_cast; field_simp]
  congr 1
  rw [show (1 : ℝ) - b = -(b - 1) by ring, Real.rpow_neg hx1.le, Real.rpow_neg h0.le]
  have := Real.rpow_pos_of_pos h0 a
  have := Real.rpow_pos_of_pos hx1 (b - 1)
  field_simp

/-- Any `F` holomorphic in `ℜz < 1` that agrees with `F(1, α; 1 + β; z)` on the unit disk is
Euler's integral there (`ℜβ > 0`). -/
theorem eq_eulerHypF_of_agree {β α : ℂ} (hβ : 0 < β.re) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z | z.re < 1}) (hF1 : ∀ z, ‖z‖ < 1 → F z = ₂F₁ 1 α (1 + β) z)
    {z : ℂ} (hz : z.re < 1) : F z = eulerHypF β α z := by
  have hU : IsOpen {z : ℂ | z.re < 1} := isOpen_lt continuous_re continuous_const
  have hE := differentiableOn_eulerHypF (α := α) hβ
  refine (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hF.analyticOnNhd hU)
    (hE.analyticOnNhd hU) (convex_halfSpace_re_lt 1).isPreconnected (z₀ := 0) (by simp) ?_) hz
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with w hw
  have hw' : ‖w‖ < 1 := by simpa using hw
  rw [hF1 w hw', eulerHypF_eq hβ hw']

/-- **DLMF 8.17.9**: `B_x(a, b) = x^a (1 − x)^{b−1}/a · F(1, 1 − b; a + 1; x/(x − 1))`
(`0 ≤ x < 1`).  For `x ≥ 1/2` the point `x/(x − 1)` lies outside the unit disk, and `F` is the
analytic continuation of the series: any `F` holomorphic in `ℜz < 1` agreeing with `₂F₁` on the
disk (such an `F` exists, `exists_hyp_continuation`). -/
theorem dlmf_8_17_9 {a b : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z | z.re < 1})
    (hF1 : ∀ z, ‖z‖ < 1 → F z = ₂F₁ 1 (1 - (b : ℂ)) ((a : ℂ) + 1) z) :
    (incBeta a b x : ℂ) = (x : ℂ) ^ (a : ℂ) * ((1 - x : ℝ) : ℂ) ^ ((b : ℂ) - 1) / a *
      F ((x : ℂ) / (x - 1)) := by
  have hre : ((x : ℂ) / (x - 1)).re < 1 := by
    rw [show (x : ℂ) / (x - 1) = ((x / (x - 1) : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
    have : x - 1 < 0 := by linarith [hx.2]
    rw [div_lt_one_of_neg this]; linarith
  rw [incBeta_eq_eulerHypF ha hx, eq_eulerHypF_of_agree (β := a) (by simpa using ha) hF
    (fun z hz => by rw [hF1 z hz, add_comm]) hre]

/-- **DLMF 8.17.9** with the series `₂F₁` itself, for `0 ≤ x < 1/2`. -/
theorem dlmf_8_17_9_series {a b : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (1 / 2)) :
    (incBeta a b x : ℂ) = (x : ℂ) ^ (a : ℂ) * ((1 - x : ℝ) : ℂ) ^ ((b : ℂ) - 1) / a *
      ₂F₁ 1 (1 - (b : ℂ)) ((a : ℂ) + 1) ((x : ℂ) / (x - 1)) := by
  have hx' : x ∈ Ico (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
  have hz : ‖(x : ℂ) / (x - 1)‖ < 1 := by
    rw [show (x : ℂ) / (x - 1) = ((x / (x - 1) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_div, abs_of_nonneg hx.1, abs_of_neg (by linarith [hx.2]),
      div_lt_one (by linarith [hx.2])]
    linarith [hx.2]
  rw [incBeta_eq_eulerHypF ha hx', eulerHypF_eq (by simpa using ha) hz, add_comm]

/-! ### 8.17.8 -/

/-- The substitution `t = xv/(1 − x + xv)`:
`∫₀¹ v^{a−1}(1 − x + xv)^{−a−b} dv = x^{−a}(1 − x)^{−b} B_x(a, b)` (`0 < x < 1`). -/
theorem integral_mobius {a b : ℝ} {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∫ v in Ioo (0 : ℝ) 1, v ^ (a - 1) * (1 - x + x * v) ^ (-(a + b)) =
      x ^ (-a) * (1 - x) ^ (-b) * incBeta a b x := by
  have h1x : 0 < 1 - x := by linarith
  set mob : ℝ → ℝ := fun v => x * v / (1 - x + x * v) with hmob
  have hw : ∀ v : ℝ, 0 ≤ v → 0 < 1 - x + x * v := fun v hv => by nlinarith
  have himg : mob '' Ioo 0 1 = Ioo 0 x := by
    ext t
    constructor
    · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
      have := hw v h1.le
      simp only [mob, mem_Ioo]
      exact ⟨by positivity, by
        rw [div_lt_iff₀ this]; nlinarith [mul_pos (mul_pos hx0 h1x) (sub_pos.2 h2)]⟩
    · rintro ⟨h1, h2⟩
      have h1t : 0 < 1 - t := by linarith
      refine ⟨t * (1 - x) / (x * (1 - t)), ⟨by positivity, ?_⟩, ?_⟩
      · rw [div_lt_one (by positivity)]; nlinarith
      · simp only [mob]
        field_simp
        ring
  have hinj : InjOn mob (Ioo 0 1) := by
    intro v₁ h₁ v₂ h₂ h
    have hw1 := hw v₁ h₁.1.le
    have hw2 := hw v₂ h₂.1.le
    simp only [mob] at h
    rw [div_eq_div_iff hw1.ne' hw2.ne'] at h
    have : (v₁ - v₂) * (x * (1 - x)) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · exact absurd h' (by positivity)
  have hd : ∀ v ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt mob (x * (1 - x) / (1 - x + x * v) ^ 2)
      (Ioo 0 1) v := fun v hv => by
    have hw0 := (hw v hv.1.le).ne'
    have := ((hasDerivAt_id v).const_mul x).div (((hasDerivAt_id v).const_mul x).const_add (1 - x))
      hw0
    refine (this.congr_deriv ?_).hasDerivWithinAt
    simp only [id]
    field_simp
    ring
  rw [incBeta_eq_setIntegral _ _ hx0.le, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  have hw0 := hw v hv.1.le
  set w := 1 - x + x * v with hwdef
  have h1mob : 1 - x * v / w = (1 - x) / w := by field_simp; ring
  simp only [mob, smul_eq_mul]
  rw [abs_of_pos (div_pos (mul_pos hx0 h1x) (by positivity)), h1mob,
    Real.div_rpow (mul_nonneg hx0.le hv.1.le) hw0.le, Real.div_rpow h1x.le hw0.le, Real.mul_rpow hx0.le hv.1.le]
  have hwab : w ^ (-(a + b)) = (w ^ (a - 1) * w ^ (b - 1) * w ^ 2)⁻¹ := by
    rw [Real.rpow_neg hw0.le, ← Real.rpow_natCast, ← Real.rpow_add hw0, ← Real.rpow_add hw0]
    norm_num; ring_nf
  have hxa : x ^ (-a) * x ^ (a - 1) = x⁻¹ := by
    rw [← Real.rpow_add hx0, show -a + (a - 1) = -1 by ring, Real.rpow_neg_one]
  have hxb : (1 - x) ^ (-b) * (1 - x) ^ (b - 1) = (1 - x)⁻¹ := by
    rw [← Real.rpow_add h1x, show -b + (b - 1) = -1 by ring, Real.rpow_neg_one]
  have hxa' : x ^ (-a) = x⁻¹ * (x ^ (a - 1))⁻¹ := by
    rw [← hxa]; field_simp [(Real.rpow_pos_of_pos hx0 (a - 1)).ne']
  have hxb' : (1 - x) ^ (-b) = (1 - x)⁻¹ * ((1 - x) ^ (b - 1))⁻¹ := by
    rw [← hxb]; field_simp [(Real.rpow_pos_of_pos h1x (b - 1)).ne']
  rw [hwab, hxa', hxb']
  have := Real.rpow_pos_of_pos hw0 (a - 1)
  have := Real.rpow_pos_of_pos hw0 (b - 1)
  have := Real.rpow_pos_of_pos hx0 (a - 1)
  have := Real.rpow_pos_of_pos h1x (b - 1)
  field_simp

theorem hyp_symm (a b c z : ℂ) : ₂F₁ a b c z = ₂F₁ b a c z := by
  simp only [ordinaryHypergeometric, ordinaryHypergeometricSeries_symm]

/-- `B_x(a, b) = x^a (1 − x)^b/a · eulerHypF a (a + b) x` (`0 ≤ x < 1`). -/
theorem incBeta_eq_eulerHypF' {a b : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    (incBeta a b x : ℂ) = (x : ℂ) ^ (a : ℂ) * ((1 - x : ℝ) : ℂ) ^ (b : ℂ) / a *
      eulerHypF a (a + b) x := by
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  rcases eq_or_lt_of_le hx.1 with h0 | h0
  · subst h0; simp [incBeta_zero, zero_cpow ha0]
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hint : ∫ v in Ioo (0 : ℝ) 1, (v : ℂ) ^ ((a : ℂ) - 1) * (1 - (x : ℂ) * (1 - v)) ^ (-((a : ℂ) + b)) =
      ((x ^ (-a) * (1 - x) ^ (-b) * incBeta a b x : ℝ) : ℂ) := by
    rw [← integral_mobius h0 hx.2, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
    have hw : 0 < 1 - x + x * v := by nlinarith [hv.1]
    rw [show 1 - (x : ℂ) * (1 - v) = ((1 - x + x * v : ℝ) : ℂ) by push_cast; ring,
      show -((a : ℂ) + b) = ((-(a + b) : ℝ) : ℂ) by push_cast; ring,
      show (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) by push_cast; ring,
      ofReal_rpow_eq_cpow hv.1.le, ofReal_rpow_eq_cpow hw.le, ← ofReal_mul]
  rw [eulerHypF, hint, ofReal_rpow_eq_cpow h0.le, ofReal_rpow_eq_cpow hx1.le]
  rw [show (((x ^ a : ℝ) : ℂ) * (((1 - x) ^ b : ℝ) : ℂ) / a * (a * ((x ^ (-a) * (1 - x) ^ (-b) *
      incBeta a b x : ℝ) : ℂ))) = ((x ^ a * (1 - x) ^ b * (x ^ (-a) * (1 - x) ^ (-b) *
      incBeta a b x)) : ℝ) by push_cast; field_simp]
  congr 1
  rw [Real.rpow_neg h0.le, Real.rpow_neg hx1.le]
  have := Real.rpow_pos_of_pos h0 a
  have := Real.rpow_pos_of_pos hx1 b
  field_simp

/-- **DLMF 8.17.8**: `B_x(a, b) = x^a (1 − x)^b/a · F(a + b, 1; a + 1; x)` (`0 ≤ x < 1`). -/
theorem dlmf_8_17_8 {a b : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    (incBeta a b x : ℂ) = (x : ℂ) ^ (a : ℂ) * ((1 - x : ℝ) : ℂ) ^ (b : ℂ) / a *
      ₂F₁ ((a : ℂ) + b) 1 ((a : ℂ) + 1) (x : ℂ) := by
  have hz : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2
  rw [incBeta_eq_eulerHypF' ha hx, eulerHypF_eq (by simpa using ha) hz, hyp_symm, add_comm 1 (a : ℂ)]

/-! ### 8.17.24 -/

theorem ascPochhammer_natCast_mul_factorial {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    (ascPochhammer ℂ k).eval (N : ℂ) * ((N - 1)! : ℂ) = ((N + k - 1)! : ℂ) := by
  have hp : ∀ j : ℕ, (N : ℂ) ≠ -j := fun j h => by
    have := congrArg re h; simp at this; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  rw [ascPochhammer_eval_eq_Gamma hp k]
  have h1 : Complex.Gamma (N : ℂ) = ((N - 1)! : ℂ) := by
    rw [show (N : ℂ) = ((N - 1 : ℕ) : ℂ) + 1 by rw [Nat.cast_sub hN]; push_cast; ring,
      Complex.Gamma_nat_eq_factorial]
  have h2 : Complex.Gamma ((N : ℂ) + k) = ((N + k - 1)! : ℂ) := by
    rw [show (N : ℂ) + k = ((N + k - 1 : ℕ) : ℂ) + 1 by
      rw [Nat.cast_sub (by omega)]; push_cast; ring, Complex.Gamma_nat_eq_factorial]
  rw [h1, h2]
  have : ((N - 1)! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp

theorem betaR_nat {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    betaR m n * (m + n - 1)! = (m - 1)! * (n - 1)! := by
  have hg : ∀ N : ℕ, 1 ≤ N → Real.Gamma N = (N - 1)! := fun N hN => by
    rw [show (N : ℝ) = ((N - 1 : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hN]; push_cast; ring,
      Real.Gamma_nat_eq_factorial]
  rw [betaR, hg m hm, hg n hn, show (m : ℝ) + n = ((m + n : ℕ) : ℝ) by push_cast; ring,
    hg (m + n) (by omega)]
  have : ((m + n - 1)! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp

/-- **DLMF 8.17.24**: `I_x(m, n) = (1 − x)^n ∑_{j≥m} (n + j − 1 choose j) x^j` (`m, n ≥ 1`,
`0 ≤ x < 1`), as a `HasSum` over `j = m + k`. -/
theorem dlmf_8_17_24_hasSum {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) :
    HasSum (fun k : ℕ => (1 - x) ^ n * ((n + (m + k) - 1).choose (m + k) : ℝ) * x ^ (m + k))
      (regIncBeta m n x) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h8 := dlmf_8_17_8 (a := m) (b := n) hm0 hx
  have hz : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2
  have hS := summable_hyp (a := (m : ℂ) + n) (b := 1) (c := (m : ℂ) + 1) (fun k =>
    ⟨natCast_ne_neg_of_re_pos (by simp; positivity) k, natCast_ne_neg_of_re_pos (by simp) k,
      natCast_ne_neg_of_re_pos (by simp; positivity) k⟩) hz
  have hF : HasSum (fun k : ℕ => ((k !⁻¹ : ℂ) * (ascPochhammer ℂ k).eval ((m : ℂ) + n) *
      (ascPochhammer ℂ k).eval 1 * ((ascPochhammer ℂ k).eval ((m : ℂ) + 1))⁻¹) • (x : ℂ) ^ k)
      (₂F₁ ((m : ℂ) + n) 1 ((m : ℂ) + 1) (x : ℂ)) := by
    rw [ordinaryHypergeometric_eq_tsum]; exact hS.hasSum
  have hB := (betaR_pos hm0 hn0).ne'
  set K : ℂ := (x : ℂ) ^ m * ((1 : ℂ) - x) ^ n / m / (betaR m n : ℂ) with hK
  have hreg : ((regIncBeta m n x : ℝ) : ℂ) = K * ₂F₁ ((m : ℂ) + n) 1 ((m : ℂ) + 1) (x : ℂ) := by
    rw [regIncBeta, ofReal_div, h8, hK]
    push_cast
    rw [cpow_natCast, cpow_natCast]
    ring
  rw [← Complex.hasSum_ofReal, hreg]
  convert hF.mul_left K using 1
  funext k
  have hp1 := ascPochhammer_natCast_mul_factorial (N := m + n) (by omega) k
  have hp2 := ascPochhammer_natCast_mul_factorial (N := m + 1) (by omega) k
  have hb := betaR_nat hm hn
  push_cast at hp1 hp2
  rw [show m + n + k - 1 = n + (m + k) - 1 by omega] at hp1
  rw [show m + 1 + k - 1 = m + k by omega] at hp2
  have hc : ((n + (m + k) - 1).choose (m + k) : ℂ) * ((m + k)! : ℂ) * ((n - 1)! : ℂ) =
      ((n + (m + k) - 1)! : ℂ) := by
    have := Nat.choose_mul_factorial_mul_factorial (n := n + (m + k) - 1) (k := m + k)
      (by omega)
    rw [show n + (m + k) - 1 - (m + k) = n - 1 by omega] at this
    exact_mod_cast this
  have hbc : (betaR m n : ℂ) * ((m + n - 1)! : ℂ) = ((m - 1)! : ℂ) * ((n - 1)! : ℂ) := by
    exact_mod_cast hb
  have hm1 : (m : ℂ) * ((m - 1)! : ℂ) = (m ! : ℂ) := by
    rw [← Nat.cast_mul, Nat.mul_factorial_pred (by omega)]
  have hf : ∀ j : ℕ, (j ! : ℂ) ≠ 0 := fun j => by exact_mod_cast Nat.factorial_ne_zero j
  have hpc : (ascPochhammer ℂ k).eval ((m : ℂ) + 1) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hp2; exact hf _ hp2.symm
  have hm0' : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hB' : (betaR m n : ℂ) ≠ 0 := ofReal_ne_zero.2 hB
  set C : ℂ := ((n + (m + k) - 1).choose (m + k) : ℂ)
  set Pa := (ascPochhammer ℂ k).eval ((m : ℂ) + n)
  set Pc := (ascPochhammer ℂ k).eval ((m : ℂ) + 1)
  have key : C * ((m : ℂ) * (betaR m n : ℂ) * Pc) * (((m + n - 1)! : ℂ) * (m ! : ℂ)) =
      Pa * (((m + n - 1)! : ℂ) * (m ! : ℂ)) := by
    calc C * ((m : ℂ) * (betaR m n : ℂ) * Pc) * (((m + n - 1)! : ℂ) * (m ! : ℂ))
        = C * m * ((betaR m n : ℂ) * ((m + n - 1)! : ℂ)) * (Pc * (m ! : ℂ)) := by ring
      _ = (C * ((m + k)! : ℂ) * ((n - 1)! : ℂ)) * ((m : ℂ) * ((m - 1)! : ℂ)) := by
          rw [hbc, hp2]; ring
      _ = Pa * (((m + n - 1)! : ℂ) * (m ! : ℂ)) := by rw [hc, hm1, ← hp1]; ring
  have hC : C = Pa / ((m : ℂ) * (betaR m n : ℂ) * Pc) := by
    rw [eq_div_iff (by simp [hm0', hB', hpc])]
    exact mul_right_cancel₀ (mul_ne_zero (hf _) (hf _)) key
  rw [ascPochhammer_eval_one, smul_eq_mul, hK]
  push_cast
  rw [show (((n + (m + k) - 1).choose (m + k) : ℕ) : ℂ) =
    Pa / ((m : ℂ) * (betaR m n : ℂ) * Pc) from hC]
  have := hf k
  field_simp
  ring

/-- **DLMF 8.17.24**: `I_x(m, n) = (1 − x)^n ∑_{j=m}^∞ (n + j − 1 choose j) x^j`. -/
theorem dlmf_8_17_24 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    regIncBeta m n x =
      (1 - x) ^ n * ∑' k : ℕ, ((n + (m + k) - 1).choose (m + k) : ℝ) * x ^ (m + k) := by
  rw [← tsum_mul_left, ← (dlmf_8_17_24_hasSum hm hn hx).tsum_eq]
  exact tsum_congr fun k => by ring

/-! ### 8.17.7 -/

/-- **DLMF 8.17.7**: `B_x(a, b) = x^a/a · F(a, 1 − b; a + 1; x)` (`0 ≤ x < 1`), by integrating
the binomial series of `(1 − t)^{b−1}` term by term. -/
theorem dlmf_8_17_7 {a b : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    (incBeta a b x : ℂ) = (x : ℂ) ^ (a : ℂ) / a * ₂F₁ (a : ℂ) (1 - (b : ℂ)) ((a : ℂ) + 1) (x : ℂ) := by
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  rcases eq_or_lt_of_le hx.1 with h0 | h0
  · subst h0; simp [incBeta_zero, zero_cpow ha0]
  set c : ℕ → ℂ := fun k => (ascPochhammer ℂ k).eval (1 - (b : ℂ)) / k ! with hc
  have hmem : (x : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_one_iff,
      ← NNReal.coe_lt_coe]
    simpa [abs_of_pos h0] using hx.2
  have hP := one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (1 - (b : ℂ))
  have hsum : Summable fun k => ‖c k‖ * x ^ k := by
    have := FormalMultilinearSeries.summable_norm_apply _ (Metric.eball_subset_eball hP.r_le hmem)
    refine this.congr fun k => ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, ringChoose_eq_ascPochhammer, smul_eq_mul,
      norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
  set F : ℕ → ℝ → ℂ := fun k t => ((t ^ (a - 1) : ℝ) : ℂ) * (c k * (t : ℂ) ^ k) with hF
  have hH := intervalIntegral.hasSum_integral_of_dominated_convergence (a := 0) (b := x)
    (μ := volume) (f := fun t => ((t ^ (a - 1) * (1 - t) ^ (b - 1) : ℝ) : ℂ)) (F := F)
    (fun k t => t ^ (a - 1) * (‖c k‖ * x ^ k))
    (fun k => ((measurable_ofReal.comp (measurable_id.pow_const _)).mul (measurable_const.mul
      (measurable_ofReal.pow_const k))).aestronglyMeasurable)
    (fun k => ae_of_all _ fun t ht => by
      rw [uIoc_of_le h0.le] at ht
      simp only [F]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
        (Real.rpow_nonneg ht.1.le _), norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht.1]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ht.1.le ht.2 k) (norm_nonneg _)) (Real.rpow_nonneg ht.1.le _))
    (ae_of_all _ fun t _ => hsum.mul_left _)
    (by
      simp_rw [tsum_mul_left]
      exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_const _)
    (ae_of_all _ fun t ht => by
      rw [uIoc_of_le h0.le] at ht
      have ht1 : ‖(t : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]; linarith [ht.2, hx.2]
      have h := ((dlmf_1_10_4 (1 - (b : ℂ)) ht1).1).mul_left ((t ^ (a - 1) : ℝ) : ℂ)
      convert h using 1
      rw [ofReal_mul, ofReal_cpow (x := 1 - t) (by linarith [ht.2, hx.2])]
      push_cast; ring_nf)
  rw [intervalIntegral.integral_ofReal] at hH
  have hval : ∀ k : ℕ, ∫ t in (0 : ℝ)..x, F k t = c k * (((x ^ (a + k) / (a + k)) : ℝ) : ℂ) := by
    intro k
    have hak : 0 < a + k := by positivity
    rw [intervalIntegral.integral_congr_ae (g := fun t : ℝ => c k * ((t ^ (a - 1 + k) : ℝ) : ℂ))
      (ae_of_all _ fun t ht => by
        rw [uIoc_of_le h0.le] at ht
        simp only [F]
        rw [Real.rpow_add ht.1, Real.rpow_natCast]
        push_cast; ring),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_rpow (Or.inl (by linarith)), show a - 1 + k + 1 = a + k by ring,
      Real.zero_rpow hak.ne', sub_zero]
  simp_rw [hval] at hH
  have hpoch : ∀ k : ℕ, (ascPochhammer ℂ k).eval (a : ℂ) * ((a : ℂ) + k) =
      (a : ℂ) * (ascPochhammer ℂ k).eval ((a : ℂ) + 1) := fun k => by
    rw [← ascPochhammer_succ_eval, ascPochhammer_succ_eval_left]
  have hterm : ∀ k : ℕ, c k * (((x ^ (a + k) / (a + k)) : ℝ) : ℂ) =
      (x : ℂ) ^ (a : ℂ) / a * (((k !⁻¹ : ℂ) * (ascPochhammer ℂ k).eval (a : ℂ) *
        (ascPochhammer ℂ k).eval (1 - (b : ℂ)) * ((ascPochhammer ℂ k).eval ((a : ℂ) + 1))⁻¹) •
        (x : ℂ) ^ k) := by
    intro k
    have hak : (a : ℂ) + k ≠ 0 := by
      intro h; have := congrArg re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hpc : (ascPochhammer ℂ k).eval ((a : ℂ) + 1) ≠ 0 := by
      intro h; have := hpoch k; rw [h, mul_zero] at this
      exact hak ((mul_eq_zero.1 this).resolve_left (by
        intro h'; rw [ascPochhammer_eval_eq_zero_iff] at h'
        obtain ⟨j, -, hj⟩ := h'
        have := congrArg re hj; simp at this; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]))
    have hf : (k ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    rw [ofReal_div, ofReal_cpow h0.le, smul_eq_mul]
    push_cast
    rw [cpow_add _ _ (ofReal_ne_zero.2 h0.ne'), cpow_natCast]
    have hp := hpoch k
    simp only [hc]
    field_simp
    linear_combination (-((x : ℂ) ^ (a : ℂ) * (x : ℂ) ^ k *
      (ascPochhammer ℂ k).eval (1 - (b : ℂ)))) * hp
  simp_rw [hterm] at hH
  have hx0 : (x : ℂ) ^ (a : ℂ) / a ≠ 0 := div_ne_zero
    ((cpow_ne_zero_iff_of_exponent_ne_zero ha0).2 (ofReal_ne_zero.2 h0.ne')) ha0
  have hH' := hH.mul_left ((x : ℂ) ^ (a : ℂ) / a)⁻¹
  simp_rw [← mul_assoc, inv_mul_cancel₀ hx0, one_mul] at hH'
  simp only [ordinaryHypergeometric_eq_tsum]
  rw [hH'.tsum_eq, incBeta]
  have hxa : (x : ℂ) ^ (a : ℂ) ≠ 0 :=
    (cpow_ne_zero_iff_of_exponent_ne_zero ha0).2 (ofReal_ne_zero.2 h0.ne')
  field_simp

end Azurite.DLMF
