/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section6Stieltjes

@[expose] public section

/-!
# §8.7: series expansions

* 8.7.1: the first form is 8.5.2 with Olver's `𝐌(1, 1 + a, z) = ∑ zᵏ/Γ(a + k + 1)`, for every
  `a` (the continued `γ*`, `incGammaStarCont`). The second form is `γ = z^a F(a, z)`
  (`incGammaLowerCont_eq_series`) divided by `z^a Γ(a)`, for `a ≠ 0, −1, …`.
* 8.7.3 is 8.7.1 with 8.2.3, for the continued `γ`.
* 8.7.2 (`x > 0`, `|y| < x`):
  - `Γ(a, x) − Γ(a, x + y)` is the integral of `t^{a−1} e^{−t}` along the segment from `x` to
    `x + y`, which stays in `ℜt > 0` (`incGammaUpper_sub_eq_segment`, the FTC with
    `∂_z Γ = −z^{a−1}e^{−z}`).
  - Expand `(x + sy)^{a−1} = x^{a−1}(1 + sy/x)^{a−1}` by the binomial series (Mathlib's
    `one_add_cpow_hasFPowerSeriesOnBall_zero`, `choose_sub_one_eq`), and integrate termwise.
  - Each term is `x^{−n} e^{−x} γ(n + 1, y) = x^{−n} e^{−x} n!(1 − e^{−y} eₙ(y))` (8.4.7).

**Deferred.**
* 8.7.4 needs the modified Bessel function `I_ν` (Chapter 10).
* 8.7.5 needs the modified spherical Bessel functions `i_n^{(1)}` (Chapter 10).
* 8.7.6 needs the Laguerre polynomials `L_n^{(a)}` (Chapter 18), their generating function
  (18.12.13) and their large-`n` asymptotics (18.15.14) for the convergence.
-/

open Complex Filter Topology Set MeasureTheory Finset
open scoped Real Nat

namespace Azurite.DLMF

/-! ### 8.7.1 -/

/-- `𝐌(1, 1 + a, z) = ∑ zᵏ/Γ(a + k + 1)`. -/
theorem olverM_one_one_add (a z : ℂ) :
    olverM 1 (1 + a) z = ∑' k : ℕ, z ^ k / Gamma (a + k + 1) := by
  refine tsum_congr fun k => ?_
  have hk0 : (k ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  rw [ascPochhammer_eval_one, show 1 + a + (k : ℂ) = a + k + 1 by ring]
  calc (k ! : ℂ) / Gamma (a + k + 1) * z ^ k / k !
      = ((k ! : ℂ) / k !) * (z ^ k / Gamma (a + k + 1)) := by ring
    _ = z ^ k / Gamma (a + k + 1) := by rw [div_self hk0, one_mul]

/-- `γ*(a, z) = z^{−a} γ(a, z)/Γ(a)` for the continued functions, `a ≠ 0, −1, …`. -/
theorem incGammaStarCont_eq_div {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) (z : ℂ) :
    incGammaStarCont a z = z ^ (-a) * incGammaLowerCont a z / Gamma a := by
  have hG := Complex.Gamma_ne_zero ha
  rw [incGammaStarCont, incGammaLowerCont]
  field_simp

/-- **DLMF 8.7.1** (first form): `γ*(a, z) = e^{−z} ∑ zᵏ/Γ(a + k + 1)`, every `a`, for the
continued `γ*`, `z ∉ (−∞, 0]`. -/
theorem dlmf_8_7_1 (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    incGammaStarCont a z = cexp (-z) * ∑' k : ℕ, z ^ k / Gamma (a + k + 1) := by
  rw [(dlmf_8_5_2 a hz).1, olverM_one_one_add]

/-- **DLMF 8.7.1** (second form): `γ*(a, z) = (1/Γ(a)) ∑ (−z)ᵏ/(k!(a + k))`, `a ≠ 0, −1, …`,
`z ∉ (−∞, 0]`. -/
theorem dlmf_8_7_1_second {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) {z : ℂ} (hz : z ∈ slitPlane) :
    incGammaStarCont a z = 1 / Gamma a * ∑' k : ℕ, (-z) ^ k / (k ! * (a + k)) := by
  have hz0 := slitPlane_ne_zero hz
  have hza : z ^ a ≠ 0 := by rw [cpow_def_of_ne_zero hz0]; exact Complex.exp_ne_zero _
  rw [incGammaStarCont_eq_div ha, incGammaLowerCont_eq_series ha hz, ← incGammaSeries,
    cpow_neg]
  field_simp

/-- **DLMF 8.7.1** for the principal `γ*` (8.2.6), `ℜa > 0`. -/
theorem dlmf_8_7_1_principal {a : ℂ} (ha : 0 < a.re) {z : ℂ} (hz : z ∈ slitPlane) :
    incGammaStar a z = cexp (-z) * ∑' k : ℕ, z ^ k / Gamma (a + k + 1) ∧
      incGammaStar a z = 1 / Gamma a * ∑' k : ℕ, (-z) ^ k / (k ! * (a + k)) := by
  have ha' : ∀ n : ℕ, a ≠ -n := fun n h => add_natCast_ne_zero_of_re_pos ha n (by rw [h]; ring)
  rw [← incGammaStarCont_eq ha hz]
  exact ⟨dlmf_8_7_1 a hz, dlmf_8_7_1_second ha' hz⟩

/-! ### 8.7.3 -/

/-- **DLMF 8.7.3**: `Γ(a, z) = Γ(a) − ∑ (−1)ᵏ z^{a+k}/(k!(a + k))
= Γ(a)(1 − z^a e^{−z} ∑ zᵏ/Γ(a + k + 1))`, `a ≠ 0, −1, …`, `z ∉ (−∞, 0]`. -/
theorem dlmf_8_7_3 {a : ℂ} (ha : ∀ n : ℕ, a ≠ -n) {z : ℂ} (hz : z ∈ slitPlane) :
    incGammaUpper a z = Gamma a - ∑' k : ℕ, (-1) ^ k * z ^ (a + k) / (k ! * (a + k)) ∧
      incGammaUpper a z =
        Gamma a * (1 - z ^ a * cexp (-z) * ∑' k : ℕ, z ^ k / Gamma (a + k + 1)) := by
  have hz0 := slitPlane_ne_zero hz
  have hG := Complex.Gamma_ne_zero ha
  have hza : z ^ a ≠ 0 := by rw [cpow_def_of_ne_zero hz0]; exact Complex.exp_ne_zero _
  have hlow := incGammaLowerCont_eq_series ha hz
  have hU : incGammaUpper a z = Gamma a - incGammaLowerCont a z := by
    rw [incGammaLowerCont]; ring
  refine ⟨?_, ?_⟩
  · rw [hU, hlow, incGammaSeries, ← tsum_mul_left]
    congr 1
    refine tsum_congr fun k => ?_
    rw [cpow_add _ _ hz0, cpow_natCast, neg_pow]
    ring
  · have h1 := dlmf_8_7_1 a hz
    have h2 : z ^ a * cexp (-z) * ∑' k : ℕ, z ^ k / Gamma (a + k + 1) =
        z ^ a * incGammaStarCont a z := by rw [h1]; ring
    rw [h2, incGammaStarCont_eq_div ha, cpow_neg, hU]
    field_simp

/-! ### 8.7.2 -/

/-- `(r w)^c = r^c w^c` for a real `r > 0`. -/
theorem ofReal_pos_mul_cpow {r : ℝ} (hr : 0 < r) (w c : ℂ) :
    ((r : ℂ) * w) ^ c = (r : ℂ) ^ c * w ^ c := by
  by_cases hw : w = 0
  · subst hw
    by_cases hc : c = 0
    · subst hc; simp
    · simp [zero_cpow hc]
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hr0 hw), cpow_def_of_ne_zero hr0, cpow_def_of_ne_zero hw,
    log_ofReal_mul hr hw, ← Complex.exp_add, ← Complex.ofReal_log hr.le]
  ring_nf

/-- `Ring.choose (a − 1) n = (−1)ⁿ (1 − a)ₙ/n!`. -/
theorem choose_sub_one_eq (a : ℂ) (n : ℕ) :
    Ring.choose (a - 1) n = (-1) ^ n * (ascPochhammer ℂ n).eval (1 - a) / n ! := by
  have hn0 : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose (a - 1) n
  rw [Polynomial.descPochhammer_smeval_eq_ascPochhammer, Polynomial.ascPochhammer_smeval_eq_eval,
    nsmul_eq_mul] at h1
  have h2 := ascPochhammer_eval_neg_eq_descPochhammer ℂ (a - 1) n
  rw [descPochhammer_eval_eq_ascPochhammer, neg_sub] at h2
  rw [h2, eq_div_iff hn0, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    one_mul, show a - 1 - n + 1 = a - 1 - (n : ℂ) + 1 from rfl, h1]
  ring

/-- **The binomial series** `(1 + u)^{a−1} = ∑ (−1)ⁿ (1 − a)ₙ uⁿ/n!`, `|u| < 1`. -/
theorem hasSum_one_add_cpow_sub_one (a : ℂ) {u : ℂ} (hu : ‖u‖ < 1) :
    HasSum (fun n : ℕ => (-1) ^ n * (ascPochhammer ℂ n).eval (1 - a) / n ! * u ^ n)
      ((1 + u) ^ (a - 1)) := by
  have hmem : u ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_one_iff,
      ← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_one]
    exact hu
  have h := (one_add_cpow_hasFPowerSeriesOnBall_zero (a := a - 1)).hasSum hmem
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul,
    zero_add] at h
  refine h.congr_fun fun n => ?_
  rw [choose_sub_one_eq]

/-- The segment from `x > 0` to `x + y`, `|y| < x`, lies in `ℜt > 0`. -/
theorem re_pos_of_segment {x : ℝ} (_hx : 0 < x) {y : ℂ} (hy : ‖y‖ < x) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : 0 < ((x : ℂ) + s * y).re := by
  have h1 : |y.re| ≤ ‖y‖ := Complex.abs_re_le_norm y
  simp only [add_re, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero]
  nlinarith [abs_le.mp h1, hs.1, hs.2]

/-- `Γ(a, x) − Γ(a, x + y) = ∫₀¹ (x + sy)^{a−1} e^{−(x+sy)} y ds`, `x > 0`, `|y| < x`. -/
theorem incGammaUpper_sub_eq_segment (a : ℂ) {x : ℝ} (hx : 0 < x) {y : ℂ} (hy : ‖y‖ < x) :
    incGammaUpper a x - incGammaUpper a (x + y) =
      ∫ s in (0 : ℝ)..1, ((x : ℂ) + s * y) ^ (a - 1) * cexp (-((x : ℂ) + s * y)) * y := by
  have hseg : ∀ s ∈ uIcc (0 : ℝ) 1, ((x : ℂ) + s * y) ∈ slitPlane := fun s hs =>
    mem_slitPlane_iff.2 (Or.inl (re_pos_of_segment hx hy
      (by rwa [Set.uIcc_of_le zero_le_one] at hs)))
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => incGammaUpper a (x + s * y))
      (-(((x : ℂ) + s * y) ^ (a - 1) * cexp (-((x : ℂ) + s * y))) * y) s := by
    intro s hs
    have h1 := (hasDerivAt_incGammaUpper a (hseg s hs)).comp (s : ℂ)
      (((hasDerivAt_id (s : ℂ)).mul_const y).const_add (x : ℂ))
    simp only [id, one_mul] at h1
    exact h1.comp_ofReal
  have hcont : ContinuousOn (fun s : ℝ =>
      -(((x : ℂ) + s * y) ^ (a - 1) * cexp (-((x : ℂ) + s * y))) * y) (uIcc 0 1) := by
    intro s hs
    have hc : ContinuousAt (fun s : ℝ => (x : ℂ) + s * y) s := by fun_prop
    exact ((((hc.cpow continuousAt_const (hseg s hs)).mul
      (Complex.continuous_exp.continuousAt.comp hc.neg)).neg).mul
      continuousAt_const).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable)
  simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero] at hftc
  rw [← neg_sub, ← hftc, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s _ => ?_
  ring

/-- **DLMF 8.7.2**: `γ(a, x + y) − γ(a, x) = Γ(a, x) − Γ(a, x + y)
= e^{−x} x^{a−1} ∑ (1 − a)ₙ/(−x)ⁿ (1 − e^{−y} eₙ(y))`, for real `x > 0` and `|y| < x` (the
continued `γ`; every `a`). -/
theorem dlmf_8_7_2 (a : ℂ) {x : ℝ} (hx : 0 < x) {y : ℂ} (hy : ‖y‖ < x) :
    incGammaLowerCont a (x + y) - incGammaLowerCont a x =
        incGammaUpper a x - incGammaUpper a (x + y) ∧
      incGammaUpper a x - incGammaUpper a (x + y) =
        cexp (-(x : ℂ)) * (x : ℂ) ^ (a - 1) * ∑' n : ℕ, (ascPochhammer ℂ n).eval (1 - a) /
          (-(x : ℂ)) ^ n * (1 - cexp (-y) * expPartialSum n y) := by
  refine ⟨by rw [incGammaLowerCont, incGammaLowerCont]; ring, ?_⟩
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  set r : ℝ := ‖y‖ / x with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one hx]; exact hy
  set c : ℕ → ℂ := fun n => (-1) ^ n * (ascPochhammer ℂ n).eval (1 - a) / n ! with hc
  set F : ℕ → ℝ → ℂ := fun n s =>
    (x : ℂ) ^ (a - 1) * (c n * (s * y / x) ^ n) * cexp (-((x : ℂ) + s * y)) * y with hF
  -- the integrand as the sum of `F n`
  have hpt : ∀ s ∈ Ioc (0 : ℝ) 1, ((x : ℂ) + s * y) ^ (a - 1) * cexp (-((x : ℂ) + s * y)) * y
      = ∑' n, F n s := by
    intro s hs
    have hu : ‖(s : ℂ) * y / x‖ < 1 := by
      rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg hs.1.le, abs_of_pos hx, div_lt_one hx]
      nlinarith [hs.2, norm_nonneg y]
    have hb := (hasSum_one_add_cpow_sub_one a hu).tsum_eq
    have hfac : ((x : ℂ) + s * y) ^ (a - 1) = (x : ℂ) ^ (a - 1) * (1 + s * y / x) ^ (a - 1) := by
      rw [show (x : ℂ) + s * y = (x : ℂ) * (1 + s * y / x) by field_simp,
        ofReal_pos_mul_cpow hx]
    rw [hfac, ← hb, ← tsum_mul_left, ← tsum_mul_right, ← tsum_mul_right]
  -- integrability and summability
  have hcont : ∀ n, Continuous (F n) := fun n => by rw [hF]; fun_prop
  have hint : ∀ n, Integrable (F n) (volume.restrict (Ioc (0 : ℝ) 1)) := fun n =>
    (hcont n).integrableOn_Ioc
  set K : ℝ := ‖(x : ℂ) ^ (a - 1)‖ * Real.exp (-x + ‖y‖) * ‖y‖ with hK
  have hnorm : ∀ n, ∀ s ∈ Ioc (0 : ℝ) 1, ‖F n s‖ ≤ K * (‖c n‖ * r ^ n) := by
    intro n s hs
    have hs0 : 0 ≤ s := hs.1.le
    have hq : ‖(s : ℂ) * y / x‖ ≤ r := by
      rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg hs0, abs_of_pos hx, hr]
      gcongr
      nlinarith [hs.2, norm_nonneg y]
    have he : ‖cexp (-((x : ℂ) + s * y))‖ ≤ Real.exp (-x + ‖y‖) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.2 ?_
      simp only [neg_re, add_re, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero]
      have h1 : |y.re| ≤ ‖y‖ := Complex.abs_re_le_norm y
      nlinarith [abs_le.mp h1, hs.2]
    simp only [hF, norm_mul, norm_pow]
    rw [hK]
    have h2 : ‖(s : ℂ) * y / x‖ ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg _) hq n
    calc ‖(x : ℂ) ^ (a - 1)‖ * (‖c n‖ * ‖(s : ℂ) * y / x‖ ^ n) * ‖cexp (-((x : ℂ) + s * y))‖ *
          ‖y‖ ≤ ‖(x : ℂ) ^ (a - 1)‖ * (‖c n‖ * r ^ n) * Real.exp (-x + ‖y‖) * ‖y‖ := by gcongr
      _ = _ := by ring
  have hsumc : Summable fun n => ‖c n‖ * r ^ n := by
    let R : NNReal := ⟨r, hr0⟩
    have hR1 : R < 1 := by rw [← NNReal.coe_lt_coe]; exact hr1
    have hrad : (R : ENNReal) < (binomialSeries ℂ (a - 1)).radius :=
      lt_of_lt_of_le (ENNReal.coe_lt_one_iff.2 hR1) binomialSeries_radius_ge_one
    have h := (binomialSeries ℂ (a - 1)).summable_norm_mul_pow hrad
    refine h.congr fun n => ?_
    rw [binomialSeries, FormalMultilinearSeries.ofScalars_norm, choose_sub_one_eq]
    rfl
  have hsum : Summable fun n => ∫ s, ‖F n s‖ ∂(volume.restrict (Ioc (0 : ℝ) 1)) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun s => norm_nonneg _)
      (fun n => ?_) (hsumc.mul_left K)
    calc ∫ s, ‖F n s‖ ∂(volume.restrict (Ioc (0 : ℝ) 1))
        ≤ ∫ _s, K * (‖c n‖ * r ^ n) ∂(volume.restrict (Ioc (0 : ℝ) 1)) :=
          setIntegral_mono_on (hint n).norm (integrableOn_const (by simp))
            measurableSet_Ioc (hnorm n)
      _ = K * (‖c n‖ * r ^ n) := by simp
  -- each term
  have hterm : ∀ n : ℕ, ∫ s in (0 : ℝ)..1, F n s = cexp (-(x : ℂ)) * (x : ℂ) ^ (a - 1) *
      ((ascPochhammer ℂ n).eval (1 - a) / (-(x : ℂ)) ^ n *
        (1 - cexp (-y) * expPartialSum n y)) := by
    intro n
    have hn0 : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    have hlow := dlmf_8_4_7 n y
    rw [incGammaLower, show (n : ℂ) + 1 - 1 = (n : ℕ) by ring] at hlow
    simp only [cpow_natCast] at hlow
    have hF' : ∀ s : ℝ, F n s = (x : ℂ) ^ (a - 1) * cexp (-(x : ℂ)) * (c n / (x : ℂ) ^ n) *
        ((y * s) ^ n * cexp (-(y * s)) * y) := by
      intro s
      rw [hF]
      simp only
      rw [show -((x : ℂ) + s * y) = -(x : ℂ) + -(y * s) by ring, Complex.exp_add, div_pow]
      field_simp
    simp only [hF']
    rw [intervalIntegral.integral_const_mul, hlow, hc]
    simp only
    rw [neg_pow (x : ℂ) n]
    field_simp
    ring_nf
    rw [show ((-1 : ℂ)) ^ (n * 2) = 1 by rw [pow_mul', neg_one_sq, one_pow]]
    ring
  rw [incGammaUpper_sub_eq_segment a hx hy, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_fun measurableSet_Ioc hpt,
    ← integral_tsum_of_summable_integral_norm hint hsum, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← intervalIntegral.integral_of_le zero_le_one, hterm]

end Azurite.DLMF
