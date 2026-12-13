/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section2Fresnel
public import Azurite.Texts.DLMF.Chapter6.Section3

@[expose] public section

/-!
# DLMF §7.3: graphics

<https://dlmf.nist.gov/7.3> consists of six figures (no numbered equations).  The features they
show are formalized, as in §6.3.

* Figure 7.3.1 (`erfc x`, `erfc(10x)`): real values (`erfc_ofReal`), strictly decreasing from `2`
  to `0` (`dlmf_7_3_F1_anti`, `dlmf_7_3_F1_top`, `dlmf_7_3_F1_bot`, `dlmf_7_3_F1_bounds`), `= 1` at
  `0` (`dlmf_7_3_F1_zero`), point-symmetric about `(0, 1)` (`dlmf_7_3_F1_symm`), concave on
  `x ≤ 0` and convex on `x ≥ 0` (`dlmf_7_3_F1_inflection`); `erfc(10x)` is the same curve,
  ten times steeper at `0` (`dlmf_7_3_F1_scale`).
* Figure 7.3.2 (Dawson's `F(x)`): real (`dawson_ofReal`), odd, `0` at `0`, positive for `x > 0`,
  `→ 0` as `x → ∞` (`F(x) ≤ 1/x`), and a unique maximum on `(0, ∞)`: strictly increasing on
  `[0, c]`, strictly decreasing on `[c, ∞)` (`dlmf_7_3_F2_max`), with `F′ = 1 − 2xF`.
* Figure 7.3.3 (`C(x)`, `S(x)`): `0` at `0`, stationary points at `√(2k + 1)` (`C`) and `√(2k)`
  (`S`), and oscillation about `½`: the maxima `C(√(4m + 1))`, `S(√(4m + 2))` lie above `½` and
  decrease, the minima `C(√(4m + 3))`, `S(√(4m + 4))` lie below `½` and increase
  (`dlmf_7_3_F3_C_extrema`, `dlmf_7_3_F3_S_extrema`).
* Figure 7.3.4 (`|𝓕(x)|²`) and its caption: `|𝓕(x)|² = (½ − C(x))² + (½ − S(x))²`
  (`dlmf_7_3_F4`), `= ½` at `0`, `→ 0` as `x → ∞`, `→ 2` as `x → −∞`.  Fresnel's 1818
  interference pattern is history.
* Figures 7.3.5, 7.3.6 (`|erf(x + iy)|`, `|erfc(x + iy)|`): symmetric under `y ↦ −y`
  (`dlmf_7_3_F5_conj`, `dlmf_7_3_F6_conj`) and, for `erf`, under `z ↦ −z` (`erf_neg`); along the
  imaginary axis both grow without bound (`dlmf_7_3_F5_imag`, `dlmf_7_3_F6_imag`).  The zeros
  ("compare §7.13") belong to §7.13.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Interval ComplexConjugate

namespace Azurite.DLMF

/-! ### Figure 7.3.1: `erfc x` and `erfc(10x)` -/

/-- The real complementary error function, `1 − (2/√π) ∫_0^x e^{−t²} dt`. -/
theorem BZ_erfc_eq (x : ℝ) : BZ.erfc x = 1 - 2 / √π * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2) := by
  have := BZ.erf_eq_integral x
  rw [BZ.erf] at this
  linarith

theorem continuous_exp_neg_sq : Continuous fun t : ℝ => Real.exp (-t ^ 2) := by fun_prop

theorem hasDerivAt_BZ_erfc (x : ℝ) :
    HasDerivAt BZ.erfc (-(2 / √π * Real.exp (-x ^ 2))) x := by
  have h := ((continuous_exp_neg_sq.integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul
    (2 / √π)).const_sub 1
  have heq : BZ.erfc = fun x => 1 - 2 / √π * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2) :=
    funext BZ_erfc_eq
  rw [heq]
  exact h

theorem continuous_BZ_erfc : Continuous BZ.erfc :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_BZ_erfc x).continuousAt

/-- **Figure 7.3.1**: `erfc x` is strictly decreasing. -/
theorem dlmf_7_3_F1_anti : StrictAnti BZ.erfc :=
  strictAnti_of_deriv_neg fun x => by
    rw [(hasDerivAt_BZ_erfc x).deriv, neg_lt_zero]
    positivity

/-- **Figure 7.3.1**: `erfc 0 = 1`. -/
theorem dlmf_7_3_F1_zero : BZ.erfc 0 = 1 := by simp [BZ_erfc_eq]

/-- **Figure 7.3.1**: `erfc(−x) = 2 − erfc x` (the curve is symmetric about `(0, 1)`). -/
theorem dlmf_7_3_F1_symm (x : ℝ) : BZ.erfc (-x) = 2 - BZ.erfc x := by
  have h := BZ.erf_neg x
  rw [BZ.erf, BZ.erf] at h
  linarith

/-- **Figure 7.3.1**: `erfc x → 0` as `x → ∞`. -/
theorem dlmf_7_3_F1_top : Tendsto BZ.erfc atTop (𝓝 0) := by
  have h := tendsto_erfPrim_ofReal
  simp only [erfPrim_ofReal] at h
  have h' : Tendsto (fun x : ℝ => ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2)) atTop (𝓝 (√π / 2)) :=
    (Complex.continuous_re.tendsto _).comp h |>.congr fun x => by simp
  have := (h'.const_mul (2 / √π)).const_sub 1
  have hs : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [show (1 : ℝ) - 2 / √π * (√π / 2) = 0 by field_simp; ring] at this
  exact this.congr fun x => (BZ_erfc_eq x).symm

/-- **Figure 7.3.1**: `erfc x → 2` as `x → −∞`. -/
theorem dlmf_7_3_F1_bot : Tendsto BZ.erfc atBot (𝓝 2) := by
  have h := (dlmf_7_3_F1_top.const_sub 2).comp tendsto_neg_atBot_atTop
  rw [sub_zero] at h
  exact h.congr fun x => by simp [dlmf_7_3_F1_symm]

/-- **Figure 7.3.1**: `0 < erfc x < 2`. -/
theorem dlmf_7_3_F1_bounds (x : ℝ) : 0 < BZ.erfc x ∧ BZ.erfc x < 2 := by
  constructor
  · exact lt_of_le_of_lt (dlmf_7_3_F1_anti.antitone.le_of_tendsto dlmf_7_3_F1_top (x + 1))
      (dlmf_7_3_F1_anti (by linarith))
  · exact lt_of_lt_of_le (dlmf_7_3_F1_anti (by linarith : x - 1 < x))
      (dlmf_7_3_F1_anti.antitone.ge_of_tendsto dlmf_7_3_F1_bot (x - 1))

/-- **Figure 7.3.1**: `erfc` is strictly concave on `x ≤ 0` and strictly convex on `x ≥ 0`
(inflection at `0`). -/
theorem dlmf_7_3_F1_inflection :
    StrictConcaveOn ℝ (Iic 0) BZ.erfc ∧ StrictConvexOn ℝ (Ici 0) BZ.erfc := by
  have hd : ∀ x, deriv BZ.erfc x = -(2 / √π * Real.exp (-x ^ 2)) := fun x =>
    (hasDerivAt_BZ_erfc x).deriv
  have hc : 0 < 2 / √π := by positivity
  constructor
  · refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Iic 0) continuous_BZ_erfc.continuousOn ?_
    rw [interior_Iic]
    intro x hx y hy hxy
    rw [hd, hd, neg_lt_neg_iff]
    have hx' : x < 0 := hx
    have hy' : y < 0 := hy
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hc
    nlinarith
  · refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0) continuous_BZ_erfc.continuousOn ?_
    rw [interior_Ici]
    intro x hx y hy hxy
    rw [hd, hd, neg_lt_neg_iff]
    have hx' : 0 < x := hx
    refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hc
    nlinarith

/-- **Figure 7.3.1**: `erfc(10x)` is the same curve compressed: at `0` its slope is
`−20/√π`, ten times that of `erfc x` (`−2/√π`). -/
theorem dlmf_7_3_F1_scale :
    HasDerivAt BZ.erfc (-(2 / √π)) 0 ∧
      HasDerivAt (fun x => BZ.erfc (10 * x)) (-(20 / √π)) 0 := by
  have h0 := hasDerivAt_BZ_erfc 0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, Real.exp_zero,
    mul_one] at h0
  refine ⟨h0, ?_⟩
  have h1 := hasDerivAt_BZ_erfc (10 * 0)
  have h2 := h1.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul 10)
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
    Real.exp_zero, mul_one] at h2
  convert h2 using 1
  · rfl
  · ring

/-! ### Figure 7.3.2: Dawson's integral -/

/-- Dawson's integral on the real axis, `F(x) = e^{−x²} ∫_0^x e^{t²} dt`. -/
noncomputable def dawsonR (x : ℝ) : ℝ := Real.exp (-x ^ 2) * ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2)

theorem continuous_exp_sq : Continuous fun t : ℝ => Real.exp (t ^ 2) := by fun_prop

/-- **Figure 7.3.2**: `F` is real on the real axis. -/
theorem dawson_ofReal (x : ℝ) : dawson x = (dawsonR x : ℂ) := by
  have h : (∫ s in (0 : ℝ)..1, cexp (((x : ℂ) * s) ^ 2) * x) =
      originSegInt (fun w => cexp (w ^ 2)) x := rfl
  rw [dawson, h, originSegInt_ofReal (g := fun t => Real.exp (t ^ 2)) (by fun_prop)
    (fun t => by push_cast; rfl)]
  simp only [dawsonR]
  push_cast
  rfl

/-- `F′ = 1 − 2xF`. -/
theorem hasDerivAt_dawsonR (x : ℝ) : HasDerivAt dawsonR (1 - 2 * x * dawsonR x) x := by
  have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2)) (Real.exp (-x ^ 2) * (-(2 * x))) x := by
    have := ((hasDerivAt_pow 2 x).neg).exp
    convert this using 1
    simp
  have h2 := (continuous_exp_sq.integral_hasStrictDerivAt 0 x).hasDerivAt
  have := h1.mul h2
  refine this.congr_deriv ?_
  rw [dawsonR, show Real.exp (-x ^ 2) * Real.exp (x ^ 2) = 1 by
    rw [← Real.exp_add]; simp]
  ring

theorem continuous_dawsonR : Continuous dawsonR :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_dawsonR x).continuousAt

theorem dawsonR_zero : dawsonR 0 = 0 := by simp [dawsonR]

/-- **Figure 7.3.2**: `F` is odd. -/
theorem dawsonR_neg (x : ℝ) : dawsonR (-x) = -dawsonR x := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x) fun t => Real.exp (t ^ 2)
  simp only [neg_sq, neg_zero] at h
  rw [dawsonR, dawsonR, neg_sq, h, intervalIntegral.integral_symm]
  ring

/-- **Figure 7.3.2**: `F(x) > 0` for `x > 0`. -/
theorem dawsonR_pos {x : ℝ} (hx : 0 < x) : 0 < dawsonR x :=
  mul_pos (Real.exp_pos _) (intervalIntegral.intervalIntegral_pos_of_pos_on
    (continuous_exp_sq.intervalIntegrable _ _) (fun _ _ => Real.exp_pos _) hx)

/-- `F(x) ≤ 1/x` for `x > 0`. -/
theorem dawsonR_le {x : ℝ} (hx : 0 < x) : dawsonR x ≤ 1 / x := by
  have hint : ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2) ≤ ∫ t in (0 : ℝ)..x, Real.exp (x * t) :=
    intervalIntegral.integral_mono_on hx.le (continuous_exp_sq.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t : ℝ => Real.exp (x * t)).intervalIntegrable _ _)
      fun t ht => Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2])
  have hval : ∫ t in (0 : ℝ)..x, Real.exp (x * t) = (Real.exp (x * x) - 1) / x := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt (fun t => Real.exp (x * t) / x)
        (Real.exp (x * t)) t := by
      intro t _
      have := (((hasDerivAt_id t).const_mul x).exp).div_const x
      convert this using 1
      · rfl
      · simp only [id, mul_one]
        field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun t : ℝ => Real.exp (x * t)).intervalIntegrable _ _)]
    simp only [mul_zero, Real.exp_zero]
    ring
  rw [dawsonR]
  calc Real.exp (-x ^ 2) * ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2)
      ≤ Real.exp (-x ^ 2) * ((Real.exp (x * x) - 1) / x) :=
        mul_le_mul_of_nonneg_left (hint.trans hval.le) (Real.exp_pos _).le
    _ ≤ 1 / x := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hx, mul_sub, mul_one,
          show Real.exp (-x ^ 2) * Real.exp (x * x) = 1 by rw [← Real.exp_add]; ring_nf; simp]
        linarith [Real.exp_pos (-x ^ 2)]

/-- **Figure 7.3.2**: `F(x) → 0` as `x → ∞`. -/
theorem dlmf_7_3_F2_top : Tendsto dawsonR atTop (𝓝 0) := by
  refine squeeze_zero' (eventually_gt_atTop 0 |>.mono fun x hx => (dawsonR_pos hx).le)
    (eventually_gt_atTop 0 |>.mono fun x hx => dawsonR_le hx) ?_
  exact (tendsto_inv_atTop_zero (𝕜 := ℝ)).congr fun x => (one_div x).symm

/-- The quantity `h(x) = 2xF(x) − 1 = −F′(x)`. -/
theorem hasDerivAt_dawson_h (x : ℝ) :
    HasDerivAt (fun x => 2 * x * dawsonR x - 1)
      (2 * dawsonR x - 2 * x * (2 * x * dawsonR x - 1)) x := by
  have := (((hasDerivAt_id x).const_mul 2).mul (hasDerivAt_dawsonR x)).sub_const 1
  convert this using 1
  · funext y; simp [Pi.mul_apply]
  · simp only [id]
    ring

/-- Once `h = 2xF − 1 ≥ 0` at some `x₀ > 0`, `h > 0` from then on. -/
theorem dawson_h_pos {x₀ : ℝ} (hx₀ : 0 < x₀) (h0 : 0 ≤ 2 * x₀ * dawsonR x₀ - 1) :
    ∀ x, x₀ < x → 0 < 2 * x * dawsonR x - 1 := by
  set h : ℝ → ℝ := fun x => 2 * x * dawsonR x - 1 with hh
  have hcont : Continuous h := by
    rw [hh]; exact (continuous_const.mul continuous_id).mul continuous_dawsonR |>.sub
      continuous_const
  -- `h ≥ 0` on `[x₀, ∞)`, by comparison with `0`
  have hge : ∀ x, x₀ ≤ x → 0 ≤ h x := by
    intro x hx
    have := image_le_of_deriv_right_lt_deriv_boundary' (f := fun x => -h x)
      (f' := fun x => -(2 * dawsonR x - 2 * x * h x)) (a := x₀) (b := x)
      hcont.neg.continuousOn
      (fun y _ => (hasDerivAt_dawson_h y).neg.hasDerivWithinAt)
      (B := fun _ => 0) (B' := fun _ => 0) (by simp only [hh]; linarith) continuousOn_const
      (fun y _ => hasDerivWithinAt_const _ _ _)
      (fun y hy hfy => by
        have hy0 : 0 < y := hx₀.trans_le hy.1
        have : h y = 0 := by simpa using hfy
        simp only [this, mul_zero, sub_zero, neg_lt_zero]
        exact mul_pos two_pos (dawsonR_pos hy0))
      ⟨hx, le_rfl⟩
    simpa using this
  intro x hx
  rcases (hge x hx.le).lt_or_eq with hpos | hzero
  · exact hpos
  · exfalso
    have hmin : IsLocalMin h x := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [← hzero]
      exact hge y (le_of_lt hy)
    have hd := hmin.hasDerivAt_eq_zero (hasDerivAt_dawson_h x)
    have hz' : 2 * x * dawsonR x - 1 = 0 := by simp only [hh] at hzero; linarith
    rw [hz', mul_zero, sub_zero] at hd
    have := dawsonR_pos (hx₀.trans hx)
    linarith

/-- **Figure 7.3.2**: `F` has a unique maximum on `(0, ∞)`: it increases strictly on `[0, c]`
and decreases strictly on `[c, ∞)`. -/
theorem dlmf_7_3_F2_max :
    ∃ c, 0 < c ∧ StrictMonoOn dawsonR (Icc 0 c) ∧ StrictAntiOn dawsonR (Ici c) := by
  have h1 := dawsonR_pos one_pos
  -- a maximum on `[0, R]` with `F(R) < F(1)`
  obtain ⟨R, hR, hR1⟩ := ((dlmf_7_3_F2_top.eventually (gt_mem_nhds h1)).and
    (eventually_gt_atTop 1)).exists
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by linarith : (0 : ℝ) ≤ R))
    continuous_dawsonR.continuousOn
  have hc1 : dawsonR 1 ≤ dawsonR c := hmax ⟨zero_le_one, hR1.le⟩
  have hc0 : 0 < c := by
    rcases hc.1.lt_or_eq with h | h
    · exact h
    · rw [← h, dawsonR_zero] at hc1; linarith
  have hcR : c < R := by
    rcases hc.2.lt_or_eq with h | h
    · exact h
    · rw [h] at hc1; linarith
  have hloc : IsLocalMax dawsonR c :=
    hmax.isLocalMax (Icc_mem_nhds hc0 hcR)
  have hd := hloc.hasDerivAt_eq_zero (hasDerivAt_dawsonR c)
  have hpos := dawson_h_pos hc0 (by linarith)
  have hneg : ∀ x, 0 ≤ x → x < c → 2 * x * dawsonR x - 1 < 0 := by
    intro x hx0 hxc
    rcases hx0.lt_or_eq with hx | hx
    · by_contra hge
      have := hpos' hx (not_lt.mp hge) c hxc
      linarith
    · rw [← hx]; simp
  refine ⟨c, hc0, ?_, ?_⟩
  · refine strictMonoOn_of_deriv_pos (convex_Icc 0 c) continuous_dawsonR.continuousOn ?_
    rw [interior_Icc]
    intro x hx
    rw [(hasDerivAt_dawsonR x).deriv]
    linarith [hneg x hx.1.le hx.2]
  · refine strictAntiOn_of_deriv_neg (convex_Ici c) continuous_dawsonR.continuousOn ?_
    rw [interior_Ici]
    intro x hx
    rw [(hasDerivAt_dawsonR x).deriv]
    linarith [hpos x hx]
where
  hpos' {x : ℝ} (hx : 0 < x) (h : 0 ≤ 2 * x * dawsonR x - 1) := dawson_h_pos hx h

/-! ### Figure 7.3.3: `C(x)` and `S(x)` -/

/-- `C(x) = ∫_0^x cos(πt²/2) dt` on the real axis. -/
noncomputable def fresnelCR (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, Real.cos (π / 2 * t ^ 2)

/-- `S(x) = ∫_0^x sin(πt²/2) dt` on the real axis. -/
noncomputable def fresnelSR (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, Real.sin (π / 2 * t ^ 2)

theorem fresnelC_ofReal' (x : ℝ) : fresnelC x = (fresnelCR x : ℂ) := fresnelC_ofReal x

theorem fresnelS_ofReal' (x : ℝ) : fresnelS x = (fresnelSR x : ℂ) := fresnelS_ofReal x

theorem hasDerivAt_fresnelCR (x : ℝ) : HasDerivAt fresnelCR (Real.cos (π / 2 * x ^ 2)) x :=
  ((by fun_prop : Continuous fun t : ℝ => Real.cos (π / 2 * t ^ 2)).integral_hasStrictDerivAt
    0 x).hasDerivAt

theorem hasDerivAt_fresnelSR (x : ℝ) : HasDerivAt fresnelSR (Real.sin (π / 2 * x ^ 2)) x :=
  ((by fun_prop : Continuous fun t : ℝ => Real.sin (π / 2 * t ^ 2)).integral_hasStrictDerivAt
    0 x).hasDerivAt

/-- **Figure 7.3.3**: `C(0) = S(0) = 0`. -/
theorem dlmf_7_3_F3_zero : fresnelCR 0 = 0 ∧ fresnelSR 0 = 0 := by
  simp [fresnelCR, fresnelSR]

/-- **Figure 7.3.3**: the stationary points: `C′ = 0` at `√(2k + 1)`, `S′ = 0` at `√(2k)`. -/
theorem dlmf_7_3_F3_stationary (k : ℕ) :
    Real.cos (π / 2 * √(2 * k + 1) ^ 2) = 0 ∧ Real.sin (π / 2 * √(2 * k) ^ 2) = 0 := by
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  constructor
  · rw [show π / 2 * (2 * k + 1) = π / 2 + k * π by ring, Real.cos_add_nat_mul_pi,
      Real.cos_pi_div_two, mul_zero]
  · rw [show π / 2 * (2 * k) = (k : ℝ) * π by ring, Real.sin_nat_mul_pi]

theorem fresnelCR_neg (x : ℝ) : fresnelCR (-x) = -fresnelCR x := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x)
    fun t => Real.cos (π / 2 * t ^ 2)
  simp only [neg_sq, neg_zero] at h
  rw [fresnelCR, fresnelCR, h, intervalIntegral.integral_symm]

theorem fresnelSR_neg (x : ℝ) : fresnelSR (-x) = -fresnelSR x := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x)
    fun t => Real.sin (π / 2 * t ^ 2)
  simp only [neg_sq, neg_zero] at h
  rw [fresnelSR, fresnelSR, h, intervalIntegral.integral_symm]

theorem tendsto_fresnelCR : Tendsto fresnelCR atTop (𝓝 (1 / 2)) := by
  have h := tendsto_integral_cos_mul_sq (a := π / 2) (by positivity)
  rwa [sqrt_div_two_sqrt_self (by positivity)] at h

theorem tendsto_fresnelSR : Tendsto fresnelSR atTop (𝓝 (1 / 2)) := by
  have h := tendsto_integral_sin_mul_sq (a := π / 2) (by positivity)
  rwa [sqrt_div_two_sqrt_self (by positivity)] at h

/-- `∫_{√a}^{√b} g(πt²/2) dt = ∫_a^b g(πu/2)/(2√u) du` for `a, b > 0`. -/
theorem integral_sqrt_subst {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    ∫ t in √a..√b, g (π / 2 * t ^ 2) = ∫ u in a..b, g (π / 2 * u) / (2 * √u) := by
  have hpos : ∀ u ∈ uIcc a b, 0 < u := fun u hu => by
    rcases le_total a b with h | h
    · rw [uIcc_of_le h] at hu; linarith [hu.1]
    · rw [uIcc_of_ge h] at hu; linarith [hu.1]
  have h := intervalIntegral.integral_comp_mul_deriv (f := Real.sqrt)
    (f' := fun u => 1 / (2 * √u)) (g := fun t => g (π / 2 * t ^ 2))
    (fun u hu => Real.hasDerivAt_sqrt (hpos u hu).ne')
    (continuousOn_const.div (continuous_const.mul Real.continuous_sqrt).continuousOn
      fun v hv => by have := Real.sqrt_pos.mpr (hpos v hv); positivity) (by fun_prop)
  rw [← h]
  refine intervalIntegral.integral_congr fun u hu => ?_
  simp only [Function.comp_apply]
  rw [Real.sq_sqrt (hpos u hu).le]
  ring

/-- The half-oscillation increments `∫_0^2 sin(πv/2)/(2√(v + 2n + c)) dv`. -/
noncomputable def fresnelStep (c : ℝ) (n : ℕ) : ℝ :=
  ∫ v in (0 : ℝ)..2, Real.sin (π / 2 * v) / (2 * √(v + (2 * n + c)))

theorem continuous_fresnelStep_integrand {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ContinuousOn (fun v => Real.sin (π / 2 * v) / (2 * √(v + (2 * n + c)))) (Icc 0 2) := by
  refine (by fun_prop : Continuous fun v : ℝ => Real.sin (π / 2 * v)).continuousOn.div
    (by fun_prop) fun v hv => ?_
  have : 0 < v + (2 * n + c) := by have := hv.1; positivity
  have := Real.sqrt_pos.mpr this
  positivity

theorem fresnelStep_strictAnti {c : ℝ} (hc : 0 < c) : StrictAnti (fresnelStep c) := by
  refine strictAnti_nat_of_succ_lt fun n => ?_
  have hi : ∀ k : ℕ, IntervalIntegrable
      (fun v => Real.sin (π / 2 * v) / (2 * √(v + (2 * k + c)))) volume 0 2 := fun k =>
    (continuous_fresnelStep_integrand hc k).intervalIntegrable_of_Icc zero_le_two
  rw [← sub_pos, fresnelStep, fresnelStep, ← intervalIntegral.integral_sub (hi n) (hi (n + 1))]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ((hi n).sub (hi (n + 1)))
    (fun v hv => ?_) two_pos
  have hs : 0 < Real.sin (π / 2 * v) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hv.1, Real.pi_pos])
      (by nlinarith [hv.2, Real.pi_pos])
  have h1 : 0 < v + (2 * n + c) := by have := hv.1; positivity
  have h2 : √(v + (2 * n + c)) < √(v + (2 * ((n + 1 : ℕ) : ℝ) + c)) :=
    Real.sqrt_lt_sqrt h1.le (by push_cast; linarith)
  have h3 := Real.sqrt_pos.mpr h1
  rw [sub_pos]
  exact div_lt_div_of_pos_left hs (by positivity) (by linarith)

/-- The increment of `C` between `√(2n + 1)` and `√(2n + 3)`. -/
theorem fresnelCR_step (n : ℕ) :
    fresnelCR (√(2 * ((n : ℝ) + 1) + 1)) - fresnelCR (√(2 * n + 1)) =
      (-1) ^ (n + 1) * fresnelStep 1 n := by
  have hc : Continuous fun t : ℝ => Real.cos (π / 2 * t ^ 2) := by fun_prop
  rw [fresnelCR, fresnelCR, intervalIntegral.integral_interval_sub_left
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    integral_sqrt_subst Real.continuous_cos (by positivity) (by positivity)]
  have hshift := intervalIntegral.integral_comp_add_right (a := 0) (b := 2)
    (fun u => Real.cos (π / 2 * u) / (2 * √u)) (2 * n + 1)
  rw [show (0 : ℝ) + (2 * n + 1) = 2 * n + 1 by ring,
    show (2 : ℝ) + (2 * n + 1) = 2 * ((n : ℝ) + 1) + 1 by ring] at hshift
  rw [← hshift, fresnelStep, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v _ => ?_
  rw [show π / 2 * (v + (2 * n + 1)) = (π / 2 * v + π / 2) + n * π by ring,
    Real.cos_add_nat_mul_pi, Real.cos_add_pi_div_two, pow_succ]
  ring

/-- The increment of `S` between `√(2n + 2)` and `√(2n + 4)`. -/
theorem fresnelSR_step (n : ℕ) :
    fresnelSR (√(2 * ((n : ℝ) + 1) + 2)) - fresnelSR (√(2 * n + 2)) =
      (-1) ^ (n + 1) * fresnelStep 2 n := by
  have hc : Continuous fun t : ℝ => Real.sin (π / 2 * t ^ 2) := by fun_prop
  rw [fresnelSR, fresnelSR, intervalIntegral.integral_interval_sub_left
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    integral_sqrt_subst Real.continuous_sin (by positivity) (by positivity)]
  have hshift := intervalIntegral.integral_comp_add_right (a := 0) (b := 2)
    (fun u => Real.sin (π / 2 * u) / (2 * √u)) (2 * n + 2)
  rw [show (0 : ℝ) + (2 * n + 2) = 2 * n + 2 by ring,
    show (2 : ℝ) + (2 * n + 2) = 2 * ((n : ℝ) + 1) + 2 by ring] at hshift
  rw [← hshift, fresnelStep, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v _ => ?_
  rw [show π / 2 * (v + (2 * n + 2)) = π / 2 * v + ((n + 1 : ℕ) : ℝ) * π by push_cast; ring,
    Real.sin_add_nat_mul_pi]
  ring

theorem tendsto_sqrt_two_mul_add (c : ℝ) :
    Tendsto (fun n : ℕ => √(2 * n + c)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ c
    (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))

theorem fresnelCR_alternating :
    StrictMono (fun m : ℕ => 1 - fresnelCR (√(2 * ((2 * m : ℕ) : ℝ) + 1))) ∧
      StrictAnti (fun m : ℕ => 1 - fresnelCR (√(2 * ((2 * m + 1 : ℕ) : ℝ) + 1))) ∧
      (∀ m : ℕ, 1 - fresnelCR (√(2 * ((2 * m : ℕ) : ℝ) + 1)) < 1 / 2) ∧
      (∀ m : ℕ, 1 / 2 < 1 - fresnelCR (√(2 * ((2 * m + 1 : ℕ) : ℝ) + 1))) := by
  have h := alternating_bounds (S := fun n : ℕ => 1 - fresnelCR (√(2 * (n : ℝ) + 1)))
    (a := fresnelStep 1) (L := 1 / 2) (fun n => by
      have := fresnelCR_step n
      push_cast
      rw [pow_succ] at this
      linarith)
    (fresnelStep_strictAnti one_pos)
    (by
      have := (tendsto_fresnelCR.comp (tendsto_sqrt_two_mul_add 1)).const_sub 1
      norm_num at this ⊢
      exact this)
  exact h

theorem fresnelSR_alternating :
    StrictMono (fun m : ℕ => 1 - fresnelSR (√(2 * ((2 * m : ℕ) : ℝ) + 2))) ∧
      StrictAnti (fun m : ℕ => 1 - fresnelSR (√(2 * ((2 * m + 1 : ℕ) : ℝ) + 2))) ∧
      (∀ m : ℕ, 1 - fresnelSR (√(2 * ((2 * m : ℕ) : ℝ) + 2)) < 1 / 2) ∧
      (∀ m : ℕ, 1 / 2 < 1 - fresnelSR (√(2 * ((2 * m + 1 : ℕ) : ℝ) + 2))) := by
  have h := alternating_bounds (S := fun n : ℕ => 1 - fresnelSR (√(2 * (n : ℝ) + 2)))
    (a := fresnelStep 2) (L := 1 / 2) (fun n => by
      have := fresnelSR_step n
      push_cast
      rw [pow_succ] at this
      linarith)
    (fresnelStep_strictAnti two_pos)
    (by
      have := (tendsto_fresnelSR.comp (tendsto_sqrt_two_mul_add 2)).const_sub 1
      norm_num at this ⊢
      exact this)
  exact h

/-- **Figure 7.3.3**: the maxima `C(√(4m + 1))` lie above `½` and decrease; the minima
`C(√(4m + 3))` lie below `½` and increase. -/
theorem dlmf_7_3_F3_C_extrema (m : ℕ) :
    1 / 2 < fresnelCR (√(4 * m + 1)) ∧ fresnelCR (√(4 * m + 3)) < 1 / 2 ∧
      fresnelCR (√(4 * m + 5)) < fresnelCR (√(4 * m + 1)) ∧
      fresnelCR (√(4 * m + 3)) < fresnelCR (√(4 * m + 7)) := by
  obtain ⟨he, ho, hl, hu⟩ := fresnelCR_alternating
  have h1 := hl m
  have h2 := hu m
  have h3 := he (Nat.lt_succ_self m)
  have h4 := ho (Nat.lt_succ_self m)
  push_cast at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : (2 * (2 * (m : ℝ)) + 1) = 4 * m + 1 := by ring
    rw [e] at h1; linarith
  · have e : (2 * (2 * (m : ℝ) + 1) + 1) = 4 * m + 3 := by ring
    rw [e] at h2; linarith
  · have e1 : (2 * (2 * (m : ℝ)) + 1) = 4 * m + 1 := by ring
    have e2 : (2 * (2 * ((m : ℝ) + 1)) + 1) = 4 * m + 5 := by ring
    rw [e1, e2] at h3; linarith
  · have e1 : (2 * (2 * (m : ℝ) + 1) + 1) = 4 * m + 3 := by ring
    have e2 : (2 * (2 * ((m : ℝ) + 1) + 1) + 1) = 4 * m + 7 := by ring
    rw [e1, e2] at h4; linarith

/-- **Figure 7.3.3**: the maxima `S(√(4m + 2))` lie above `½` and decrease; the minima
`S(√(4m + 4))` lie below `½` and increase. -/
theorem dlmf_7_3_F3_S_extrema (m : ℕ) :
    1 / 2 < fresnelSR (√(4 * m + 2)) ∧ fresnelSR (√(4 * m + 4)) < 1 / 2 ∧
      fresnelSR (√(4 * m + 6)) < fresnelSR (√(4 * m + 2)) ∧
      fresnelSR (√(4 * m + 4)) < fresnelSR (√(4 * m + 8)) := by
  obtain ⟨he, ho, hl, hu⟩ := fresnelSR_alternating
  have h1 := hl m
  have h2 := hu m
  have h3 := he (Nat.lt_succ_self m)
  have h4 := ho (Nat.lt_succ_self m)
  push_cast at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : (2 * (2 * (m : ℝ)) + 2) = 4 * m + 2 := by ring
    rw [e] at h1; linarith
  · have e : (2 * (2 * (m : ℝ) + 1) + 2) = 4 * m + 4 := by ring
    rw [e] at h2; linarith
  · have e1 : (2 * (2 * (m : ℝ)) + 2) = 4 * m + 2 := by ring
    have e2 : (2 * (2 * ((m : ℝ) + 1)) + 2) = 4 * m + 6 := by ring
    rw [e1, e2] at h3; linarith
  · have e1 : (2 * (2 * (m : ℝ) + 1) + 2) = 4 * m + 4 := by ring
    have e2 : (2 * (2 * ((m : ℝ) + 1) + 1) + 2) = 4 * m + 8 := by ring
    rw [e1, e2] at h4; linarith

/-! ### Figure 7.3.4: `|𝓕(x)|²` -/

/-- **Figure 7.3.4**: `|𝓕(x)|² = (½ − C(x))² + (½ − S(x))²`. -/
theorem dlmf_7_3_F4 (x : ℝ) :
    ‖fresnelF x‖ ^ 2 = (1 / 2 - fresnelCR x) ^ 2 + (1 / 2 - fresnelSR x) ^ 2 := by
  rw [fresnelF_eq, fresnelP_eq_C_add_S, fresnelC_ofReal', fresnelS_ofReal', Complex.sq_norm,
    Complex.normSq_apply]
  simp
  ring

/-- **Figure 7.3.4**: `|𝓕(0)|² = ½`. -/
theorem dlmf_7_3_F4_zero : ‖fresnelF 0‖ ^ 2 = 1 / 2 := by
  have h := dlmf_7_3_F4 0
  rw [dlmf_7_3_F3_zero.1, dlmf_7_3_F3_zero.2] at h
  rw [show ((0 : ℝ) : ℂ) = 0 from ofReal_zero] at h
  rw [h]; norm_num

/-- **Figure 7.3.4**: `|𝓕(x)|² → 0` as `x → ∞`. -/
theorem dlmf_7_3_F4_top : Tendsto (fun x : ℝ => ‖fresnelF x‖ ^ 2) atTop (𝓝 0) := by
  have h := (((tendsto_fresnelCR.const_sub (1 / 2)).pow 2).add
    ((tendsto_fresnelSR.const_sub (1 / 2)).pow 2))
  norm_num at h
  exact h.congr fun x => (dlmf_7_3_F4 x).symm

/-- **Figure 7.3.4**: `|𝓕(x)|² → 2` as `x → −∞`. -/
theorem dlmf_7_3_F4_bot : Tendsto (fun x : ℝ => ‖fresnelF x‖ ^ 2) atBot (𝓝 2) := by
  have hC : Tendsto fresnelCR atBot (𝓝 (-(1 / 2))) :=
    (tendsto_fresnelCR.neg.comp tendsto_neg_atBot_atTop).congr fun x => by
      simp [fresnelCR_neg]
  have hS : Tendsto fresnelSR atBot (𝓝 (-(1 / 2))) :=
    (tendsto_fresnelSR.neg.comp tendsto_neg_atBot_atTop).congr fun x => by
      simp [fresnelSR_neg]
  have h := (((hC.const_sub (1 / 2)).pow 2).add ((hS.const_sub (1 / 2)).pow 2))
  norm_num at h
  exact h.congr fun x => (dlmf_7_3_F4 x).symm

/-! ### Figures 7.3.5, 7.3.6: `|erf(x + iy)|`, `|erfc(x + iy)|` -/

theorem erfPrim_neg (z : ℂ) : erfPrim (-z) = -erfPrim z := by
  rw [erfPrim, erfPrim, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s _ => ?_
  ring_nf

/-- `erf` is odd. -/
theorem erf_neg (z : ℂ) : erf (-z) = -erf z := by
  rw [erf_eq, erf_eq, erfPrim_neg]; ring

theorem erfPrim_conj (z : ℂ) : erfPrim (conj z) = conj (erfPrim z) := by
  rw [erfPrim, erfPrim, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp [map_mul, ← Complex.exp_conj, map_neg, map_pow]

theorem erf_conj (z : ℂ) : erf (conj z) = conj (erf z) := by
  rw [erf_eq, erf_eq, erfPrim_conj, map_mul]
  congr 1
  rw [map_div₀, Complex.conj_ofReal, map_ofNat]

theorem erfc_conj (z : ℂ) : erfc (conj z) = conj (erfc z) := by
  rw [dlmf_7_2_2, dlmf_7_2_2, erf_conj, map_sub, map_one]

/-- **Figure 7.3.5**: `|erf(x + iy)|` is symmetric under `y ↦ −y` and under `z ↦ −z`. -/
theorem dlmf_7_3_F5_conj (z : ℂ) : ‖erf (conj z)‖ = ‖erf z‖ ∧ ‖erf (-z)‖ = ‖erf z‖ := by
  rw [erf_conj, erf_neg, Complex.norm_conj, norm_neg]
  exact ⟨rfl, rfl⟩

/-- **Figure 7.3.6**: `|erfc(x + iy)|` is symmetric under `y ↦ −y`. -/
theorem dlmf_7_3_F6_conj (z : ℂ) : ‖erfc (conj z)‖ = ‖erfc z‖ := by
  rw [erfc_conj, Complex.norm_conj]

/-- On the imaginary axis, `∫_0^{iy} e^{−t²} dt = i ∫_0^y e^{t²} dt`. -/
theorem erfPrim_mul_I (y : ℝ) :
    erfPrim (y * I) = I * ((∫ t in (0 : ℝ)..y, Real.exp (t ^ 2) : ℝ) : ℂ) := by
  have h := integral_exp_sq_eq (y : ℂ)
  have h1 : (∫ s in (0 : ℝ)..1, cexp (((y : ℂ) * s) ^ 2) * y) =
      originSegInt (fun w => cexp (w ^ 2)) y := rfl
  rw [h1, originSegInt_ofReal (g := fun t => Real.exp (t ^ 2)) (by fun_prop)
    (fun t => by push_cast; rfl)] at h
  have h2 : erfPrim (y * I) = -erfPrim (-I * y) := by
    rw [← erfPrim_neg]; ring_nf
  rw [h2]
  have h3 : erfPrim (-I * y) = -I * (I * erfPrim (-I * y)) := by
    ring_nf; rw [I_sq]; ring
  rw [h3, ← h]
  ring

/-- `∫_0^y e^{t²} dt ≥ y` for `y ≥ 0`. -/
theorem integral_exp_sq_ge {y : ℝ} (hy : 0 ≤ y) : y ≤ ∫ t in (0 : ℝ)..y, Real.exp (t ^ 2) := by
  have := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ : ℝ => (1 : ℝ)) hy
    (by simp) (continuous_exp_sq.intervalIntegrable 0 y) fun t _ => Real.one_le_exp (sq_nonneg t)
  simpa using this

/-- **Figure 7.3.5**: `|erf(iy)| → ∞` as `y → ∞`. -/
theorem dlmf_7_3_F5_imag : Tendsto (fun y : ℝ => ‖erf (y * I)‖) atTop atTop := by
  have hc : 0 < 2 / √π := by positivity
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop hc)
  filter_upwards [eventually_ge_atTop 0] with y hy
  rw [erf_eq, erfPrim_mul_I, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (hy.trans (integral_exp_sq_ge hy))]
  have h2 : ‖(2 : ℂ) / ((√π : ℝ) : ℂ)‖ = 2 / √π := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos)]
    simp
  rw [h2]
  exact mul_le_mul_of_nonneg_left (integral_exp_sq_ge hy) hc.le

/-- **Figure 7.3.6**: `|erfc(iy)| → ∞` as `y → ∞`. -/
theorem dlmf_7_3_F6_imag : Tendsto (fun y : ℝ => ‖erfc (y * I)‖) atTop atTop := by
  refine tendsto_atTop_mono' atTop (Eventually.of_forall fun y => ?_)
    (tendsto_atTop_add_const_right _ (-1) dlmf_7_3_F5_imag)
  show ‖erf (y * I)‖ + -1 ≤ ‖erfc (y * I)‖
  rw [dlmf_7_2_2]
  have := norm_sub_norm_le (erf (y * I)) 1
  rw [norm_sub_rev, norm_one] at this
  linarith [norm_sub_rev (1 : ℂ) (erf (y * I))]

end Azurite.DLMF
