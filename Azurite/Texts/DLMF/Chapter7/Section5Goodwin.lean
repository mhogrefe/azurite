/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section5

@[expose] public section

/-!
# DLMF 7.5.13: the Goodwin–Staton integral through Dawson's integral and `Ei`

`G(x) = √π F(x) − ½ e^{−x²} Ei(x²)` for `x > 0` (`dlmf_7_5_13`).

Both sides solve `y′ + 2xy = √π − 1/x` on `(0, ∞)`: for `G` by differentiating under the integral
and integrating by parts (`hasDerivAt_goodwinStatonR`), for the right side from `F′ = 1 − 2xF` and
`Ei′(y) = e^y/y` (`hasDerivAt_goodwinRhs`).  So `e^{x²}(G − rhs)` is constant, and it tends to `0`
as `x → 0+`, because both sides are `−ln x − γ/2 + o(1)` there: for the right side from
`Ei(y) = γ + ln y − Ein(−y)`, for `G` by splitting `∫_0^∞` at `1`
(`tendsto_goodwinStatonR_add_log`), with the constant
`∫_0^1 (e^{−t²} − 1)/t dt + ∫_1^∞ e^{−t²}/t dt = −(Ein 1 − E₁(1))/2 = −γ/2`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Interval

namespace Azurite.DLMF

local notation "γ" => Real.eulerMascheroniConstant

/-- The Goodwin–Staton integral on the real axis, `∫_0^∞ e^{−t²}/(t + x) dt`. -/
noncomputable def goodwinStatonR (x : ℝ) : ℝ := ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2) / (t + x)

theorem goodwinStaton_ofReal (x : ℝ) : goodwinStaton x = (goodwinStatonR x : ℂ) := by
  rw [goodwinStaton, goodwinStatonR, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  push_cast
  rfl

theorem integrable_exp_neg_sq : Integrable fun t : ℝ => Real.exp (-t ^ 2) := by
  simpa using integrable_exp_neg_mul_sq (b := 1) one_pos

/-- `t ↦ e^{−t²}/(t + x)^k` is integrable on `(0, ∞)` for `x > 0`. -/
theorem integrableOn_gs {x : ℝ} (hx : 0 < x) (k : ℕ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2) / (t + x) ^ k) (Ioi 0) := by
  refine ((integrable_exp_neg_sq.const_mul (x⁻¹ ^ k)).integrableOn).mono' ?_ ?_
  · exact ContinuousOn.aestronglyMeasurable (fun t ht =>
      ((by fun_prop : Continuous fun t : ℝ => Real.exp (-t ^ 2)).continuousAt.div
        ((continuous_id.add continuous_const).pow k).continuousAt
        (pow_ne_zero _ (by have : (0 : ℝ) < t := ht
                           exact (show (0 : ℝ) < t + x by linarith).ne'))).continuousWithinAt)
      measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
    have ht' : (0 : ℝ) < t := ht
    have hpos : 0 < t + x := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hk : ((t + x) ^ k)⁻¹ ≤ (x ^ k)⁻¹ :=
      inv_anti₀ (pow_pos hx k) (pow_le_pow_left₀ hx.le (by linarith) k)
    calc Real.exp (-t ^ 2) / (t + x) ^ k = ((t + x) ^ k)⁻¹ * Real.exp (-t ^ 2) := by
          rw [div_eq_inv_mul]
      _ ≤ (x ^ k)⁻¹ * Real.exp (-t ^ 2) := mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le
      _ = x⁻¹ ^ k * Real.exp (-t ^ 2) := by rw [inv_pow]

/-- `∫_0^∞ e^{−t²}/(t + x)² dt = 1/x − √π + 2x G(x)` (integration by parts). -/
theorem integral_gs_two {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2) / (t + x) ^ 2 =
      1 / x - √π + 2 * x * goodwinStatonR x := by
  have h2 := intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_gs hx 2) tendsto_id
  have h1 := intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_gs hx 1) tendsto_id
  have h0 := intervalIntegral_tendsto_integral_Ioi 0 integrable_exp_neg_sq.integrableOn tendsto_id
  have hval : ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2) = √π / 2 := by
    simpa using integral_gaussian_Ioi 1
  -- the finite identity
  have hfin : ∀ R : ℝ, 0 < R → ∫ t in (0 : ℝ)..R, Real.exp (-t ^ 2) / (t + x) ^ 2 =
      (1 / x - Real.exp (-R ^ 2) / (R + x)) - 2 * (∫ t in (0 : ℝ)..R, Real.exp (-t ^ 2)) +
        2 * x * ∫ t in (0 : ℝ)..R, Real.exp (-t ^ 2) / (t + x) ^ 1 := by
    intro R hR
    have hd : ∀ t ∈ uIcc (0 : ℝ) R, HasDerivAt (fun t => -(Real.exp (-t ^ 2) / (t + x)))
        (Real.exp (-t ^ 2) / (t + x) ^ 2 + 2 * Real.exp (-t ^ 2) -
          2 * x * (Real.exp (-t ^ 2) / (t + x) ^ 1)) t := by
      intro t ht
      rw [uIcc_of_le hR.le] at ht
      have hne : t + x ≠ 0 := by linarith [ht.1]
      have := (((hasDerivAt_pow 2 t).neg.exp).div ((hasDerivAt_id t).add_const x) hne).neg
      convert this using 1
      · funext s; rfl
      · simp only [Pi.neg_apply, id]
        field_simp
        ring
    have hc : ContinuousOn (fun t => Real.exp (-t ^ 2) / (t + x) ^ 2 + 2 * Real.exp (-t ^ 2) -
        2 * x * (Real.exp (-t ^ 2) / (t + x) ^ 1)) (uIcc 0 R) := by
      intro t ht
      rw [uIcc_of_le hR.le] at ht
      have hne : t + x ≠ 0 := by linarith [ht.1]
      refine ContinuousAt.continuousWithinAt ?_
      fun_prop (disch := exact pow_ne_zero _ hne)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)
    have i2 : IntervalIntegrable (fun t => Real.exp (-t ^ 2) / (t + x) ^ 2) volume 0 R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).2
        ((integrableOn_gs hx 2).mono_set Ioc_subset_Ioi_self)
    have i1 : IntervalIntegrable (fun t => Real.exp (-t ^ 2) / (t + x) ^ 1) volume 0 R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).2
        ((integrableOn_gs hx 1).mono_set Ioc_subset_Ioi_self)
    have i0 : IntervalIntegrable (fun t : ℝ => Real.exp (-t ^ 2)) volume 0 R :=
      integrable_exp_neg_sq.intervalIntegrable
    rw [intervalIntegral.integral_sub (i2.add (i0.const_mul 2)) (i1.const_mul _),
      intervalIntegral.integral_add i2 (i0.const_mul 2), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hftc
    simp only [zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      Real.exp_zero] at hftc
    linear_combination hftc
  have hlim : Tendsto (fun R : ℝ => (1 / x - Real.exp (-R ^ 2) / (R + x)) -
      2 * (∫ t in (0 : ℝ)..R, Real.exp (-t ^ 2)) +
        2 * x * ∫ t in (0 : ℝ)..R, Real.exp (-t ^ 2) / (t + x) ^ 1) atTop
      (𝓝 ((1 / x - 0) - 2 * (√π / 2) + 2 * x * goodwinStatonR x)) := by
    have he : Tendsto (fun R : ℝ => Real.exp (-R ^ 2) / (R + x)) atTop (𝓝 0) := by
      have hexp : Tendsto (fun R : ℝ => Real.exp (-R ^ 2)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero))
      have hinv : Tendsto (fun R : ℝ => (R + x)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ x tendsto_id)
      simpa [div_eq_mul_inv] using hexp.mul hinv
    have hG : goodwinStatonR x = ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2) / (t + x) ^ 1 := by
      simp [goodwinStatonR]
    rw [hG, ← hval]
    simp only [id] at h0 h1
    exact ((tendsto_const_nhds.sub he).sub (h0.const_mul 2)).add (h1.const_mul (2 * x))
  simp only [id] at h2
  have := tendsto_nhds_unique (h2.congr' (eventually_gt_atTop 0 |>.mono fun R hR =>
    (hfin R hR))) hlim
  rw [this]
  ring

/-- **`G′(x) = √π − 1/x − 2xG(x)`** for `x > 0`. -/
theorem hasDerivAt_goodwinStatonR {x : ℝ} (hx : 0 < x) :
    HasDerivAt goodwinStatonR (√π - 1 / x - 2 * x * goodwinStatonR x) x := by
  have hx2 : 0 < x / 2 := half_pos hx
  have hball : ∀ y ∈ Metric.ball x (x / 2), x / 2 < y := by
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    linarith [hy.1]
  set μ := volume.restrict (Ioi (0 : ℝ))
  have hmeas : ∀ y, 0 < y → AEStronglyMeasurable (fun t : ℝ => Real.exp (-t ^ 2) / (t + y)) μ :=
    fun y hy => ((integrableOn_gs hy 1).congr_fun (fun t _ => by simp) measurableSet_Ioi).1
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := x)
    (F := fun (y : ℝ) (t : ℝ) => Real.exp (-t ^ 2) / (t + y))
    (F' := fun (y : ℝ) (t : ℝ) => -(Real.exp (-t ^ 2) / (t + y) ^ 2))
    (bound := fun t : ℝ => (x / 2)⁻¹ ^ 2 * Real.exp (-t ^ 2))
    (Metric.ball_mem_nhds (ε := x / 2) x hx2)
    (eventually_of_mem (Ioi_mem_nhds hx) fun y hy => hmeas y hy)
    ((integrableOn_gs hx 1).congr_fun (fun t _ => by simp) measurableSet_Ioi)
    ((integrableOn_gs hx 2).neg.1)
    (by
      refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht y hy => ?_)
      have ht' : (0 : ℝ) < t := ht
      have hy' := hball y hy
      have hpos : x / 2 < t + y := by linarith
      rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) (inv_anti₀ hx2 hpos.le) 2)
    ((integrable_exp_neg_sq.const_mul _).integrableOn)
    (by
      refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht y hy => ?_)
      have ht' : (0 : ℝ) < t := ht
      have hne : t + y ≠ 0 := by linarith [hball y hy]
      have := (((hasDerivAt_id y).const_add t).inv hne).const_mul (Real.exp (-t ^ 2))
      convert this using 1
      · funext w; simp [div_eq_mul_inv]
      · simp only [id]
        field_simp)
  have h2 := hd.2
  rw [integral_neg, integral_gs_two hx] at h2
  convert h2 using 1
  · rfl
  · ring

/-- `Ei′(y) = e^y/y` for `y > 0`. -/
theorem hasDerivAt_Ei {y : ℝ} (hy : 0 < y) : HasDerivAt Ei (Real.exp y / y) y :=
  (BZ.hasDerivAt_EiEin hy.ne').congr_of_eventuallyEq
    (eventually_of_mem (Ioi_mem_nhds hy) fun _ hz => Ei_eq_EiEin hz)

/-- The right side of 7.5.13, `√π F(x) − ½ e^{−x²} Ei(x²)`. -/
noncomputable def goodwinRhs (x : ℝ) : ℝ :=
  √π * dawsonR x - 1 / 2 * Real.exp (-x ^ 2) * Ei (x ^ 2)

/-- The right side solves the same equation. -/
theorem hasDerivAt_goodwinRhs {x : ℝ} (hx : 0 < x) :
    HasDerivAt goodwinRhs (√π - 1 / x - 2 * x * goodwinRhs x) x := by
  have hE : HasDerivAt (fun x => Ei (x ^ 2)) (Real.exp (x ^ 2) / x ^ 2 * (2 * x)) x := by
    have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have hEi : HasDerivAt Ei (Real.exp (x ^ 2) / x ^ 2) (x ^ 2) := hasDerivAt_Ei (pow_pos hx 2)
    exact HasDerivAt.comp x (h := fun y : ℝ => y ^ 2) hEi hp
  have hexp : HasDerivAt (fun x => Real.exp (-x ^ 2)) (Real.exp (-x ^ 2) * (-(2 * x))) x := by
    have := ((hasDerivAt_pow 2 x).neg).exp
    convert this using 1
    simp
  have h := ((hasDerivAt_dawsonR x).const_mul √π).sub ((hexp.const_mul (1 / 2)).mul hE)
  refine h.congr_deriv ?_
  have hx0 : x ≠ 0 := hx.ne'
  have hinv : Real.exp (x ^ 2) = (Real.exp (-x ^ 2))⁻¹ := by
    rw [Real.exp_neg, inv_inv]
  rw [goodwinRhs, hinv]
  have he := Real.exp_pos (-x ^ 2)
  field_simp
  ring

/-- `e^{x²}(G(x) − rhs(x))` is constant on `(0, ∞)`. -/
theorem goodwin_diff_const {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.exp (b ^ 2) * (goodwinStatonR b - goodwinRhs b) =
      Real.exp (a ^ 2) * (goodwinStatonR a - goodwinRhs a) := by
  set D : ℝ → ℝ := fun x => Real.exp (x ^ 2) * (goodwinStatonR x - goodwinRhs x)
  have hD : ∀ x, 0 < x → HasDerivAt D 0 x := by
    intro x hx
    have hexp : HasDerivAt (fun x => Real.exp (x ^ 2)) (Real.exp (x ^ 2) * (2 * x)) x := by
      have := (hasDerivAt_pow 2 x).exp
      convert this using 1
      simp
    have := hexp.mul ((hasDerivAt_goodwinStatonR hx).sub (hasDerivAt_goodwinRhs hx))
    refine this.congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  have hcont : ContinuousOn D (Icc a b) := fun x hx =>
    (hD x (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  exact constant_of_has_deriv_right_zero hcont
    (fun x hx => (hD x (ha.trans_le hx.1)).hasDerivWithinAt) b ⟨hab, le_rfl⟩

/-! ### The behaviour at `0+` -/

/-- `|(e^{−t²} − 1)/(t + x)| ≤ 1` for `0 < t ≤ 1`, `x ≥ 0`. -/
theorem abs_exp_neg_sq_sub_one_div_le {t x : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hx : 0 ≤ x) :
    |(Real.exp (-t ^ 2) - 1) / (t + x)| ≤ 1 := by
  have hpos : 0 < t + x := by linarith
  have h1 : Real.exp (-t ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h2 : -t ^ 2 + 1 ≤ Real.exp (-t ^ 2) := Real.add_one_le_exp _
  rw [abs_div, abs_of_pos hpos, abs_sub_comm, abs_of_nonneg (by linarith),
    div_le_one hpos]
  nlinarith

theorem measurable_exp_neg_sq_sub_one_div (x : ℝ) :
    Measurable fun t : ℝ => (Real.exp (-t ^ 2) - 1) / (t + x) := by
  fun_prop

theorem measurable_exp_neg_sq_div (x : ℝ) :
    Measurable fun t : ℝ => Real.exp (-t ^ 2) / (t + x) := by
  fun_prop

theorem intervalIntegrable_exp_neg_sq_sub_one_div :
    IntervalIntegrable (fun t : ℝ => (Real.exp (-t ^ 2) - 1) / t) volume 0 1 := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
    (by simpa using (measurable_exp_neg_sq_sub_one_div 0).aestronglyMeasurable) ?_
  rw [uIoc_of_le zero_le_one]
  refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht => ?_)
  have := abs_exp_neg_sq_sub_one_div_le ht.1 ht.2 le_rfl
  rw [add_zero] at this
  show ‖(Real.exp (-t ^ 2) - 1) / t‖ ≤ 1
  rwa [Real.norm_eq_abs]

theorem integrableOn_exp_neg_sq_div_Ioi_one :
    IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2) / t) (Ioi 1) := by
  refine integrable_exp_neg_sq.integrableOn.mono'
    (by simpa using (measurable_exp_neg_sq_div 0).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
  have ht' : (1 : ℝ) < t := ht
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le (by linarith))]
  exact div_le_self (Real.exp_pos _).le ht'.le

/-- The constant: `∫_0^1 (e^{−t²} − 1)/t dt + ∫_1^∞ e^{−t²}/t dt = −γ/2`, from
`d/dt Ein(t²) = 2(1 − e^{−t²})/t` and `d/dt E₁(t²) = −2e^{−t²}/t`. -/
theorem goodwin_const :
    (∫ t in (0 : ℝ)..1, (Real.exp (-t ^ 2) - 1) / t) +
      ∫ t in Ioi (1 : ℝ), Real.exp (-t ^ 2) / t = -(γ / 2) := by
  have hp : ∀ t : ℝ, HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := fun t => by
    simpa using hasDerivAt_pow 2 t
  have h1 : ∫ t in (0 : ℝ)..1, (Real.exp (-t ^ 2) - 1) / t = -(1 / 2) * BZ.EinR 1 := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => -(1 / 2) * BZ.EinR (t ^ 2))
        ((Real.exp (-t ^ 2) - 1) / t) t := by
      intro t _
      have := ((BZ.hasDerivAt_EinR (t ^ 2)).comp t (h := fun x : ℝ => x ^ 2) (hp t)).const_mul
        (-(1 / 2) : ℝ)
      refine this.congr_deriv ?_
      rcases eq_or_ne t 0 with rfl | ht
      · simp
      · have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
        simp only [BZ.EinDerivR, ht2, ite_false]
        field_simp
        ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      intervalIntegrable_exp_neg_sq_sub_one_div]
    simp [BZ.EinR_zero]
  have h2 : ∫ t in Ioi (1 : ℝ), Real.exp (-t ^ 2) / t = 1 / 2 * expIntE₁R 1 := by
    have hd : ∀ t ∈ Ioi (1 : ℝ), HasDerivAt (fun t : ℝ => -(1 / 2) * expIntE₁R (t ^ 2))
        (Real.exp (-t ^ 2) / t) t := by
      intro t ht
      have ht' : (0 : ℝ) < t := lt_trans one_pos ht
      have := ((hasDerivAt_expIntE₁R (pow_pos ht' 2)).comp t (h := fun x : ℝ => x ^ 2)
        (hp t)).const_mul (-(1 / 2) : ℝ)
      refine this.congr_deriv ?_
      field_simp
    have hc : ContinuousWithinAt (fun t : ℝ => -(1 / 2) * expIntE₁R (t ^ 2)) (Ici 1) 1 := by
      have := ((hasDerivAt_expIntE₁R (by norm_num : (0 : ℝ) < 1 ^ 2)).comp (1 : ℝ)
        (h := fun x : ℝ => x ^ 2) (hp 1)).const_mul (-(1 / 2) : ℝ)
      exact this.continuousAt.continuousWithinAt
    have hlim : Tendsto (fun t : ℝ => -(1 / 2) * expIntE₁R (t ^ 2)) atTop (𝓝 0) := by
      simpa using (tendsto_expIntE₁R_atTop.comp (tendsto_pow_atTop two_ne_zero)).const_mul
        (-(1 / 2) : ℝ)
    rw [integral_Ioi_of_hasDerivAt_of_tendsto hc hd integrableOn_exp_neg_sq_div_Ioi_one hlim]
    simp
  rw [h1, h2, expIntE₁R, Real.log_one]
  ring

/-- `G(x) + ln x → ∫_0^1 (e^{−t²} − 1)/t dt + ∫_1^∞ e^{−t²}/t dt` as `x → 0+`. -/
theorem tendsto_goodwinStatonR_add_log :
    Tendsto (fun x => goodwinStatonR x + Real.log x) (𝓝[>] 0)
      (𝓝 ((∫ t in (0 : ℝ)..1, (Real.exp (-t ^ 2) - 1) / t) + Real.log (1 + 0) +
        ∫ t in Ioi (1 : ℝ), Real.exp (-t ^ 2) / t)) := by
  have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  -- the three pieces
  have hA : Tendsto (fun x => ∫ t in (0 : ℝ)..1, (Real.exp (-t ^ 2) - 1) / (t + x)) (𝓝[>] 0)
      (𝓝 (∫ t in (0 : ℝ)..1, (Real.exp (-t ^ 2) - 1) / t)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun x => (measurable_exp_neg_sq_sub_one_div x).aestronglyMeasurable)
      ?_ (by simp) ?_
    · filter_upwards [hpos] with x hx
      refine ae_of_all _ fun t ht => ?_
      rw [uIoc_of_le zero_le_one] at ht
      rw [Real.norm_eq_abs]
      exact abs_exp_neg_sq_sub_one_div_le ht.1 ht.2 hx.le
    · refine ae_of_all _ fun t ht => ?_
      rw [uIoc_of_le zero_le_one] at ht
      have h : Tendsto (fun x : ℝ => (Real.exp (-t ^ 2) - 1) / (t + x)) (𝓝 0)
          (𝓝 ((Real.exp (-t ^ 2) - 1) / (t + 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_id) (by simpa using ht.1.ne')
      rw [add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
  have hB : Tendsto (fun x : ℝ => Real.log (1 + x)) (𝓝[>] 0) (𝓝 (Real.log (1 + 0))) :=
    (((Real.continuousAt_log (by norm_num)).comp
      (continuous_const.add continuous_id).continuousAt).tendsto).mono_left nhdsWithin_le_nhds
  have hC : Tendsto (fun x => ∫ t in Ioi (1 : ℝ), Real.exp (-t ^ 2) / (t + x)) (𝓝[>] 0)
      (𝓝 (∫ t in Ioi (1 : ℝ), Real.exp (-t ^ 2) / t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => Real.exp (-t ^ 2))
      (Eventually.of_forall fun x => (measurable_exp_neg_sq_div x).aestronglyMeasurable)
      ?_ integrable_exp_neg_sq.integrableOn ?_
    · filter_upwards [hpos] with x hx
      refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
      have ht' : (1 : ℝ) < t := ht
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le (by linarith))]
      exact div_le_self (Real.exp_pos _).le (by linarith)
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
      have ht' : (1 : ℝ) < t := ht
      have h : Tendsto (fun x : ℝ => Real.exp (-t ^ 2) / (t + x)) (𝓝 0)
          (𝓝 (Real.exp (-t ^ 2) / (t + 0))) :=
        tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_id) (by linarith)
      rw [add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
  refine ((hA.add hB).add hC).congr' ?_
  filter_upwards [hpos] with x hx
  -- split `∫_0^∞` at `1` and `e^{−t²} = (e^{−t²} − 1) + 1`
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-t ^ 2) / (t + x)) (Ioi 0) := by
    simpa using integrableOn_gs hx 1
  have hsplit : goodwinStatonR x = (∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2) / (t + x)) +
      ∫ t in Ioi (1 : ℝ), Real.exp (-t ^ 2) / (t + x) := by
    rw [goodwinStatonR, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi zero_le_one)),
      intervalIntegral.integral_of_le zero_le_one]
  have hc : ∀ g : ℝ → ℝ, Continuous g →
      IntervalIntegrable (fun t => g t / (t + x)) volume 0 1 := by
    intro g hg
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    exact (hg.continuousAt.div (continuous_id.add continuous_const).continuousAt
      (show t + x ≠ 0 by linarith [ht.1])).continuousWithinAt
  have hsum : ∫ t in (0 : ℝ)..1, Real.exp (-t ^ 2) / (t + x) =
      (∫ t in (0 : ℝ)..1, (Real.exp (-t ^ 2) - 1) / (t + x)) +
        ∫ t in (0 : ℝ)..1, 1 / (t + x) := by
    rw [← intervalIntegral.integral_add (hc _ (by fun_prop)) (hc _ continuous_const)]
    congr 1
    funext t
    ring
  have hlog : ∫ t in (0 : ℝ)..1, 1 / (t + x) = Real.log ((1 + x) / x) := by
    simp only [one_div]
    rw [intervalIntegral.integral_comp_add_right (fun t : ℝ => t⁻¹) x, zero_add,
      integral_inv_of_pos hx (by linarith)]
  rw [hsplit, hsum, hlog, Real.log_div (by linarith) hx.ne']
  ring

/-- `rhs(x) + ln x → −γ/2` as `x → 0+`, from `Ei(y) = γ + ln y − Ein(−y)`. -/
theorem tendsto_goodwinRhs_add_log :
    Tendsto (fun x => goodwinRhs x + Real.log x) (𝓝[>] 0) (𝓝 (-(γ / 2))) := by
  have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  have hF : Continuous dawsonR := continuous_iff_continuousAt.2 fun x =>
    (hasDerivAt_dawsonR x).continuousAt
  have hF0 : dawsonR 0 = 0 := by
    have := dawsonR_neg 0
    rw [neg_zero] at this
    linarith
  -- the smooth part
  have hS : Tendsto (fun x : ℝ => √π * dawsonR x - 1 / 2 * Real.exp (-x ^ 2) * γ +
      1 / 2 * Real.exp (-x ^ 2) * BZ.EinR (-x ^ 2)) (𝓝[>] 0)
      (𝓝 (√π * dawsonR 0 - 1 / 2 * Real.exp (-0 ^ 2) * γ +
        1 / 2 * Real.exp (-0 ^ 2) * BZ.EinR (-0 ^ 2))) := by
    refine Continuous.tendsto ?_ 0 |>.mono_left nhdsWithin_le_nhds
    have := continuous_EinR
    fun_prop
  -- `(1 − e^{−x²}) ln x → 0`
  have hL : Tendsto (fun x : ℝ => (1 - Real.exp (-x ^ 2)) * Real.log x) (𝓝[>] 0) (𝓝 0) := by
    have hm : Tendsto (fun x : ℝ => x * (x * Real.log x)) (𝓝 0) (𝓝 (0 * (0 * Real.log 0))) :=
      (continuous_id.mul Real.continuous_mul_log).tendsto 0
    rw [zero_mul] at hm
    have hm' : Tendsto (fun x : ℝ => ‖x * (x * Real.log x)‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using hm.norm.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hm'
    filter_upwards [hpos] with x hx
    have h1 : Real.exp (-x ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h2 : -x ^ 2 + 1 ≤ Real.exp (-x ^ 2) := Real.add_one_le_exp _
    simp only [norm_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (show 0 ≤ 1 - Real.exp (-x ^ 2) by linarith), abs_of_pos hx]
    have := mul_le_mul_of_nonneg_right (show 1 - Real.exp (-x ^ 2) ≤ x * x by nlinarith)
      (abs_nonneg (Real.log x))
    linarith
  have hlim := hS.add hL
  have hv : (√π * dawsonR 0 - 1 / 2 * Real.exp (-0 ^ 2) * γ +
      1 / 2 * Real.exp (-0 ^ 2) * BZ.EinR (-0 ^ 2)) + 0 = -(γ / 2) := by
    rw [hF0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      Real.exp_zero, BZ.EinR_zero]
    ring
  rw [hv] at hlim
  refine hlim.congr' ?_
  · filter_upwards [hpos] with x hx
    rw [goodwinRhs, Ei_eq_EiEin (pow_pos hx 2), BZ.EiEin, Real.log_pow]
    push_cast
    ring

/-- **7.5.13**: `G(x) = √π F(x) − ½ e^{−x²} Ei(x²)` for `x > 0` (real form). -/
theorem goodwinStatonR_eq {x : ℝ} (hx : 0 < x) : goodwinStatonR x = goodwinRhs x := by
  set K := Real.exp (x ^ 2) * (goodwinStatonR x - goodwinRhs x)
  have hlim : Tendsto (fun y => Real.exp (y ^ 2) * (goodwinStatonR y - goodwinRhs y)) (𝓝[>] 0)
      (𝓝 (Real.exp (0 ^ 2) * (((∫ t in (0 : ℝ)..1, (Real.exp (-t ^ 2) - 1) / t) +
        Real.log (1 + 0) + ∫ t in Ioi (1 : ℝ), Real.exp (-t ^ 2) / t) - -(γ / 2)))) := by
    refine ((Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds).mul
      ((tendsto_goodwinStatonR_add_log.sub tendsto_goodwinRhs_add_log).congr fun y => ?_)
    ring
  have hK : Tendsto (fun y => Real.exp (y ^ 2) * (goodwinStatonR y - goodwinRhs y)) (𝓝[>] 0)
      (𝓝 K) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hx] with y hy
    exact goodwin_diff_const hy.1 hy.2.le
  have h0 := tendsto_nhds_unique hK hlim
  rw [add_assoc, add_comm (Real.log _), ← add_assoc, goodwin_const] at h0
  simp only [add_zero, Real.log_one, sub_self, mul_zero] at h0
  have := mul_eq_zero.1 h0
  rcases this with h | h
  · exact absurd h (Real.exp_pos _).ne'
  · linarith

/-- **7.5.13**: `G(x) = √π F(x) − ½ e^{−x²} Ei(x²)` for `x > 0`. -/
theorem dlmf_7_5_13 {x : ℝ} (hx : 0 < x) :
    goodwinStaton x = √π * dawson x - 1 / 2 * cexp (-(x : ℂ) ^ 2) * Ei (x ^ 2) := by
  rw [goodwinStaton_ofReal, goodwinStatonR_eq hx, goodwinRhs, dawson_ofReal]
  push_cast
  ring

end Azurite.DLMF
