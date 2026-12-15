/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section20

@[expose] public section

/-!
# §8.2: incomplete gamma functions — definitions and differential equations

The principal values are defined earlier, in DLMF's form:
* `incGammaLower a z = γ(a, z)` (8.2.1, `Chapter7/Section11`): the integral along `[0, z]` with the
  principal power, for `ℜa > 0`;
* `incGammaUpper a z = Γ(a, z)` (8.2.2, `Chapter6/Section11`): the integral along the horizontal ray
  from `z`, for `z ∉ (−∞, 0]`.

**Method.**
* `γ(a, z) = z^a J_{a−1}(z)` with the entire function `J_b(z) = ∫₀¹ tᵇ e^{−zt} dt`
  (`incGammaJ`). The integration by parts `a J_{a−1}(z) − z J_a(z) = e^{−z}` (`incGammaJ_ibp`)
  gives `∂_z γ = z^{a−1} e^{−z}` (`hasDerivAt_incGammaLower`).
* `∂_z Γ = −z^{a−1} e^{−z}` (`hasDerivAt_incGammaUpper`, every `a`): differentiation under the
  integral along the ray, dominated near any point of the slit plane (`slit_shift`,
  `norm_cpow_mul_exp_shift_le`).
* 8.2.3: `γ + Γ` has derivative `0` on the connected slit plane and equals `Γ(a)` at `z = 1`.
* 8.2.4–8.2.7: `P`, `Q`, `γ*` (`incGammaP`, `incGammaQ`, `incGammaStar`); 8.2.7 for `z ≠ 0` (at
  `z = 0` the definition 8.2.6 gives the junk value `0`, the right side of 8.2.7 its limit).
* 8.2.12–8.2.14: from the two derivatives; 8.2.14 through the ODE of `J` (`incGammaJ_ode`).

§8.2(ii) is in `Section2Cont`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### Powers of a complex number times a nonnegative real -/

/-- `(z s)^w = z^w s^w` for real `s ≥ 0`. -/
theorem mul_ofReal_cpow (z w : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    (z * s) ^ w = z ^ w * (s : ℂ) ^ w := by
  rcases eq_or_lt_of_le hs with rfl | hs
  · rcases eq_or_ne w 0 with rfl | hw
    · simp
    · simp [zero_cpow hw]
  rcases eq_or_ne z 0 with rfl | hz
  · rcases eq_or_ne w 0 with rfl | hw
    · simp
    · simp [zero_cpow hw]
  have hs' : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hz hs'), cpow_def_of_ne_zero hz, cpow_def_of_ne_zero hs',
    log_mul_ofReal s hs z hz, ← Complex.exp_add, ← ofReal_log hs.le]
  ring_nf

/-! ### The integrals `J_b(z) = ∫₀¹ tᵇ e^{−zt} dt` -/

/-- `J_b(z) = ∫₀¹ tᵇ e^{−zt} dt` (the integral of 8.2.7 with `b = a − 1`). -/
noncomputable def incGammaJ (b z : ℂ) : ℂ := ∫ t in (0 : ℝ)..1, (t : ℂ) ^ b * cexp (-(z * t))

theorem norm_ofReal_cpow_of_pos {t : ℝ} (ht : 0 < t) (b : ℂ) : ‖(t : ℂ) ^ b‖ = t ^ b.re :=
  norm_cpow_eq_rpow_re_of_pos ht b

theorem intervalIntegrable_incGammaJ {b : ℂ} (hb : -1 < b.re) (z : ℂ) :
    IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ b * cexp (-(z * t))) volume 0 1 := by
  have h1 : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ b) volume 0 1 :=
    intervalIntegral.intervalIntegrable_cpow' hb
  exact h1.mul_continuousOn (by fun_prop)

/-- `∂_z J_b = −J_{b+1}`, with `J_{b+1}` written as `∫₀¹ t·tᵇ e^{−zt}`. -/
theorem hasDerivAt_incGammaJ {b : ℂ} (hb : -1 < b.re) (z₀ : ℂ) :
    HasDerivAt (incGammaJ b)
      (∫ t in (0 : ℝ)..1, -((t : ℂ) * ((t : ℂ) ^ b * cexp (-(z₀ * t))))) z₀ := by
  set K : ℝ := Real.exp (‖z₀‖ + 1)
  have hbound : IntervalIntegrable (fun t : ℝ => t ^ b.re * K) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' hb).mul_const K
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z t => (t : ℂ) ^ b * cexp (-(z * t)))
    (F' := fun z t => -((t : ℂ) * ((t : ℂ) ^ b * cexp (-(z * t)))))
    (bound := fun t => t ^ b.re * K) (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z => by
      rw [uIoc_of_le zero_le_one]; exact (intervalIntegrable_incGammaJ hb z).aestronglyMeasurable)
    (intervalIntegrable_incGammaJ hb z₀) ?_ ?_ hbound ?_).2
  · rw [uIoc_of_le zero_le_one]
    exact ((intervalIntegrable_incGammaJ hb z₀).continuousOn_mul (by fun_prop)).neg
      |>.aestronglyMeasurable
  · refine Eventually.of_forall fun t ht z hz => ?_
    rw [uIoc_of_le zero_le_one] at ht
    obtain ⟨ht0, ht1⟩ := ht
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0,
      norm_ofReal_cpow_of_pos ht0, Complex.norm_exp]
    have hz' : ‖z‖ ≤ ‖z₀‖ + 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hz; linarith [norm_sub_norm_le z z₀]
    have hre : (-(z * t)).re ≤ ‖z₀‖ + 1 := by
      have : (-(z * t)).re = -(z.re * t) := by simp
      rw [this]
      nlinarith [abs_nonneg z.re, neg_abs_le z.re, Complex.abs_re_le_norm z,
        mul_le_mul_of_nonneg_left ht1 (abs_nonneg z.re)]
    have hp : 0 ≤ t ^ b.re := Real.rpow_nonneg ht0.le _
    calc t * (t ^ b.re * Real.exp (-(z * t)).re) ≤ 1 * (t ^ b.re * K) := by
          gcongr
          exact Real.exp_le_exp.2 hre
      _ = _ := one_mul _
  · refine Eventually.of_forall fun t _ z _ => ?_
    have h := ((hasDerivAt_id z).mul_const (t : ℂ)).neg.cexp.const_mul ((t : ℂ) ^ b)
    exact h.congr_deriv (by simp only [id, Pi.neg_apply]; ring)

theorem incGammaJ_succ {b : ℂ} (z : ℂ) :
    (∫ t in (0 : ℝ)..1, (t : ℂ) * ((t : ℂ) ^ b * cexp (-(z * t)))) = incGammaJ (b + 1) z := by
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
  rw [uIoc_of_le zero_le_one] at ht
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.1.ne'
  rw [cpow_add _ _ ht0, cpow_one]; ring

theorem hasDerivAt_incGammaJ' {b : ℂ} (hb : -1 < b.re) (z : ℂ) :
    HasDerivAt (incGammaJ b) (-incGammaJ (b + 1) z) z := by
  have h := hasDerivAt_incGammaJ hb z
  rwa [intervalIntegral.integral_neg, incGammaJ_succ] at h

theorem differentiable_incGammaJ {b : ℂ} (hb : -1 < b.re) : Differentiable ℂ (incGammaJ b) :=
  fun z => (hasDerivAt_incGammaJ' hb z).differentiableAt

/-- The integration by parts behind `∂_z γ`: `a J_{a−1}(z) − z J_a(z) = e^{−z}`, `ℜa > 0`. -/
theorem incGammaJ_ibp {a : ℂ} (ha : 0 < a.re) (z : ℂ) :
    a * incGammaJ (a - 1) z - z * incGammaJ a z = cexp (-z) := by
  have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ a * cexp (-(z * t))) (Icc 0 1) := by
    intro t _
    exact ((continuousAt_ofReal_cpow_const t a (Or.inl ha)).mul
      (by fun_prop : Continuous fun t : ℝ => cexp (-(z * t))).continuousAt).continuousWithinAt
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t : ℝ => (t : ℂ) ^ a * cexp (-(z * t)))
      (a * (t : ℂ) ^ (a - 1) * cexp (-(z * t)) - z * ((t : ℂ) ^ a * cexp (-(z * t)))) t := by
    intro t ht
    have hsl : (t : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 ht.1
    have h1 := ((hasDerivAt_id (t : ℂ)).cpow_const (c := a) hsl).comp_ofReal
    have h2 := ((hasDerivAt_id (t : ℂ)).const_mul z).neg.cexp.comp_ofReal
    exact (h1.mul h2).congr_deriv (by simp only [id, Pi.neg_apply]; ring)
  have hint : IntervalIntegrable (fun t : ℝ =>
      a * (t : ℂ) ^ (a - 1) * cexp (-(z * t)) - z * ((t : ℂ) ^ a * cexp (-(z * t))))
      volume 0 1 := by
    refine IntervalIntegrable.sub ?_ ((intervalIntegrable_incGammaJ (by linarith) z).const_mul z)
    have := (intervalIntegrable_incGammaJ (b := a - 1) (by simp; linarith) z).const_mul a
    exact this.congr fun t _ => by ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint
  rw [intervalIntegral.integral_sub ?_ ((intervalIntegrable_incGammaJ (by linarith) z).const_mul z),
    intervalIntegral.integral_const_mul] at h
  · rw [incGammaJ, incGammaJ, ← intervalIntegral.integral_const_mul]
    rw [show (∫ x in (0 : ℝ)..1, a * (x : ℂ) ^ (a - 1) * cexp (-(z * x))) =
      ∫ x in (0 : ℝ)..1, a * ((x : ℂ) ^ (a - 1) * cexp (-(z * x))) from
      intervalIntegral.integral_congr fun x _ => by ring] at h
    rw [h]
    have ha0 : a ≠ 0 := fun h => by rw [h, zero_re] at ha; exact lt_irrefl _ ha
    simp [zero_cpow ha0]
  · have := (intervalIntegrable_incGammaJ (b := a - 1) (by simp; linarith) z).const_mul a
    exact this.congr fun t _ => by ring

/-! ### `γ(a, z) = z^a J_{a−1}(z)` -/

theorem incGammaLower_eq_cpow_mul {a z : ℂ} (hz : z ≠ 0) :
    incGammaLower a z = z ^ a * incGammaJ (a - 1) z := by
  rw [incGammaLower, incGammaJ, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  rw [mul_ofReal_cpow z (a - 1) hs.1, show z ^ a = z ^ (a - 1) * z by
    rw [cpow_sub _ _ hz, cpow_one, div_mul_cancel₀ _ hz]]
  ring

/-- **`∂_z γ(a, z) = z^{a−1} e^{−z}`** on `ℂ ∖ (−∞, 0]`, `ℜa > 0`. -/
theorem hasDerivAt_incGammaLower {a : ℂ} (ha : 0 < a.re) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (incGammaLower a) (z ^ (a - 1) * cexp (-z)) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have heq : (fun w => w ^ a * incGammaJ (a - 1) w) =ᶠ[𝓝 z] incGammaLower a := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact (incGammaLower_eq_cpow_mul (slitPlane_ne_zero hw)).symm
  have h1 := (hasDerivAt_id z).cpow_const (c := a) hz
  have h2 := hasDerivAt_incGammaJ' (b := a - 1) (by simp; linarith) z
  refine ((h1.mul h2).congr_of_eventuallyEq heq.symm).congr_deriv ?_
  have hibp := incGammaJ_ibp ha z
  simp only [id, sub_add_cancel] at hibp ⊢
  rw [show z ^ a = z ^ (a - 1) * z by rw [cpow_sub _ _ hz0, cpow_one, div_mul_cancel₀ _ hz0]]
  linear_combination z ^ (a - 1) * hibp

/-! ### The upper function along the ray: domination -/

/-- The distance scale of a point of the slit plane: `ℜz₀` if positive, else `|ℑz₀|`. -/
noncomputable def slitScale (z₀ : ℂ) : ℝ := if 0 < z₀.re then z₀.re else |z₀.im|

theorem slitScale_pos {z₀ : ℂ} (hz : z₀ ∈ slitPlane) : 0 < slitScale z₀ := by
  unfold slitScale
  split_ifs with h
  · exact h
  · rcases mem_slitPlane_iff.1 hz with h' | h'
    · exact absurd h' h
    · exact abs_pos.2 h'

/-- Points `z + s`, `s ≥ 0`, `z` near `z₀ ∈ slitPlane`, stay in the slit plane at distance at least
`c/2` from `0`, `c = slitScale z₀`. -/
theorem slit_shift {z₀ : ℂ} (_hz₀ : z₀ ∈ slitPlane) {z : ℂ}
    (hz : z ∈ Metric.ball z₀ (slitScale z₀ / 2)) {s : ℝ} (hs : 0 ≤ s) :
    z + s ∈ slitPlane ∧ slitScale z₀ / 2 ≤ ‖z + s‖ := by
  rw [Metric.mem_ball, dist_eq_norm] at hz
  have hre := Complex.abs_re_le_norm (z - z₀)
  have him := Complex.abs_im_le_norm (z - z₀)
  simp only [sub_re, sub_im] at hre him
  unfold slitScale at hz ⊢
  split_ifs at hz ⊢ with h
  · have h1 : z₀.re / 2 < (z + s).re := by
      simp only [add_re, ofReal_re]; linarith [neg_abs_le (z.re - z₀.re)]
    exact ⟨mem_slitPlane_iff.2 (Or.inl (by linarith)),
      (le_of_lt h1).trans (Complex.re_le_norm _)⟩
  · have h1 : |z₀.im| / 2 < |(z + s).im| := by
      simp only [add_im, ofReal_im, add_zero]
      have := abs_sub_abs_le_abs_sub z₀.im z.im
      rw [abs_sub_comm] at this; linarith
    have h2 : (z + s).im ≠ 0 := fun h0 => by
      rw [h0, abs_zero] at h1; linarith [abs_nonneg z₀.im]
    exact ⟨mem_slitPlane_iff.2 (Or.inr h2), (le_of_lt h1).trans (Complex.abs_im_le_norm _)⟩

/-- `‖wᵖ‖ ≤ ‖w‖^{ℜp} e^{π|ℑp|}`. -/
theorem norm_cpow_le_exp (w p : ℂ) : ‖w ^ p‖ ≤ ‖w‖ ^ p.re * Real.exp (π * |p.im|) := by
  refine (norm_cpow_le w p).trans ?_
  rw [div_eq_mul_inv, ← Real.exp_neg]
  gcongr
  have h1 := neg_pi_lt_arg w
  have h2 := arg_le_pi w
  have : |arg w| ≤ π := abs_le.2 ⟨h1.le, h2⟩
  calc -(arg w * p.im) ≤ |arg w * p.im| := neg_le_abs _
    _ = |arg w| * |p.im| := abs_mul _ _
    _ ≤ π * |p.im| := by gcongr

/-- `xᵠ ≤ mᵠ + Mᵠ` for `0 < m ≤ x ≤ M`. -/
theorem rpow_le_add_rpow {m x M q : ℝ} (hm : 0 < m) (hx : m ≤ x) (hxM : x ≤ M) :
    x ^ q ≤ m ^ q + M ^ q := by
  have hx0 : 0 < x := lt_of_lt_of_le hm hx
  rcases le_or_gt 0 q with hq | hq
  · have := Real.rpow_le_rpow hx0.le hxM hq
    linarith [Real.rpow_nonneg hm.le q]
  · have := Real.rpow_le_rpow_of_nonpos hm hx hq.le
    linarith [Real.rpow_nonneg (hx0.trans_le hxM).le q]

theorem isBigO_add_rpow_mul_exp_neg {R : ℝ} (_hR : 0 < R) (q : ℝ) :
    (fun s : ℝ => (R + s) ^ q * Real.exp (-s)) =O[atTop] fun s => Real.exp (-(1 / 2) * s) := by
  have h1 : (fun s : ℝ => (R + s) ^ q) =o[atTop] fun s => Real.exp (1 / 2 * (R + s)) :=
    (isLittleO_rpow_exp_pos_mul_atTop q (by norm_num : (0 : ℝ) < 1 / 2)).comp_tendsto
      (tendsto_atTop_add_const_left _ R tendsto_id)
  have h2 := h1.isBigO.mul (Asymptotics.isBigO_refl (fun s : ℝ => Real.exp (-s)) atTop)
  refine h2.trans ?_
  refine (Asymptotics.isBigO_const_mul_self (Real.exp (R / 2)) _ _).congr_left fun s => ?_
  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem integrableOn_add_rpow_mul_exp_neg {R : ℝ} (hR : 0 < R) (q : ℝ) :
    IntegrableOn (fun s : ℝ => (R + s) ^ q * Real.exp (-s)) (Ioi 0) := by
  refine integrable_of_isBigO_exp_neg (by norm_num : (0 : ℝ) < 1 / 2) ?_
    (isBigO_add_rpow_mul_exp_neg hR q)
  intro s hs
  have hs : (0 : ℝ) ≤ s := hs
  exact (((continuousAt_const.add continuousAt_id).rpow_const
    (Or.inl (show R + s ≠ 0 by positivity))).mul
    (Real.continuous_exp.comp continuous_neg).continuousAt).continuousWithinAt

theorem tendsto_add_rpow_mul_exp_neg {R : ℝ} (hR : 0 < R) (q : ℝ) :
    Tendsto (fun s : ℝ => (R + s) ^ q * Real.exp (-s)) atTop (𝓝 0) := by
  refine (isBigO_add_rpow_mul_exp_neg hR q).trans_tendsto ?_
  have := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num :
    -(1 / 2 : ℝ) < 0))
  exact this

/-- The bound `‖(z+s)^p e^{−(z+s)}‖ ≤ E K (mᵠ + (R+s)ᵠ) e^{−s}` near `z₀`, `q = ℜp`. -/
theorem norm_cpow_mul_exp_shift_le {z₀ : ℂ} (hz₀ : z₀ ∈ slitPlane) {z : ℂ}
    (hz : z ∈ Metric.ball z₀ (slitScale z₀ / 2)) {s : ℝ} (hs : 0 ≤ s) (p : ℂ) :
    ‖(z + s) ^ p * cexp (-(z + s))‖ ≤
      Real.exp (π * |p.im|) * Real.exp (‖z₀‖ + slitScale z₀ / 2) *
        (((slitScale z₀ / 2) ^ p.re + (‖z₀‖ + slitScale z₀ / 2 + s) ^ p.re) * Real.exp (-s)) := by
  obtain ⟨-, hm⟩ := slit_shift hz₀ hz hs
  have hc := slitScale_pos hz₀
  have hzn : ‖z‖ ≤ ‖z₀‖ + slitScale z₀ / 2 := by
    rw [Metric.mem_ball, dist_eq_norm] at hz; linarith [norm_sub_norm_le z z₀]
  have hM : ‖z + s‖ ≤ ‖z₀‖ + slitScale z₀ / 2 + s := by
    calc ‖z + s‖ ≤ ‖z‖ + ‖(s : ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]; linarith
  rw [norm_mul, Complex.norm_exp]
  have h1 := norm_cpow_le_exp (z + s) p
  have h2 := rpow_le_add_rpow (q := p.re) (by positivity) hm hM
  have h3 : Real.exp (-(z + s)).re ≤ Real.exp (‖z₀‖ + slitScale z₀ / 2) * Real.exp (-s) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    simp only [neg_re, add_re, ofReal_re]
    linarith [neg_abs_le z.re, Complex.abs_re_le_norm z]
  calc ‖(z + s) ^ p‖ * Real.exp (-(z + s)).re
      ≤ (‖z + s‖ ^ p.re * Real.exp (π * |p.im|)) *
          (Real.exp (‖z₀‖ + slitScale z₀ / 2) * Real.exp (-s)) := by gcongr
    _ ≤ ((slitScale z₀ / 2) ^ p.re + (‖z₀‖ + slitScale z₀ / 2 + s) ^ p.re) *
          Real.exp (π * |p.im|) * (Real.exp (‖z₀‖ + slitScale z₀ / 2) * Real.exp (-s)) := by
        gcongr
    _ = _ := by ring

theorem integrableOn_bound {m R : ℝ} (hR : 0 < R) (q : ℝ) :
    IntegrableOn (fun s : ℝ => (m ^ q + (R + s) ^ q) * Real.exp (-s)) (Ioi 0) := by
  have h0 : IntegrableOn (fun s : ℝ => m ^ q * Real.exp (-1 * s)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 one_pos).const_mul (m ^ q)
  have h1 : IntegrableOn (fun s : ℝ => m ^ q * Real.exp (-s)) (Ioi 0) :=
    h0.congr_fun (fun s _ => by simp) measurableSet_Ioi
  have h2 : IntegrableOn (fun s : ℝ => m ^ q * Real.exp (-s) + (R + s) ^ q * Real.exp (-s))
      (Ioi 0) := h1.add (integrableOn_add_rpow_mul_exp_neg hR q)
  exact h2.congr_fun (fun s _ => by ring) measurableSet_Ioi

theorem continuousOn_cpow_shift {z : ℂ} (hz : ∀ s : ℝ, 0 ≤ s → z + s ∈ slitPlane)
    (p : ℂ) : ContinuousOn (fun s : ℝ => (z + s) ^ p) (Ici 0) := by
  intro s hs
  exact (ContinuousAt.comp (f := fun s : ℝ => z + (s : ℂ)) (g := fun x : ℂ => x ^ p)
    (continuousAt_cpow_const (hz s hs)) (by fun_prop)).continuousWithinAt

theorem continuousOn_cpow_mul_exp_shift {z : ℂ} (hz : ∀ s : ℝ, 0 ≤ s → z + s ∈ slitPlane)
    (p : ℂ) : ContinuousOn (fun s : ℝ => (z + s) ^ p * cexp (-(z + s))) (Ici 0) :=
  (continuousOn_cpow_shift hz p).mul
    (by fun_prop : Continuous fun s : ℝ => cexp (-(z + s))).continuousOn

theorem integrableOn_cpow_mul_exp_shift {z : ℂ} (hz : z ∈ slitPlane) (p : ℂ) :
    IntegrableOn (fun s : ℝ => (z + s) ^ p * cexp (-(z + s))) (Ioi 0) := by
  have hc := slitScale_pos hz
  have hzb : z ∈ Metric.ball z (slitScale z / 2) := Metric.mem_ball_self (by positivity)
  have hbd := (integrableOn_bound (m := slitScale z / 2) (R := ‖z‖ + slitScale z / 2)
    (by positivity) p.re).const_mul (Real.exp (π * |p.im|) * Real.exp (‖z‖ + slitScale z / 2))
  refine hbd.mono' ((continuousOn_cpow_mul_exp_shift (fun s hs => (slit_shift hz hzb hs).1) p).mono
    Ioi_subset_Ici_self |>.aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_)
  have := norm_cpow_mul_exp_shift_le hz hzb (le_of_lt hs) p
  simpa [add_assoc] using this

/-- **`∂_z Γ(a, z) = −z^{a−1} e^{−z}`** on `ℂ ∖ (−∞, 0]`, every `a`. -/
theorem hasDerivAt_incGammaUpper (a : ℂ) {z₀ : ℂ} (hz₀ : z₀ ∈ slitPlane) :
    HasDerivAt (incGammaUpper a) (-(z₀ ^ (a - 1) * cexp (-z₀))) z₀ := by
  have hc := slitScale_pos hz₀
  set r := slitScale z₀ / 2 with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  set F : ℂ → ℝ → ℂ := fun z s => (z + s) ^ (a - 1) * cexp (-(z + s)) with hF
  set F' : ℂ → ℝ → ℂ := fun z s =>
    ((a - 1) * (z + s) ^ (a - 1 - 1) - (z + s) ^ (a - 1)) * cexp (-(z + s)) with hF'
  set E1 := Real.exp (π * |(a - 1 - 1).im|) * Real.exp (‖z₀‖ + r)
  set E2 := Real.exp (π * |(a - 1).im|) * Real.exp (‖z₀‖ + r) with hE2
  set bound : ℝ → ℝ := fun s => ‖a - 1‖ * (E1 * ((r ^ (a - 1 - 1).re + (‖z₀‖ + r + s) ^
      (a - 1 - 1).re) * Real.exp (-s))) + E2 * ((r ^ (a - 1).re + (‖z₀‖ + r + s) ^ (a - 1).re) *
      Real.exp (-s)) with hbound
  have hball : ∀ z ∈ Metric.ball z₀ r, z ∈ slitPlane := fun z hz => by
    simpa using (slit_shift hz₀ hz le_rfl).1
  have hderiv : ∀ z ∈ Metric.ball z₀ r, ∀ s : ℝ, 0 ≤ s →
      HasDerivAt (fun w => F w s) (F' z s) z := by
    intro z hz s hs
    have hsl := (slit_shift hz₀ hz hs).1
    have h1 := ((hasDerivAt_id z).add_const (s : ℂ)).cpow_const (c := a - 1) hsl
    have h2 := ((hasDerivAt_id z).add_const (s : ℂ)).neg.cexp
    exact (h1.mul h2).congr_deriv (by simp only [hF', id, Pi.neg_apply]; ring)
  have hbint : IntegrableOn bound (Ioi 0) := by
    have hR : 0 < ‖z₀‖ + r := by positivity
    have h1 := ((integrableOn_bound (m := r) hR (a - 1 - 1).re).const_mul E1).const_mul ‖a - 1‖
    have h2 := (integrableOn_bound (m := r) hR (a - 1).re).const_mul E2
    exact h1.add h2
  have hmeas : ∀ z ∈ Metric.ball z₀ r, AEStronglyMeasurable (F z) (volume.restrict (Ioi 0)) :=
    fun z hz => ((continuousOn_cpow_mul_exp_shift (fun s hs => (slit_shift hz₀ hz hs).1)
      (a - 1)).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hmeas' : AEStronglyMeasurable (F' z₀) (volume.restrict (Ioi 0)) := by
    have hz0b : z₀ ∈ Metric.ball z₀ r := Metric.mem_ball_self hr0
    have h1 := continuousOn_cpow_shift (fun s hs => (slit_shift hz₀ hz0b hs).1) (a - 1 - 1)
    have h2 := continuousOn_cpow_shift (fun s hs => (slit_shift hz₀ hz0b hs).1) (a - 1)
    have h3 : ContinuousOn (F' z₀) (Ici 0) :=
      ((continuousOn_const.mul h1).sub h2).mul
        (by fun_prop : Continuous fun s : ℝ => cexp (-(z₀ + s))).continuousOn
    exact (h3.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hbnd : ∀ᵐ s ∂(volume.restrict (Ioi 0)), ∀ z ∈ Metric.ball z₀ r, ‖F' z s‖ ≤ bound s := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun s hs z hz => ?_
    have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
    have h1 := norm_cpow_mul_exp_shift_le hz₀ hz hs0 (a - 1 - 1)
    have h2 := norm_cpow_mul_exp_shift_le hz₀ hz hs0 (a - 1)
    have e : F' z s = (a - 1) * ((z + s) ^ (a - 1 - 1) * cexp (-(z + s))) -
        (z + s) ^ (a - 1) * cexp (-(z + s)) := by simp only [hF']; ring
    rw [← hr] at h1 h2
    rw [e, hbound]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := F) (F' := F') (bound := bound) (x₀ := z₀) (Metric.ball_mem_nhds z₀ hr0)
    (eventually_of_mem (Metric.ball_mem_nhds z₀ hr0) hmeas)
    (integrableOn_cpow_mul_exp_shift hz₀ (a - 1)) hmeas' hbnd hbint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs z hz => hderiv z hz s (le_of_lt hs))
  rw [show incGammaUpper a = fun z => ∫ s in Ioi (0 : ℝ), F z s from rfl]
  refine hmain.2.congr_deriv ?_
  -- `∫₀^∞ F' z₀ = −F z₀ 0` by FTC along the ray
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun s : ℝ => F z₀ s)
    (f' := fun s => F' z₀ s) (a := 0) (m := 0) ?_ hmain.1 ?_
  · rw [hFTC]; simp [hF]
  · intro s hs
    have hsl := (slit_shift hz₀ (Metric.mem_ball_self hr0) hs).1
    have h1 := (((hasDerivAt_id (s : ℂ)).const_add z₀).cpow_const (c := a - 1)
      (by simpa using hsl)).comp_ofReal
    have h2 := (((hasDerivAt_id (s : ℂ)).const_add z₀).neg.cexp).comp_ofReal
    exact (h1.mul h2).congr_deriv (by simp only [hF', id, Pi.neg_apply]; ring)
  · have h := (tendsto_add_rpow_mul_exp_neg (R := ‖z₀‖ + r) (by positivity) (a - 1).re)
    have h' := ((tendsto_const_nhds (x := r ^ (a - 1).re)).mul
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)).add h
    rw [mul_zero, zero_add] at h'
    refine squeeze_zero_norm' ?_ (by simpa using h'.const_mul E2)
    filter_upwards [eventually_ge_atTop 0] with s hs
    have := norm_cpow_mul_exp_shift_le hz₀ (Metric.mem_ball_self hr0) hs (a - 1)
    rw [← hr] at this
    simp only [hF]
    refine this.trans (le_of_eq ?_)
    simp only [hE2, sub_re, one_re]
    ring

/-! ### 8.2.3 -/

theorem incGammaLower_one (a : ℂ) :
    incGammaLower a 1 = ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (a - 1) * cexp (-(t : ℂ)) := by
  rw [incGammaLower]; simp

theorem incGammaUpper_one (a : ℂ) :
    incGammaUpper a 1 = ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (a - 1) * cexp (-(t : ℂ)) := by
  rw [incGammaUpper, setIntegral_Ioi_shift (fun t : ℝ => (t : ℂ) ^ (a - 1) * cexp (-(t : ℂ))) 1]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  push_cast; ring_nf

/-- **DLMF 8.2.3**: `γ(a, z) + Γ(a, z) = Γ(a)`, for `ℜa > 0` and `z ∉ (−∞, 0]` (principal values;
DLMF's `a ≠ 0, −1, −2, …` refers to the continuation of `γ`, see `Section2Cont`). -/
theorem dlmf_8_2_3 {a : ℂ} (ha : 0 < a.re) {z : ℂ} (hz : z ∈ slitPlane) :
    incGammaLower a z + incGammaUpper a z = Gamma a := by
  set G : ℂ → ℂ := fun w => incGammaLower a w + incGammaUpper a w with hG
  have hd : ∀ w ∈ slitPlane, HasDerivAt G 0 w := fun w hw =>
    ((hasDerivAt_incGammaLower ha hw).add (hasDerivAt_incGammaUpper a hw)).congr_deriv (by ring)
  have hpc : IsPreconnected slitPlane :=
    (StarConvex.isPathConnected starConvex_one_slitPlane one_mem_slitPlane).isConnected
      |>.isPreconnected
  have hconst := isOpen_slitPlane.is_const_of_deriv_eq_zero hpc
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hd w hw).deriv) hz (one_mem_slitPlane)
  change G z = _
  rw [hconst, hG]
  simp only
  rw [incGammaLower_one, incGammaUpper_one, Gamma_eq_integral ha, GammaIntegral]
  have hint := GammaIntegral_convergent ha
  have hint1 : IntegrableOn (fun x : ℝ => ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (a - 1))
      (Ioi 1) := hint.mono_set (Ioi_subset_Ioi zero_le_one)
  rw [← intervalIntegral.integral_interval_add_Ioi hint hint1]
  congr 1
  · refine intervalIntegral.integral_congr fun t _ => ?_
    push_cast; ring
  · refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    push_cast; ring

/-! ### 8.2.4–8.2.7 -/

/-- **DLMF 8.2.4**: `P(a, z) = γ(a, z)/Γ(a)`. -/
noncomputable def incGammaP (a z : ℂ) : ℂ := incGammaLower a z / Gamma a

/-- **DLMF 8.2.4**: `Q(a, z) = Γ(a, z)/Γ(a)`. -/
noncomputable def incGammaQ (a z : ℂ) : ℂ := incGammaUpper a z / Gamma a

theorem Gamma_ne_zero_of_re_pos' {a : ℂ} (ha : 0 < a.re) : Gamma a ≠ 0 :=
  Gamma_ne_zero_of_re_pos ha

/-- **DLMF 8.2.5**: `P(a, z) + Q(a, z) = 1` (`ℜa > 0`, `z ∉ (−∞, 0]`). -/
theorem dlmf_8_2_5 {a : ℂ} (ha : 0 < a.re) {z : ℂ} (hz : z ∈ slitPlane) :
    incGammaP a z + incGammaQ a z = 1 := by
  rw [incGammaP, incGammaQ, ← add_div, dlmf_8_2_3 ha hz, div_self (Gamma_ne_zero_of_re_pos ha)]

/-- **DLMF 8.2.6**: `γ*(a, z) = z^{−a} P(a, z) = z^{−a} γ(a, z)/Γ(a)`.  At `z = 0` this is the
junk value `0`; the limiting value `1/Γ(a + 1)` is the value of 8.2.7 there. -/
noncomputable def incGammaStar (a z : ℂ) : ℂ := z ^ (-a) * incGammaP a z

theorem dlmf_8_2_6 (a z : ℂ) :
    incGammaStar a z = z ^ (-a) * incGammaP a z ∧
      incGammaStar a z = z ^ (-a) / Gamma a * incGammaLower a z := by
  refine ⟨rfl, ?_⟩
  rw [incGammaStar, incGammaP]; ring

/-- **DLMF 8.2.7**: `γ*(a, z) = (1/Γ(a)) ∫₀¹ t^{a−1} e^{−zt} dt`, `ℜa > 0`, `z ≠ 0`. -/
theorem dlmf_8_2_7 {a z : ℂ} (hz : z ≠ 0) :
    incGammaStar a z = 1 / Gamma a * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (a - 1) * cexp (-(z * t)) := by
  rw [incGammaStar, incGammaP, incGammaLower_eq_cpow_mul hz, incGammaJ, cpow_neg]
  have : z ^ a ≠ 0 := by rw [cpow_def_of_ne_zero hz]; exact Complex.exp_ne_zero _
  field_simp

/-- The right side of 8.2.7 is entire in `z` (`ℜa > 0`): "`γ*(a, z)` is entire in `z`". -/
theorem differentiable_incGammaStar_integral {a : ℂ} (ha : 0 < a.re) :
    Differentiable ℂ fun z => 1 / Gamma a * incGammaJ (a - 1) z :=
  (differentiable_incGammaJ (b := a - 1) (by simp; linarith)).const_mul _

/-! ### 8.2.12–8.2.14 -/

theorem hasDerivAt_cpow_mul_exp {a z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => w ^ (a - 1) * cexp (-w))
      (((a - 1) / z - 1) * (z ^ (a - 1) * cexp (-z))) z := by
  have hz0 := slitPlane_ne_zero hz
  have h := ((hasDerivAt_id z).cpow_const (c := a - 1) hz).mul (hasDerivAt_id z).neg.cexp
  refine h.congr_deriv ?_
  simp only [id, Pi.neg_apply]
  rw [show z ^ (a - 1 - 1) = z ^ (a - 1) / z by rw [cpow_sub _ _ hz0, cpow_one]]
  field_simp
  ring

theorem deriv_incGammaLower {a : ℂ} (ha : 0 < a.re) :
    EqOn (deriv (incGammaLower a)) (fun w => w ^ (a - 1) * cexp (-w)) slitPlane :=
  fun _ hw => (hasDerivAt_incGammaLower ha hw).deriv

theorem deriv_incGammaUpper (a : ℂ) :
    EqOn (deriv (incGammaUpper a)) (fun w => -(w ^ (a - 1) * cexp (-w))) slitPlane :=
  fun _ hw => (hasDerivAt_incGammaUpper a hw).deriv

/-- **DLMF 8.2.12** for `w = γ(a, z)`: `w″ + (1 + (1 − a)/z) w′ = 0` (`ℜa > 0`,
`z ∉ (−∞, 0]`). -/
theorem dlmf_8_2_12_lower {a : ℂ} (ha : 0 < a.re) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (deriv (incGammaLower a)) z + (1 + (1 - a) / z) * deriv (incGammaLower a) z = 0 := by
  have heq : deriv (incGammaLower a) =ᶠ[𝓝 z] fun w => w ^ (a - 1) * cexp (-w) :=
    eventually_of_mem (isOpen_slitPlane.mem_nhds hz) (deriv_incGammaLower ha)
  rw [heq.deriv_eq, (hasDerivAt_cpow_mul_exp hz).deriv, deriv_incGammaLower ha hz]
  have hz0 := slitPlane_ne_zero hz
  field_simp
  ring

/-- **DLMF 8.2.12** for `w = Γ(a, z)` (every `a`, `z ∉ (−∞, 0]`). -/
theorem dlmf_8_2_12_upper (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    deriv (deriv (incGammaUpper a)) z + (1 + (1 - a) / z) * deriv (incGammaUpper a) z = 0 := by
  have heq : deriv (incGammaUpper a) =ᶠ[𝓝 z] fun w => -(w ^ (a - 1) * cexp (-w)) :=
    eventually_of_mem (isOpen_slitPlane.mem_nhds hz) (deriv_incGammaUpper a)
  have hd : HasDerivAt (fun w => -(w ^ (a - 1) * cexp (-w)))
      (-(((a - 1) / z - 1) * (z ^ (a - 1) * cexp (-z)))) z := (hasDerivAt_cpow_mul_exp hz).neg
  rw [heq.deriv_eq, hd.deriv, deriv_incGammaUpper a hz]
  have hz0 := slitPlane_ne_zero hz
  field_simp
  ring

/-- **DLMF 8.2.13**: `w = e^z z^{1−a} Γ(a, z)` satisfies
`w″ − (1 + (1 − a)/z) w′ + ((1 − a)/z²) w = 0` (`z ∉ (−∞, 0]`). -/
theorem dlmf_8_2_13 (a : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    let w : ℂ → ℂ := fun z => cexp z * z ^ (1 - a) * incGammaUpper a z
    deriv (deriv w) z - (1 + (1 - a) / z) * deriv w z + (1 - a) / z ^ 2 * w z = 0 := by
  intro w
  -- `w′ = (1 + (1 − a)/z) w − 1`
  have hw' : ∀ v ∈ slitPlane, HasDerivAt w ((1 + (1 - a) / v) * w v - 1) v := by
    intro v hv
    have hv0 := slitPlane_ne_zero hv
    have h := ((hasDerivAt_exp v).mul ((hasDerivAt_id v).cpow_const (c := 1 - a) hv)).mul
      (hasDerivAt_incGammaUpper a hv)
    refine h.congr_deriv ?_
    simp only [id, w, Pi.mul_apply]
    have e1 : v ^ (1 - a - 1) = v ^ (1 - a) / v := by rw [cpow_sub _ _ hv0, cpow_one]
    have e2 : v ^ (1 - a) * v ^ (a - 1) = 1 := by
      rw [← cpow_add _ _ hv0]; simp
    have e3 : cexp v * cexp (-v) = 1 := by rw [← Complex.exp_add]; simp
    rw [e1]
    field_simp
    linear_combination (-v) * (cexp v * cexp (-v)) * e2 - v * e3
  have heq : deriv w =ᶠ[𝓝 z] fun v => (1 + (1 - a) / v) * w v - 1 :=
    eventually_of_mem (isOpen_slitPlane.mem_nhds hz) fun v hv => (hw' v hv).deriv
  have hz0 := slitPlane_ne_zero hz
  have hd : HasDerivAt (fun v => (1 + (1 - a) / v) * w v - 1)
      ((-(1 - a) / z ^ 2) * w z + (1 + (1 - a) / z) * ((1 + (1 - a) / z) * w z - 1)) z := by
    have h1 : HasDerivAt (fun v : ℂ => 1 + (1 - a) / v) (-(1 - a) / z ^ 2) z := by
      have := ((hasDerivAt_inv hz0).const_mul (1 - a)).const_add 1
      refine this.congr_deriv ?_
      field_simp
    exact (h1.mul (hw' z hz)).sub_const 1
  rw [heq.deriv_eq, hd.deriv, (hw' z hz).deriv]
  field_simp
  ring

/-- **DLMF 8.2.14** for the integral form of `γ*` (entire in `z`, `ℜa > 0`):
`z J″ + (a + 1 + z) J′ + a J = 0`, `J(z) = ∫₀¹ t^{a−1} e^{−zt} dt`. -/
theorem incGammaJ_ode {a : ℂ} (ha : 0 < a.re) (z : ℂ) :
    z * deriv (deriv (incGammaJ (a - 1))) z + (a + 1 + z) * deriv (incGammaJ (a - 1)) z +
      a * incGammaJ (a - 1) z = 0 := by
  have hb : -1 < (a - 1).re := by simp; linarith
  have hb1 : -1 < (a - 1 + 1).re := by simp; linarith
  have hd1 : deriv (incGammaJ (a - 1)) = fun w => -incGammaJ (a - 1 + 1) w :=
    funext fun w => (hasDerivAt_incGammaJ' hb w).deriv
  have hd2 : HasDerivAt (fun w => -incGammaJ (a - 1 + 1) w) (-(-incGammaJ (a - 1 + 1 + 1) z)) z :=
    (hasDerivAt_incGammaJ' hb1 z).neg
  rw [hd1, hd2.deriv]
  simp only [sub_add_cancel] at *
  -- `a J_{a−1} − z J_a = e^{−z}` and `(a+1) J_a − z J_{a+1} = e^{−z}`
  have h1 := incGammaJ_ibp ha z
  have h2 := incGammaJ_ibp (a := a + 1) (by simp; linarith) z
  simp only [add_sub_cancel_right] at h2
  linear_combination h1 - h2

/-- **DLMF 8.2.14**: `z γ*″ + (a + 1 + z) γ*′ + a γ* = 0` (`ℜa > 0`, `z ≠ 0`). -/
theorem dlmf_8_2_14 {a : ℂ} (ha : 0 < a.re) {z : ℂ} (hz : z ≠ 0) :
    z * deriv (deriv (incGammaStar a)) z + (a + 1 + z) * deriv (incGammaStar a) z +
      a * incGammaStar a z = 0 := by
  have heq : incGammaStar a =ᶠ[𝓝 z] fun w => 1 / Gamma a * incGammaJ (a - 1) w := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    rw [dlmf_8_2_7 hw, incGammaJ]
  have hb : -1 < (a - 1).re := by simp; linarith
  have hd : ∀ w, HasDerivAt (fun w => 1 / Gamma a * incGammaJ (a - 1) w)
      (1 / Gamma a * deriv (incGammaJ (a - 1)) w) w := fun w =>
    ((differentiable_incGammaJ hb w).hasDerivAt).const_mul _
  have heq' : deriv (incGammaStar a) =ᶠ[𝓝 z]
      fun w => 1 / Gamma a * deriv (incGammaJ (a - 1)) w := by
    filter_upwards [heq.eventuallyEq_nhds] with w hw
    rw [hw.deriv_eq, (hd w).deriv]
  have hJd : Differentiable ℂ (deriv (incGammaJ (a - 1))) := by
    have : deriv (incGammaJ (a - 1)) = fun w => -incGammaJ (a - 1 + 1) w :=
      funext fun w => (hasDerivAt_incGammaJ' hb w).deriv
    rw [this]
    exact (differentiable_incGammaJ (by simp; linarith)).neg
  rw [heq'.deriv_eq, heq.eq_of_nhds, heq'.eq_of_nhds, deriv_const_mul _ (hJd z)]
  have h := incGammaJ_ode ha z
  linear_combination 1 / Gamma a * h

end Azurite.DLMF
