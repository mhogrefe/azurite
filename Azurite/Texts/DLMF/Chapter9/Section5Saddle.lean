/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section5Real

@[expose] public section

/-!
# DLMF 9.5.7: the integral through the saddle point

**9.5.7** (`dlmf_9_5_7`): `Ai(z) = (e^{−ζ}/π) ∫_0^∞ exp(−z^{1/2}t²) cos(t³/3) dt`, `|ph z| < π`,
`ζ = (2/3) z^{3/2}`.

For `x = a² > 0` the contour of 9.5.4 is moved to the vertical line `t = a + is` through the
saddle point `t = a` of `t³/3 − xt`, where `t³/3 − xt = −(2/3)a³ − as² − is³/3`
(`airySaddleH_vertical`). With a primitive `F` of `h(t) = exp(t³/3 − xt)`:
`R_{e^{±πi/3}}(x) = lim F(e^{±πi/3}S) − F(0)` (`tendsto_airyRay_primitive`), the horizontal
pieces from `a ± iY` to `e^{±πi/3}S` (`Y = S√3/2`) are `O(S e^{−(2/3)aS²})`
(`norm_airySaddle_horizontal`), and the vertical piece is `2i e^{−ζ} ∫_0^Y e^{−as²} cos(s³/3) ds`.
Both sides of 9.5.7 are analytic on `|ph z| < π` (`ℜ z^{1/2} > 0` there), so they agree by the
identity theorem.
-/

open Complex Filter Topology Set MeasureTheory intervalIntegral
open scoped Real

namespace Azurite.DLMF

/-- `h(t) = exp(t³/3 − xt)`. -/
noncomputable def airySaddleH (x : ℂ) (t : ℂ) : ℂ := cexp (t ^ 3 / 3 - x * t)

theorem differentiable_airySaddleH (x : ℂ) : Differentiable ℂ (airySaddleH x) := by
  unfold airySaddleH; fun_prop

/-- On a ray `t = ωs` with `ω³ = −1`, `h(ωs)ω` is `ω` times the integrand of `R_ω`. -/
theorem airySaddleH_ray {ω : ℂ} (hω : ω ^ 3 = -1) (x : ℂ) (s : ℝ) :
    airySaddleH x (s * ω) * ω = ω * airyMomentF 0 ω x s := by
  rw [airySaddleH, airyMomentF, pow_zero, one_mul, mul_pow, hω]
  ring_nf

/-- `R_ω(x) = lim_{S→∞} F(ωS) − F(0)` for a primitive `F` of `h`. -/
theorem tendsto_airyRay_primitive {F : ℂ → ℂ} {x : ℂ}
    (hF : ∀ z, HasDerivAt F (airySaddleH x z) z) {ω : ℂ} (hω : ‖ω‖ = 1) (hω3 : ω ^ 3 = -1) :
    Tendsto (fun S : ℝ => F (S * ω) - F 0) atTop (𝓝 (airyRay ω x)) := by
  have hpath : ∀ S : ℝ, ∫ s in (0 : ℝ)..S, airySaddleH x (s * ω) * ω = F (S * ω) - F 0 := by
    intro S
    have := integral_path_eq hF (differentiable_airySaddleH x).continuous
      (γ := fun s : ℝ => (s : ℂ) * ω) (γ' := fun _ => ω)
      (fun s => by simpa using ((hasDerivAt_id (s : ℂ)).mul_const ω).comp_ofReal)
      continuous_const 0 S
    simpa using this
  have h := (intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_airyMomentF 0 hω x)
    tendsto_id).const_mul ω
  rw [airyRay, airyMoment]
  refine h.congr fun S => ?_
  rw [← hpath, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  exact (airySaddleH_ray hω3 x s).symm

theorem re_airySaddle_exponent (u V x : ℝ) :
    (((u : ℂ) + V * I) ^ 3 / 3 - (x : ℂ) * ((u : ℂ) + V * I)).re =
      (u ^ 3 - 3 * u * V ^ 2) / 3 - x * u := by
  simp [pow_succ, sub_re, mul_re, mul_im, add_re, add_im]
  ring

/-- `‖h(u + iV)‖ ≤ e^{−(2/3)aS²}` for `a ≤ u ≤ S/2`, `V² = 3S²/4`, `x = a²`. -/
theorem norm_airySaddleH_horizontal {a S u V : ℝ} (ha : 0 < a) (hu : a ≤ u) (huS : u ≤ S / 2)
    (hV : V ^ 2 = 3 * S ^ 2 / 4) :
    ‖airySaddleH ((a ^ 2 : ℝ) : ℂ) (u + V * I)‖ ≤ Real.exp (-(2 / 3 * a * S ^ 2)) := by
  rw [airySaddleH, Complex.norm_exp, re_airySaddle_exponent]
  refine Real.exp_le_exp.2 ?_
  have hu0 : 0 < u := lt_of_lt_of_le ha hu
  have hS : 0 ≤ S := by linarith
  have h1 : u ^ 2 ≤ S ^ 2 / 4 := by nlinarith
  have h2 : u ^ 3 - 3 * u * V ^ 2 ≤ -(2 * u * S ^ 2) := by rw [hV]; nlinarith
  have h3 : -(2 * u * S ^ 2) ≤ -(2 * a * S ^ 2) := by nlinarith [sq_nonneg S]
  have h4 : 0 ≤ a ^ 2 * u := by positivity
  linarith

/-- The horizontal pieces: `‖F(S/2 + iV) − F(a + iV)‖ ≤ S e^{−(2/3)aS²}`. -/
theorem norm_airySaddle_horizontal {F : ℂ → ℂ} {a : ℝ} (ha : 0 < a)
    (hF : ∀ z, HasDerivAt F (airySaddleH ((a ^ 2 : ℝ) : ℂ) z) z) {S V : ℝ} (hS : 2 * a ≤ S)
    (hV : V ^ 2 = 3 * S ^ 2 / 4) :
    ‖F ((S / 2 : ℝ) + V * I) - F (a + V * I)‖ ≤ S * Real.exp (-(2 / 3 * a * S ^ 2)) := by
  have hpath := integral_path_eq hF (differentiable_airySaddleH _).continuous
    (γ := fun u : ℝ => (u : ℂ) + V * I) (γ' := fun _ => 1)
    (fun u => by simpa using ((hasDerivAt_id (u : ℂ)).add_const ((V : ℂ) * I)).comp_ofReal)
    continuous_const a (S / 2)
  simp only [mul_one] at hpath
  rw [← hpath]
  refine (norm_integral_le_of_norm_le_const (C := Real.exp (-(2 / 3 * a * S ^ 2)))
    fun u hu => ?_).trans ?_
  · rw [Set.uIoc_of_le (by linarith)] at hu
    exact norm_airySaddleH_horizontal ha hu.1.le hu.2 hV
  · rw [abs_of_nonneg (by linarith)]
    have := Real.exp_pos (-(2 / 3 * a * S ^ 2))
    nlinarith

/-- On the vertical line `t = a + is`: `t³/3 − a²t = −(2/3)a³ − as² − is³/3`. -/
theorem airySaddleH_vertical (a s : ℝ) :
    airySaddleH ((a ^ 2 : ℝ) : ℂ) (a + s * I) * I =
      I * (cexp (-(2 / 3 * (a : ℂ) ^ 3)) * (cexp (-(a : ℂ) * s ^ 2) * cexp (-((s : ℂ) ^ 3 / 3) * I))) := by
  rw [airySaddleH, ← Complex.exp_add, ← Complex.exp_add, mul_comm]
  congr 2
  push_cast
  linear_combination ((a : ℂ) * s ^ 2 + (s : ℂ) ^ 3 / 3 * I) * I_sq

/-! ### The integral `∫_0^∞ exp(−w t²) cos(t³/3) dt` -/

/-- The integrand `exp(−w t²) cos(t³/3)` of 9.5.7, with `w = z^{1/2}`. -/
noncomputable def airySaddleK (w : ℂ) (t : ℝ) : ℂ := cexp (-w * (t : ℂ) ^ 2) * Complex.cos ((t : ℂ) ^ 3 / 3)

/-- `∫_0^∞ exp(−w t²) cos(t³/3) dt`. -/
noncomputable def airySaddleI (w : ℂ) : ℂ := ∫ t in Ioi (0 : ℝ), airySaddleK w t

theorem continuous_airySaddleK (w : ℂ) : Continuous (airySaddleK w) := by
  unfold airySaddleK; fun_prop

theorem norm_airySaddleK_le {w : ℂ} {b : ℝ} (hb : b ≤ w.re) (t : ℝ) :
    ‖airySaddleK w t‖ ≤ Real.exp (-b * t ^ 2) := by
  rw [airySaddleK, norm_mul, Complex.norm_exp,
    show (t : ℂ) ^ 3 / 3 = ((t ^ 3 / 3 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cos, Complex.norm_real,
    Real.norm_eq_abs]
  have h1 := Real.abs_cos_le_one (t ^ 3 / 3)
  have h2 : (-w * (t : ℂ) ^ 2).re = -w.re * t ^ 2 := by
    rw [show (t : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) by push_cast; ring, mul_re, ofReal_re, ofReal_im]
    simp
  rw [h2]
  have : Real.exp (-w.re * t ^ 2) ≤ Real.exp (-b * t ^ 2) :=
    Real.exp_le_exp.2 (by nlinarith [sq_nonneg t])
  nlinarith [Real.exp_pos (-w.re * t ^ 2)]

theorem integrableOn_airySaddleK {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (airySaddleK w) (Ioi 0) := by
  refine ((integrable_exp_neg_mul_sq hw).integrableOn).mono'
    (continuous_airySaddleK w).aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => norm_airySaddleK_le le_rfl t

theorem hasDerivAt_airySaddleI {w₀ : ℂ} (hw : 0 < w₀.re) :
    HasDerivAt airySaddleI (∫ t in Ioi (0 : ℝ), -(t : ℂ) ^ 2 * airySaddleK w₀ t) w₀ := by
  set b := w₀.re / 2 with hb
  have hb0 : 0 < b := by positivity
  have hd : ∀ (w : ℂ) (t : ℝ), HasDerivAt (fun w => airySaddleK w t)
      (-(t : ℂ) ^ 2 * airySaddleK w t) w := by
    intro w t
    have h0 : HasDerivAt (fun v : ℂ => -v * (t : ℂ) ^ 2) (-1 * (t : ℂ) ^ 2) w :=
      ((hasDerivAt_id w).fun_neg).mul_const ((t : ℂ) ^ 2)
    have h := (h0.cexp).mul_const (Complex.cos ((t : ℂ) ^ 3 / 3))
    exact h.congr_deriv (by simp only [airySaddleK]; ring)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun w t => airySaddleK w t) (F' := fun w t => -(t : ℂ) ^ 2 * airySaddleK w t)
    (x₀ := w₀) (bound := fun t => t ^ (2 : ℝ) * Real.exp (-b * t ^ 2))
    (Metric.ball_mem_nhds w₀ hb0)
    (Eventually.of_forall fun w => (continuous_airySaddleK w).aestronglyMeasurable)
    (integrableOn_airySaddleK hw)
    ((by fun_prop : Continuous fun t : ℝ => -(t : ℂ) ^ 2).aestronglyMeasurable.mul
      (continuous_airySaddleK w₀).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht w hw' => by
      have ht0 : (0 : ℝ) < t := ht
      have hre : b ≤ w.re := by
        rw [Metric.mem_ball, dist_eq_norm] at hw'
        have := Complex.abs_re_le_norm (w - w₀)
        rw [sub_re] at this
        have := (abs_le.1 (this.trans hw'.le)).1
        linarith
      rw [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le,
        Real.rpow_two]
      exact mul_le_mul_of_nonneg_left (norm_airySaddleK_le hre t) (by positivity))
    (integrableOn_rpow_mul_exp_neg_mul_sq hb0 (by norm_num))
    (Eventually.of_forall fun t w _ => hd w t)
  exact key.2

/-- `ℜ z^{1/2} > 0` for `|ph z| < π`. -/
theorem re_cpow_half_pos_of_slitPlane {z : ℂ} (hz : z ∈ slitPlane) : 0 < (z ^ (1 / 2 : ℂ)).re := by
  have hz0 := slitPlane_ne_zero hz
  rw [cpow_def_of_ne_zero hz0, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
  · have := Complex.neg_pi_lt_arg z
    simp [Complex.log_im]
    linarith
  · have h1 := Complex.arg_le_pi z
    have h2 : z.arg ≠ π := (mem_slitPlane_iff_arg.1 hz).1
    have := lt_of_le_of_ne h1 h2
    simp [Complex.log_im]
    linarith

/-! ### The real case -/

theorem airySaddle_symm {a : ℝ} (Y : ℝ) :
    ∫ s in (-Y)..Y, cexp (-(a : ℂ) * s ^ 2) * cexp (-((s : ℂ) ^ 3 / 3) * I) =
      2 * ∫ s in (0 : ℝ)..Y, airySaddleK a s := by
  have hc : Continuous fun s : ℝ => cexp (-(a : ℂ) * s ^ 2) * cexp (-((s : ℂ) ^ 3 / 3) * I) := by
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have hc' : Continuous fun s : ℝ => cexp (-(a : ℂ) * s ^ 2) * cexp (((s : ℂ) ^ 3 / 3) * I) := by
    fun_prop
  have hneg : ∫ s in (-Y)..0, cexp (-(a : ℂ) * s ^ 2) * cexp (-((s : ℂ) ^ 3 / 3) * I) =
      ∫ s in (0 : ℝ)..Y, cexp (-(a : ℂ) * s ^ 2) * cexp (((s : ℂ) ^ 3 / 3) * I) := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := Y)
      (fun s : ℝ => cexp (-(a : ℂ) * s ^ 2) * cexp (-((s : ℂ) ^ 3 / 3) * I))
    rw [neg_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [ofReal_neg]
    congr 2 <;> ring
  rw [hneg, ← intervalIntegral.integral_add (hc'.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
  · refine intervalIntegral.integral_congr fun s _ => ?_
    rw [airySaddleK, Complex.cos]
    ring

/-- `S e^{−(2/3)aS²} → 0`. -/
theorem tendsto_mul_exp_neg_sq {a : ℝ} (ha : 0 < a) :
    Tendsto (fun S : ℝ => S * Real.exp (-(2 / 3 * a * S ^ 2))) atTop (𝓝 0) := by
  have hc : 0 < 2 / 3 * a := by positivity
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (2 / 3 * a) hc
  refine squeeze_zero' ((eventually_ge_atTop 0).mono fun S hS => by positivity)
    ((eventually_ge_atTop 1).mono fun S hS => ?_) h
  rw [Real.rpow_one]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by linarith)
  have : S ≤ S ^ 2 := by nlinarith
  nlinarith

/-- **9.5.7 for `z = a² > 0`**: `Ai(a²) = (e^{−(2/3)a³}/π) ∫_0^∞ e^{−at²} cos(t³/3) dt`. -/
theorem airyAi_saddle_real {a : ℝ} (ha : 0 < a) :
    airyAi ((a ^ 2 : ℝ) : ℂ) = cexp (-(2 / 3 * (a : ℂ) ^ 3)) / π * airySaddleI a := by
  obtain ⟨F, hF⟩ := (differentiable_airySaddleH ((a ^ 2 : ℝ) : ℂ)).isExactOn_univ
  have hF' : ∀ z, HasDerivAt F (airySaddleH ((a ^ 2 : ℝ) : ℂ) z) z := fun z => hF z (mem_univ z)
  obtain ⟨c2, c10⟩ := zeta12_pow_cube
  have hT := (tendsto_airyRay_primitive hF' (norm_zeta12_pow 2) c2).sub
    (tendsto_airyRay_primitive hF' (norm_zeta12_pow 10) c10)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hz2 : zeta12 ^ 2 = ((1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * I := by
    rw [zeta12_sq]; push_cast; ring
  have hz10 : zeta12 ^ 10 = ((1 / 2 : ℝ) : ℂ) + ((-(Real.sqrt 3 / 2) : ℝ) : ℂ) * I := by
    have := zeta12_ray_identities.2.2.1
    rw [show zeta12 ^ 10 = 1 - zeta12 ^ 2 by linear_combination this, hz2]
    push_cast; ring
  set Y : ℝ → ℝ := fun S => S * Real.sqrt 3 / 2 with hY
  have hYsq : ∀ S, Y S ^ 2 = 3 * S ^ 2 / 4 := fun S => by simp only [hY]; rw [div_pow, mul_pow, hs3]; ring
  have hYsq' : ∀ S, (-Y S) ^ 2 = 3 * S ^ 2 / 4 := fun S => by rw [neg_sq, hYsq]
  have hp1 : ∀ S : ℝ, (S : ℂ) * zeta12 ^ 2 = ((S / 2 : ℝ) : ℂ) + (Y S : ℂ) * I := fun S => by
    rw [hz2]; simp only [hY]; push_cast; ring
  have hp2 : ∀ S : ℝ, (S : ℂ) * zeta12 ^ 10 = ((S / 2 : ℝ) : ℂ) + ((-Y S : ℝ) : ℂ) * I :=
    fun S => by rw [hz10]; simp only [hY]; push_cast; ring
  -- the vertical piece
  have hvert : ∀ S : ℝ, F (a + Y S * I) - F (a + (-Y S : ℝ) * I) =
      I * cexp (-(2 / 3 * (a : ℂ) ^ 3)) * (2 * ∫ s in (0 : ℝ)..Y S, airySaddleK a s) := by
    intro S
    have h := integral_path_eq hF' (differentiable_airySaddleH _).continuous
      (γ := fun s : ℝ => (a : ℂ) + s * I) (γ' := fun _ => I)
      (fun s => by simpa using ((hasDerivAt_id (s : ℂ)).mul_const I).const_add (a : ℂ) |>.comp_ofReal)
      continuous_const (-Y S) (Y S)
    rw [← h, ← airySaddle_symm, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [airySaddleH_vertical]
    ring
  have hlimV : Tendsto (fun S : ℝ => F (a + Y S * I) - F (a + (-Y S : ℝ) * I)) atTop
      (𝓝 (I * cexp (-(2 / 3 * (a : ℂ) ^ 3)) * (2 * airySaddleI a))) := by
    have hYt : Tendsto Y atTop atTop := by
      simp only [hY]
      exact (tendsto_id.atTop_mul_const (by positivity)).atTop_div_const (by norm_num)
    have h := ((intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_airySaddleK (w := (a : ℂ)) (by simpa using ha)) hYt).const_mul 2).const_mul
      (I * cexp (-(2 / 3 * (a : ℂ) ^ 3)))
    rw [airySaddleI]
    exact h.congr fun S => (hvert S).symm
  have hE1 : Tendsto (fun S : ℝ => F ((S / 2 : ℝ) + Y S * I) - F (a + Y S * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_mul_exp_neg_sq ha)
    filter_upwards [eventually_ge_atTop (2 * a)] with S hS
    exact norm_airySaddle_horizontal ha hF' hS (hYsq S)
  have hE2 : Tendsto (fun S : ℝ => F ((S / 2 : ℝ) + (-Y S : ℝ) * I) -
      F (a + (-Y S : ℝ) * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_mul_exp_neg_sq ha)
    filter_upwards [eventually_ge_atTop (2 * a)] with S hS
    exact norm_airySaddle_horizontal ha hF' hS (hYsq' S)
  have hsum := (hE1.add hlimV).sub hE2
  rw [zero_add, sub_zero] at hsum
  have hT' : Tendsto (fun S : ℝ => F ((S / 2 : ℝ) + Y S * I) - F ((S / 2 : ℝ) + (-Y S : ℝ) * I))
      atTop (𝓝 (airyRay (zeta12 ^ 2) ((a ^ 2 : ℝ) : ℂ) - airyRay (zeta12 ^ 10) ((a ^ 2 : ℝ) : ℂ))) := by
    refine hT.congr fun S => ?_
    rw [hp1, hp2]; ring
  have heq := tendsto_nhds_unique hT' (hsum.congr fun S => by ring)
  rw [dlmf_9_5_4, airyOmega_eq.1, airyOmega_eq.2, heq]
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp

/-! ### 9.5.7 -/

/-- **DLMF 9.5.7**: `Ai(z) = (e^{−ζ}/π) ∫_0^∞ exp(−z^{1/2}t²) cos(t³/3) dt`, `|ph z| < π`,
`ζ = (2/3)z^{3/2}`. -/
theorem dlmf_9_5_7 {z : ℂ} (hz : z ∈ slitPlane) :
    airyAi z = cexp (-(2 / 3 * z ^ (3 / 2 : ℂ))) / π * airySaddleI (z ^ (1 / 2 : ℂ)) := by
  have hg : DifferentiableOn ℂ (fun z : ℂ => cexp (-(2 / 3 * z ^ (3 / 2 : ℂ))) / π *
      airySaddleI (z ^ (1 / 2 : ℂ))) slitPlane := by
    intro z hz
    have h1 : DifferentiableAt ℂ (fun z : ℂ => z ^ (1 / 2 : ℂ)) z :=
      differentiableAt_id.cpow_const hz
    have h2 : DifferentiableAt ℂ airySaddleI (z ^ (1 / 2 : ℂ)) :=
      (hasDerivAt_airySaddleI (re_cpow_half_pos_of_slitPlane hz)).differentiableAt
    have h3 : DifferentiableAt ℂ (fun z : ℂ => cexp (-(2 / 3 * z ^ (3 / 2 : ℂ))) / π) z :=
      (((differentiableAt_id.cpow_const hz).const_mul _).neg.cexp).div_const _
    exact (h3.mul (h2.comp z h1)).differentiableWithinAt
  have hEq := eqOn_of_eq_on_pos_reals
    (differentiable_airyAi.differentiableOn.analyticOnNhd isOpen_slitPlane)
    (hg.analyticOnNhd isOpen_slitPlane)
    (starConvex_one_slitPlane.isPathConnected (by simp [mem_slitPlane_iff])).isConnected.isPreconnected
    isOpen_slitPlane
    one_mem_slitPlane (fun x hx _ => ?_) hz
  · exact hEq
  · set a := Real.sqrt x with ha
    have ha0 : 0 < a := Real.sqrt_pos.2 hx
    have hx2 : a ^ 2 = x := Real.sq_sqrt hx.le
    have e1 : (x : ℂ) ^ (1 / 2 : ℂ) = a := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hx.le,
        ← Real.sqrt_eq_rpow]
    have e3 : (x : ℂ) ^ (3 / 2 : ℂ) = (a : ℂ) ^ 3 := by
      rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow hx.le, ← hx2,
        ← Real.rpow_natCast, ← Real.rpow_mul ha0.le]
      norm_num
    rw [e1, e3, ← hx2]
    exact airyAi_saddle_real ha0

end Azurite.DLMF
