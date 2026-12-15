/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section6
public import Azurite.Texts.DLMF.Chapter7.Section7Analytic

@[expose] public section

/-!
# §8.6(i): `Γ(a, z)` along the radial ray

`Γ(a, z)` (8.2.2) is the integral along the horizontal ray from `z`. 8.6.5 integrates along the
ray `z(1 + t)` instead: `Γ(a, z) = z^a e^{−z} L(a, z)`, `L(a, z) = ∫₀^∞ e^{−zt} (1 + t)^{a−1} dt`
(`incGammaRayIntegral`), for `ℜz > 0`.

* For a real `x > 0` this is the substitution `s = xt` (`incGammaUpper_ofReal_eq_ray`).
* `L(a, ·)` is holomorphic on `ℜz > 0` (`hasDerivAt_incGammaRayIntegral`, dominated
  differentiation with the bound `(1 + t)^{ℜa} e^{−ℜz₀ t/2}`), so the identity theorem
  (`eqOn_of_seq`) extends the real case to the half-plane.

8.6.7 is 8.6.5 with `1 + t = e^s` (`integral_comp_exp_Ioi`). 8.6.4 is in `Section6Stieltjes.lean`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-- The integral `L(a, z) = ∫₀^∞ e^{−zt} (1 + t)^{a−1} dt` of 8.6.5. -/
noncomputable def incGammaRayIntegral (a z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) * ((1 + t : ℝ) : ℂ) ^ (a - 1)

/-! ### The bound -/

theorem isBigO_one_add_rpow_mul_exp_neg_mul (q : ℝ) {b : ℝ} (hb : 0 < b) :
    (fun t : ℝ => (1 + t) ^ q * Real.exp (-(b * t))) =O[atTop]
      fun t => Real.exp (-(b / 2) * t) := by
  have h1 : (fun t : ℝ => (1 + t) ^ q) =o[atTop] fun t => Real.exp (b / 2 * (1 + t)) :=
    (isLittleO_rpow_exp_pos_mul_atTop q (half_pos hb)).comp_tendsto
      (tendsto_atTop_add_const_left _ 1 tendsto_id)
  have h2 := h1.isBigO.mul (Asymptotics.isBigO_refl (fun t : ℝ => Real.exp (-(b * t))) atTop)
  refine h2.trans ?_
  refine (Asymptotics.isBigO_const_mul_self (Real.exp (b / 2)) _ _).congr_left fun t => ?_
  rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem integrableOn_one_add_rpow_mul_exp_neg_mul (q : ℝ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => (1 + t) ^ q * Real.exp (-(b * t))) (Ioi 0) := by
  refine integrable_of_isBigO_exp_neg (half_pos hb) ?_
    (isBigO_one_add_rpow_mul_exp_neg_mul q hb)
  intro t ht
  have ht : (0 : ℝ) ≤ t := ht
  exact (((continuousAt_const.add continuousAt_id).rpow_const
    (Or.inl (show 1 + t ≠ 0 by positivity))).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousAt
    ).continuousWithinAt

theorem continuousOn_ray_integrand (a z : ℂ) :
    ContinuousOn (fun t : ℝ => cexp (-(z * t)) * ((1 + t : ℝ) : ℂ) ^ (a - 1)) (Ici 0) := by
  intro t ht
  have ht : (0 : ℝ) ≤ t := ht
  have hs : ((1 + t : ℝ) : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.2 (by linarith)
  have h1 : ContinuousAt (fun t : ℝ => ((1 + t : ℝ) : ℂ)) t := by fun_prop
  exact ((by fun_prop : Continuous fun t : ℝ => cexp (-(z * t))).continuousAt.mul
    (h1.cpow continuousAt_const hs)).continuousWithinAt

theorem norm_ray_cpow {a : ℂ} {t : ℝ} (ht : 0 ≤ t) :
    ‖((1 + t : ℝ) : ℂ) ^ (a - 1)‖ = (1 + t) ^ (a.re - 1) := by
  rw [norm_ofReal_cpow_of_pos (by linarith)]
  simp

/-! ### `L(a, ·)` is holomorphic on `ℜz > 0` -/

theorem hasDerivAt_incGammaRayIntegral (a : ℂ) {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    HasDerivAt (incGammaRayIntegral a)
      (∫ t in Ioi (0 : ℝ), -(t : ℂ) * cexp (-(z₀ * t)) * ((1 + t : ℝ) : ℂ) ^ (a - 1)) z₀ := by
  set c := z₀.re with hc
  set r := c / 2 with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  set F : ℂ → ℝ → ℂ := fun z t => cexp (-(z * t)) * ((1 + t : ℝ) : ℂ) ^ (a - 1) with hF
  set F' : ℂ → ℝ → ℂ := fun z t => -(t : ℂ) * cexp (-(z * t)) * ((1 + t : ℝ) : ℂ) ^ (a - 1)
    with hF'
  set bound : ℝ → ℝ := fun t => (1 + t) ^ (a.re - 1 + 1) * Real.exp (-(r * t)) with hbound
  have hre : ∀ z ∈ Metric.ball z₀ r, r ≤ z.re := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have := Complex.abs_re_le_norm (z - z₀)
    rw [sub_re] at this
    have := (abs_le.mp this).1
    rw [hr] at hz ⊢; linarith
  have hderiv : ∀ z : ℂ, ∀ t : ℝ, HasDerivAt (fun w => F w t) (F' z t) z := by
    intro z t
    have h := (((hasDerivAt_id z).mul_const (t : ℂ)).neg.cexp).mul_const
      (((1 + t : ℝ) : ℂ) ^ (a - 1))
    exact h.congr_deriv (by simp only [hF', id, Pi.neg_apply]; ring)
  have hbint : IntegrableOn bound (Ioi 0) :=
    integrableOn_one_add_rpow_mul_exp_neg_mul _ hr0
  have hmeas : ∀ z, AEStronglyMeasurable (F z) (volume.restrict (Ioi 0)) := fun z =>
    ((continuousOn_ray_integrand a z).mono Ioi_subset_Ici_self).aestronglyMeasurable
      measurableSet_Ioi
  have hmeas' : AEStronglyMeasurable (F' z₀) (volume.restrict (Ioi 0)) := by
    have h : ContinuousOn (F' z₀) (Ici 0) := by
      have := (continuous_ofReal.neg.continuousOn (s := Ici (0 : ℝ))).mul
        (continuousOn_ray_integrand a z₀)
      refine this.congr fun t _ => ?_
      simp only [hF', Pi.mul_apply, Pi.neg_apply]; ring
    exact (h.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hint0 : Integrable (F z₀) (volume.restrict (Ioi 0)) := by
    refine (integrableOn_one_add_rpow_mul_exp_neg_mul (a.re - 1) (b := c)
      (by rw [hc]; exact hz₀)).mono' (hmeas z₀)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
    simp only [hF, norm_mul, Complex.norm_exp, norm_ray_cpow ht0]
    rw [mul_comm]
    gcongr
    simp [hc, mul_re]
  have hbnd : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ z ∈ Metric.ball z₀ r, ‖F' z t‖ ≤ bound t := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht z hz => ?_
    have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
    have hz' := hre z hz
    simp only [hF', hbound, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht0, Complex.norm_exp, norm_ray_cpow ht0]
    rw [Real.rpow_add (by linarith), Real.rpow_one]
    have h1 : Real.exp (-(z * t)).re ≤ Real.exp (-(r * t)) := by
      refine Real.exp_le_exp.2 ?_
      simp only [neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
      nlinarith
    have h2 : (0 : ℝ) ≤ (1 + t) ^ (a.re - 1) := Real.rpow_nonneg (by linarith) _
    calc t * Real.exp (-(z * t)).re * (1 + t) ^ (a.re - 1)
        ≤ (1 + t) * Real.exp (-(r * t)) * (1 + t) ^ (a.re - 1) := by gcongr; linarith
      _ = (1 + t) ^ (a.re - 1) * (1 + t) * Real.exp (-(r * t)) := by ring
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := F) (F' := F') (bound := bound) (x₀ := z₀) (Metric.ball_mem_nhds z₀ hr0)
    (Eventually.of_forall hmeas) hint0 hmeas' hbnd hbint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ z _ => hderiv z t)
  exact hmain.2

theorem differentiableOn_incGammaRayIntegral (a : ℂ) :
    DifferentiableOn ℂ (incGammaRayIntegral a) {z | 0 < z.re} := fun _ hz =>
  (hasDerivAt_incGammaRayIntegral a hz).differentiableAt.differentiableWithinAt

/-! ### The real case -/

/-- **8.6.5 for a real `x > 0`**, by the substitution `s = xt`. -/
theorem incGammaUpper_ofReal_eq_ray (a : ℂ) {x : ℝ} (hx : 0 < x) :
    incGammaUpper a x = (x : ℂ) ^ a * cexp (-(x : ℂ)) * incGammaRayIntegral a x := by
  set G : ℝ → ℂ := fun s => ((x : ℂ) + s) ^ (a - 1) * cexp (-((x : ℂ) + s)) with hG
  have hsub := integral_comp_mul_left_Ioi G 0 hx
  rw [mul_zero] at hsub
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hpt : ∀ t ∈ Ioi (0 : ℝ), G (x * t) =
      (x : ℂ) ^ (a - 1) * cexp (-(x : ℂ)) *
        (cexp (-((x : ℂ) * t)) * ((1 + t : ℝ) : ℂ) ^ (a - 1)) := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
    rw [hG]
    dsimp only
    rw [show (x : ℂ) + ((x * t : ℝ) : ℂ) = ((x : ℝ) : ℂ) * ((1 + t : ℝ) : ℂ) by push_cast; ring,
      mul_cpow_ofReal_nonneg hx.le (by linarith), show -((x : ℂ) * ((1 + t : ℝ) : ℂ)) =
        -(x : ℂ) + -((x : ℂ) * t) by push_cast; ring, Complex.exp_add]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul] at hsub
  have hval : incGammaUpper a x = ∫ s in Ioi (0 : ℝ), G s := rfl
  rw [hval, show (∫ s in Ioi (0 : ℝ), G s) = (x : ℂ) * ((x : ℝ)⁻¹ • ∫ s in Ioi (0 : ℝ), G s) by
    rw [Complex.real_smul, ← mul_assoc, ofReal_inv, mul_inv_cancel₀ hx0, one_mul], ← hsub,
    incGammaRayIntegral]
  have hpow : (x : ℂ) * (x : ℂ) ^ (a - 1) = (x : ℂ) ^ a := by
    conv_rhs => rw [show a = (a - 1) + 1 by ring, cpow_add _ _ hx0, cpow_one]
    ring
  rw [← hpow]
  ring

/-! ### 8.6.5 and 8.6.7 -/

/-- `Γ(a, z) = z^a e^{−z} L(a, z)` for `ℜz > 0`. -/
theorem incGammaUpper_eq_ray (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    incGammaUpper a z = z ^ a * cexp (-z) * incGammaRayIntegral a z := by
  have hf : DifferentiableOn ℂ (incGammaUpper a) {z | 0 < z.re} := fun w hw =>
    ((hasDerivAt_incGammaUpper a (mem_slitPlane_iff.2 (Or.inl hw))).differentiableAt
      ).differentiableWithinAt
  have hg : DifferentiableOn ℂ (fun w => w ^ a * cexp (-w) * incGammaRayIntegral a w)
      {z | 0 < z.re} := by
    intro w hw
    have hs : w ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl hw)
    exact (((differentiableAt_id.cpow (differentiableAt_const a) hs).mul
      (differentiableAt_id.neg.cexp)).mul
      (hasDerivAt_incGammaRayIntegral a hw).differentiableAt).differentiableWithinAt
  refine eqOn_of_seq isOpen_re_pos isPreconnected_re_pos hf hg (z₀ := 1) (by simp)
    tendsto_one_add_inv_succ one_add_inv_succ_ne_one (fun n => ?_) hz
  exact incGammaUpper_ofReal_eq_ray a (one_add_inv_succ_pos n)

/-- **DLMF 8.6.5**: `Γ(a, z) = z^a e^{−z} ∫₀^∞ e^{−zt}/(1 + t)^{1−a} dt`, `ℜz > 0`. -/
theorem dlmf_8_6_5 (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    incGammaUpper a z =
      z ^ a * cexp (-z) * ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) / ((1 + t : ℝ) : ℂ) ^ (1 - a) := by
  rw [incGammaUpper_eq_ray a hz, incGammaRayIntegral]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [div_eq_mul_inv, ← cpow_neg, neg_sub]

/-- `e^{−z} L(a, z) = ∫₀^∞ exp(at − z e^t) dt` (`1 + t = e^s`). -/
theorem exp_mul_incGammaRayIntegral (a z : ℂ) :
    cexp (-z) * incGammaRayIntegral a z =
      ∫ s in Ioi (0 : ℝ), cexp (a * s - z * Real.exp s) := by
  set g : ℝ → ℂ := fun y => (y : ℂ) ^ (a - 1) * cexp (-(z * y)) with hg
  have h1 := integral_comp_exp_Ioi g 0
  rw [Real.exp_zero] at h1
  have h2 : ∀ s ∈ Ioi (0 : ℝ), Real.exp s • g (Real.exp s) = cexp (a * s - z * Real.exp s) := by
    intro s _
    rw [hg]
    dsimp only
    rw [Complex.real_smul, cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos s).ne'),
      ← Complex.ofReal_log (Real.exp_pos s).le, Real.log_exp, Complex.ofReal_exp,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h2] at h1
  rw [h1]
  -- shift `y = 1 + t`
  have h3 : (∫ y in Ioi (1 : ℝ), g y) = ∫ t in Ioi (0 : ℝ), g (t + 1) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self _ (1 : ℝ)]
    congr 1
    funext t
    by_cases ht : 0 < t
    · rw [indicator_of_mem (show t + 1 ∈ Ioi (1 : ℝ) by simp [ht]),
        indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht)]
    · rw [indicator_of_notMem (show t + 1 ∉ Ioi (1 : ℝ) by simpa using ht),
        indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht)]
  rw [h3, incGammaRayIntegral, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [hg]
  dsimp only
  rw [show ((t + 1 : ℝ) : ℂ) = ((1 + t : ℝ) : ℂ) by push_cast; ring,
    show -(z * ((1 + t : ℝ) : ℂ)) = -z + -(z * t) by push_cast; ring, Complex.exp_add]
  ring

/-- **DLMF 8.6.7**: `Γ(a, z) = z^a ∫₀^∞ exp(at − z e^t) dt`, `ℜz > 0`. -/
theorem dlmf_8_6_7 (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    incGammaUpper a z = z ^ a * ∫ s in Ioi (0 : ℝ), cexp (a * s - z * Real.exp s) := by
  rw [incGammaUpper_eq_ray a hz, ← exp_mul_incGammaRayIntegral]
  ring

end Azurite.DLMF
