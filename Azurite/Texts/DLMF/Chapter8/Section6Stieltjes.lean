/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section6Ray

@[expose] public section

/-!
# §8.6(i): `Γ(a, z)` as a Stieltjes-type integral (8.6.4)

`M(a, z) = ∫₀^∞ t^{−a} e^{−t}/(z + t) dt` (`incGammaStieltjes`), `ℜa < 1`.

* For a real `x > 0`, `1/(x + t) = ∫₀^∞ e^{−(x+t)u} du` and Fubini give
  `M(a, x) = Γ(1 − a) L(a, x)` (`incGammaStieltjes_ofReal`). With 8.6.5 this is 8.6.4 at `x`.
* `M(a, ·)` is holomorphic on `ℂ ∖ (−∞, 0]` (`hasDerivAt_incGammaStieltjes`): near `z₀`,
  `|z + t| ≥ r > 0` (`slit_shift`), so `t^{−ℜa} e^{−t}/r²` dominates the derivative.
* The identity theorem on the slit plane gives 8.6.4 for every `z ∉ (−∞, 0]`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-- The integral `M(a, z) = ∫₀^∞ t^{−a} e^{−t}/(z + t) dt` of 8.6.4. -/
noncomputable def incGammaStieltjes (a z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-a) * cexp (-(t : ℂ)) / (z + t)

theorem integrableOn_rpow_neg_mul_exp {a : ℂ} (ha : a.re < 1) :
    IntegrableOn (fun t : ℝ => t ^ (-a.re) * Real.exp (-t)) (Ioi 0) := by
  have := Real.GammaIntegral_convergent (s := 1 - a.re) (by linarith)
  refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
  rw [mul_comm, show 1 - a.re - 1 = -a.re by ring]

theorem norm_ofReal_cpow_neg {a : ℂ} {t : ℝ} (ht : 0 < t) : ‖(t : ℂ) ^ (-a)‖ = t ^ (-a.re) := by
  rw [norm_ofReal_cpow_of_pos ht, neg_re]

theorem continuousAt_ofReal_cpow {t : ℝ} (ht : 0 < t) (b : ℂ) :
    ContinuousAt (fun s : ℝ => (s : ℂ) ^ b) t :=
  continuous_ofReal.continuousAt.cpow continuousAt_const (ofReal_mem_slitPlane.2 ht)

/-! ### Holomorphy on the slit plane -/

theorem hasDerivAt_incGammaStieltjes {a : ℂ} (ha : a.re < 1) {z₀ : ℂ} (hz₀ : z₀ ∈ slitPlane) :
    HasDerivAt (incGammaStieltjes a)
      (∫ t in Ioi (0 : ℝ), -((t : ℂ) ^ (-a) * cexp (-(t : ℂ)) / (z₀ + t) ^ 2)) z₀ := by
  have hc := slitScale_pos hz₀
  set r := slitScale z₀ / 2 with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  set F : ℂ → ℝ → ℂ := fun z t => (t : ℂ) ^ (-a) * cexp (-(t : ℂ)) / (z + t) with hF
  set F' : ℂ → ℝ → ℂ := fun z t => -((t : ℂ) ^ (-a) * cexp (-(t : ℂ)) / (z + t) ^ 2) with hF'
  set bound : ℝ → ℝ := fun t => t ^ (-a.re) * Real.exp (-t) / r ^ 2 with hbound
  have hshift : ∀ z ∈ Metric.ball z₀ r, ∀ t : ℝ, 0 ≤ t → z + t ≠ 0 ∧ r ≤ ‖z + t‖ :=
    fun z hz t ht => ⟨slitPlane_ne_zero (slit_shift hz₀ hz ht).1, (slit_shift hz₀ hz ht).2⟩
  have hderiv : ∀ z ∈ Metric.ball z₀ r, ∀ t : ℝ, 0 < t →
      HasDerivAt (fun w => F w t) (F' z t) z := by
    intro z hz t ht
    have hne := (hshift z hz t ht.le).1
    have h := (((hasDerivAt_id z).add_const (t : ℂ)).inv hne).const_mul
      ((t : ℂ) ^ (-a) * cexp (-(t : ℂ)))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    · simp only [hF', id]; ring
    · simp only [hF, id, div_eq_mul_inv, Pi.inv_apply]
  have hcont : ∀ z ∈ Metric.ball z₀ r, ContinuousOn (F z) (Ioi 0) := by
    intro z hz t ht
    have hne := (hshift z hz t (le_of_lt ht)).1
    refine ((continuousAt_ofReal_cpow ht (-a)).mul (by fun_prop :
      Continuous fun s : ℝ => cexp (-(s : ℂ))).continuousAt |>.div
      (by fun_prop : Continuous fun s : ℝ => z + (s : ℂ)).continuousAt hne).continuousWithinAt
  have hmeas : ∀ z ∈ Metric.ball z₀ r, AEStronglyMeasurable (F z) (volume.restrict (Ioi 0)) :=
    fun z hz => (hcont z hz).aestronglyMeasurable measurableSet_Ioi
  have hz0b : z₀ ∈ Metric.ball z₀ r := Metric.mem_ball_self hr0
  have hmeas' : AEStronglyMeasurable (F' z₀) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
    have hne := (hshift z₀ hz0b t (le_of_lt ht)).1
    exact (((continuousAt_ofReal_cpow ht (-a)).mul (by fun_prop :
      Continuous fun s : ℝ => cexp (-(s : ℂ))).continuousAt).div
      ((by fun_prop : Continuous fun s : ℝ => (z₀ + (s : ℂ)) ^ 2).continuousAt)
      (pow_ne_zero 2 hne)).neg.continuousWithinAt
  have hnormF : ∀ z ∈ Metric.ball z₀ r, ∀ t : ℝ, 0 < t →
      ‖(t : ℂ) ^ (-a) * cexp (-(t : ℂ))‖ = t ^ (-a.re) * Real.exp (-t) := by
    intro z _ t ht
    rw [norm_mul, norm_ofReal_cpow_neg ht, Complex.norm_exp]
    simp
  have hint0 : Integrable (F z₀) (volume.restrict (Ioi 0)) := by
    refine ((integrableOn_rpow_neg_mul_exp ha).div_const r).mono' (hmeas z₀ hz0b)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_)
    have hs := hshift z₀ hz0b t (le_of_lt ht)
    simp only [hF, norm_div, hnormF z₀ hz0b t ht]
    exact div_le_div_of_nonneg_left
      (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le) hr0 hs.2
  have hbnd : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ z ∈ Metric.ball z₀ r, ‖F' z t‖ ≤ bound t := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht z hz => ?_
    have hs := hshift z hz t (le_of_lt ht)
    simp only [hF', hbound, norm_neg, norm_div, norm_pow, hnormF z hz t ht]
    exact div_le_div_of_nonneg_left
      (mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le) (by positivity)
      (pow_le_pow_left₀ hr0.le hs.2 2)
  have hbint : IntegrableOn bound (Ioi 0) := (integrableOn_rpow_neg_mul_exp ha).div_const _
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := F) (F' := F') (bound := bound) (x₀ := z₀) (Metric.ball_mem_nhds z₀ hr0)
    (eventually_of_mem (Metric.ball_mem_nhds z₀ hr0) hmeas) hint0 hmeas' hbnd hbint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht z hz => hderiv z hz t ht)
  exact hmain.2

/-! ### The real case: Fubini -/

/-- `M(a, x) = Γ(1 − a) L(a, x)` for a real `x > 0`, `ℜa < 1`. -/
theorem incGammaStieltjes_ofReal {a : ℂ} (ha : a.re < 1) {x : ℝ} (hx : 0 < x) :
    incGammaStieltjes a x = Gamma (1 - a) * incGammaRayIntegral a x := by
  set f : ℝ → ℝ → ℂ := fun t u =>
    (t : ℂ) ^ (-a) * cexp (-(t : ℂ)) * cexp (-((x + t : ℝ) : ℂ) * u) with hf
  set μ : Measure ℝ := volume.restrict (Ioi 0) with hμ
  -- the inner integral over `u`
  have hinner : ∀ t ∈ Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), f t u =
      (t : ℂ) ^ (-a) * cexp (-(t : ℂ)) / ((x : ℂ) + t) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have hre : (-((x + t : ℝ) : ℂ)).re < 0 := by simp; linarith
    have hne : ((x + t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : x + t ≠ 0)
    rw [hf]
    dsimp only
    rw [integral_const_mul, integral_exp_mul_complex_Ioi hre 0]
    simp only [ofReal_zero, mul_zero, Complex.exp_zero]
    push_cast
    field_simp
  -- integrability on the product
  have hcont : ContinuousOn (Function.uncurry f) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
    intro p hp
    have hp1 : (0 : ℝ) < p.1 := hp.1
    have h1 : ContinuousAt (fun q : ℝ × ℝ => ((q.1 : ℝ) : ℂ) ^ (-a)) p :=
      (continuous_ofReal.comp continuous_fst).continuousAt.cpow continuousAt_const
        (ofReal_mem_slitPlane.2 hp1)
    refine (h1.mul (by fun_prop : Continuous fun q : ℝ × ℝ =>
      cexp (-((q.1 : ℝ) : ℂ)) * cexp (-((x + q.1 : ℝ) : ℂ) * q.2)).continuousAt
      |>.congr (Eventually.of_forall fun q => ?_)).continuousWithinAt
    simp only [hf, Function.uncurry, Pi.mul_apply]; ring
  have hmeas : AEStronglyMeasurable (Function.uncurry f) (μ.prod μ) := by
    rw [hμ, Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
  have hnorm : ∀ t ∈ Ioi (0 : ℝ), ∀ u : ℝ, ‖f t u‖ =
      t ^ (-a.re) * Real.exp (-t) * Real.exp (-(x + t) * u) := by
    intro t ht u
    simp only [hf, norm_mul, norm_ofReal_cpow_neg (show (0 : ℝ) < t from ht), Complex.norm_exp]
    simp
  have hprod : Integrable (Function.uncurry f) (μ.prod μ) := by
    rw [integrable_prod_iff hmeas]
    refine ⟨ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_, ?_⟩
    · have hre : (-((x + t : ℝ) : ℂ)).re < 0 := by
        simp; linarith [show (0 : ℝ) < t from ht]
      show Integrable (fun u => f t u) (volume.restrict (Ioi 0))
      simp only [hf]
      exact (integrableOn_exp_mul_complex_Ioi hre 0).const_mul _
    · have hval : ∀ t ∈ Ioi (0 : ℝ), ∫ u, ‖Function.uncurry f (t, u)‖ ∂μ =
          t ^ (-a.re) * Real.exp (-t) / (x + t) := by
        intro t ht
        have ht0 : (0 : ℝ) < t := ht
        simp only [Function.uncurry]
        rw [hμ, setIntegral_congr_fun measurableSet_Ioi (fun u _ => hnorm t ht u),
          integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
        simp only [mul_zero, Real.exp_zero]
        field_simp
      refine ((integrableOn_rpow_neg_mul_exp ha).div_const x).mono' ?_ ?_
      · exact (hmeas.norm.integral_prod_right')
      · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
        have ht0 : (0 : ℝ) < t := ht
        rw [hval t ht, Real.norm_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_left (by positivity) hx (by linarith)
  -- assemble
  have hstep1 : incGammaStieltjes a x = ∫ t, ∫ u, f t u ∂μ ∂μ := by
    rw [incGammaStieltjes, hμ]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => (hinner t ht).symm
  rw [hstep1, integral_integral_swap hprod, incGammaRayIntegral, ← integral_const_mul, hμ]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu0 : (0 : ℝ) < u := hu
  have hr : (0 : ℝ) < 1 + u := by linarith
  have h1a : 0 < (1 - a).re := by simp; linarith
  have hpt : ∀ t : ℝ, f t u = cexp (-((x : ℂ) * u)) *
      ((t : ℂ) ^ ((1 - a) - 1) * cexp (-(((1 + u : ℝ) : ℂ) * t))) := by
    intro t
    rw [hf]
    dsimp only
    rw [show (1 - a) - 1 = -a by ring, mul_assoc, ← Complex.exp_add, mul_left_comm,
      ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp only [hpt]
  rw [integral_const_mul, integral_cpow_mul_exp_neg_mul_Ioi h1a hr, one_div,
    inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hr.le]; exact Real.pi_ne_zero.symm),
    ← cpow_neg, neg_sub]
  ring

/-! ### 8.6.4 -/

/-- **DLMF 8.6.4**: `Γ(a, z) = (z^a e^{−z}/Γ(1 − a)) ∫₀^∞ t^{−a} e^{−t}/(z + t) dt`,
`|ph z| < π`, `ℜa < 1`. -/
theorem dlmf_8_6_4 {a : ℂ} (ha : a.re < 1) {z : ℂ} (hz : z ∈ slitPlane) :
    incGammaUpper a z = z ^ a * cexp (-z) / Gamma (1 - a) *
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-a) * cexp (-(t : ℂ)) / (z + t) := by
  have hG : Gamma (1 - a) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hf : DifferentiableOn ℂ (incGammaUpper a) slitPlane := fun w hw =>
    ((hasDerivAt_incGammaUpper a hw).differentiableAt).differentiableWithinAt
  have hg : DifferentiableOn ℂ
      (fun w => w ^ a * cexp (-w) / Gamma (1 - a) * incGammaStieltjes a w) slitPlane := by
    intro w hw
    exact ((((differentiableAt_id.cpow (differentiableAt_const a) hw).mul
      (differentiableAt_id.neg.cexp)).div_const _).mul
      (hasDerivAt_incGammaStieltjes ha hw).differentiableAt).differentiableWithinAt
  refine eqOn_of_seq isOpen_slitPlane isPreconnected_slitPlane hf hg (z₀ := 1)
    (mem_slitPlane_iff.2 (Or.inl (by simp))) tendsto_one_add_inv_succ one_add_inv_succ_ne_one
    (fun n => ?_) hz
  have hx := one_add_inv_succ_pos n
  rw [incGammaStieltjes_ofReal ha hx, incGammaUpper_ofReal_eq_ray a hx]
  field_simp

end Azurite.DLMF
