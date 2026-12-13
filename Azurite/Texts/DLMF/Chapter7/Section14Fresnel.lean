/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section14Erfc

@[expose] public section

/-!
# §7.14(ii): Laplace transforms of the Fresnel integrals

* **7.14.5–7.14.6** (`dlmf_7_14_5`, `dlmf_7_14_6`): integrate by parts. A rescaling
  `t = √(2/π)s` turns `∫ e^{−at} cos(πt²/2) dt` into 7.7.15 (resp. 7.7.16 for `sin`).
* **7.14.7–7.14.8** (`dlmf_7_14_7`, `dlmf_7_14_8`): substitute `t = u²`, integrate by parts and
  evaluate complex Gaussian integrals. This gives `(1/(2√2 a))(1/√(a − i) ± 1/√(a + i))` (DLMF's
  note: `1/(a√(2(a ∓ i)))` for `C ± iS`). The algebra `√(a+i)√(a−i) = √(a²+1)`,
  `√(a+i) + √(a−i) = √2 (√(a²+1) + a)^{1/2}` and `(√(a²+1) − a)^{1/2} = (√(a²+1) + a)^{−1/2}`
  (`fres_branch`) brings this to DLMF's form.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- A continuous function with a limit at `∞` is bounded on `[0, ∞)`. -/
theorem bounded_Ici_of_tendsto {f : ℝ → ℂ} {L : ℂ} (hf : Continuous f)
    (hl : Tendsto f atTop (𝓝 L)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 0 ≤ x → ‖f x‖ ≤ M := by
  obtain ⟨X, hX⟩ := eventually_atTop.1 (hl.eventually (Metric.closedBall_mem_nhds L one_pos))
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := X)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max (max M₁ (‖L‖ + 1)) 0, le_max_right _ _, fun x hx => ?_⟩
  rcases le_or_gt x X with h | h
  · exact (hM₁ x ⟨hx, h⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  · have h1 := hX x h.le
    rw [dist_eq_norm] at h1
    have : ‖f x‖ ≤ ‖L‖ + 1 := by
      have := norm_sub_norm_le (f x) L; linarith
    exact this.trans ((le_max_right _ _).trans (le_max_left _ _))

theorem continuous_fresnelC_ofReal : Continuous fun t : ℝ => fresnelC t :=
  differentiable_fresnelC.continuous.comp continuous_ofReal

theorem continuous_fresnelS_ofReal : Continuous fun t : ℝ => fresnelS t :=
  differentiable_fresnelS.continuous.comp continuous_ofReal

theorem fresnelC_zero' : fresnelC 0 = 0 := by simp [fresnelC]

theorem fresnelS_zero' : fresnelS 0 = 0 := by simp [fresnelS]

/-- **Laplace integration by parts** for a bounded `u`:
`∫ e^{−at} u = u(0)/a + (1/a)∫ e^{−at} u′`. -/
theorem laplace_ibp_bounded {u u' : ℝ → ℂ} {a : ℂ} {M : ℝ} (ha : 0 < a.re) (hu : Continuous u)
    (hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt u (u' t) t) (hM : ∀ t : ℝ, 0 ≤ t → ‖u t‖ ≤ M)
    (hu' : IntegrableOn (fun t : ℝ => cexp (-a * t) * u' t) (Ioi 0)) :
    ∫ t in Ioi (0 : ℝ), cexp (-a * t) * u t =
      u 0 / a + 1 / a * ∫ t in Ioi (0 : ℝ), cexp (-a * t) * u' t := by
  have ha0 : a ≠ 0 := fun h => by rw [h, zero_re] at ha; exact lt_irrefl _ ha
  have hv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => -(1 / a) * cexp (-a * t))
      (cexp (-a * t)) t := fun t _ => by
    refine ((hasDerivAt_ofReal_mul (-a) t).cexp.const_mul (-(1 / a))).congr_deriv ?_
    field_simp
  have hbd : ∀ t ∈ Ioi (0 : ℝ), ‖u t * cexp (-a * t)‖ ≤ M * Real.exp (-a.re * t) := by
    intro t ht
    rw [norm_mul, Complex.norm_exp]
    have : (-a * (t : ℂ)).re = -a.re * t := by simp
    rw [this]
    exact mul_le_mul_of_nonneg_right (hM t (le_of_lt ht)) (Real.exp_pos _).le
  have hi1 : IntegrableOn (u * fun t : ℝ => cexp (-a * t)) (Ioi 0) :=
    integrableOn_Ioi_of_le_exp ha (hu.continuousOn.mul (Continuous.continuousOn (by fun_prop)))
      hbd
  have hi2 : IntegrableOn (u' * fun t : ℝ => -(1 / a) * cexp (-a * t)) (Ioi 0) := by
    exact IntegrableOn.congr_fun (hu'.const_mul (-(1 / a)))
      (fun t _ => by simp only [Pi.mul_apply]; ring) measurableSet_Ioi
  have hcont : Continuous fun t : ℝ => u t * (-(1 / a) * cexp (-a * t)) := by fun_prop
  have h0 : Tendsto (u * fun t : ℝ => -(1 / a) * cexp (-a * t)) (𝓝[>] 0)
      (𝓝 (u 0 * (-(1 / a) * cexp (-a * (0 : ℝ))))) :=
    (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hinf : Tendsto (u * fun t : ℝ => -(1 / a) * cexp (-a * t)) atTop (𝓝 0) := by
    have hlim := (tendsto_exp_neg_mul_atTop ha).const_mul (M * ‖1 / a‖)
    rw [mul_zero] at hlim
    refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun t ht => ?_) hlim
    simp only [Pi.mul_apply]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_exp]
    have : (-a * (t : ℂ)).re = -a.re * t := by simp
    rw [this]
    calc ‖u t‖ * (‖1 / a‖ * Real.exp (-a.re * t)) ≤ M * (‖1 / a‖ * Real.exp (-a.re * t)) := by
          gcongr; exact hM t ht
      _ = M * ‖1 / a‖ * Real.exp (-a.re * t) := by ring
  have h := integral_Ioi_mul_deriv_eq_deriv_mul hd hv hi1 hi2 h0 hinf
  have e1 : ∫ t in Ioi (0 : ℝ), cexp (-a * t) * u t = ∫ t in Ioi (0 : ℝ), u t * cexp (-a * t) := by
    congr 1; funext t; ring
  have e2 : ∫ t in Ioi (0 : ℝ), u' t * (-(1 / a) * cexp (-a * t)) =
      -(1 / a) * ∫ t in Ioi (0 : ℝ), cexp (-a * t) * u' t := by
    rw [← integral_const_mul]; congr 1; funext t; ring
  rw [e1, h, e2]
  simp
  field_simp

/-- `√(2/π)·√(π/2) = 1` and `√(2/π)/√(2π) = 1/π`. -/
theorem sqrt_two_div_pi_facts : √(2 / π) * √(π / 2) = 1 ∧ √(2 / π) / √(2 * π) = 1 / π ∧
    π * √(2 / π) ^ 2 / 2 = 1 := by
  have hπ := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.sqrt_mul (by positivity), show 2 / π * (π / 2) = 1 by field_simp, Real.sqrt_one]
  · rw [← Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ 2 * π),
      show 2 / π / (2 * π) = (1 / π) ^ 2 by field_simp, Real.sqrt_sq (by positivity)]
  · rw [Real.sq_sqrt (by positivity)]; field_simp

/-- `∫_0^∞ e^{−at} cos(πt²/2) dt = f(a/π)` and the `sin`/`g` analogue (7.7.15–7.7.16 rescaled). -/
theorem laplace_cos_sin_half_sq {a : ℂ} (ha : 0 < a.re) :
    ∫ t in Ioi (0 : ℝ), cexp (-a * t) * Complex.cos (π / 2 * (t : ℂ) ^ 2) = fresnelAuxF (a / π) ∧
      ∫ t in Ioi (0 : ℝ), cexp (-a * t) * Complex.sin (π / 2 * (t : ℂ) ^ 2) =
        fresnelAuxG (a / π) := by
  have hπ := Real.pi_pos
  obtain ⟨f1, f2, f3⟩ := sqrt_two_div_pi_facts
  set l := √(2 / π) with hl
  have hl0 : 0 < l := Real.sqrt_pos.2 (by positivity)
  have hal : 0 < (a * (l : ℂ)).re := by rw [re_mul_ofReal]; positivity
  have harg : a * (l : ℂ) / ((√(2 * π) : ℝ) : ℂ) = a / π := by
    rw [mul_div_assoc, ← ofReal_div, f2]; push_cast; ring
  have hsc : ∀ t : ℝ, (π : ℂ) / 2 * ((l * t : ℝ) : ℂ) ^ 2 = ((t ^ 2 : ℝ) : ℂ) := fun t => by
    have : ((π * l ^ 2 / 2 : ℝ) : ℂ) = 1 := by rw [f3]; simp
    push_cast at this ⊢
    linear_combination (t : ℂ) ^ 2 * this
  constructor
  · have h := integral_comp_mul_left_Ioi
      (fun t : ℝ => cexp (-a * t) * Complex.cos (π / 2 * (t : ℂ) ^ 2)) 0 hl0
    rw [mul_zero] at h
    have e : ∫ t in Ioi (0 : ℝ), cexp (-a * t) * Complex.cos (π / 2 * (t : ℂ) ^ 2) =
        l • ∫ t in Ioi (0 : ℝ), cexp (-a * ((l * t : ℝ) : ℂ)) *
          Complex.cos (π / 2 * ((l * t : ℝ) : ℂ) ^ 2) := by
      rw [h, smul_smul, mul_inv_cancel₀ hl0.ne', one_smul]
    rw [e]
    have e3 : (fun t : ℝ => cexp (-a * ((l * t : ℝ) : ℂ)) *
        Complex.cos (π / 2 * ((l * t : ℝ) : ℂ) ^ 2)) =
        fun t : ℝ => cexp (-(a * l) * t) * (Real.cos (t ^ 2) : ℂ) := by
      funext t
      rw [hsc, ← ofReal_cos]
      congr 2
      push_cast; ring
    rw [e3, dlmf_7_7_15 hal, harg, Complex.real_smul, ← mul_assoc, ← ofReal_mul, f1, ofReal_one,
      one_mul]
  · have h := integral_comp_mul_left_Ioi
      (fun t : ℝ => cexp (-a * t) * Complex.sin (π / 2 * (t : ℂ) ^ 2)) 0 hl0
    rw [mul_zero] at h
    have e : ∫ t in Ioi (0 : ℝ), cexp (-a * t) * Complex.sin (π / 2 * (t : ℂ) ^ 2) =
        l • ∫ t in Ioi (0 : ℝ), cexp (-a * ((l * t : ℝ) : ℂ)) *
          Complex.sin (π / 2 * ((l * t : ℝ) : ℂ) ^ 2) := by
      rw [h, smul_smul, mul_inv_cancel₀ hl0.ne', one_smul]
    rw [e]
    have e3 : (fun t : ℝ => cexp (-a * ((l * t : ℝ) : ℂ)) *
        Complex.sin (π / 2 * ((l * t : ℝ) : ℂ) ^ 2)) =
        fun t : ℝ => cexp (-(a * l) * t) * (Real.sin (t ^ 2) : ℂ) := by
      funext t
      rw [hsc, ← ofReal_sin]
      congr 2
      push_cast; ring
    rw [e3, dlmf_7_7_16 hal, harg, Complex.real_smul, ← mul_assoc, ← ofReal_mul, f1, ofReal_one,
      one_mul]

theorem norm_cos_ofReal_le (x : ℝ) : ‖Complex.cos (x : ℂ)‖ ≤ 1 := by
  rw [← ofReal_cos, Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one x

theorem norm_sin_ofReal_le (x : ℝ) : ‖Complex.sin (x : ℂ)‖ ≤ 1 := by
  rw [← ofReal_sin, Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one x

theorem integrableOn_exp_mul_bounded {g : ℝ → ℂ} {a : ℂ} (ha : 0 < a.re) (hg : Continuous g)
    (hb : ∀ t, ‖g t‖ ≤ 1) : IntegrableOn (fun t : ℝ => cexp (-a * t) * g t) (Ioi 0) := by
  refine integrableOn_Ioi_of_le_exp (C := 1) ha (Continuous.continuousOn (by fun_prop))
    fun t _ => ?_
  rw [norm_mul, Complex.norm_exp]
  have : (-a * (t : ℂ)).re = -a.re * t := by simp
  rw [this, one_mul]
  calc Real.exp (-a.re * t) * ‖g t‖ ≤ Real.exp (-a.re * t) * 1 := by gcongr; exact hb t
    _ = _ := mul_one _

/-- **DLMF 7.14.5**: `∫_0^∞ e^{−at} C(t) dt = (1/a) f(a/π)`, `ℜa > 0`. -/
theorem dlmf_7_14_5 {a : ℂ} (ha : 0 < a.re) :
    ∫ t in Ioi (0 : ℝ), cexp (-a * t) * fresnelC t = 1 / a * fresnelAuxF (a / π) := by
  obtain ⟨M, -, hM⟩ := bounded_Ici_of_tendsto continuous_fresnelC_ofReal dlmf_7_2_9_C
  have hc : ∀ t : ℝ, ‖Complex.cos (π / 2 * (t : ℂ) ^ 2)‖ ≤ 1 := fun t => by
    have := norm_cos_ofReal_le (π / 2 * t ^ 2); push_cast at this; exact this
  rw [laplace_ibp_bounded ha continuous_fresnelC_ofReal (fun t _ => (hasDerivAt_fresnelC t).comp_ofReal)
    hM (integrableOn_exp_mul_bounded ha (by fun_prop) hc), (laplace_cos_sin_half_sq ha).1]
  simp [fresnelC_zero']

/-- **DLMF 7.14.6**: `∫_0^∞ e^{−at} S(t) dt = (1/a) g(a/π)`, `ℜa > 0`. -/
theorem dlmf_7_14_6 {a : ℂ} (ha : 0 < a.re) :
    ∫ t in Ioi (0 : ℝ), cexp (-a * t) * fresnelS t = 1 / a * fresnelAuxG (a / π) := by
  obtain ⟨M, -, hM⟩ := bounded_Ici_of_tendsto continuous_fresnelS_ofReal dlmf_7_2_9_S
  have hc : ∀ t : ℝ, ‖Complex.sin (π / 2 * (t : ℂ) ^ 2)‖ ≤ 1 := fun t => by
    have := norm_sin_ofReal_le (π / 2 * t ^ 2); push_cast at this; exact this
  rw [laplace_ibp_bounded ha continuous_fresnelS_ofReal (fun t _ => (hasDerivAt_fresnelS t).comp_ofReal)
    hM (integrableOn_exp_mul_bounded ha (by fun_prop) hc), (laplace_cos_sin_half_sq ha).2]
  simp [fresnelS_zero']

/-- **Substitution `t = u²` and integration by parts** for `W = C, S`:
`∫_0^∞ e^{−at} W(√(2t/π)) dt = (√(2/π)/a) ∫_0^∞ W′(√(2/π)u) e^{−au²} du`. -/
theorem laplace_sqrt_arg {W w : ℂ → ℂ} {a : ℂ} (ha : 0 < a.re) (hW : Differentiable ℂ W)
    (hd : ∀ z, HasDerivAt W (w z) z) (hw : Continuous w) (hW0 : W 0 = 0)
    (hlim : ∃ L, Tendsto (fun x : ℝ => W x) atTop (𝓝 L)) (hwb : ∀ x : ℝ, ‖w (√(2 / π) * x)‖ ≤ 1) :
    ∫ t in Ioi (0 : ℝ), cexp (-a * t) * W ((√(2 * t / π) : ℝ) : ℂ) =
      (√(2 / π) : ℝ) / a * ∫ u in Ioi (0 : ℝ), w ((√(2 / π) * u : ℝ) : ℂ) * cexp (-a * u ^ 2) := by
  have hπ := Real.pi_pos
  have ha0 : a ≠ 0 := fun h => by rw [h, zero_re] at ha; exact lt_irrefl _ ha
  set l := √(2 / π) with hl
  have hl0 : 0 < l := Real.sqrt_pos.2 (by positivity)
  obtain ⟨L, hL⟩ := hlim
  obtain ⟨M, hM0, hM⟩ := bounded_Ici_of_tendsto (hW.continuous.comp continuous_ofReal) hL
  have hWc : Continuous fun x : ℝ => W x := hW.continuous.comp continuous_ofReal
  set g : ℝ → ℂ := fun t => cexp (-a * t) * W ((√(2 * t / π) : ℝ) : ℂ) with hg
  have hgc : Continuous g := by
    have := hW.continuous
    have := Real.continuous_sqrt
    simp only [hg]; fun_prop
  have hgb : ∀ t : ℝ, 0 ≤ t → ‖g t‖ ≤ M * Real.exp (-a.re * t) := fun t ht => by
    simp only [hg]
    rw [norm_mul, Complex.norm_exp, mul_comm]
    have : (-a * (t : ℂ)).re = -a.re * t := by simp
    rw [this]
    exact mul_le_mul_of_nonneg_right (hM _ (Real.sqrt_nonneg _)) (Real.exp_pos _).le
  have hgi : IntegrableOn g (Ioi 0) :=
    integrableOn_Ioi_of_le_exp ha hgc.continuousOn fun t ht => hgb t (le_of_lt ht)
  -- the substitution
  have hsq : ∀ u : ℝ, 0 ≤ u → √(2 * u ^ 2 / π) = l * u := fun u hu => by
    rw [show 2 * u ^ 2 / π = 2 / π * u ^ 2 by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hu]
  have hg1 : IntegrableOn g ((fun u : ℝ => u ^ 2) '' Ici 0) := by
    have hgi' : IntegrableOn g (Ici 0) := by
      refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 ha).const_mul M |>
        (integrableOn_Ici_iff_integrableOn_Ioi' (by simp) (by simp)).2)
        (hgc.continuousOn.aestronglyMeasurable measurableSet_Ici)
        (ae_restrict_of_forall_mem measurableSet_Ici fun t ht => hgb t ht)
    refine hgi'.mono_set ?_
    rintro _ ⟨u, -, rfl⟩; exact sq_nonneg u
  have hmeas : AEStronglyMeasurable (fun u : ℝ => (2 * u) • (g ∘ fun u => u ^ 2) u)
      (volume.restrict (Ici 0)) :=
    ((continuous_const.mul continuous_id).smul (hgc.comp (continuous_pow 2))).continuousOn
      |>.aestronglyMeasurable measurableSet_Ici
  have hg2 : IntegrableOn (fun u : ℝ => (2 * u) • (g ∘ fun u => u ^ 2) u) (Ici 0) := by
    refine Integrable.mono' ((integrable_mul_exp_neg_mul_sq ha).const_mul (2 * M)).integrableOn
      hmeas ?_
    refine ae_restrict_of_forall_mem measurableSet_Ici fun u hu => ?_
    have hu : 0 ≤ u := hu
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have := hgb (u ^ 2) (sq_nonneg u)
    simp only [Function.comp_apply]
    calc 2 * u * ‖g (u ^ 2)‖ ≤ 2 * u * (M * Real.exp (-a.re * u ^ 2)) := by gcongr
      _ = 2 * M * (u * Real.exp (-a.re * u ^ 2)) := by ring
  have hsub := integral_deriv_smul_comp_Ioi (f := fun u : ℝ => u ^ 2) (f' := fun u => 2 * u)
    (g := g) (a := 0) (continuous_pow 2).continuousOn (tendsto_pow_atTop two_ne_zero)
    (fun x _ => by simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt) hgc.continuousOn hg1 hg2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hsub
  rw [← hsub]
  -- the integral in `u`
  set U : ℝ → ℂ := fun u => W ((l * u : ℝ) : ℂ) with hU
  have hUc : Continuous U := by
    have := hW.continuous; simp only [hU]; fun_prop
  have hUb : ∀ u : ℝ, 0 ≤ u → ‖U u‖ ≤ M := fun u hu => hM _ (by positivity)
  have e1 : ∫ u in Ioi (0 : ℝ), (2 * u) • (g ∘ fun u => u ^ 2) u =
      ∫ u in Ioi (0 : ℝ), U u * (2 * u * cexp (-a * u ^ 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    simp only [Function.comp_apply, hg, hU, hsq u (le_of_lt hu), Complex.real_smul]
    push_cast; ring
  rw [e1]
  have hUd : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt U (w ((l * u : ℝ) : ℂ) * l) u := fun u _ => by
    have h1 : HasDerivAt (fun u : ℝ => ((l * u : ℝ) : ℂ)) (l : ℂ) u := by
      simpa using hasDerivAt_ofReal_mul (l : ℂ) u
    exact (hd _).comp u h1
  have hVd : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt (fun u : ℝ => -(1 / a) * cexp (-a * u ^ 2))
      (2 * u * cexp (-a * u ^ 2)) u := fun u _ => by
    have h1 : HasDerivAt (fun u : ℝ => -a * (u : ℂ) ^ 2) (-a * (2 * u)) u := by
      have := (((hasDerivAt_id (u : ℂ)).pow 2).const_mul (-a)).comp_ofReal
      simpa using this
    refine (h1.cexp.const_mul (-(1 / a))).congr_deriv ?_
    field_simp
  have hi1 : IntegrableOn (U * fun u : ℝ => 2 * u * cexp (-a * u ^ 2)) (Ioi 0) := by
    refine Integrable.mono' ((integrable_mul_exp_neg_mul_sq ha).const_mul (2 * M)).integrableOn
      ((hUc.mul (by fun_prop)).continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_
    have hu : 0 < u := hu
    simp only [Pi.mul_apply]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hu, RCLike.norm_ofNat]
    have : (-a * (u : ℂ) ^ 2).re = -a.re * u ^ 2 := by
      rw [← ofReal_pow, mul_comm, re_ofReal_mul]; simp; ring
    rw [this]
    calc ‖U u‖ * (2 * u * Real.exp (-a.re * u ^ 2)) ≤ M * (2 * u * Real.exp (-a.re * u ^ 2)) := by
          gcongr; exact hUb u hu.le
      _ = 2 * M * (u * Real.exp (-a.re * u ^ 2)) := by ring
  have hwi : IntegrableOn (fun u : ℝ => w ((l * u : ℝ) : ℂ) * cexp (-a * u ^ 2)) (Ioi 0) := by
    refine Integrable.mono' (integrable_exp_neg_mul_sq ha).integrableOn
      ((Continuous.continuousOn (by fun_prop)).aestronglyMeasurable measurableSet_Ioi) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun u _ => ?_
    rw [norm_mul, Complex.norm_exp]
    have : (-a * (u : ℂ) ^ 2).re = -a.re * u ^ 2 := by
      rw [← ofReal_pow, mul_comm, re_ofReal_mul]; simp; ring
    rw [this]
    have h := hwb u
    push_cast at h ⊢
    calc ‖w (↑l * ↑u)‖ * Real.exp (-a.re * u ^ 2) ≤ 1 * Real.exp (-a.re * u ^ 2) := by gcongr
      _ = _ := one_mul _
  have hi2 : IntegrableOn ((fun u => w ((l * u : ℝ) : ℂ) * l) *
      fun u : ℝ => -(1 / a) * cexp (-a * u ^ 2)) (Ioi 0) :=
    IntegrableOn.congr_fun (hwi.const_mul (-(l / a)))
      (fun u _ => by simp only [Pi.mul_apply]; ring) measurableSet_Ioi
  have hcont : Continuous (U * fun u : ℝ => -(1 / a) * cexp (-a * u ^ 2)) :=
    hUc.mul (by fun_prop)
  have h0 : Tendsto (U * fun u : ℝ => -(1 / a) * cexp (-a * u ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    convert this using 2
    simp [hU, hW0]
  have hinf : Tendsto (U * fun u : ℝ => -(1 / a) * cexp (-a * u ^ 2)) atTop (𝓝 0) := by
    have hg2 : Tendsto (fun u : ℝ => Real.exp (-a.re * u ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg
        (by linarith))
    have hlim := hg2.const_mul (M * ‖1 / a‖)
    rw [mul_zero] at hlim
    refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun u hu => ?_) hlim
    simp only [Pi.mul_apply]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_exp]
    have : (-a * (u : ℂ) ^ 2).re = -a.re * u ^ 2 := by
      rw [← ofReal_pow, mul_comm, re_ofReal_mul]; simp; ring
    rw [this]
    calc ‖U u‖ * (‖1 / a‖ * Real.exp (-a.re * u ^ 2)) ≤
        M * (‖1 / a‖ * Real.exp (-a.re * u ^ 2)) := by gcongr; exact hUb u hu
      _ = M * ‖1 / a‖ * Real.exp (-a.re * u ^ 2) := by ring
  have h := integral_Ioi_mul_deriv_eq_deriv_mul hUd hVd hi1 hi2 h0 hinf
  rw [h, sub_zero, zero_sub, ← integral_neg, ← integral_const_mul]
  congr 1; funext u; field_simp

theorem re_cpow_half_mul_pos {u v : ℂ} (hu : |u.im| < u.re) (hv : |v.im| < v.re) :
    0 < (u * v).re := by
  rw [mul_re]
  have h4 : |u.im * v.im| < u.re * v.re := by
    rw [abs_mul]
    calc |u.im| * |v.im| ≤ |u.im| * v.re := by gcongr
      _ < u.re * v.re := mul_lt_mul_of_pos_right hu (lt_of_le_of_lt (abs_nonneg _) hv)
  linarith [le_abs_self (u.im * v.im)]

/-- **The branch algebra** for 7.14.7–7.14.8 (`ℜa > 0`): with `u = √(a+i)`, `v = √(a−i)`,
`Q = √(a²+1)`, `P = (Q + a)^{1/2}`: `uv = Q`, `u + v = √2 P`, `(Q − a)^{1/2} P = 1`. -/
theorem fres_branch {a : ℂ} (ha : 0 < a.re) :
    (a + I) ^ (1 / 2 : ℂ) * (a - I) ^ (1 / 2 : ℂ) = (a ^ 2 + 1) ^ (1 / 2 : ℂ) ∧
      (a + I) ^ (1 / 2 : ℂ) + (a - I) ^ (1 / 2 : ℂ) =
        ((√2 : ℝ) : ℂ) * ((a ^ 2 + 1) ^ (1 / 2 : ℂ) + a) ^ (1 / 2 : ℂ) ∧
      ((a ^ 2 + 1) ^ (1 / 2 : ℂ) - a) ^ (1 / 2 : ℂ) * ((a ^ 2 + 1) ^ (1 / 2 : ℂ) + a) ^ (1 / 2 : ℂ)
        = 1 ∧ ((a ^ 2 + 1) ^ (1 / 2 : ℂ) + a) ^ (1 / 2 : ℂ) ≠ 0 := by
  have h1 : 0 < (a + I).re := by simpa using ha
  have h2 : 0 < (a - I).re := by simpa using ha
  obtain ⟨hu2, hur, hus⟩ := cpow_half_props h1
  obtain ⟨hv2, hvr, hvs⟩ := cpow_half_props h2
  set u := (a + I) ^ (1 / 2 : ℂ)
  set v := (a - I) ^ (1 / 2 : ℂ)
  have hQ : (a ^ 2 + 1) ^ (1 / 2 : ℂ) = u * v := by
    refine cpow_half_eq_of_sq ?_ (re_cpow_half_mul_pos hus hvs)
    rw [mul_pow, hu2, hv2]; linear_combination -I_sq
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hs2c : ((√2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hs2.ne'
  have hss : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by rw [← ofReal_pow, Real.sq_sqrt two_pos.le]; simp
  have hP : ((a ^ 2 + 1) ^ (1 / 2 : ℂ) + a) ^ (1 / 2 : ℂ) = (u + v) / ((√2 : ℝ) : ℂ) := by
    refine cpow_half_eq_of_sq ?_ ?_
    · rw [hQ, div_pow, hss]
      field_simp
      linear_combination hu2 + hv2
    · rw [Complex.div_ofReal_re]; simp only [add_re]; positivity
  have hP0 : (u + v) / ((√2 : ℝ) : ℂ) ≠ 0 := by
    refine div_ne_zero (fun h => ?_) hs2c
    have := congrArg Complex.re h; simp at this; linarith
  refine ⟨hQ.symm, ?_, ?_, ?_⟩
  · rw [hP]; field_simp
  · rw [hP]
    have hPr : 0 < ((u + v) / ((√2 : ℝ) : ℂ)).re := by
      rw [Complex.div_ofReal_re]; simp only [add_re]; positivity
    have hq : ((a ^ 2 + 1) ^ (1 / 2 : ℂ) - a) ^ (1 / 2 : ℂ) = 1 / ((u + v) / ((√2 : ℝ) : ℂ)) := by
      refine cpow_half_eq_of_sq ?_ ?_
      · rw [hQ, div_pow, div_pow, hss, one_pow]
        have hsum : u + v ≠ 0 := fun h => by rw [h, zero_div] at hP0; exact hP0 rfl
        field_simp
        linear_combination (-(u * v + 2 * v ^ 2 - a)) * hu2 + (-(u * v + a + 2 * I)) * hv2 +
          2 * I_sq
      · rw [one_div, Complex.inv_re]
        exact div_pos hPr (Complex.normSq_pos.2 hP0)
    rw [hq, one_div, inv_mul_cancel₀ hP0]
  · rw [hP]; exact hP0

/-- `∫_0^∞ cos(u²) e^{−au²} du` and `∫_0^∞ sin(u²) e^{−au²} du` as complex Gaussians. -/
theorem gauss_cos_sin_sq {a : ℂ} (ha : 0 < a.re) :
    ∫ u in Ioi (0 : ℝ), Complex.cos ((u : ℂ) ^ 2) * cexp (-a * u ^ 2) =
        ((π / (a - I)) ^ (1 / 2 : ℂ) + (π / (a + I)) ^ (1 / 2 : ℂ)) / 4 ∧
      ∫ u in Ioi (0 : ℝ), Complex.sin ((u : ℂ) ^ 2) * cexp (-a * u ^ 2) =
        I * ((π / (a + I)) ^ (1 / 2 : ℂ) - (π / (a - I)) ^ (1 / 2 : ℂ)) / 4 := by
  have h1 : 0 < (a - I).re := by simpa using ha
  have h2 : 0 < (a + I).re := by simpa using ha
  have i1 := (integrable_cexp_neg_mul_sq h1).integrableOn (s := Ioi 0)
  have i2 := (integrable_cexp_neg_mul_sq h2).integrableOn (s := Ioi 0)
  have g1 := integral_gaussian_complex_Ioi h1
  have g2 := integral_gaussian_complex_Ioi h2
  have ec : ∀ u : ℝ, Complex.cos ((u : ℂ) ^ 2) * cexp (-a * u ^ 2) =
      1 / 2 * (cexp (-(a - I) * u ^ 2) + cexp (-(a + I) * u ^ 2)) := fun u => by
    have p1 : cexp ((u : ℂ) ^ 2 * I) * cexp (-a * u ^ 2) = cexp (-(a - I) * u ^ 2) := by
      rw [← Complex.exp_add]; congr 1; ring
    have p2 : cexp (-(u : ℂ) ^ 2 * I) * cexp (-a * u ^ 2) = cexp (-(a + I) * u ^ 2) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [Complex.cos]
    linear_combination (1 / 2) * p1 + (1 / 2) * p2
  have es : ∀ u : ℝ, Complex.sin ((u : ℂ) ^ 2) * cexp (-a * u ^ 2) =
      I / 2 * (cexp (-(a + I) * u ^ 2) - cexp (-(a - I) * u ^ 2)) := fun u => by
    have p1 : cexp ((u : ℂ) ^ 2 * I) * cexp (-a * u ^ 2) = cexp (-(a - I) * u ^ 2) := by
      rw [← Complex.exp_add]; congr 1; ring
    have p2 : cexp (-(u : ℂ) ^ 2 * I) * cexp (-a * u ^ 2) = cexp (-(a + I) * u ^ 2) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [Complex.sin]
    linear_combination (I / 2) * p2 - (I / 2) * p1
  constructor
  · simp_rw [ec]
    rw [integral_const_mul, integral_add i1 i2, g1, g2]
    ring
  · simp_rw [es]
    rw [integral_const_mul, integral_sub i2 i1, g1, g2]
    ring

theorem half_sq_scale' (x : ℝ) :
    (π : ℂ) / 2 * (((√(2 / π) : ℝ) : ℂ) * (x : ℂ)) ^ 2 = (x : ℂ) ^ 2 := by
  have h := (sqrt_two_div_pi_facts).2.2
  have : ((π * √(2 / π) ^ 2 / 2 : ℝ) : ℂ) = 1 := by rw [h]; simp
  push_cast at this ⊢
  linear_combination (x : ℂ) ^ 2 * this

theorem half_sq_scale (x : ℝ) :
    (π : ℂ) / 2 * ((√(2 / π) * x : ℝ) : ℂ) ^ 2 = (x : ℂ) ^ 2 := by
  have h := (sqrt_two_div_pi_facts).2.2
  have : ((π * √(2 / π) ^ 2 / 2 : ℝ) : ℂ) = 1 := by rw [h]; simp
  push_cast at this ⊢
  linear_combination (x : ℂ) ^ 2 * this

/-- **DLMF 7.14.7**: `∫_0^∞ e^{−at} C(√(2t/π)) dt = (√(a²+1) + a)^{1/2}/(2a√(a²+1))`, `ℜa > 0`. -/
theorem dlmf_7_14_7 {a : ℂ} (ha : 0 < a.re) :
    ∫ t in Ioi (0 : ℝ), cexp (-a * t) * fresnelC ((√(2 * t / π) : ℝ) : ℂ) =
      ((a ^ 2 + 1) ^ (1 / 2 : ℂ) + a) ^ (1 / 2 : ℂ) / (2 * a * (a ^ 2 + 1) ^ (1 / 2 : ℂ)) := by
  have hπ := Real.pi_pos
  have ha0 : a ≠ 0 := fun h => by rw [h, zero_re] at ha; exact lt_irrefl _ ha
  rw [laplace_sqrt_arg ha differentiable_fresnelC hasDerivAt_fresnelC (by fun_prop)
    fresnelC_zero' ⟨_, dlmf_7_2_9_C⟩ (fun x => by
      rw [half_sq_scale']; have := norm_cos_ofReal_le (x ^ 2); push_cast at this; exact this)]
  simp_rw [half_sq_scale]
  rw [(gauss_cos_sin_sq ha).1, cpow_half_pi_div (by simpa using ha),
    cpow_half_pi_div (by simpa using ha)]
  obtain ⟨huv, hsum, -, hP0⟩ := fres_branch ha
  obtain ⟨-, hur, -⟩ := cpow_half_props (show 0 < (a + I).re by simpa using ha)
  obtain ⟨-, hvr, -⟩ := cpow_half_props (show 0 < (a - I).re by simpa using ha)
  have hu0 : (a + I) ^ (1 / 2 : ℂ) ≠ 0 := fun h => by rw [h, zero_re] at hur; exact lt_irrefl _ hur
  have hv0 : (a - I) ^ (1 / 2 : ℂ) ≠ 0 := fun h => by rw [h, zero_re] at hvr; exact lt_irrefl _ hvr
  have hl : ((√(2 / π) : ℝ) : ℂ) * ((√π : ℝ) : ℂ) = ((√2 : ℝ) : ℂ) := by
    rw [← ofReal_mul, ← Real.sqrt_mul (by positivity), show 2 / π * π = 2 by field_simp]
  have hss : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt two_pos.le]; simp
  have hs := sqrt_pi_ne_zero
  have hs2 : ((√2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 two_pos).ne'
  have hP : ((a ^ 2 + 1) ^ (1 / 2 : ℂ) + a) ^ (1 / 2 : ℂ) =
      ((a + I) ^ (1 / 2 : ℂ) + (a - I) ^ (1 / 2 : ℂ)) / ((√2 : ℝ) : ℂ) := by
    rw [hsum]; field_simp
  rw [hP, ← huv]
  field_simp
  linear_combination (2 * ((a + I) ^ (1 / 2 : ℂ) + (a - I) ^ (1 / 2 : ℂ)) * ((√2 : ℝ) : ℂ)) * hl +
    (2 * ((a + I) ^ (1 / 2 : ℂ) + (a - I) ^ (1 / 2 : ℂ))) * hss

/-- **DLMF 7.14.8**: `∫_0^∞ e^{−at} S(√(2t/π)) dt = (√(a²+1) − a)^{1/2}/(2a√(a²+1))`, `ℜa > 0`. -/
theorem dlmf_7_14_8 {a : ℂ} (ha : 0 < a.re) :
    ∫ t in Ioi (0 : ℝ), cexp (-a * t) * fresnelS ((√(2 * t / π) : ℝ) : ℂ) =
      ((a ^ 2 + 1) ^ (1 / 2 : ℂ) - a) ^ (1 / 2 : ℂ) / (2 * a * (a ^ 2 + 1) ^ (1 / 2 : ℂ)) := by
  have hπ := Real.pi_pos
  have ha0 : a ≠ 0 := fun h => by rw [h, zero_re] at ha; exact lt_irrefl _ ha
  rw [laplace_sqrt_arg ha differentiable_fresnelS hasDerivAt_fresnelS (by fun_prop)
    fresnelS_zero' ⟨_, dlmf_7_2_9_S⟩ (fun x => by
      rw [half_sq_scale']; have := norm_sin_ofReal_le (x ^ 2); push_cast at this; exact this)]
  simp_rw [half_sq_scale]
  rw [(gauss_cos_sin_sq ha).2, cpow_half_pi_div (by simpa using ha),
    cpow_half_pi_div (by simpa using ha)]
  obtain ⟨huv, hsum, hprod, hP0⟩ := fres_branch ha
  obtain ⟨hu2, hur, -⟩ := cpow_half_props (show 0 < (a + I).re by simpa using ha)
  obtain ⟨hv2, hvr, -⟩ := cpow_half_props (show 0 < (a - I).re by simpa using ha)
  set u := (a + I) ^ (1 / 2 : ℂ)
  set v := (a - I) ^ (1 / 2 : ℂ)
  have hu0 : u ≠ 0 := fun h => by rw [h, zero_re] at hur; exact lt_irrefl _ hur
  have hv0 : v ≠ 0 := fun h => by rw [h, zero_re] at hvr; exact lt_irrefl _ hvr
  set P := ((a ^ 2 + 1) ^ (1 / 2 : ℂ) + a) ^ (1 / 2 : ℂ)
  have hq : ((a ^ 2 + 1) ^ (1 / 2 : ℂ) - a) ^ (1 / 2 : ℂ) = 1 / P := by
    rw [eq_div_iff hP0, hprod]
  rw [hq]
  have hl : ((√(2 / π) : ℝ) : ℂ) * ((√π : ℝ) : ℂ) = ((√2 : ℝ) : ℂ) := by
    rw [← ofReal_mul, ← Real.sqrt_mul (by positivity), show 2 / π * π = 2 by field_simp]
  have hss : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt two_pos.le]; simp
  have hs := sqrt_pi_ne_zero
  have hs2 : ((√2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 two_pos).ne'
  have hP : P = (u + v) / ((√2 : ℝ) : ℂ) := by rw [hsum]; field_simp
  have hdiff : (u - v) * (u + v) = 2 * I := by linear_combination hu2 - hv2
  have hsum0 : u + v ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  rw [hP, ← huv]
  field_simp
  linear_combination (-2 * I * (((√(2 / π) : ℝ) : ℂ) * ((√π : ℝ) : ℂ))) * hdiff +
    (-4 * I ^ 2) * hl + (-4 * ((√2 : ℝ) : ℂ)) * I_sq

end Azurite.DLMF
