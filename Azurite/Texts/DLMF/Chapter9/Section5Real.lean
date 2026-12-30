/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section5
public import Mathlib.Analysis.Complex.HasPrimitives

@[expose] public section

/-!
# DLMF §9.5(i): the real integrals 9.5.1–9.5.3

The oscillatory integrals are improper (limits of `∫_0^R`). The key fact is
`∫_0^∞ e^{i(t³/3 + xt)} dt = i R_{e^{−πi/3}}(x)` for real `x` (`tendsto_airyOsc`): rotate the
path `[0, R]` to the ray `t = e^{πi/6}s` (on which `e^{i t³/3} = e^{−s³/3}`), using a primitive of
the entire integrand (`Differentiable.isExactOn_univ`) and Jordan's inequality on the arc
`t = Re^{iφ}`, `0 ≤ φ ≤ π/6`, where `|e^{i(t³/3 + xt)}| ≤ e^{−φ(2R³/π − |x|R)}`. With
`R_{e^{πi/3}}(x) = conj R_{e^{−πi/3}}(x)` and 9.5.4, 9.5.5:

* **9.5.1** (`dlmf_9_5_1`): `Ai(x) = (1/π) ∫_0^∞ cos(t³/3 + xt) dt`.
* **9.5.2** (`dlmf_9_5_2`): `Ai(−x) = (x^{1/2}/π) ∫_{−1}^∞ cos(x^{3/2}(t³/3 + t² − 2/3)) dt`,
  `x > 0` (substitute `u = x^{1/2}(t + 1)` in 9.5.1).
* **9.5.3** (`dlmf_9_5_3`): `Bi(x) = (1/π) ∫_0^∞ exp(−t³/3 + xt) dt + (1/π) ∫_0^∞ sin(t³/3 + xt) dt`.
-/

open Complex Filter Topology Set MeasureTheory intervalIntegral
open scoped Real ComplexConjugate

namespace Azurite.DLMF

/-- The entire function `t ↦ e^{i(t³/3 + xt)}`. -/
noncomputable def airyOscF (x : ℝ) (t : ℂ) : ℂ := cexp (I * (t ^ 3 / 3 + x * t))

theorem differentiable_airyOscF (x : ℝ) : Differentiable ℂ (airyOscF x) := by
  unfold airyOscF; fun_prop

/-- Path integrals of an entire function with a primitive `F`. -/
theorem integral_path_eq {h F : ℂ → ℂ} (hF : ∀ z, HasDerivAt F (h z) z) (hh : Continuous h)
    {γ γ' : ℝ → ℂ} (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hγ' : Continuous γ') (a b : ℝ) :
    ∫ t in a..b, h (γ t) * γ' t = F (γ b) - F (γ a) := by
  have hc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  refine integral_eq_sub_of_hasDerivAt (fun t _ => (hF (γ t)).comp t (hγ t)) ?_
  exact ((hh.comp hc).mul hγ').intervalIntegrable _ _

theorem norm_airyOscF_arc {x R φ : ℝ} (hR : 0 ≤ R) (hφ0 : 0 ≤ φ) (hφ : φ ≤ π / 6) :
    ‖airyOscF x (R * cexp (φ * I))‖ ≤ Real.exp (-(φ * (2 * R ^ 3 / π - |x| * R))) := by
  rw [airyOscF, Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  have e1 : (I * (((R : ℂ) * cexp (φ * I)) ^ 3 / 3 + (x : ℂ) * (R * cexp (φ * I)))).re =
      -(R ^ 3 * Real.sin (3 * φ) / 3) - x * R * Real.sin φ := by
    rw [mul_pow, ← Complex.exp_natCast_mul, show ((R : ℂ)) ^ 3 = ((R ^ 3 : ℝ) : ℂ) by push_cast; ring]
    simp only [mul_re, I_re, I_im, add_im, div_im, mul_im, ofReal_re, ofReal_im]
    rw [show ((3 : ℕ) : ℂ) * (φ * I) = ((3 * φ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_re]
    norm_num
    ring
  rw [e1]
  have h3 := Real.mul_le_sin (by linarith : 0 ≤ 3 * φ) (by linarith : 3 * φ ≤ π / 2)
  have hs1 := Real.sin_le hφ0
  have hs0 := Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [Real.pi_pos])
  have hx : -(x * R * Real.sin φ) ≤ |x| * R * φ := by
    have : -(x * R * Real.sin φ) ≤ |x| * R * Real.sin φ := by
      have := neg_abs_le x
      nlinarith [mul_nonneg hR hs0]
    nlinarith [abs_nonneg x, mul_nonneg (abs_nonneg x) hR]
  have hπ := Real.pi_pos
  have hR3 : 0 ≤ R ^ 3 := by positivity
  have : R ^ 3 * (2 / π * (3 * φ)) / 3 ≤ R ^ 3 * Real.sin (3 * φ) / 3 := by
    have := mul_le_mul_of_nonneg_left h3 hR3
    linarith
  have e2 : R ^ 3 * (2 / π * (3 * φ)) / 3 = φ * (2 * R ^ 3 / π) := by field_simp
  nlinarith

/-- The arc contribution tends to `0`. -/
theorem tendsto_airyOsc_arc (x : ℝ) :
    Tendsto (fun R : ℝ => ∫ φ in (0 : ℝ)..π / 6,
      airyOscF x (R * cexp (φ * I)) * (R * (cexp (φ * I) * I))) atTop (𝓝 0) := by
  have hπ := Real.pi_pos
  set c : ℝ → ℝ := fun R => 2 * R ^ 3 / π - |x| * R with hc
  have hbound : ∀ᶠ R : ℝ in atTop, ‖∫ φ in (0 : ℝ)..π / 6,
      airyOscF x (R * cexp (φ * I)) * (R * (cexp (φ * I) * I))‖ ≤ R / c R := by
    filter_upwards [eventually_ge_atTop (max 1 (|x| * π))] with R hR
    have hR1 : 1 ≤ R := le_of_max_le_left hR
    have hR0 : 0 ≤ R := by linarith
    have hcpos : 0 < c R := by
      have h2 : |x| * π ≤ R := le_of_max_le_right hR
      simp only [hc]
      have : |x| * R ≤ R ^ 2 * R / π := by
        rw [le_div_iff₀ hπ]; nlinarith [abs_nonneg x]
      have : R ^ 2 * R / π < 2 * R ^ 3 / π := by
        rw [div_lt_div_iff_of_pos_right hπ]; nlinarith
      linarith
    have hle : ∀ φ ∈ Set.uIoc (0 : ℝ) (π / 6),
        ‖airyOscF x (R * cexp (φ * I)) * (R * (cexp (φ * I) * I))‖ ≤
          R * Real.exp (-(c R * φ)) := by
      intro φ hφ
      rw [Set.uIoc_of_le (by positivity)] at hφ
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_I, mul_one, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hR0, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ hR0
      have := norm_airyOscF_arc (x := x) hR0 hφ.1.le hφ.2
      rw [show -(c R * φ) = -(φ * (2 * R ^ 3 / π - |x| * R)) by simp only [hc]; ring]
      exact this
    refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith : (0 : ℝ) ≤ π / 6)
      (Eventually.of_forall fun φ hφ => hle φ (by rwa [Set.uIoc_of_le (by linarith)]))
      ((by fun_prop : Continuous fun φ : ℝ => R * Real.exp (-(c R * φ))).intervalIntegrable
        _ _)).trans ?_
    have hd : ∀ φ ∈ Set.uIcc (0 : ℝ) (π / 6), HasDerivAt (fun φ => -(R / c R) * Real.exp (-(c R * φ)))
        (R * Real.exp (-(c R * φ))) φ := by
      intro φ _
      have h0 : HasDerivAt (fun φ : ℝ => -(c R * φ)) (-(c R)) φ := by
        simpa using ((hasDerivAt_id φ).const_mul (c R)).fun_neg
      have := (h0.exp).const_mul (-(R / c R))
      refine this.congr_deriv ?_
      field_simp
    rw [integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun φ : ℝ => R * Real.exp (-(c R * φ))).intervalIntegrable _ _)]
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
    have := Real.exp_pos (-(c R * (π / 6)))
    have : 0 ≤ R / c R := div_nonneg hR0 hcpos.le
    nlinarith
  have hlim : Tendsto (fun R : ℝ => R / c R) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => 1 / (2 * R ^ 2 / π - |x|)) atTop (𝓝 0) := by
      have : Tendsto (fun R : ℝ => 2 * R ^ 2 / π - |x|) atTop atTop := by
        refine tendsto_atTop_add_const_right _ _ ?_
        exact ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).const_mul_atTop
          (by positivity : (0 : ℝ) < 2)).atTop_div_const hπ
      refine (this.inv_tendsto_atTop).congr fun R => ?_
      simp [one_div]
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    simp only [hc]
    field_simp
  exact squeeze_zero_norm' hbound hlim

/-- `∫_0^R e^{i(t³/3 + xt)} dt = ∫_0^R (ray) + (arc)`, with the ray `t = e^{πi/6}s`. -/
theorem airyOsc_split (x R : ℝ) :
    ∫ t in (0 : ℝ)..R, airyOscF x t =
      (∫ s in (0 : ℝ)..R, airyOscF x (s * zeta12) * zeta12) -
        ∫ φ in (0 : ℝ)..π / 6, airyOscF x (R * cexp (φ * I)) * (R * (cexp (φ * I) * I)) := by
  obtain ⟨F, hF⟩ := (differentiable_airyOscF x).isExactOn_univ
  have hF' : ∀ z, HasDerivAt F (airyOscF x z) z := fun z => hF z (mem_univ z)
  have hc := (differentiable_airyOscF x).continuous
  have h1 := integral_path_eq hF' hc (γ := fun t : ℝ => (t : ℂ)) (γ' := fun _ => 1)
    (fun t => by simpa using (hasDerivAt_id (t : ℂ)).comp_ofReal) continuous_const 0 R
  have h2 := integral_path_eq hF' hc (γ := fun s : ℝ => (s : ℂ) * zeta12) (γ' := fun _ => zeta12)
    (fun s => by simpa using ((hasDerivAt_id (s : ℂ)).mul_const zeta12).comp_ofReal)
    continuous_const 0 R
  have h3 := integral_path_eq hF' hc (γ := fun φ : ℝ => (R : ℂ) * cexp (φ * I))
    (γ' := fun φ => R * (cexp (φ * I) * I))
    (fun φ => by
      have := ((((hasDerivAt_id (φ : ℂ)).mul_const I).cexp).const_mul (R : ℂ)).comp_ofReal
      simpa using this)
    (by fun_prop) 0 (π / 6)
  simp only [mul_one] at h1
  rw [h1, h2, h3]
  have e0 : cexp (((π / 6 : ℝ) : ℂ) * I) = zeta12 := by
    rw [zeta12]; congr 1; push_cast; ring
  simp only [ofReal_zero, zero_mul, Complex.exp_zero, mul_one, e0]
  ring

/-- `e^{i(t³/3 + xt)}` on the ray `t = e^{πi/6}s`, times `e^{πi/6}`, is `i e^{−πi/3}` times the
integrand of `R_{e^{−πi/3}}(x)`. -/
theorem airyOscF_ray (x s : ℝ) :
    airyOscF x (s * zeta12) * zeta12 = I * (zeta12 ^ 10 * airyMomentF 0 (zeta12 ^ 10) x s) := by
  have h6 := zeta12_pow_six
  have h12 := zeta12_pow_twelve
  have hI := I_eq_zeta12_pow
  have e : I * (((s : ℂ) * zeta12) ^ 3 / 3 + (x : ℂ) * (s * zeta12)) =
      -(s : ℂ) ^ 3 / 3 - (x : ℂ) * zeta12 ^ 10 * s := by
    rw [hI]
    linear_combination ((s : ℂ) ^ 3 / 3 + (x : ℂ) * s * zeta12 ^ 4) * h6
  rw [airyOscF, e, airyMomentF, hI, pow_zero, one_mul]
  linear_combination (-(cexp (-(s : ℂ) ^ 3 / 3 - (x : ℂ) * zeta12 ^ 10 * s) * zeta12)) * h12

/-- `∫_0^∞ e^{i(t³/3 + xt)} dt = i R_{e^{−πi/3}}(x)`, as an improper integral. -/
theorem tendsto_airyOsc (x : ℝ) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, airyOscF x t) atTop
      (𝓝 (I * airyRay (zeta12 ^ 10) x)) := by
  have hray : Tendsto (fun R : ℝ => ∫ s in (0 : ℝ)..R, airyOscF x (s * zeta12) * zeta12) atTop
      (𝓝 (I * airyRay (zeta12 ^ 10) x)) := by
    simp only [airyOscF_ray, intervalIntegral.integral_const_mul]
    rw [airyRay, airyMoment]
    exact ((intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_airyMomentF 0 (norm_zeta12_pow 10) x) tendsto_id).const_mul _).const_mul _
  have h := hray.sub (tendsto_airyOsc_arc x)
  rw [sub_zero] at h
  exact h.congr fun R => (airyOsc_split x R).symm

/-! ### Real and imaginary parts -/

theorem conj_zeta12 : conj zeta12 = zeta12 ^ 11 := by
  rw [← cexp_eq_zeta12_pow.2.2.2.2.2, zeta12, ← Complex.exp_conj]
  congr 1
  rw [map_div₀, map_mul, conj_ofReal, conj_I, show (starRingEnd ℂ) 6 = 6 from map_ofNat _ 6]
  ring

theorem conj_zeta12_pow_ten : conj (zeta12 ^ 10) = zeta12 ^ 2 := by
  rw [map_pow, conj_zeta12, ← pow_mul, show 11 * 10 = 12 * 9 + 2 by norm_num, pow_add, pow_mul,
    zeta12_pow_twelve, one_pow, one_mul]

/-- For real `x`, `R_{e^{πi/3}}(x) = conj R_{e^{−πi/3}}(x)`. -/
theorem airyRay_conj (x : ℝ) : airyRay (zeta12 ^ 2) x = conj (airyRay (zeta12 ^ 10) x) := by
  rw [airyRay, airyRay, map_mul, conj_zeta12_pow_ten, airyMoment, airyMoment, ← integral_conj]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  rw [airyMomentF, airyMomentF, map_mul, ← Complex.exp_conj]
  simp [map_sub, map_div₀, map_neg, conj_ofReal, conj_zeta12_pow_ten, map_ofNat]

/-- `Ai(x) = −ℑ R_{e^{−πi/3}}(x)/π`. -/
theorem airyAi_eq_im (x : ℝ) : Airy.Ai x = -(airyRay (zeta12 ^ 10) x).im / π := by
  have h := dlmf_9_5_4 (x : ℂ)
  rw [airyOmega_eq.1, airyOmega_eq.2, airyAi_ofReal, airyRay_conj] at h
  set w := airyRay (zeta12 ^ 10) x
  have hc : conj w - w = -(((2 * w.im : ℝ) : ℂ) * I) := by
    rw [← Complex.sub_conj]; ring
  rw [hc] at h
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have h' : (Airy.Ai x : ℂ) = ((-w.im / π : ℝ) : ℂ) := by
    rw [h]; push_cast; field_simp
  exact_mod_cast h'

/-- `Bi(x) = ℜ R_{e^{−πi/3}}(x)/π − R_{−1}(x)/π`. -/
theorem airyBi_eq_re (x : ℝ) :
    (Airy.Bi x : ℂ) = ((airyRay (zeta12 ^ 10) x).re / π : ℝ) - airyRay (-1) x / π := by
  have h := dlmf_9_5_5 (x : ℂ)
  rw [airyOmega_eq.1, airyOmega_eq.2, airyBi_ofReal, airyRay_conj] at h
  set w := airyRay (zeta12 ^ 10) x
  have hc : conj w + w = ((2 * w.re : ℝ) : ℂ) := by
    rw [add_comm, Complex.add_conj]
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [h]
  rw [show (conj w - airyRay (-1) x) / (2 * π) + (w - airyRay (-1) x) / (2 * π) =
    (conj w + w) / (2 * π) - airyRay (-1) x / π by field_simp; ring, hc]
  push_cast
  field_simp

theorem airyOscF_ofReal (x t : ℝ) :
    airyOscF x t = cexp (((t ^ 3 / 3 + x * t : ℝ) : ℂ) * I) := by
  rw [airyOscF]; congr 1; push_cast; ring

theorem intervalIntegrable_airyOscF (x a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => airyOscF x t) volume a b :=
  ((differentiable_airyOscF x).continuous.comp continuous_ofReal).intervalIntegrable _ _

theorem integral_cos_eq_re (x R : ℝ) :
    ∫ t in (0 : ℝ)..R, Real.cos (t ^ 3 / 3 + x * t) = (∫ t in (0 : ℝ)..R, airyOscF x t).re := by
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm _
    (intervalIntegrable_airyOscF x 0 R)]
  refine integral_congr fun t _ => ?_
  simp only [Complex.reCLM_apply, airyOscF_ofReal, Complex.exp_ofReal_mul_I_re]

theorem integral_sin_eq_im (x R : ℝ) :
    ∫ t in (0 : ℝ)..R, Real.sin (t ^ 3 / 3 + x * t) = (∫ t in (0 : ℝ)..R, airyOscF x t).im := by
  rw [← Complex.imCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm _
    (intervalIntegrable_airyOscF x 0 R)]
  refine integral_congr fun t _ => ?_
  simp only [Complex.imCLM_apply, airyOscF_ofReal, Complex.exp_ofReal_mul_I_im]

/-! ### 9.5.1–9.5.3 -/

/-- **DLMF 9.5.1**: `Ai(x) = (1/π) ∫_0^∞ cos(t³/3 + xt) dt` (improper integral). -/
theorem dlmf_9_5_1 (x : ℝ) :
    Tendsto (fun R : ℝ => 1 / π * ∫ t in (0 : ℝ)..R, Real.cos (t ^ 3 / 3 + x * t)) atTop
      (𝓝 (Airy.Ai x)) := by
  have h := ((Complex.continuous_re.tendsto _).comp (tendsto_airyOsc x)).const_mul (1 / π)
  rw [airyAi_eq_im]
  convert h using 2 with R
  · simp [Function.comp, integral_cos_eq_re]
  · simp only [mul_re, I_re, I_im, zero_mul, one_mul, zero_sub]
    ring

/-- **DLMF 9.5.3**: `Bi(x) = (1/π) ∫_0^∞ exp(−t³/3 + xt) dt + (1/π) ∫_0^∞ sin(t³/3 + xt) dt` (the
second integral improper). -/
theorem dlmf_9_5_3 (x : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t ^ 3 / 3 + x * t)) (Ioi 0) ∧
      Tendsto (fun R : ℝ => 1 / π * (∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 3 / 3 + x * t)) +
        1 / π * ∫ t in (0 : ℝ)..R, Real.sin (t ^ 3 / 3 + x * t)) atTop (𝓝 (Airy.Bi x)) := by
  have hF : ∀ t : ℝ, airyMomentF 0 (-1) x t = ((Real.exp (-t ^ 3 / 3 + x * t) : ℝ) : ℂ) := by
    intro t
    rw [airyMomentF, ofReal_exp]
    push_cast
    ring_nf
  have hint := integrableOn_airyMomentF 0 (by simp : ‖(-1 : ℂ)‖ = 1) (x : ℂ)
  have hintR : IntegrableOn (fun t : ℝ => Real.exp (-t ^ 3 / 3 + x * t)) (Ioi 0) := by
    have := hint.re
    refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
    show RCLike.re (airyMomentF 0 (-1) (x : ℂ) t) = _
    rw [hF]
    rfl
  refine ⟨hintR, ?_⟩
  have hR1 : airyRay (-1) x = -(((∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 3 / 3 + x * t)) : ℝ) : ℂ) := by
    rw [airyRay, airyMoment, ← integral_complex_ofReal]
    simp only [hF, neg_one_mul]
  have hB := airyBi_eq_re x
  rw [hR1] at hB
  have hB' : Airy.Bi x = (airyRay (zeta12 ^ 10) x).re / π +
      1 / π * ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 3 / 3 + x * t) := by
    have : ((Airy.Bi x : ℝ) : ℂ) = (((airyRay (zeta12 ^ 10) x).re / π +
        1 / π * ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 3 / 3 + x * t) : ℝ) : ℂ) := by
      rw [hB]; push_cast; ring
    exact_mod_cast this
  have h := (((Complex.continuous_im.tendsto _).comp (tendsto_airyOsc x)).const_mul
    (1 / π)).const_add (1 / π * ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 3 / 3 + x * t))
  rw [hB']
  convert h using 2 with R
  · simp [Function.comp, integral_sin_eq_im]
  · simp only [mul_im, I_re, I_im, zero_mul, one_mul, zero_add]
    ring

/-- **DLMF 9.5.2**: `Ai(−x) = (x^{1/2}/π) ∫_{−1}^∞ cos(x^{3/2}(t³/3 + t² − 2/3)) dt`, `x > 0`
(improper integral). -/
theorem dlmf_9_5_2 {x : ℝ} (hx : 0 < x) :
    Tendsto (fun R : ℝ => x ^ (1 / 2 : ℝ) / π *
      ∫ t in (-1 : ℝ)..R, Real.cos (x ^ (3 / 2 : ℝ) * (t ^ 3 / 3 + t ^ 2 - 2 / 3))) atTop
      (𝓝 (Airy.Ai (-x))) := by
  set q := Real.sqrt x with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 hx
  have hq2 : q ^ 2 = x := Real.sq_sqrt hx.le
  have h12 : x ^ (1 / 2 : ℝ) = q := by rw [hq, Real.sqrt_eq_rpow]
  have h32 : x ^ (3 / 2 : ℝ) = q ^ 3 := by
    rw [hq, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  have h := (dlmf_9_5_1 (-x)).comp ((tendsto_atTop_add_const_right _ 1 tendsto_id).const_mul_atTop hq0)
  refine h.congr fun R => ?_
  simp only [Function.comp, id]
  rw [h12, h32]
  have hs := intervalIntegral.integral_comp_mul_add
    (fun u : ℝ => Real.cos (u ^ 3 / 3 + -x * u)) hq0.ne' (a := -1) (b := R) q
  rw [show q * -1 + q = 0 by ring, show q * R + q = q * (R + 1) by ring] at hs
  have e : ∫ t in (-1 : ℝ)..R, Real.cos (q ^ 3 * (t ^ 3 / 3 + t ^ 2 - 2 / 3)) =
      ∫ t in (-1 : ℝ)..R, Real.cos ((q * t + q) ^ 3 / 3 + -x * (q * t + q)) := by
    refine integral_congr fun t _ => ?_
    congr 1
    rw [← hq2]
    ring
  rw [e, hs, smul_eq_mul]
  field_simp

end Azurite.DLMF
