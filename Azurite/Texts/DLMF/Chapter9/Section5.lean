/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section2Connection
public import Azurite.Texts.DLMF.Chapter5.Section9
public import Mathlib.MeasureTheory.Integral.Gamma

@[expose] public section

/-!
# DLMF §9.5(ii): the contour integrals 9.5.4, 9.5.5

For `ω³ = −1` (`ω = e^{±πi/3}` or `ω = −1`) the integral of `exp(t³/3 − zt)` along the ray
`t = ωs`, `s ≥ 0`, is `R_ω(z) = ω ∫_0^∞ exp(−s³/3 − zωs) ds` (`airyRay`), absolutely convergent
for every `z`. Differentiating under the integral and integrating by parts gives
`R_ω″(z) = z R_ω(z) − 1` (`hasDerivAt_airyRayD`): the `−1` is the value of the integrand at the
start `t = 0`. So the contour integrals from one ray to another solve Airy's equation, and their
values at `0` (Γ integrals) identify them:

* **9.5.4** (`dlmf_9_5_4`): `Ai(z) = (R_{e^{πi/3}}(z) − R_{e^{−πi/3}}(z))/(2πi)`, the contour from
  `∞e^{−πi/3}` through `0` to `∞e^{πi/3}`.
* **9.5.5** (`dlmf_9_5_5`): `Bi(z) = (R_{e^{πi/3}} − R_{−1})/(2π) + (R_{e^{−πi/3}} − R_{−1})/(2π)`,
  the contours from `−∞` through `0` to `∞e^{±πi/3}` (`∫_{−∞}^0 = −R_{−1}`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### The moments `M_k(c, z) = ∫_0^∞ s^k exp(−s³/3 − zcs) ds` -/

/-- The integrand `s^k exp(−s³/3 − zcs)`. -/
noncomputable def airyMomentF (k : ℕ) (c z : ℂ) (s : ℝ) : ℂ :=
  (s : ℂ) ^ k * cexp (-(s : ℂ) ^ 3 / 3 - z * c * s)

/-- `M_k(c, z) = ∫_0^∞ s^k exp(−s³/3 − zcs) ds`. -/
noncomputable def airyMoment (k : ℕ) (c z : ℂ) : ℂ := ∫ s in Ioi (0 : ℝ), airyMomentF k c z s

/-- `Rs − s³/3 ≤ (R + 1)(3R + 4) − s` for `R, s ≥ 0`. -/
theorem cubic_exponent_le {R s : ℝ} (hR : 0 ≤ R) (hs : 0 ≤ s) :
    R * s - s ^ 3 / 3 ≤ (R + 1) * (3 * R + 4) - s := by
  rcases le_or_gt (3 * (R + 1)) (s ^ 2) with h | h
  · have : (R + 1) * s ≤ s ^ 3 / 3 := by nlinarith
    nlinarith
  · have hs1 : s ≤ 3 * R + 4 := by nlinarith
    nlinarith

theorem norm_airyMomentF_le {k : ℕ} {c z : ℂ} (hc : ‖c‖ = 1) {R : ℝ} (hz : ‖z‖ ≤ R) {s : ℝ}
    (hs : 0 < s) :
    ‖airyMomentF k c z s‖ ≤ Real.exp ((R + 1) * (3 * R + 4)) * (s ^ (k : ℝ) * Real.exp (-(1 * s))) := by
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  rw [airyMomentF, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le,
    Complex.norm_exp, Real.rpow_natCast]
  have hre : (-(s : ℂ) ^ 3 / 3 - z * c * s).re ≤ R * s - s ^ 3 / 3 := by
    have h1 : (z * c * (s : ℂ)).re ≥ -(R * s) := by
      have h0 := Complex.abs_re_le_norm (z * c * (s : ℂ))
      rw [norm_mul, norm_mul, hc, Complex.norm_real, Real.norm_of_nonneg hs.le] at h0
      have h1 := neg_abs_le (z * c * (s : ℂ)).re
      have h2 : ‖z‖ * 1 * s ≤ R * s := by nlinarith [norm_nonneg z]
      linarith
    have h2 : (-(s : ℂ) ^ 3 / 3).re = -(s ^ 3 / 3) := by
      rw [show -(s : ℂ) ^ 3 / 3 = ((-(s ^ 3 / 3) : ℝ) : ℂ) by push_cast; ring, ofReal_re]
    rw [sub_re, h2]
    linarith
  have hb := cubic_exponent_le hR hs.le
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hs.le _)
  rw [← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

theorem continuous_airyMomentF (k : ℕ) (c z : ℂ) : Continuous (airyMomentF k c z) := by
  unfold airyMomentF; fun_prop

theorem integrableOn_airyMomentF (k : ℕ) {c : ℂ} (hc : ‖c‖ = 1) (z : ℂ) :
    IntegrableOn (airyMomentF k c z) (Ioi 0) := by
  have hb : IntegrableOn (fun s : ℝ => Real.exp ((‖z‖ + 1) * (3 * ‖z‖ + 4)) *
      (s ^ (k : ℝ) * Real.exp (-(1 * s)))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul (by have := (k.cast_nonneg : (0 : ℝ) ≤ k); linarith)
      one_pos).const_mul _
  refine hb.mono' (continuous_airyMomentF k c z).aestronglyMeasurable ?_
  exact (ae_restrict_mem measurableSet_Ioi).mono fun s hs =>
    norm_airyMomentF_le hc le_rfl hs

/-- `d/dz M_k(c, z) = −c M_{k+1}(c, z)`. -/
theorem hasDerivAt_airyMoment (k : ℕ) {c : ℂ} (hc : ‖c‖ = 1) (z₀ : ℂ) :
    HasDerivAt (airyMoment k c) (-c * airyMoment (k + 1) c z₀) z₀ := by
  set R := ‖z₀‖ + 1 with hR
  have hd : ∀ (z : ℂ) (s : ℝ), HasDerivAt (fun z => airyMomentF k c z s)
      (-c * airyMomentF (k + 1) c z s) z := by
    intro z s
    have h := ((((hasDerivAt_id z).mul_const (c * (s : ℂ))).const_sub
      (-(s : ℂ) ^ 3 / 3)).cexp).const_mul ((s : ℂ) ^ k)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    · simp only [airyMomentF, id]; ring
    · simp only [airyMomentF, id]; ring_nf
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun z s => airyMomentF k c z s) (F' := fun z s => -c * airyMomentF (k + 1) c z s)
    (x₀ := z₀) (bound := fun s => Real.exp ((R + 1) * (3 * R + 4)) *
      (s ^ ((k + 1 : ℕ) : ℝ) * Real.exp (-(1 * s))))
    (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z => (continuous_airyMomentF k c z).aestronglyMeasurable)
    (integrableOn_airyMomentF k hc z₀)
    ((continuous_airyMomentF (k + 1) c z₀).aestronglyMeasurable.const_mul _)
    ((ae_restrict_mem measurableSet_Ioi).mono fun s hs z hz => by
      have hz' : ‖z‖ ≤ R := by
        have := norm_le_norm_add_norm_sub' z z₀
        rw [Metric.mem_ball, dist_eq_norm] at hz
        rw [hR]; linarith [norm_sub_rev z z₀]
      rw [norm_mul, norm_neg, hc, one_mul]
      exact norm_airyMomentF_le hc hz' hs)
    ((integrableOn_rpow_mul_exp_neg_mul
      (by have := ((k + 1 : ℕ).cast_nonneg : (0 : ℝ) ≤ (k + 1 : ℕ)); linarith) one_pos).const_mul _)
    (Eventually.of_forall fun s z _ => hd z s)
  have e : ∫ s in Ioi (0 : ℝ), -c * airyMomentF (k + 1) c z₀ s = -c * airyMoment (k + 1) c z₀ := by
    rw [integral_const_mul, airyMoment]
  rw [← e]
  exact key.2

/-- Integration by parts: `M₂(c, z) + zc M₀(c, z) = 1`. -/
theorem airyMoment_two_add (z : ℂ) {c : ℂ} (hc : ‖c‖ = 1) :
    airyMoment 2 c z + z * c * airyMoment 0 c z = 1 := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => cexp (-(s : ℂ) ^ 3 / 3 - z * c * s))
      (-(airyMomentF 2 c z s + z * c * airyMomentF 0 c z s)) s := by
    intro s
    have h : HasDerivAt (fun w : ℂ => cexp (-w ^ 3 / 3 - z * c * w))
        (cexp (-(s : ℂ) ^ 3 / 3 - z * c * s) * (-(3 * (s : ℂ) ^ 2) / 3 - z * c)) (s : ℂ) := by
      have := (((hasDerivAt_pow 3 (s : ℂ)).neg.div_const 3).sub
        ((hasDerivAt_id (s : ℂ)).const_mul (z * c))).cexp
      simpa using this
    refine h.comp_ofReal.congr_deriv ?_
    simp only [airyMomentF]
    ring
  have hlim : Tendsto (fun s : ℝ => cexp (-(s : ℂ) ^ 3 / 3 - z * c * s)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ => Real.exp ((‖z‖ + 1) * (3 * ‖z‖ + 4)) *
        (s ^ (0 : ℝ) * Real.exp (-(1 * s)))) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot)).const_mul
        (Real.exp ((‖z‖ + 1) * (3 * ‖z‖ + 4)))
      simpa [Function.comp] using this
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_gt_atTop 0] with s hs
    have := norm_airyMomentF_le (k := 0) (z := z) (R := ‖z‖) hc le_rfl hs
    simpa [airyMomentF] using this
  have hint : IntegrableOn (fun s => -(airyMomentF 2 c z s + z * c * airyMomentF 0 c z s))
      (Ioi 0) :=
    ((integrableOn_airyMomentF 2 hc z).add ((integrableOn_airyMomentF 0 hc z).const_mul _)).neg
  have key := integral_Ioi_of_hasDerivAt_of_tendsto
    (hd 0).continuousAt.continuousWithinAt (fun s _ => hd s) hint hlim
  rw [integral_neg, integral_add (integrableOn_airyMomentF 2 hc z)
    ((integrableOn_airyMomentF 0 hc z).const_mul _), integral_const_mul] at key
  simp only [ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
    zero_div, mul_zero, sub_zero, Complex.exp_zero, zero_sub] at key
  rw [airyMoment, airyMoment]
  linear_combination -key

/-- `M_k(c, 0) = ∫_0^∞ s^k e^{−s³/3} ds = 3^{(k+1)/3 − 1} Γ((k + 1)/3)`. -/
theorem airyMoment_zero (k : ℕ) (c : ℂ) :
    airyMoment k c 0 = ((3 : ℝ) ^ ((k + 1 : ℝ) / 3) / 3 * Real.Gamma ((k + 1) / 3) : ℝ) := by
  have h := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 3) (q := k) (b := 1 / 3) (by norm_num)
    (by have := (k.cast_nonneg : (0 : ℝ) ≤ k); linarith) (by norm_num)
  rw [airyMoment]
  have e : ∫ s in Ioi (0 : ℝ), airyMomentF k c 0 s =
      ((∫ s in Ioi (0 : ℝ), s ^ (k : ℝ) * Real.exp (-(1 / 3) * s ^ (3 : ℝ)) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    have hs0 : (0 : ℝ) ≤ s := le_of_lt hs
    simp only [airyMomentF, zero_mul, sub_zero]
    rw [Real.rpow_natCast, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast
    congr 2
    ring
  rw [e, h]
  congr 1
  rw [show (1 / 3 : ℝ) ^ (-((k : ℝ) + 1) / 3) = (3 : ℝ) ^ ((k + 1 : ℝ) / 3) by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; ring_nf]
  ring

/-! ### The rays -/

/-- `R_ω(z) = ω ∫_0^∞ exp(−s³/3 − zωs) ds`: the integral of `exp(t³/3 − zt)` along `t = ωs`,
`s ≥ 0`, when `ω³ = −1`. -/
noncomputable def airyRay (ω z : ℂ) : ℂ := ω * airyMoment 0 ω z

/-- `R_ω′(z) = −ω² M₁(ω, z)`. -/
noncomputable def airyRayD (ω z : ℂ) : ℂ := -ω ^ 2 * airyMoment 1 ω z

theorem hasDerivAt_airyRay {ω : ℂ} (hω : ‖ω‖ = 1) (z : ℂ) :
    HasDerivAt (airyRay ω) (airyRayD ω z) z := by
  have h := (hasDerivAt_airyMoment 0 hω z).const_mul ω
  refine h.congr_deriv ?_
  simp only [airyRayD]; ring

/-- `R_ω″(z) = z R_ω(z) − 1` for `ω³ = −1`. -/
theorem hasDerivAt_airyRayD {ω : ℂ} (hω : ‖ω‖ = 1) (hω3 : ω ^ 3 = -1) (z : ℂ) :
    HasDerivAt (airyRayD ω) (z * airyRay ω z - 1) z := by
  have h := (hasDerivAt_airyMoment 1 hω z).const_mul (-ω ^ 2)
  refine h.congr_deriv ?_
  have h2 := airyMoment_two_add z hω
  rw [airyRay, show (1 + 1 : ℕ) = 2 from rfl]
  linear_combination (airyMoment 2 ω z) * hω3 - h2

/-! ### 9.5.4, 9.5.5 -/

/-- `e^{πi/3} = ζ²`, `e^{−πi/3} = ζ¹⁰`. -/
theorem airyOmega_eq : cexp (π * I / 3) = zeta12 ^ 2 ∧ cexp (-(π * I / 3)) = zeta12 ^ 10 :=
  ⟨cexp_eq_zeta12_pow.2.1, cexp_eq_zeta12_pow.2.2.2.2.1⟩

theorem norm_zeta12_pow (k : ℕ) : ‖zeta12 ^ k‖ = 1 := by
  rw [norm_pow, zeta12, Complex.norm_exp]
  simp

theorem zeta12_pow_cube : (zeta12 ^ 2) ^ 3 = -1 ∧ (zeta12 ^ 10) ^ 3 = -1 := by
  have h6 := zeta12_pow_six
  have h12 := zeta12_pow_twelve
  constructor
  · rw [← pow_mul]; exact h6
  · rw [← pow_mul, show 10 * 3 = 12 + 12 + 6 by norm_num, pow_add, pow_add, h12, h6]; ring

/-- `Γ(1/3) Γ(2/3) = 2π/√3`. -/
theorem gamma_third_mul_gamma_two_thirds :
    Real.Gamma (1 / 3) * Real.Gamma (2 / 3) = 2 * π / Real.sqrt 3 := by
  have h := Real.Gamma_mul_Gamma_one_sub (1 / 3)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, show π * (1 / 3) = π / 3 by ring,
    Real.sin_pi_div_three] at h
  rw [h]
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  field_simp

theorem airyMoment_zero_values (c : ℂ) :
    airyMoment 0 c 0 = (((3 : ℝ) ^ (-(2 / 3 : ℝ)) * Real.Gamma (1 / 3) : ℝ) : ℂ) ∧
      airyMoment 1 c 0 = (((3 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.Gamma (2 / 3) : ℝ) : ℂ) := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  constructor
  · rw [airyMoment_zero]
    congr 1
    rw [show -(2 / 3 : ℝ) = 1 / 3 - 1 by norm_num, Real.rpow_sub_one h3.ne']
    norm_num
  · rw [airyMoment_zero]
    congr 1
    rw [show -(1 / 3 : ℝ) = 2 / 3 - 1 by norm_num, Real.rpow_sub_one h3.ne']
    norm_num

/-- `c₁ = (√3/2π) 3^{−2/3} Γ(1/3)`, `c₂ = (√3/2π) 3^{−1/3} Γ(2/3)`. -/
theorem airy_c_eq :
    Airy.c₁ = Real.sqrt 3 / (2 * π) * ((3 : ℝ) ^ (-(2 / 3 : ℝ)) * Real.Gamma (1 / 3)) ∧
      Airy.c₂ = Real.sqrt 3 / (2 * π) * ((3 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.Gamma (2 / 3)) := by
  have h := gamma_third_mul_gamma_two_thirds
  have g1 := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)).ne'
  have g2 := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3)).ne'
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have hp := Real.pi_ne_zero
  have h' : Real.sqrt 3 * (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) = 2 * π := by
    rw [h]; field_simp
  have hG2 : Real.Gamma (2 / 3) = 2 * π / (Real.sqrt 3 * Real.Gamma (1 / 3)) := by
    rw [eq_div_iff (mul_ne_zero hs g1)]; linear_combination h'
  have hG1 : Real.Gamma (1 / 3) = 2 * π / (Real.sqrt 3 * Real.Gamma (2 / 3)) := by
    rw [eq_div_iff (mul_ne_zero hs g2)]; linear_combination h'
  constructor
  · rw [Airy.c₁, hG2]
    field_simp
  · rw [Airy.c₂, hG1]
    field_simp

theorem zeta12_ray_identities :
    zeta12 ^ 2 - zeta12 ^ 10 = (Real.sqrt 3 : ℂ) * I ∧
      zeta12 ^ 4 - zeta12 ^ 20 = (Real.sqrt 3 : ℂ) * I ∧
      zeta12 ^ 2 + zeta12 ^ 10 = 1 ∧ zeta12 ^ 4 + zeta12 ^ 20 = -1 := by
  have hc := zeta12_cyclotomic
  rw [sqrt_three_eq_zeta12, I_eq_zeta12_pow]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (-zeta12 ^ 2 * (zeta12 ^ 4 + zeta12 ^ 2 - 1)) * hc
  · linear_combination
      (-zeta12 ^ 4 * (zeta12 ^ 12 + zeta12 ^ 10 - zeta12 ^ 6 - zeta12 ^ 4 + 1)) * hc
  · linear_combination (zeta12 ^ 6 + zeta12 ^ 4 - 1) * hc
  · linear_combination ((zeta12 ^ 2 - zeta12 + 1) * (zeta12 ^ 2 + zeta12 + 1) *
      (zeta12 ^ 12 - zeta12 ^ 8 + 1)) * hc

theorem airyRay_zero (ω : ℂ) :
    airyRay ω 0 = ω * (((3 : ℝ) ^ (-(2 / 3 : ℝ)) * Real.Gamma (1 / 3) : ℝ) : ℂ) ∧
      airyRayD ω 0 = -ω ^ 2 * (((3 : ℝ) ^ (-(1 / 3 : ℝ)) * Real.Gamma (2 / 3) : ℝ) : ℂ) := by
  rw [airyRay, airyRayD, (airyMoment_zero_values ω).1, (airyMoment_zero_values ω).2]
  exact ⟨rfl, rfl⟩

theorem airy_two_pi_I_ne_zero : (2 * π * I : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero, I_ne_zero]

theorem airy_two_pi_ne_zero : (2 * π : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero]

/-- **DLMF 9.5.4**: `Ai(z) = (1/2πi) ∫_{∞e^{−πi/3}}^{∞e^{πi/3}} exp(t³/3 − zt) dt`, the contour
being the two rays `t = e^{∓πi/3}s` through `0`. -/
theorem dlmf_9_5_4 (z : ℂ) :
    airyAi z = (airyRay (cexp (π * I / 3)) z - airyRay (cexp (-(π * I / 3))) z) / (2 * π * I) := by
  rw [airyOmega_eq.1, airyOmega_eq.2]
  have n2 := norm_zeta12_pow 2
  have n10 := norm_zeta12_pow 10
  obtain ⟨c2, c10⟩ := zeta12_pow_cube
  have h1 : ∀ z, HasDerivAt (fun z => (airyRay (zeta12 ^ 2) z - airyRay (zeta12 ^ 10) z) /
      (2 * π * I)) ((airyRayD (zeta12 ^ 2) z - airyRayD (zeta12 ^ 10) z) / (2 * π * I)) z :=
    fun z => ((hasDerivAt_airyRay n2 z).sub (hasDerivAt_airyRay n10 z)).div_const _
  have h2 : ∀ z, HasDerivAt (fun z => (airyRayD (zeta12 ^ 2) z - airyRayD (zeta12 ^ 10) z) /
      (2 * π * I)) (z * ((airyRay (zeta12 ^ 2) z - airyRay (zeta12 ^ 10) z) / (2 * π * I))) z :=
    fun z => by
      have := ((hasDerivAt_airyRayD n2 c2 z).sub (hasDerivAt_airyRayD n10 c10 z)).div_const
        (2 * π * I)
      refine this.congr_deriv ?_
      ring
  obtain ⟨k1, k2, -, -⟩ := zeta12_ray_identities
  obtain ⟨e1, e2⟩ := airy_c_eq
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hA0 : (airyRay (zeta12 ^ 2) 0 - airyRay (zeta12 ^ 10) 0) / (2 * π * I) = Airy.c₁ := by
    rw [(airyRay_zero _).1, (airyRay_zero _).1, ← sub_mul, k1, e1]
    have hI : (I : ℂ) ≠ 0 := I_ne_zero
    push_cast
    field_simp
  have hA0' : (airyRayD (zeta12 ^ 2) 0 - airyRayD (zeta12 ^ 10) 0) / (2 * π * I) =
      -Airy.c₂ := by
    rw [(airyRay_zero _).2, (airyRay_zero _).2, ← pow_mul, ← pow_mul,
      show ∀ m : ℂ, -zeta12 ^ (2 * 2) * m - -zeta12 ^ (10 * 2) * m =
        -((zeta12 ^ 4 - zeta12 ^ 20) * m) from fun m => by ring, k2, e2]
    have hI : (I : ℂ) ≠ 0 := I_ne_zero
    push_cast
    field_simp
  have := airyAi_unique h1 h2 hA0 hA0'
  exact (congrFun this z).symm

/-- **DLMF 9.5.5**: `Bi(z) = (1/2π) ∫_{−∞}^{∞e^{πi/3}} exp(t³/3 − zt) dt +
(1/2π) ∫_{−∞}^{∞e^{−πi/3}} exp(t³/3 − zt) dt`, each contour being `(−∞, 0]` and a ray
(`∫_{−∞}^0 = −R_{−1}`). -/
theorem dlmf_9_5_5 (z : ℂ) :
    airyBi z = (airyRay (cexp (π * I / 3)) z - airyRay (-1) z) / (2 * π) +
      (airyRay (cexp (-(π * I / 3))) z - airyRay (-1) z) / (2 * π) := by
  rw [airyOmega_eq.1, airyOmega_eq.2]
  have n2 := norm_zeta12_pow 2
  have n10 := norm_zeta12_pow 10
  have n1 : ‖(-1 : ℂ)‖ = 1 := by simp
  obtain ⟨c2, c10⟩ := zeta12_pow_cube
  have c1 : (-1 : ℂ) ^ 3 = -1 := by norm_num
  set B : ℂ → ℂ := fun z => (airyRay (zeta12 ^ 2) z - airyRay (-1) z) / (2 * π) +
    (airyRay (zeta12 ^ 10) z - airyRay (-1) z) / (2 * π) with hB
  set B' : ℂ → ℂ := fun z => (airyRayD (zeta12 ^ 2) z - airyRayD (-1) z) / (2 * π) +
    (airyRayD (zeta12 ^ 10) z - airyRayD (-1) z) / (2 * π) with hB'
  have h1 : ∀ z, HasDerivAt B (B' z) z := fun z =>
    (((hasDerivAt_airyRay n2 z).sub (hasDerivAt_airyRay n1 z)).div_const _).add
      (((hasDerivAt_airyRay n10 z).sub (hasDerivAt_airyRay n1 z)).div_const _)
  have h2 : ∀ z, HasDerivAt B' (z * B z) z := fun z => by
    have := (((hasDerivAt_airyRayD n2 c2 z).sub (hasDerivAt_airyRayD n1 c1 z)).div_const
      (2 * π : ℂ)).add (((hasDerivAt_airyRayD n10 c10 z).sub
      (hasDerivAt_airyRayD n1 c1 z)).div_const (2 * π : ℂ))
    refine this.congr_deriv ?_
    simp only [hB]
    ring
  obtain ⟨-, -, k3, k4⟩ := zeta12_ray_identities
  obtain ⟨e1, e2⟩ := airy_c_eq
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hs3 := sqrt_three_sq
  have hB0 : B 0 = Real.sqrt 3 * Airy.c₁ := by
    simp only [hB]
    rw [(airyRay_zero _).1, (airyRay_zero _).1, (airyRay_zero _).1,
      show ∀ m : ℂ, (zeta12 ^ 2 * m - -1 * m) / (2 * π) + (zeta12 ^ 10 * m - -1 * m) / (2 * π) =
        ((zeta12 ^ 2 + zeta12 ^ 10) + 2) * m / (2 * π) from fun m => by ring, k3, e1]
    rw [show ((1 : ℂ) + 2) = (Real.sqrt 3 : ℂ) ^ 2 by rw [hs3]; norm_num]
    push_cast
    field_simp
  have hB0' : B' 0 = Real.sqrt 3 * Airy.c₂ := by
    simp only [hB']
    rw [(airyRay_zero _).2, (airyRay_zero _).2, (airyRay_zero _).2, ← pow_mul, ← pow_mul,
      show ∀ m : ℂ, (-zeta12 ^ (2 * 2) * m - -(-1) ^ 2 * m) / (2 * π) +
        (-zeta12 ^ (10 * 2) * m - -(-1) ^ 2 * m) / (2 * π) =
        (2 - (zeta12 ^ 4 + zeta12 ^ 20)) * m / (2 * π) from fun m => by ring, k4, e2]
    rw [show ((2 : ℂ) - -1) = (Real.sqrt 3 : ℂ) ^ 2 by rw [hs3]; norm_num]
    push_cast
    field_simp
  have := airyBi_unique h1 h2 (by rw [hB0]) (by rw [hB0'])
  exact (congrFun this z).symm

end Azurite.DLMF
