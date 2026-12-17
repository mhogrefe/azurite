/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter9.Section13

@[expose] public section

/-!
# DLMF §9.14: incomplete Airy functions

§9.14 has no numbered equations: incomplete Airy functions are the contour integral 9.5.4,
`Ai(z) = (2πi)⁻¹∫_{∞e^{−πi/3}}^{∞e^{πi/3}} exp(t³/3 − zt) dt`, with one of the limits replaced by a
variable `w ∈ ℂ`:

* `airyIncLower z w = (2πi)⁻¹∫_{∞e^{−πi/3}}^{w}` (lower limit kept),
* `airyIncUpper z w = (2πi)⁻¹∫_{w}^{∞e^{πi/3}}` (upper limit kept),

both along the ray from `∞e^{∓πi/3}` to `0` and the segment `[0, w]`. The integrand is entire, so the
value does not depend on the path: `airyIncLower z` is the unique antiderivative of
`(2πi)⁻¹ exp(w³/3 − zw)` that tends to `0` as `w → ∞e^{−πi/3}` (`dlmf_9_14_lower_unique`); it tends
to `Ai(z)` as `w → ∞e^{πi/3}` (along any ray in that direction), and
`airyIncLower + airyIncUpper = Ai` (`dlmf_9_14_sum`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- The integrand `exp(t³/3 − zt)` of 9.5.4. -/
noncomputable def airyIncF (z t : ℂ) : ℂ := cexp (t ^ 3 / 3 - z * t)

/-- `∫_0^w exp(t³/3 − zt) dt` along the segment `[0, w]`. -/
noncomputable def airySeg (z w : ℂ) : ℂ := ∫ s in (0 : ℝ)..1, w * airyIncF z (s * w)

/-- **§9.14**: the incomplete Airy function `(2πi)⁻¹∫_{∞e^{−πi/3}}^{w} exp(t³/3 − zt) dt`. -/
noncomputable def airyIncLower (z w : ℂ) : ℂ :=
  (2 * π * I)⁻¹ * (airySeg z w - vray (airyIncF z) 0 (cexp (-(π * I / 3))))

/-- **§9.14**: the incomplete Airy function `(2πi)⁻¹∫_{w}^{∞e^{πi/3}} exp(t³/3 − zt) dt`. -/
noncomputable def airyIncUpper (z w : ℂ) : ℂ :=
  (2 * π * I)⁻¹ * (vray (airyIncF z) 0 (cexp (π * I / 3)) - airySeg z w)

theorem airyIncF_eq (z t : ℂ) : airyIncF z t = reidF z 0 (-t) := by
  rw [reidF_zero, airyIncF]; congr 1; ring

theorem continuous_airyIncF (z : ℂ) : Continuous (airyIncF z) := by unfold airyIncF; fun_prop

/-- The ray integrals are the `R_ω` of §9.5: `∫_0^{∞ω} exp(t³/3 − zt) dt = R_ω(z)`, `ω³ = −1`. -/
theorem vray_airyIncF {ω : ℂ} (hω : ω ^ 3 = -1) (z : ℂ) : vray (airyIncF z) 0 ω = airyRay ω z := by
  rw [airyRay, airyMoment, vray, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  simp only [airyIncF, airyMomentF, pow_zero, one_mul, zero_add]
  rw [show ((r : ℂ) * ω) ^ 3 = (r : ℂ) ^ 3 * ω ^ 3 by ring, hω]
  ring_nf

theorem upDir_cube : cexp (π * I / 3) ^ 3 = -1 := by
  rw [airyOmega_eq.1]; exact zeta12_pow_cube.1

theorem downDir_cube : cexp (-(π * I / 3)) ^ 3 = -1 := by
  rw [airyOmega_eq.2]; exact zeta12_pow_cube.2

/-- **DLMF §9.14**: the two incomplete Airy functions add up to `Ai(z)` (9.5.4). -/
theorem dlmf_9_14_sum (z w : ℂ) : airyIncLower z w + airyIncUpper z w = airyAi z := by
  rw [airyIncLower, airyIncUpper, dlmf_9_5_4, vray_airyIncF upDir_cube, vray_airyIncF downDir_cube]
  field_simp
  ring

/-! ### Primitives and limits -/

/-- Decay of `exp(t³/3 − zt)` along `t = c + Rω`, `ω³ = −1`. -/
theorem airyIncF_bound (z : ℂ) {K : ℝ} (hK : 0 ≤ K) : ∃ C, ∀ (c ω : ℂ) (R : ℝ), ‖c‖ ≤ K →
    ω ^ 3 = -1 → ‖ω‖ = 1 → 0 ≤ R → ‖airyIncF z (c + R * ω)‖ ≤ C * Real.exp (-R) := by
  obtain ⟨C, hC⟩ := reidF_bound 0 0 (by simp) (norm_nonneg z) hK
  refine ⟨C, fun c ω R hc hω hω1 hR => ?_⟩
  rw [airyIncF_eq, show -(c + R * ω) = -c + R * -ω by ring]
  exact hC z (-c) (-ω) R le_rfl (by rwa [norm_neg]) (by rw [neg_pow, hω]; norm_num)
    (by rwa [norm_neg]) hR (Or.inr (by simp))

/-- A primitive of `exp(t³/3 − zt)` on `ℂ`. -/
theorem exists_primitive_airyIncF (z : ℂ) : ∃ F : ℂ → ℂ, ∀ t, HasDerivAt F (airyIncF z t) t := by
  obtain ⟨F, -, hF⟩ := exists_primitive_of_simplyConnected isOpen_univ isConnected_univ
    isSimplyConnectedDLMF_univ (fun t _ => (show DifferentiableAt ℂ (airyIncF z) t by
      unfold airyIncF; fun_prop).differentiableWithinAt) (mem_univ (0 : ℂ))
  exact ⟨F, fun t => hF t (mem_univ t)⟩

/-- Along any ray in a direction `ω` with `ω³ = −1`, a primitive tends to `F(0) + ∫_0^{∞ω}`. -/
theorem tendsto_primitive_airyIncF {z : ℂ} {F : ℂ → ℂ} (hF : ∀ t, HasDerivAt F (airyIncF z t) t)
    {ω : ℂ} (hω : ω ^ 3 = -1) (hω1 : ‖ω‖ = 1) (a : ℂ) :
    Tendsto (fun R : ℝ => F (a + R * ω)) atTop (𝓝 (F 0 + vray (airyIncF z) 0 ω)) := by
  obtain ⟨C, hC⟩ := airyIncF_bound z (norm_nonneg a)
  have hint : IntegrableOn (fun r : ℝ => ω * airyIncF z (0 + r * ω)) (Ioi 0) :=
    integrableOn_vray hω1 ((continuous_airyIncF z).comp (by fun_prop)).continuousOn
      fun r hr => hC 0 ω r (by simp) hω hω1 hr.le
  have t0 := tendsto_vray (F := F) (a := 0) (fun r _ => hF _)
    ((continuous_airyIncF z).comp (by fun_prop)).continuousOn hint
  have hd := tendsto_sub_of_seg (U := univ) (fun t _ => hF t) (continuous_airyIncF z).continuousOn
    (a := 0) (b := a) (ω := ω) (R₀ := 0) (C := C) (fun _ _ _ _ => mem_univ _) fun R hR s hs => by
      have hc : ‖(0 : ℂ) + s * (a - 0)‖ ≤ ‖a‖ := by
        rw [zero_add, sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
        exact mul_le_of_le_one_left (norm_nonneg a) hs.2
      have := hC _ ω R hc hω hω1 hR
      rwa [show (0 : ℂ) + s * (a - 0) + R * ω = 0 + R * ω + s * (a - 0) by ring] at this
  have := t0.add hd
  simp only [zero_add, add_sub_cancel, add_zero] at this
  exact this

theorem airySeg_eq {z : ℂ} {F : ℂ → ℂ} (hF : ∀ t, HasDerivAt F (airyIncF z t) t) (w : ℂ) :
    airySeg z w = F w - F 0 := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => F (s * w)) (w * airyIncF z (s * w)) s :=
    fun s _ => by
      have h : HasDerivAt (fun r : ℝ => (r : ℂ) * w) w s := by
        simpa using hasDerivAt_ray_param 0 w s
      exact ((hF (s * w)).comp s h).congr_deriv (mul_comm _ _)
  rw [airySeg, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul ((continuous_airyIncF z).comp (by fun_prop))).intervalIntegrable _ _)]
  simp

theorem norm_downDir : ‖cexp (-(π * I / 3))‖ = 1 := by
  rw [airyOmega_eq.2]; exact norm_zeta12_pow 10

theorem norm_upDir : ‖cexp (π * I / 3)‖ = 1 := by
  rw [airyOmega_eq.1]; exact norm_zeta12_pow 2

/-- **DLMF §9.14**, lower-limit form: `w ↦ (2πi)⁻¹∫_{∞e^{−πi/3}}^{w}` has derivative
`(2πi)⁻¹ exp(w³/3 − zw)`, tends to `0` as `w → ∞e^{−πi/3}` and to `Ai(z)` as `w → ∞e^{πi/3}`
(along any ray `a + Re^{∓πi/3}`). -/
theorem dlmf_9_14_lower (z : ℂ) :
    (∀ w, HasDerivAt (airyIncLower z) ((2 * π * I)⁻¹ * airyIncF z w) w) ∧
    (∀ a : ℂ, Tendsto (fun R : ℝ => airyIncLower z (a + R * cexp (-(π * I / 3)))) atTop (𝓝 0)) ∧
    (∀ a : ℂ, Tendsto (fun R : ℝ => airyIncLower z (a + R * cexp (π * I / 3))) atTop
      (𝓝 (airyAi z))) := by
  obtain ⟨F, hF⟩ := exists_primitive_airyIncF z
  have e : airyIncLower z = fun w => (2 * π * I)⁻¹ *
      (F w - (F 0 + vray (airyIncF z) 0 (cexp (-(π * I / 3))))) := funext fun w => by
    rw [airyIncLower, airySeg_eq hF]; ring
  refine ⟨fun w => ?_, fun a => ?_, fun a => ?_⟩
  · rw [e]; exact ((hF w).sub_const _).const_mul _
  · rw [e]
    have := ((tendsto_primitive_airyIncF hF downDir_cube norm_downDir a).sub_const
      (F 0 + vray (airyIncF z) 0 (cexp (-(π * I / 3))))).const_mul (2 * π * I)⁻¹
    simpa using this
  · rw [e]
    have := ((tendsto_primitive_airyIncF hF upDir_cube norm_upDir a).sub_const
      (F 0 + vray (airyIncF z) 0 (cexp (-(π * I / 3))))).const_mul (2 * π * I)⁻¹
    convert this using 2
    rw [dlmf_9_5_4, ← vray_airyIncF upDir_cube, ← vray_airyIncF downDir_cube]
    field_simp
    ring

/-- **DLMF §9.14**, upper-limit form: `w ↦ (2πi)⁻¹∫_{w}^{∞e^{πi/3}}` has derivative
`−(2πi)⁻¹ exp(w³/3 − zw)`, tends to `0` as `w → ∞e^{πi/3}` and to `Ai(z)` as `w → ∞e^{−πi/3}`. -/
theorem dlmf_9_14_upper (z : ℂ) :
    (∀ w, HasDerivAt (airyIncUpper z) (-((2 * π * I)⁻¹ * airyIncF z w)) w) ∧
    (∀ a : ℂ, Tendsto (fun R : ℝ => airyIncUpper z (a + R * cexp (π * I / 3))) atTop (𝓝 0)) ∧
    (∀ a : ℂ, Tendsto (fun R : ℝ => airyIncUpper z (a + R * cexp (-(π * I / 3)))) atTop
      (𝓝 (airyAi z))) := by
  have e : airyIncUpper z = fun w => airyAi z - airyIncLower z w :=
    funext fun w => by rw [← dlmf_9_14_sum z w]; ring
  obtain ⟨h1, h2, h3⟩ := dlmf_9_14_lower z
  refine ⟨fun w => ?_, fun a => ?_, fun a => ?_⟩
  · rw [e]; exact (h1 w).const_sub _
  · rw [e]; simpa using (h3 a).const_sub (airyAi z)
  · rw [e]; simpa using (h2 a).const_sub (airyAi z)

/-- **Well-definedness (path independence)**: `airyIncLower z` is the only antiderivative of
`(2πi)⁻¹ exp(w³/3 − zw)` that tends to `0` along the ray `Re^{−πi/3}`. -/
theorem dlmf_9_14_lower_unique {z : ℂ} {H : ℂ → ℂ}
    (hH : ∀ w, HasDerivAt H ((2 * π * I)⁻¹ * airyIncF z w) w)
    (h0 : Tendsto (fun R : ℝ => H (R * cexp (-(π * I / 3)))) atTop (𝓝 0)) :
    H = airyIncLower z := by
  obtain ⟨h1, h2, -⟩ := dlmf_9_14_lower z
  have hd : ∀ w, HasDerivAt (fun w => H w - airyIncLower z w) 0 w := fun w => by
    have := (hH w).sub (h1 w)
    rw [sub_self] at this
    exact this
  have hc : ∀ w, H w - airyIncLower z w = H 0 - airyIncLower z 0 := fun w =>
    is_const_of_deriv_eq_zero (fun w => (hd w).differentiableAt) (fun w => (hd w).deriv) w 0
  have hlim := h0.sub (by simpa using h2 0)
  simp only [hc, sub_zero] at hlim
  have hk : H 0 - airyIncLower z 0 = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  funext w
  have := hc w
  rw [hk] at this
  exact sub_eq_zero.1 this

end Azurite.DLMF
