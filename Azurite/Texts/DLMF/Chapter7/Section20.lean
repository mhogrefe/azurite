/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter7.Section19

@[expose] public section

/-!
# §7.20: mathematical applications

* §7.20(i) (asymptotics) consists of references only.
* §7.20(ii): Cornu's spiral `x = C(t)`, `y = S(t)`, `t ≥ 0`.
  - The arc length from the origin is `t` (`cornu_arcLength`).
  - The curvature is `πt` (`cornu_curvature`), hence proportional to the arc length.
  - `dy/dx = tan(πt²/2)` (`cornu_slope`), and the tangent makes the angle `πt²/2` with the
    `x`-axis (`cornu_tangent`).
* §7.20(iii): the normal distribution function 7.20.1, with the probability functions
  `Q(z) = ½ erfc(z/√2)` and `P(z) = ½ erfc(−z/√2)` of §7.1 (`gaussQ`, `gaussP`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### §7.20(ii): Cornu's spiral -/

theorem deriv_fresnelCR (t : ℝ) : deriv fresnelCR t = Real.cos (π / 2 * t ^ 2) :=
  (hasDerivAt_fresnelCR t).deriv

theorem deriv_fresnelSR (t : ℝ) : deriv fresnelSR t = Real.sin (π / 2 * t ^ 2) :=
  (hasDerivAt_fresnelSR t).deriv

/-- The tangent of Cornu's spiral at `P(t)` is `(cos(πt²/2), sin(πt²/2))`: it makes the angle
`πt²/2` with the `x`-axis. -/
theorem cornu_tangent (t : ℝ) :
    deriv fresnelCR t = Real.cos (π / 2 * t ^ 2) ∧ deriv fresnelSR t = Real.sin (π / 2 * t ^ 2) :=
  ⟨deriv_fresnelCR t, deriv_fresnelSR t⟩

/-- `dy/dx = tan(πt²/2)` along Cornu's spiral. -/
theorem cornu_slope (t : ℝ) :
    deriv fresnelSR t / deriv fresnelCR t = Real.tan (π / 2 * t ^ 2) := by
  rw [deriv_fresnelCR, deriv_fresnelSR, Real.tan_eq_sin_div_cos]

/-- The arc length of Cornu's spiral from the origin to `P(t)` is `t`. -/
theorem cornu_arcLength (t : ℝ) :
    ∫ s in (0 : ℝ)..t, √(deriv fresnelCR s ^ 2 + deriv fresnelSR s ^ 2) = t := by
  have : ∀ s : ℝ, √(deriv fresnelCR s ^ 2 + deriv fresnelSR s ^ 2) = 1 := fun s => by
    rw [deriv_fresnelCR, deriv_fresnelSR, Real.cos_sq_add_sin_sq, Real.sqrt_one]
  simp [this]

theorem hasDerivAt_deriv_fresnelCR (t : ℝ) :
    HasDerivAt (deriv fresnelCR) (-(π * t) * Real.sin (π / 2 * t ^ 2)) t := by
  have he : deriv fresnelCR = fun t => Real.cos (π / 2 * t ^ 2) := funext deriv_fresnelCR
  rw [he]
  have h := ((hasDerivAt_pow 2 t).const_mul (π / 2)).cos
  convert h using 1; push_cast; ring

theorem hasDerivAt_deriv_fresnelSR (t : ℝ) :
    HasDerivAt (deriv fresnelSR) (π * t * Real.cos (π / 2 * t ^ 2)) t := by
  have he : deriv fresnelSR = fun t => Real.sin (π / 2 * t ^ 2) := funext deriv_fresnelSR
  rw [he]
  have h := ((hasDerivAt_pow 2 t).const_mul (π / 2)).sin
  convert h using 1; push_cast; ring

/-- The curvature `(x′y″ − y′x″)/(x′² + y′²)^{3/2}` of Cornu's spiral at `P(t)` is `πt`. -/
theorem cornu_curvature (t : ℝ) :
    (deriv fresnelCR t * deriv (deriv fresnelSR) t -
        deriv fresnelSR t * deriv (deriv fresnelCR) t) /
      (deriv fresnelCR t ^ 2 + deriv fresnelSR t ^ 2) ^ ((3 : ℝ) / 2) = π * t := by
  rw [(hasDerivAt_deriv_fresnelSR t).deriv, (hasDerivAt_deriv_fresnelCR t).deriv,
    deriv_fresnelCR, deriv_fresnelSR, Real.cos_sq_add_sin_sq, Real.one_rpow, div_one]
  have := Real.cos_sq_add_sin_sq (π / 2 * t ^ 2)
  linear_combination (π * t) * this

/-- The curvature of Cornu's spiral is proportional to the arc length: it is `π` times `t`. -/
theorem cornu_curvature_eq_pi_mul_arcLength (t : ℝ) :
    (deriv fresnelCR t * deriv (deriv fresnelSR) t -
        deriv fresnelSR t * deriv (deriv fresnelCR) t) /
      (deriv fresnelCR t ^ 2 + deriv fresnelSR t ^ 2) ^ ((3 : ℝ) / 2) =
      π * ∫ s in (0 : ℝ)..t, √(deriv fresnelCR s ^ 2 + deriv fresnelSR s ^ 2) := by
  rw [cornu_curvature, cornu_arcLength]

/-! ### §7.20(iii): the normal distribution function -/

/-- **§7.1**: the probability function `Q(z) = ½ erfc(z/√2)`. -/
noncomputable def gaussQ (z : ℂ) : ℂ := 1 / 2 * erfc (z / ((√2 : ℝ) : ℂ))

/-- **§7.1**: the probability function `P(z) = Φ(z) = ½ erfc(−z/√2)`. -/
noncomputable def gaussP (z : ℂ) : ℂ := 1 / 2 * erfc (-z / ((√2 : ℝ) : ℂ))

theorem tendsto_BZerfc_atTop : Tendsto BZ.erfc atTop (𝓝 0) := by
  have h := tendsto_BZerf_atTop.const_sub (1 : ℝ)
  rw [sub_self] at h
  refine h.congr fun x => ?_
  simp [BZ.erf]

/-- The normal distribution function in real form:
`(1/(σ√(2π))) ∫_{−∞}^x e^{−(t−m)²/(2σ²)} dt = ½ erfc((m − x)/(σ√2))`. -/
theorem normal_cdf_eq_erfc (x m : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    1 / (σ * √(2 * π)) * ∫ t in Iic x, Real.exp (-(t - m) ^ 2 / (2 * σ ^ 2)) =
      1 / 2 * BZ.erfc ((m - x) / (σ * √2)) := by
  have hs2 : 0 < √2 := by positivity
  have hpi : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hs2pi : √(2 * π) = √2 * √π := Real.sqrt_mul (by norm_num) _
  set F : ℝ → ℝ := fun y => σ * √(2 * π) / 2 * BZ.erfc ((m - y) / (σ * √2)) with hF
  have hd : ∀ y, HasDerivAt F (Real.exp (-(y - m) ^ 2 / (2 * σ ^ 2))) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => (m - y) / (σ * √2)) (-1 / (σ * √2)) y := by
      simpa using ((hasDerivAt_id y).const_sub m).div_const (σ * √2)
    have h2 := ((hasDerivAt_BZerfc ((m - y) / (σ * √2))).comp y h1).const_mul
      (σ * √(2 * π) / 2)
    have h3 : HasDerivAt F _ y := h2
    convert h3 using 1
    rw [hs2pi]
    have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [show -((m - y) / (σ * √2)) ^ 2 = -(y - m) ^ 2 / (2 * σ ^ 2) by
      rw [div_pow, mul_pow, hsq]; ring]
    field_simp
  have hint : IntegrableOn (fun t => Real.exp (-(t - m) ^ 2 / (2 * σ ^ 2))) (Iic x) := by
    have h := (integrable_exp_neg_mul_sq (b := 1 / (2 * σ ^ 2)) (by positivity)).comp_sub_right m
    refine (h.congr (Eventually.of_forall fun t => ?_)).integrableOn
    simp only; congr 1; ring
  have hlim : Tendsto F atBot (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => (m - y) / (σ * √2)) atBot atTop := by
      refine Tendsto.atTop_div_const (by positivity) ?_
      exact tendsto_atTop_add_const_left _ m tendsto_neg_atBot_atTop |>.congr fun y => by ring
    have h2 := (tendsto_BZerfc_atTop.comp h1).const_mul (σ * √(2 * π) / 2)
    rw [mul_zero] at h2
    exact h2
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun y _ => hd y) hint hlim, sub_zero, hF]
  have : 0 < √(2 * π) := by positivity
  field_simp

/-- **DLMF 7.20.1**: the normal distribution function with mean `m` and standard deviation `σ`:
`(1/(σ√(2π))) ∫_{−∞}^x e^{−(t−m)²/(2σ²)} dt = ½ erfc((m − x)/(σ√2)) = Q((m − x)/σ)
= P((x − m)/σ)`. -/
theorem dlmf_7_20_1 (x m : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (((1 / (σ * √(2 * π)) * ∫ t in Iic x, Real.exp (-(t - m) ^ 2 / (2 * σ ^ 2))) : ℝ) : ℂ) =
        1 / 2 * erfc (((m - x) / (σ * √2) : ℝ) : ℂ) ∧
      1 / 2 * erfc (((m - x) / (σ * √2) : ℝ) : ℂ) = gaussQ (((m - x) / σ : ℝ) : ℂ) ∧
      gaussQ (((m - x) / σ : ℝ) : ℂ) = gaussP (((x - m) / σ : ℝ) : ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [normal_cdf_eq_erfc x m hσ, erfc_ofReal]; push_cast; ring
  · rw [gaussQ]; congr 2; push_cast; field_simp
  · rw [gaussQ, gaussP]; congr 2; push_cast; ring

end Azurite.DLMF
