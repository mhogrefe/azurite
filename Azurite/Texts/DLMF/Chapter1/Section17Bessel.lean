/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter1.Section14LaplaceInversion
public import Azurite.Texts.DLMF.Chapter10.Section22Hankel
public import Azurite.Texts.DLMF.Chapter10.Section48

@[expose] public section

/-!
# DLMF §1.17(ii): the Dirac delta by Bessel functions and spherical Bessel functions

1.17.13 and 1.17.14 are read as the other formulas of §1.17(ii) in `Section17Integral.lean`: with a test function `φ` and the integrals
interchanged, the integral over `t` as `lim_{R → ∞}∫_0^R`. Both are Hankel's inversion theorem 10.22.77.

* **1.17.13** (`dlmf_1_17_13`), `δ(x − a) = x∫_0^∞ tJ_ν(xt)J_ν(at)dt`, for real `ν > −1` (DLMF: `ℜν > −1`; 10.22.77 is for real `ν`).
* **1.17.14** (`dlmf_1_17_14`), `δ(x − a) = (2xa/π)∫_0^∞ t²𝗃_ℓ(xt)𝗃_ℓ(at)dt`, `ℓ = 0, 1, 2, …`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- **DLMF 1.17.13**, real `ν > −1`: `∫_0^∞ tJ_ν(at)(∫_0^∞ xJ_ν(xt)φ(x)dx)dt = φ(a)` if `φ` has bounded variation near `a > 0`, is
continuous at `a`, `∫_0^∞ x^{1/2}|φ(x)|dx < ∞`, and, for `ν < −½`, `∫_0^1 x^{ν+1}|φ(x)|dx < ∞`. -/
theorem dlmf_1_17_13 {ν : ℝ} (hν : -1 < ν) {φ : ℝ → ℂ} (hφ : IntegrableOn (fun x => (√x : ℂ) * φ x) (Ioi 0))
    (hφ1 : ν < -(1 / 2) → IntegrableOn (fun x => x ^ (ν + 1) * ‖φ x‖) (Ioc 0 1)) {a δ : ℝ} (hδ : 0 < δ) (hδa : δ < a)
    (hbv : BoundedVariationOn φ (Icc (a - δ) (a + δ))) (hc : ContinuousAt φ a) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, (t : ℂ) * besselJ ν (a * t) * ∫ x in Ioi (0 : ℝ), (x : ℂ) * besselJ ν (x * t) * φ x) atTop
      (𝓝 (φ a)) := by
  have ha : 0 < a := hδ.trans hδa
  have hsa : ((√a : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 ha).ne'
  have hsq : ∀ x : ℝ, 0 < x → ((√x : ℝ) : ℂ) * ((√x : ℝ) : ℂ) = x := fun x hx => by rw [← ofReal_mul, Real.mul_self_sqrt hx.le]
  have hmono : BoundedVariationOn (fun x => ((√x : ℝ) : ℂ)) (Icc (a - δ) (a + δ)) := by
    have h := (Real.sqrt_monotone.monotoneOn (Icc (a - δ) (a + δ))).locallyBoundedVariationOn (a - δ) (a + δ)
      ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
    rw [inter_self] at h
    exact isometry_ofReal.lipschitzWith.comp_boundedVariationOn h
  have hmem : a ∈ Icc (a - δ) (a + δ) := ⟨by linarith, by linarith⟩
  have hB : ∀ x ∈ Icc (a - δ) (a + δ), ‖φ x‖ ≤ ‖φ a‖ + (eVariationOn φ (Icc (a - δ) (a + δ))).toReal := fun x hx => by
    have h1 := hbv.dist_le hx hmem
    rw [dist_eq_norm] at h1
    have h2 := norm_add_le (φ a) (φ x - φ a)
    rw [add_sub_cancel] at h2
    linarith
  have hA : ∀ x ∈ Icc (a - δ) (a + δ), ‖((√x : ℝ) : ℂ)‖ ≤ √(a + δ) := fun x hx => by
    rw [norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg x)]; exact Real.sqrt_le_sqrt hx.2
  have hf1 : ν < -(1 / 2) → IntegrableOn (fun x => x ^ (ν + 1 / 2) * ‖((√x : ℝ) : ℂ) * φ x‖) (Ioc 0 1) := fun h =>
    (hφ1 h).congr_fun (fun x hx => by
      beta_reduce
      rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg x), Real.sqrt_eq_rpow, ← mul_assoc, ← Real.rpow_add hx.1]
      congr 2; ring) measurableSet_Ioc
  have h := (dlmf_10_22_77_continuousAt hν (f := fun x => ((√x : ℝ) : ℂ) * φ x) hφ hf1 hδ hδa (boundedVariationOn_mul hmono hbv hA hB)
    ((continuous_ofReal.comp Real.continuous_sqrt).continuousAt.mul hc)).const_mul ((√a : ℝ) : ℂ)⁻¹
  rw [inv_mul_cancel_left₀ hsa] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
  rw [uIoc_of_le hR] at ht
  have ht0 : 0 < t := ht.1
  have e : hankelTransform ν (fun x => ((√x : ℝ) : ℂ) * φ x) t =
      ((√t : ℝ) : ℂ) * ∫ x in Ioi (0 : ℝ), (x : ℂ) * besselJ ν (x * t) * φ x := by
    rw [hankelTransform, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [Real.sqrt_mul (le_of_lt hx), ofReal_mul]
    linear_combination (φ x * besselJ ν (x * t) * (√t : ℝ)) * hsq x hx
  rw [e, Real.sqrt_mul ht0.le, ofReal_mul, mul_comm (t : ℂ) (a : ℂ), ← hsq t ht0]
  field_simp

/-- **DLMF 1.17.14**, `ℓ = 0, 1, 2, …`: `(2a/π)∫_0^∞ t²𝗃_ℓ(at)(∫_0^∞ x𝗃_ℓ(xt)φ(x)dx)dt = φ(a)` if `φ` is integrable on `(0, ∞)`, has bounded
variation near `a > 0` and is continuous at `a`. -/
theorem dlmf_1_17_14 (l : ℕ) {φ : ℝ → ℂ} (hφ : IntegrableOn φ (Ioi 0)) {a δ : ℝ} (hδ : 0 < δ) (hδa : δ < a)
    (hbv : BoundedVariationOn φ (Icc (a - δ) (a + δ))) (hc : ContinuousAt φ a) :
    Tendsto (fun R : ℝ => ((2 * a / π : ℝ) : ℂ) * ∫ t in (0 : ℝ)..R,
      (t : ℂ) ^ 2 * sphJ l (a * t) * ∫ x in Ioi (0 : ℝ), (x : ℂ) * sphJ l (x * t) * φ x) atTop (𝓝 (φ a)) := by
  have ha : 0 < a := hδ.trans hδa
  have hπ := Real.pi_pos
  have hν : -1 < (l : ℝ) + 1 / 2 := by have := half_nonneg l; linarith
  have h := dlmf_10_22_77_continuousAt hν hφ (fun h => absurd h (by have := half_nonneg l; linarith)) hδ hδa hbv hc
  -- `y𝗃_ℓ(y) = √(½π)·√y J_{ℓ+½}(y)`
  have key : ∀ y : ℝ, 0 < y → (y : ℂ) * sphJ l y = ((√(π / 2) : ℝ) : ℂ) * (besselJ ((l + 1 / 2 : ℝ) : ℂ) y * ((√y : ℝ) : ℂ)) := fun y hy => by
    have hy2 : ((√y : ℝ) : ℂ) * ((√y : ℝ) : ℂ) = y := by rw [← ofReal_mul, Real.mul_self_sqrt hy.le]
    have hy0 : ((√y : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hy).ne'
    rw [(dlmf_10_47_3 l (ofReal_ne_zero.2 hy.ne')).1, sphPre_ofReal hy, sphPreR, Real.sqrt_div (by positivity), cast_half, ofReal_div, ← hy2]
    field_simp
  have hs2 : ((√(π / 2) : ℝ) : ℂ) * ((√(π / 2) : ℝ) : ℂ) = π / 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
  rw [uIoc_of_le hR] at ht
  have ht0 : 0 < t := ht.1
  have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht0.ne'
  have e : ∫ x in Ioi (0 : ℝ), (x : ℂ) * sphJ l (x * t) * φ x =
      (t : ℂ)⁻¹ * ((√(π / 2) : ℝ) : ℂ) * hankelTransform (l + 1 / 2) φ t := by
    rw [hankelTransform, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have h1 := key (x * t) (mul_pos hx ht0)
    rw [ofReal_mul] at h1
    generalize besselJ ((l + 1 / 2 : ℝ) : ℂ) (x * t) = B at h1 ⊢
    refine mul_left_cancel₀ htc ?_
    have h4 : (t : ℂ) * (t : ℂ)⁻¹ = 1 := mul_inv_cancel₀ htc
    linear_combination φ x * h1 - ((√(π / 2) : ℝ) : ℂ) * φ x * B * ((√(x * t) : ℝ) : ℂ) * h4
  have h2 := key (t * a) (mul_pos ht0 ha)
  rw [ofReal_mul] at h2
  rw [e, mul_comm (a : ℂ) t]
  generalize hankelTransform (l + 1 / 2) φ t = H
  generalize besselJ ((l + 1 / 2 : ℝ) : ℂ) (t * a) = B at h2 ⊢
  have h4 : (t : ℂ) * (t : ℂ)⁻¹ = 1 := mul_inv_cancel₀ htc
  have h5 : (π : ℂ) * (π : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hπ0
  have h6 : ((2 * a / π : ℝ) : ℂ) * ((t : ℂ) ^ 2 * sphJ l (t * a) * ((t : ℂ)⁻¹ * ((√(π / 2) : ℝ) : ℂ) * H)) =
      2 * (π : ℂ)⁻¹ * ((√(π / 2) : ℝ) : ℂ) * H * (t * a * sphJ l (t * a)) := by
    push_cast
    linear_combination (2 * a * (π : ℂ)⁻¹ * t * sphJ l (t * a) * ((√(π / 2) : ℝ) : ℂ) * H) * h4
  rw [h6, h2]
  linear_combination (-(2 * (π : ℂ)⁻¹ * H * B * ((√(t * a) : ℝ) : ℂ))) * hs2 - (H * B * ((√(t * a) : ℝ) : ℂ)) * h5

end Azurite.DLMF
