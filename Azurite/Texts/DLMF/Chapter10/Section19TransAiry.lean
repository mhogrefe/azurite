/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section19TransCoeff
public import Azurite.Texts.DLMF.Chapter9.Section5
public import Mathlib.Data.List.TakeWhile

@[expose] public section

/-!
# Airy-type ray integrals for the transition region

`trRayI θ m a = ∫_0^∞ e^{iθ} (re^{iθ})^m exp((re^{iθ})³/6 + a re^{iθ}) dr`, the integral of
`s^m e^{s³/6 + as}` along the ray `arg s = θ`. It converges when `cos 3θ < 0` (a valley of `s³`),
and it does not depend on `θ` within a valley (`trRayI_rotate`): its `θ`-derivative is `i` times the
integral of an `r`-derivative that vanishes at both ends. Differentiating in `a` raises `m`
(`hasDerivAt_trRayI`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-- `e^{iθ}`. -/
noncomputable def trDir (θ : ℝ) : ℂ := cexp (θ * I)

/-- `E(z) = exp(z³/6 + az)`. -/
noncomputable def cubE (a z : ℂ) : ℂ := cexp (z ^ 3 / 6 + a * z)

/-- The integrand `e^{iθ} z^m E(z)`, `z = re^{iθ}`. -/
noncomputable def trRayF (θ : ℝ) (m : ℕ) (a : ℂ) (r : ℝ) : ℂ :=
  trDir θ * ((r : ℂ) * trDir θ) ^ m * cubE a ((r : ℂ) * trDir θ)

/-- `∫_0^∞ e^{iθ} (re^{iθ})^m E(re^{iθ}) dr`. -/
noncomputable def trRayI (θ : ℝ) (m : ℕ) (a : ℂ) : ℂ := ∫ r in Ioi (0 : ℝ), trRayF θ m a r

theorem norm_trDir (θ : ℝ) : ‖trDir θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

theorem re_cube_ray (θ r : ℝ) : (((r : ℂ) * trDir θ) ^ 3).re = r ^ 3 * Real.cos (3 * θ) := by
  rw [mul_pow, trDir, ← Complex.exp_natCast_mul, show ((3 : ℕ) : ℂ) * (θ * I) = ((3 * θ : ℝ) : ℂ) * I
    by push_cast; ring, ← ofReal_pow, re_ofReal_mul, exp_ofReal_mul_I_re]

/-- `‖E(re^{iθ})‖ ≤ exp(−κr³/6 + ‖a‖r)` when `cos 3θ ≤ −κ`. -/
theorem norm_cubE_ray_le {θ κ : ℝ} (hθ : Real.cos (3 * θ) ≤ -κ) (a : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ‖cubE a ((r : ℂ) * trDir θ)‖ ≤ Real.exp (-(κ * r ^ 3 / 6) + ‖a‖ * r) := by
  rw [cubE, Complex.norm_exp]
  refine Real.exp_le_exp.2 ?_
  have h3 : (((r : ℂ) * trDir θ) ^ 3 / 6).re = (((r : ℂ) * trDir θ) ^ 3).re / 6 := by
    simp
  rw [add_re, h3]
  have h1 := re_cube_ray θ r
  have h2 : (a * ((r : ℂ) * trDir θ)).re ≤ ‖a‖ * r := by
    refine (Complex.re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, norm_trDir, Complex.norm_real, Real.norm_of_nonneg hr, mul_one]
  rw [h1]
  have : r ^ 3 * Real.cos (3 * θ) ≤ r ^ 3 * (-κ) := mul_le_mul_of_nonneg_left hθ (by positivity)
  linarith

/-- `Br − κr³/6 ≤ (B + 1)(6(B + 1)/κ + 1) − r` for `r ≥ 0`. -/
theorem cubic_exponent_le' {B κ r : ℝ} (hB : 0 ≤ B) (hκ : 0 < κ) (hr : 0 ≤ r) :
    B * r - κ * r ^ 3 / 6 ≤ (B + 1) * (6 * (B + 1) / κ + 1) - r := by
  rcases le_or_gt (6 * (B + 1) / κ) (r ^ 2) with h | h
  · have h' : 6 * (B + 1) ≤ κ * r ^ 2 := by rw [div_le_iff₀ hκ] at h; linarith
    have : (B + 1) * r ≤ κ * r ^ 3 / 6 := by nlinarith
    have : 0 ≤ (B + 1) * (6 * (B + 1) / κ + 1) := by positivity
    nlinarith
  · have hr1 : r ≤ 6 * (B + 1) / κ + 1 := by nlinarith
    have : 0 ≤ κ * r ^ 3 := by positivity
    nlinarith

/-- The dominating function `C r^k e^{−r}`. -/
theorem trRayF_bound {θ κ : ℝ} (hκ : 0 < κ) (hθ : Real.cos (3 * θ) ≤ -κ) (m : ℕ) {a : ℂ} {B : ℝ}
    (ha : ‖a‖ ≤ B) {r : ℝ} (hr : 0 ≤ r) :
    ‖trRayF θ m a r‖ ≤ Real.exp ((B + 1) * (6 * (B + 1) / κ + 1)) * (r ^ (m : ℝ) * Real.exp (-(1 * r))) := by
  have hB : 0 ≤ B := (norm_nonneg a).trans ha
  rw [trRayF, norm_mul, norm_mul, norm_trDir, norm_pow, norm_mul, norm_trDir, Complex.norm_real,
    Real.norm_of_nonneg hr, one_mul, mul_one, Real.rpow_natCast]
  have h1 := norm_cubE_ray_le hθ a hr
  have h2 : Real.exp (-(κ * r ^ 3 / 6) + ‖a‖ * r) ≤
      Real.exp ((B + 1) * (6 * (B + 1) / κ + 1)) * Real.exp (-(1 * r)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := cubic_exponent_le' hB hκ hr
    have : ‖a‖ * r ≤ B * r := mul_le_mul_of_nonneg_right ha hr
    linarith
  calc r ^ m * ‖cubE a ((r : ℂ) * trDir θ)‖ ≤ r ^ m * (Real.exp ((B + 1) * (6 * (B + 1) / κ + 1)) *
      Real.exp (-(1 * r))) := by gcongr; exact h1.trans h2
    _ = _ := by ring

theorem continuous_trRayF (θ : ℝ) (m : ℕ) (a : ℂ) : Continuous (trRayF θ m a) := by
  unfold trRayF cubE; fun_prop

theorem integrableOn_trRayF {θ : ℝ} (hθ : Real.cos (3 * θ) < 0) (m : ℕ) (a : ℂ) :
    IntegrableOn (trRayF θ m a) (Ioi 0) := by
  have hκ : 0 < -Real.cos (3 * θ) := by linarith
  have hb : IntegrableOn (fun r : ℝ => Real.exp ((‖a‖ + 1) * (6 * (‖a‖ + 1) / -Real.cos (3 * θ) + 1)) *
      (r ^ (m : ℝ) * Real.exp (-(1 * r)))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul (by have := (m.cast_nonneg : (0 : ℝ) ≤ m); linarith)
      one_pos).const_mul _
  refine hb.mono' (continuous_trRayF θ m a).aestronglyMeasurable ?_
  exact (ae_restrict_mem measurableSet_Ioi).mono fun r hr =>
    trRayF_bound hκ (by linarith) m le_rfl (le_of_lt hr)

/-! ### Rotation within a valley -/

/-- `Ψ(z) = z^{m+1} E(z)`. -/
noncomputable def trPsi (m : ℕ) (a z : ℂ) : ℂ := z ^ (m + 1) * cubE a z

/-- `Ψ′(z) = ((m + 1)z^m + z^{m+1}(z²/2 + a)) E(z)`. -/
noncomputable def trPsi' (m : ℕ) (a z : ℂ) : ℂ :=
  (((m + 1 : ℕ) : ℂ) * z ^ m + z ^ (m + 1) * (z ^ 2 / 2 + a)) * cubE a z

theorem hasDerivAt_cubE (a z : ℂ) : HasDerivAt (cubE a) ((z ^ 2 / 2 + a) * cubE a z) z := by
  have hi : HasDerivAt (fun z : ℂ => z ^ 3 / 6 + a * z) (z ^ 2 / 2 + a) z := by
    have := ((hasDerivAt_pow 3 z).div_const 6).add ((hasDerivAt_id' z).const_mul a)
    convert this using 1
    push_cast; ring
  exact hi.cexp.congr_deriv (by rw [cubE]; ring)

theorem hasDerivAt_trPsi (m : ℕ) (a z : ℂ) : HasDerivAt (trPsi m a) (trPsi' m a z) z := by
  exact ((hasDerivAt_pow (m + 1) z).mul (hasDerivAt_cubE a z)).congr_deriv
    (by simp only [trPsi', Nat.add_sub_cancel]; ring)

theorem trRayF_eq_psi (θ : ℝ) (m : ℕ) (a : ℂ) {r : ℝ} (hr : r ≠ 0) :
    trRayF θ m a r = trPsi m a ((r : ℂ) * trDir θ) / r := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  simp only [trRayF, trPsi]
  field_simp
  ring

theorem hasDerivAt_trDir (θ : ℝ) : HasDerivAt trDir (trDir θ * I) θ := by
  have h : HasDerivAt (fun θ : ℝ => (θ : ℂ) * I) I θ := by
    simpa using (hasDerivAt_id θ).ofReal_comp.mul_const I
  exact h.cexp

theorem norm_trPsi'_le {θ κ : ℝ} (hκ : 0 < κ) (hθ : Real.cos (3 * θ) ≤ -κ) (m : ℕ) {a : ℂ}
    {B : ℝ} (ha : ‖a‖ ≤ B) {r : ℝ} (hr : 0 ≤ r) :
    ‖trPsi' m a ((r : ℂ) * trDir θ)‖ ≤ Real.exp ((B + 1) * (6 * (B + 1) / κ + 1)) *
      ((m + 1 + B) * (r ^ m + r ^ (m + 1) + r ^ (m + 3)) * Real.exp (-r)) := by
  have hB : 0 ≤ B := (norm_nonneg a).trans ha
  have hz : ‖(r : ℂ) * trDir θ‖ = r := by
    rw [norm_mul, norm_trDir, Complex.norm_real, Real.norm_of_nonneg hr, mul_one]
  have hE := norm_cubE_ray_le hθ a hr
  have hE2 : Real.exp (-(κ * r ^ 3 / 6) + ‖a‖ * r) ≤
      Real.exp ((B + 1) * (6 * (B + 1) / κ + 1)) * Real.exp (-r) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := cubic_exponent_le' hB hκ hr
    have : ‖a‖ * r ≤ B * r := mul_le_mul_of_nonneg_right ha hr
    linarith
  have hP : ‖((m + 1 : ℕ) : ℂ) * ((r : ℂ) * trDir θ) ^ m +
      ((r : ℂ) * trDir θ) ^ (m + 1) * (((r : ℂ) * trDir θ) ^ 2 / 2 + a)‖ ≤
      (m + 1 + B) * (r ^ m + r ^ (m + 1) + r ^ (m + 3)) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, norm_pow, hz, Complex.norm_natCast]
    have h1 : ‖((r : ℂ) * trDir θ) ^ 2 / 2 + a‖ ≤ r ^ 2 / 2 + B := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_div, norm_pow, hz]; simp only [Complex.norm_ofNat]; linarith
    have h2 : r ^ (m + 1) * ‖((r : ℂ) * trDir θ) ^ 2 / 2 + a‖ ≤ r ^ (m + 1) * (r ^ 2 / 2 + B) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : r ^ (m + 1) * (r ^ 2 / 2 + B) = r ^ (m + 3) / 2 + B * r ^ (m + 1) := by ring
    have h4 : (0 : ℝ) ≤ r ^ m := by positivity
    have h5 : (0 : ℝ) ≤ r ^ (m + 1) := by positivity
    have h6 : (0 : ℝ) ≤ r ^ (m + 3) := by positivity
    push_cast
    nlinarith
  rw [trPsi', norm_mul]
  calc _ ≤ (m + 1 + B) * (r ^ m + r ^ (m + 1) + r ^ (m + 3)) *
        (Real.exp ((B + 1) * (6 * (B + 1) / κ + 1)) * Real.exp (-r)) :=
        mul_le_mul hP (hE.trans hE2) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem integrableOn_pow_exp_neg (k : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ k * Real.exp (-r)) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul (s := (k : ℝ))
    (by have := (k.cast_nonneg : (0 : ℝ) ≤ k); linarith) one_pos
  refine this.congr_fun (fun r hr => ?_) measurableSet_Ioi
  simp [Real.rpow_natCast]

/-- The `θ`-derivative of the ray integral vanishes in a valley. -/
theorem hasDerivAt_trRayI_theta {θ₀ : ℝ} (hθ : Real.cos (3 * θ₀) < 0) (m : ℕ) (a : ℂ) :
    HasDerivAt (fun θ => trRayI θ m a) 0 θ₀ := by
  set c₀ := -Real.cos (3 * θ₀)
  have hc₀ : 0 < c₀ := by simp only [c₀]; linarith
  set κ := c₀ / 2
  have hκ : 0 < κ := by positivity
  set K := (‖a‖ + 1) * (6 * (‖a‖ + 1) / κ + 1)
  have hball : ∀ θ ∈ Metric.ball θ₀ (c₀ / 6), Real.cos (3 * θ) ≤ -κ := fun θ hθ' => by
    rw [Metric.mem_ball, Real.dist_eq] at hθ'
    have h := Real.abs_cos_sub_cos_le (3 * θ) (3 * θ₀)
    rw [show 3 * θ - 3 * θ₀ = 3 * (θ - θ₀) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
      at h
    have := (abs_le.1 h).2
    simp only [κ, c₀] at *
    linarith
  set bound := fun r : ℝ => Real.exp K * ((m + 1 + ‖a‖) * (r ^ m + r ^ (m + 1) + r ^ (m + 3)) *
    Real.exp (-r))
  have hbint : IntegrableOn bound (Ioi 0) := by
    have := (((integrableOn_pow_exp_neg m).add (integrableOn_pow_exp_neg (m + 1))).add
      (integrableOn_pow_exp_neg (m + 3))).const_mul (Real.exp K * (m + 1 + ‖a‖))
    exact IntegrableOn.congr_fun this (fun r _ => by simp only [bound, Pi.add_apply]; ring)
      measurableSet_Ioi
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun θ r => trRayF θ m a r)
    (F' := fun θ r => I * trDir θ * trPsi' m a ((r : ℂ) * trDir θ))
    (x₀ := θ₀) (bound := bound) (Metric.ball_mem_nhds θ₀ (by positivity : 0 < c₀ / 6))
    (Eventually.of_forall fun θ => (continuous_trRayF θ m a).aestronglyMeasurable)
    (integrableOn_trRayF hθ m a)
    (by unfold trPsi' cubE trDir; fun_prop)
    ((ae_restrict_mem measurableSet_Ioi).mono fun r hr θ hθ' => by
      rw [norm_mul, norm_mul, Complex.norm_I, norm_trDir, one_mul, one_mul]
      exact norm_trPsi'_le hκ (hball θ hθ') m le_rfl (le_of_lt hr))
    hbint
    ((ae_restrict_mem measurableSet_Ioi).mono fun r hr θ _ => by
      have hr0 : r ≠ 0 := ne_of_gt hr
      have he : (fun θ => trRayF θ m a r) = fun θ => trPsi m a ((r : ℂ) * trDir θ) / r :=
        funext fun θ => trRayF_eq_psi θ m a hr0
      rw [he]
      have h := ((hasDerivAt_trPsi m a _).comp θ ((hasDerivAt_trDir θ).const_mul (r : ℂ))).div_const
        (r : ℂ)
      convert h using 1
      · rfl
      · have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0
        field_simp)
  -- the integral of the derivative vanishes
  have hz : ∫ r in Ioi (0 : ℝ), I * trDir θ₀ * trPsi' m a ((r : ℂ) * trDir θ₀) = 0 := by
    have hfd : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (fun r : ℝ => trPsi m a ((r : ℂ) * trDir θ₀))
        (trPsi' m a ((r : ℂ) * trDir θ₀) * trDir θ₀) r := fun r _ => by
      refine ((hasDerivAt_trPsi m a ((r : ℂ) * trDir θ₀)).comp r
        (((hasDerivAt_id r).ofReal_comp).mul_const (trDir θ₀))).congr_deriv ?_
      simp
    have hint : IntegrableOn (fun r : ℝ => trPsi' m a ((r : ℂ) * trDir θ₀) * trDir θ₀) (Ioi 0) := by
      refine hbint.mono' (by unfold trPsi' cubE trDir; fun_prop) ?_
      exact (ae_restrict_mem measurableSet_Ioi).mono fun r hr => by
        rw [norm_mul, norm_trDir, mul_one]
        exact norm_trPsi'_le hκ (by simp only [κ, c₀]; linarith) m le_rfl (le_of_lt hr)
    have hlim : Tendsto (fun r : ℝ => trPsi m a ((r : ℂ) * trDir θ₀)) atTop (𝓝 0) := by
      have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (m + 1)).const_mul (Real.exp K)
      rw [mul_zero] at h0
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [eventually_ge_atTop 0] with r hr
      rw [trPsi, norm_mul, norm_pow, norm_mul, norm_trDir, Complex.norm_real,
        Real.norm_of_nonneg hr, mul_one]
      have hE := norm_cubE_ray_le (θ := θ₀) (κ := κ) (by simp only [κ, c₀]; linarith) a hr
      have hE2 : Real.exp (-(κ * r ^ 3 / 6) + ‖a‖ * r) ≤ Real.exp K * Real.exp (-r) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have := cubic_exponent_le' (norm_nonneg a) hκ hr
        simp only [K]; linarith
      calc r ^ (m + 1) * ‖cubE a ((r : ℂ) * trDir θ₀)‖ ≤ r ^ (m + 1) * (Real.exp K * Real.exp (-r)) :=
            mul_le_mul_of_nonneg_left (hE.trans hE2) (by positivity)
        _ = Real.exp K * (r ^ (m + 1) * Real.exp (-r)) := by ring
    have hc0 : ContinuousWithinAt (fun r : ℝ => trPsi m a ((r : ℂ) * trDir θ₀)) (Ici 0) 0 :=
      (by unfold trPsi cubE trDir; fun_prop : Continuous fun r : ℝ =>
        trPsi m a ((r : ℂ) * trDir θ₀)).continuousWithinAt
    have h := integral_Ioi_of_hasDerivAt_of_tendsto hc0 hfd hint hlim
    have h0 : trPsi m a (((0 : ℝ) : ℂ) * trDir θ₀) = 0 := by simp [trPsi]
    rw [h0, sub_zero] at h
    have e : (fun r : ℝ => I * trDir θ₀ * trPsi' m a ((r : ℂ) * trDir θ₀)) =
        fun r : ℝ => I * (trPsi' m a ((r : ℂ) * trDir θ₀) * trDir θ₀) :=
      funext fun r : ℝ => by ring
    rw [e, integral_const_mul, h, mul_zero]
  have := key.2
  rw [hz] at this
  exact this

/-- **Rotation**: within a valley (`cos 3θ < 0` on `(α, β)`), `trRayI θ m a` does not depend on `θ`. -/
theorem trRayI_rotate {α β θ₁ θ₂ : ℝ} (hval : ∀ θ ∈ Ioo α β, Real.cos (3 * θ) < 0)
    (h1 : θ₁ ∈ Ioo α β) (h2 : θ₂ ∈ Ioo α β) (m : ℕ) (a : ℂ) : trRayI θ₁ m a = trRayI θ₂ m a :=
  isOpen_Ioo.is_const_of_deriv_eq_zero (f := fun θ => trRayI θ m a) isPreconnected_Ioo
    (fun θ hθ => (hasDerivAt_trRayI_theta (hval θ hθ) m a).differentiableAt.differentiableWithinAt)
    (fun θ hθ => (hasDerivAt_trRayI_theta (hval θ hθ) m a).deriv) h1 h2

/-! ### The `a`-derivative -/

theorem hasDerivAt_trRayF_a (θ : ℝ) (m : ℕ) (a : ℂ) (r : ℝ) :
    HasDerivAt (fun a => trRayF θ m a r) (trRayF θ (m + 1) a r) a := by
  have hi : HasDerivAt (fun a : ℂ => ((r : ℂ) * trDir θ) ^ 3 / 6 + a * ((r : ℂ) * trDir θ))
      ((r : ℂ) * trDir θ) a := by
    have := ((hasDerivAt_id a).mul_const ((r : ℂ) * trDir θ)).const_add
      (((r : ℂ) * trDir θ) ^ 3 / 6)
    simpa using this
  have h := (hi.cexp).const_mul (trDir θ * ((r : ℂ) * trDir θ) ^ m)
  convert h using 1
  · rfl
  · simp only [trRayF, cubE]; ring

/-- `∂_a ∫ s^m e^{s³/6+as} = ∫ s^{m+1} e^{s³/6+as}`. -/
theorem hasDerivAt_trRayI {θ : ℝ} (hθ : Real.cos (3 * θ) < 0) (m : ℕ) (a₀ : ℂ) :
    HasDerivAt (trRayI θ m) (trRayI θ (m + 1) a₀) a₀ := by
  have hκ : 0 < -Real.cos (3 * θ) := by linarith
  set B := ‖a₀‖ + 1
  set K := (B + 1) * (6 * (B + 1) / -Real.cos (3 * θ) + 1)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun a r => trRayF θ m a r) (F' := fun a r => trRayF θ (m + 1) a r) (x₀ := a₀)
    (bound := fun r => Real.exp K * (r ^ ((m + 1 : ℕ) : ℝ) * Real.exp (-(1 * r))))
    (Metric.ball_mem_nhds a₀ one_pos)
    (Eventually.of_forall fun a => (continuous_trRayF θ m a).aestronglyMeasurable)
    (integrableOn_trRayF hθ m a₀) (continuous_trRayF θ (m + 1) a₀).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun r hr a ha => by
      have ha' : ‖a‖ ≤ B := by
        rw [Metric.mem_ball, dist_eq_norm] at ha
        have := norm_le_norm_add_norm_sub' a a₀
        simp only [B]; linarith [norm_sub_rev a a₀]
      exact trRayF_bound hκ (by linarith) (m + 1) ha' (le_of_lt hr))
    ((integrableOn_rpow_mul_exp_neg_mul
      (by have := ((m + 1 : ℕ).cast_nonneg : (0 : ℝ) ≤ (m + 1 : ℕ)); linarith) one_pos).const_mul _)
    (Eventually.of_forall fun r a _ => hasDerivAt_trRayF_a θ m a r)
  exact key.2

theorem iteratedDeriv_trRayI {θ : ℝ} (hθ : Real.cos (3 * θ) < 0) (m : ℕ) :
    iteratedDeriv m (trRayI θ 0) = trRayI θ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    funext a
    exact (hasDerivAt_trRayI hθ m a).deriv

/-! ### Identification with the Airy rays of 9.5.4–9.5.5 -/

/-- `c = 2^{1/3}`. -/
noncomputable def cbrt2 : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ)

theorem cbrt2_pos : 0 < cbrt2 := Real.rpow_pos_of_pos (by norm_num) _

theorem cbrt2_cube : cbrt2 ^ 3 = 2 := by
  rw [cbrt2, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num

/-- For `ω = e^{iθ}` with `ω³ = −1`: `∫ s^0 e^{s³/6+as}` along the ray is `2^{1/3} R_ω(−2^{1/3}a)`. -/
theorem trRayI_zero_eq_airyRay {θ : ℝ} (h3 : trDir θ ^ 3 = -1) (a : ℂ) :
    trRayI θ 0 a = cbrt2 * airyRay (trDir θ) (-(cbrt2 * a)) := by
  have hc := cbrt2_pos
  have hc3 := cbrt2_cube
  rw [airyRay, airyMoment, trRayI]
  have hsub := integral_comp_mul_left_Ioi (fun r => trRayF θ 0 a r) 0 hc
  rw [mul_zero] at hsub
  rw [← mul_inv_cancel_left₀ (show (cbrt2 : ℂ) ≠ 0 by exact_mod_cast hc.ne')
    (∫ r in Ioi (0 : ℝ), trRayF θ 0 a r)]
  rw [show (cbrt2 : ℂ)⁻¹ * ∫ r in Ioi (0 : ℝ), trRayF θ 0 a r =
    ∫ s in Ioi (0 : ℝ), trRayF θ 0 a (cbrt2 * s) by
      rw [hsub, Complex.real_smul]; push_cast; ring]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  simp only [trRayF, cubE, airyMomentF, pow_zero, mul_one, one_mul]
  congr 2
  have hc3' : ((cbrt2 : ℝ) : ℂ) ^ 3 = 2 := by exact_mod_cast hc3
  push_cast
  rw [mul_pow, mul_pow, h3, hc3']
  ring_nf

theorem trDir_pi_div_three : trDir (π / 3) = cexp (π * I / 3) := by
  rw [trDir]; congr 1; push_cast; ring

theorem trDir_neg_pi_div_three : trDir (-(π / 3)) = cexp (-(π * I / 3)) := by
  rw [trDir]; congr 1; push_cast; ring

theorem trDir_pi : trDir π = -1 := by
  rw [trDir, Complex.exp_pi_mul_I]

theorem trDir_cube_eq {θ : ℝ} (h : Real.cos (3 * θ) = -1) : trDir θ ^ 3 = -1 := by
  have hs : Real.sin (3 * θ) = 0 := by
    have := Real.sin_sq_add_cos_sq (3 * θ); rw [h] at this; nlinarith [sq_nonneg (Real.sin (3 * θ))]
  rw [trDir, ← Complex.exp_natCast_mul, show ((3 : ℕ) : ℂ) * (θ * I) = ((3 * θ : ℝ) : ℂ) * I by
    push_cast; ring, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, h, hs]
  simp

/-- **The `H⁽¹⁾` combination**: `∫_{∞e^{iπ}}^{∞e^{iπ/3}} e^{s³/6+as} ds = 2^{1/3}πi(Ai − iBi)(−2^{1/3}a)`. -/
theorem trRayI_H1 (a : ℂ) :
    trRayI (π / 3) 0 a - trRayI π 0 a =
      cbrt2 * (π * I * (airyAi (-(cbrt2 * a)) - I * airyBi (-(cbrt2 * a)))) := by
  have h1 : trDir (π / 3) ^ 3 = -1 := trDir_cube_eq (by rw [show 3 * (π / 3) = π by ring,
    Real.cos_pi])
  have h2 : trDir π ^ 3 = -1 := by rw [trDir_pi]; norm_num
  rw [trRayI_zero_eq_airyRay h1, trRayI_zero_eq_airyRay h2, trDir_pi_div_three, trDir_pi]
  set z := -(cbrt2 * a : ℂ)
  have hA := dlmf_9_5_4 z
  have hB := dlmf_9_5_5 z
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [hA, hB]
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- **The `H⁽²⁾` combination**: `∫_{∞e^{iπ}}^{∞e^{−iπ/3}} e^{s³/6+as} ds = −2^{1/3}πi(Ai + iBi)(−2^{1/3}a)`. -/
theorem trRayI_H2 (a : ℂ) :
    trRayI (-(π / 3)) 0 a - trRayI π 0 a =
      -(cbrt2 * (π * I * (airyAi (-(cbrt2 * a)) + I * airyBi (-(cbrt2 * a))))) := by
  have h1 : trDir (-(π / 3)) ^ 3 = -1 := trDir_cube_eq (by
    rw [show 3 * -(π / 3) = -π by ring, Real.cos_neg, Real.cos_pi])
  have h2 : trDir π ^ 3 = -1 := by rw [trDir_pi]; norm_num
  rw [trRayI_zero_eq_airyRay h1, trRayI_zero_eq_airyRay h2, trDir_neg_pi_div_three, trDir_pi]
  set z := -(cbrt2 * a : ℂ)
  have hA := dlmf_9_5_4 z
  have hB := dlmf_9_5_5 z
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [hA, hB]
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-! ### Evaluating the coefficient lists -/

/-- `∑ pᵢ zⁱ`. -/
noncomputable def tlEval (p : QPoly) (z : ℂ) : ℂ := p.foldr (fun c acc => (c : ℂ) + z * acc) 0

@[simp] theorem tlEval_nil (z : ℂ) : tlEval [] z = 0 := rfl

@[simp] theorem tlEval_cons (c : ℚ) (p : QPoly) (z : ℂ) :
    tlEval (c :: p) z = c + z * tlEval p z := rfl

theorem tlEval_add (p q : QPoly) (z : ℂ) : tlEval (tlAdd p q) z = tlEval p z + tlEval q z := by
  induction p generalizing q with
  | nil => cases q <;> simp [tlAdd]
  | cons a p ih =>
    cases q with
    | nil => simp [tlAdd]
    | cons b q => simp only [tlAdd, tlEval_cons, ih]; push_cast; ring

theorem tlEval_scale (c : ℚ) (p : QPoly) (z : ℂ) : tlEval (tlScale c p) z = c * tlEval p z := by
  induction p with
  | nil => simp [tlScale]
  | cons a p ih =>
    simp only [tlScale, List.map_cons, tlEval_cons] at ih ⊢
    rw [ih]; push_cast; ring

theorem tlEval_mul (p q : QPoly) (z : ℂ) : tlEval (tlMul p q) z = tlEval p z * tlEval q z := by
  induction p with
  | nil => simp [tlMul]
  | cons a p ih =>
    simp only [tlMul, tlEval_add, tlEval_scale, tlEval_cons, ih]; ring

theorem tlEval_deriv_aux (p : QPoly) (z : ℂ) :
    HasDerivAt (tlEval p) (tlEval (tlDeriv p) z) z ∧
      ∀ n : ℕ, tlEval (tlDerivAux n p) z = n * tlEval p z + z * tlEval (tlDeriv p) z := by
  induction p with
  | nil =>
    refine ⟨?_, fun n => by simp [tlDerivAux, tlDeriv]⟩
    have e : tlEval [] = fun _ => (0 : ℂ) := funext fun _ => rfl
    rw [e]
    exact hasDerivAt_const z (0 : ℂ)
  | cons b q ih =>
    obtain ⟨hd, ha⟩ := ih
    refine ⟨?_, fun n => ?_⟩
    · have h := ((hasDerivAt_id z).mul hd).const_add (b : ℂ)
      have e : tlEval (b :: q) = fun w => (b : ℂ) + id w * tlEval q w := funext fun w => rfl
      rw [e]
      convert h using 1
      simp only [tlDeriv, ha 1, id]; push_cast; ring
    · simp only [tlDerivAux, tlEval_cons, tlDeriv, ha (n + 1), ha 1]; push_cast; ring

theorem hasDerivAt_tlEval (p : QPoly) (z : ℂ) : HasDerivAt (tlEval p) (tlEval (tlDeriv p) z) z :=
  (tlEval_deriv_aux p z).1

theorem tlEval_append_zeros (q zs : QPoly) (hz : ∀ x ∈ zs, x = 0) (z : ℂ) :
    tlEval (q ++ zs) z = tlEval q z := by
  induction q with
  | nil =>
    simp only [List.nil_append, tlEval_nil]
    induction zs with
    | nil => rfl
    | cons x zs ih =>
      rw [tlEval_cons, hz x (List.mem_cons_self), ih fun y hy => hz y (List.mem_cons_of_mem _ hy)]
      simp
  | cons a q ih => simp [ih]

theorem tlEval_norm (p : QPoly) (z : ℂ) : tlEval (tlNorm p) z = tlEval p z := by
  have h := List.takeWhile_append_dropWhile (p := fun x : ℚ => x == 0) (l := p.reverse)
  have hp : p = (p.reverse.dropWhile (· == 0)).reverse ++ (p.reverse.takeWhile (· == 0)).reverse := by
    rw [← List.reverse_append, h, List.reverse_reverse]
  conv_rhs => rw [hp]
  rw [tlEval_append_zeros]
  · rfl
  · intro x hx
    rw [List.mem_reverse] at hx
    simpa using List.mem_takeWhile_imp hx

/-! ### Reduction of `∂ᵐ G` for `G″ = −2aG` -/

theorem tlEval_twoA (a : ℂ) : tlEval [0, -2] a = -2 * a := by simp; ring

/-- If `G″ = −2aG`, then `∂ᵐ G = α_m G + β_m G′`. -/
theorem iteratedDeriv_transAlBe {G G' : ℂ → ℂ} (hG : ∀ a, HasDerivAt G (G' a) a)
    (hG' : ∀ a, HasDerivAt G' (-2 * a * G a) a) (m : ℕ) :
    iteratedDeriv m G = fun a => tlEval (transAlBe m).1 a * G a + tlEval (transAlBe m).2 a * G' a := by
  induction m with
  | zero => funext a; simp [transAlBe, tlEval]
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    funext a
    have h : HasDerivAt (fun a => tlEval (transAlBe m).1 a * G a + tlEval (transAlBe m).2 a * G' a)
        _ a := (((hasDerivAt_tlEval (transAlBe m).1 a).mul (hG a)).add
      ((hasDerivAt_tlEval (transAlBe m).2 a).mul (hG' a)))
    rw [h.deriv]
    simp only [transAlBe, tlEval_add, tlEval_mul, tlEval_twoA]
    ring

/-! ### Integration by parts on a ray and the reduced integrals -/

/-- `½∫ s² e^{s³/6+as} + a∫ e^{s³/6+as} = −1` along any valley ray. -/
theorem trRayI_ibp {θ : ℝ} (hθ : Real.cos (3 * θ) < 0) (a : ℂ) :
    trRayI θ 2 a / 2 + a * trRayI θ 0 a = -1 := by
  have hκ : 0 < -Real.cos (3 * θ) := by linarith
  have hfd : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (fun r : ℝ => cubE a ((r : ℂ) * trDir θ))
      (trRayF θ 2 a r / 2 + a * trRayF θ 0 a r) r := fun r _ => by
    refine ((hasDerivAt_cubE a ((r : ℂ) * trDir θ)).comp r
      (((hasDerivAt_id r).ofReal_comp).mul_const (trDir θ))).congr_deriv ?_
    simp only [trRayF]; push_cast; ring
  have hint : IntegrableOn (fun r => trRayF θ 2 a r / 2 + a * trRayF θ 0 a r) (Ioi 0) :=
    ((integrableOn_trRayF hθ 2 a).div_const 2).add ((integrableOn_trRayF hθ 0 a).const_mul a)
  have hlim : Tendsto (fun r : ℝ => cubE a ((r : ℂ) * trDir θ)) atTop (𝓝 0) := by
    set K := (‖a‖ + 1) * (6 * (‖a‖ + 1) / -Real.cos (3 * θ) + 1)
    have h0 := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (Real.exp K)
    rw [mul_zero] at h0
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_ge_atTop 0] with r hr
    refine (norm_cubE_ray_le (θ := θ) (κ := -Real.cos (3 * θ)) (by linarith) a hr).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := cubic_exponent_le' (norm_nonneg a) hκ hr
    simp only [K]; linarith
  have hc0 : ContinuousWithinAt (fun r : ℝ => cubE a ((r : ℂ) * trDir θ)) (Ici 0) 0 :=
    (by unfold cubE trDir; fun_prop : Continuous fun r : ℝ =>
      cubE a ((r : ℂ) * trDir θ)).continuousWithinAt
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hc0 hfd hint hlim
  rw [integral_add ((integrableOn_trRayF hθ 2 a).div_const 2) ((integrableOn_trRayF hθ 0 a).const_mul a),
    integral_div, integral_const_mul] at h
  rw [trRayI, trRayI, h]
  simp [cubE]

/-- `∑_j e_j(a) ∫ s^{m+j} e^{s³/6+as}` along a ray. -/
noncomputable def trRayIB (θ : ℝ) : ℕ → BPoly → ℂ → ℂ
  | _, [], _ => 0
  | m, c :: e, a => tlEval c a * trRayI θ m a + trRayIB θ (m + 1) e a

/-- `∑_j e_j(a) ∂^{m+j} G`. -/
noncomputable def derivB (G : ℂ → ℂ) : ℕ → BPoly → ℂ → ℂ
  | _, [], _ => 0
  | m, c :: e, a => tlEval c a * iteratedDeriv m G a + derivB G (m + 1) e a

/-- The reduction of a whole `BPoly`. -/
theorem derivB_eq_transReduce {G G' : ℂ → ℂ} (hG : ∀ a, HasDerivAt G (G' a) a)
    (hG' : ∀ a, HasDerivAt G' (-2 * a * G a) a) (e : BPoly) (m : ℕ) (a : ℂ) :
    derivB G m e a = tlEval (transReduceAux m e).1 a * G a + tlEval (transReduceAux m e).2 a * G' a := by
  induction e generalizing m with
  | nil => simp [derivB, transReduceAux]
  | cons c e ih =>
    simp only [derivB, transReduceAux, tlEval_add, tlEval_mul, ih (m + 1),
      iteratedDeriv_transAlBe hG hG' m]
    ring

theorem iteratedDeriv_trRayI_sub {θ₁ θ₂ : ℝ} (h1 : Real.cos (3 * θ₁) < 0)
    (h2 : Real.cos (3 * θ₂) < 0) (m : ℕ) :
    iteratedDeriv m (fun a => trRayI θ₁ 0 a - trRayI θ₂ 0 a) = fun a => trRayI θ₁ m a - trRayI θ₂ m a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    funext a
    exact ((hasDerivAt_trRayI h1 m a).sub (hasDerivAt_trRayI h2 m a)).deriv

/-- Two valley rays: the difference of their `trRayIB` is `derivB` of the difference of the
`m = 0` integrals. -/
theorem trRayIB_sub {θ₁ θ₂ : ℝ} (h1 : Real.cos (3 * θ₁) < 0) (h2 : Real.cos (3 * θ₂) < 0)
    (e : BPoly) (m : ℕ) (a : ℂ) :
    trRayIB θ₁ m e a - trRayIB θ₂ m e a = derivB (fun a => trRayI θ₁ 0 a - trRayI θ₂ 0 a) m e a := by
  induction e generalizing m with
  | nil => simp [trRayIB, derivB]
  | cons c e ih =>
    have hd : iteratedDeriv m (fun a => trRayI θ₁ 0 a - trRayI θ₂ 0 a) a = trRayI θ₁ m a - trRayI θ₂ m a := by
      rw [iteratedDeriv_trRayI_sub h1 h2 m]
    simp only [trRayIB, derivB, ← ih (m + 1), hd]
    ring

/-- The difference of two valley-ray integrals solves `G″ = −2aG`. -/
theorem trRayI_sub_ode {θ₁ θ₂ : ℝ} (h1 : Real.cos (3 * θ₁) < 0) (h2 : Real.cos (3 * θ₂) < 0)
    (a : ℂ) :
    HasDerivAt (fun a => trRayI θ₁ 1 a - trRayI θ₂ 1 a)
      (-2 * a * (trRayI θ₁ 0 a - trRayI θ₂ 0 a)) a := by
  refine ((hasDerivAt_trRayI h1 1 a).sub (hasDerivAt_trRayI h2 1 a)).congr_deriv ?_
  have e1 := trRayI_ibp h1 a
  have e2 := trRayI_ibp h2 a
  linear_combination 2 * e1 - 2 * e2

/-- **Reduction of ray integrals**: for two valley rays and any `e(a, s)`,
`∫_{θ₁} e e^{s³/6+as} − ∫_{θ₂} e e^{s³/6+as} = A(a) G(a) + B(a) G′(a)` with `(A, B)` the reduction
of `e` (`transReduce`) and `G` the difference of the plain integrals. -/
theorem trRayIB_sub_eq_reduce {θ₁ θ₂ : ℝ} (h1 : Real.cos (3 * θ₁) < 0)
    (h2 : Real.cos (3 * θ₂) < 0) (e : BPoly) (a : ℂ) :
    trRayIB θ₁ 0 e a - trRayIB θ₂ 0 e a =
      tlEval (transReduce e).1 a * (trRayI θ₁ 0 a - trRayI θ₂ 0 a) +
        tlEval (transReduce e).2 a * (trRayI θ₁ 1 a - trRayI θ₂ 1 a) := by
  rw [trRayIB_sub h1 h2]
  exact derivB_eq_transReduce (G' := fun a => trRayI θ₁ 1 a - trRayI θ₂ 1 a)
    (fun a => (hasDerivAt_trRayI h1 0 a).sub (hasDerivAt_trRayI h2 0 a)) (trRayI_sub_ode h1 h2) e 0 a

end Azurite.DLMF
