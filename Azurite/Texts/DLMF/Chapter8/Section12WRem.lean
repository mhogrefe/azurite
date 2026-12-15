/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12WBounds
public import Azurite.Texts.DLMF.Chapter8.Section12T

@[expose] public section

/-!
# DLMF §8.12: `S(a, η)` and the remainder of 8.12.7 on the Riemann surface

With `w = ln λ` (so `z = a e^w`, on the Riemann surface of the logarithm):

* `gaussEW a w = e^{−aφ(w)} = e^{−aη²/2}`;
* `etaQU a w = Γ(a, a e^w)/Γ(a)` (`incGammaUpperW a (ln a + w)`), entire in `w`;
* `etaSW a w = Q − ½ erfc(η(a/2)^{1/2})` (8.12.4), holomorphic on `Ω`;
* `etaRW a K w = S − e^{−aη²/2}/(2π^{1/2}(a/2)^{1/2}) ∑_{k<K} c_k a^{−k}`.

`hasDerivAt_etaRW`: on `Ω`, for `a ≠ 0` off the poles of `Γ`,

`∂_w R_K = −(a/2)^{1/2} π^{−1/2} e^{−aφ} (ρ_K + (e^w − 1) c_K a^{−K})`,

with `ρ_K = 1/Γ*(a) − ∑_{k≤K} ε_k a^{−k}` (`cRho`), which is `O(a^{−K−1})` in
`|ph a| ≤ π − δ` (`cRho_bound_sector`).
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace Azurite.DLMF

/-! ### The Gaussian factor -/

/-- `e^{−aφ(w)} = e^{−aη²/2}`. -/
noncomputable def gaussEW (a w : ℂ) : ℂ := cexp (-a * phiW w)

theorem norm_gaussEW (a w : ℂ) : ‖gaussEW a w‖ = Real.exp (-(a * phiW w).re) := by
  rw [gaussEW, Complex.norm_exp, neg_mul, neg_re]

theorem gaussEW_ne_zero (a w : ℂ) : gaussEW a w ≠ 0 := Complex.exp_ne_zero _

theorem hasDerivAt_gaussEW (a w : ℂ) :
    HasDerivAt (gaussEW a) (-a * (cexp w - 1) * gaussEW a w) w := by
  have h := ((hasDerivAt_phiW w).const_mul (-a)).cexp
  refine h.congr_deriv ?_
  rw [gaussEW]; ring

theorem gaussEW_eq_exp_etaW {a w : ℂ} (hw : w ∈ etaOm) :
    gaussEW a w = cexp (-(etaW w * halfSqrt a) ^ 2) := by
  rw [gaussEW, mul_pow, etaW_sq hw, halfSqrt_sq]
  congr 1; ring

/-! ### `Γ` off its poles -/

theorem gamma_ne_zero_of_arg {a : ℂ} (ha : a ≠ 0) (harg : |arg a| < π) : Gamma a ≠ 0 := by
  refine Complex.Gamma_ne_zero fun m hm => ?_
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · rw [h0] at hm; simp at hm; exact ha hm
  · have : arg a = π := by
      rw [hm, show (-(m : ℂ)) = ((-(m : ℝ) : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.arg_ofReal_of_neg (by simpa using h0)
    rw [this, abs_of_pos Real.pi_pos] at harg
    exact lt_irrefl _ harg

theorem scaledGamma_ne_zero_of_gamma {a : ℂ} (ha : a ≠ 0) (hG : Gamma a ≠ 0) : scaledGamma a ≠ 0 := by
  have h2π : (0 : ℝ) < Real.sqrt (2 * π) := by positivity
  rw [scaledGamma]
  refine div_ne_zero hG
    (mul_ne_zero (mul_ne_zero (by exact_mod_cast h2π.ne') (Complex.exp_ne_zero _)) ?_)
  rw [cpow_def_of_ne_zero ha]; exact Complex.exp_ne_zero _

/-! ### `Q` on the Riemann surface -/

/-- `Q(a, a e^w)`, the argument `a e^w` on the Riemann surface of the logarithm. -/
noncomputable def etaQU (a w : ℂ) : ℂ := incGammaUpperW a (Complex.log a + w) / Gamma a

/-- The density: `e^{−ae^w} (ae^w)^a/Γ(a) = (a/2)^{1/2} π^{−1/2} e^{−aφ(w)}/Γ*(a)`. -/
theorem densityW {a : ℂ} (ha : a ≠ 0) (hG : Gamma a ≠ 0) (w : ℂ) :
    cexp (-cexp (Complex.log a + w)) * cexp (a * (Complex.log a + w)) / Gamma a =
      halfSqrt a / (Real.sqrt π : ℂ) * gaussEW a w / scaledGamma a := by
  set L := Complex.log a with hL
  have hsg0 := scaledGamma_ne_zero_of_gamma ha hG
  have hpow0 : a ^ (a - 1 / 2) ≠ 0 := by
    rw [cpow_def_of_ne_zero ha]; exact Complex.exp_ne_zero _
  have hden : (Real.sqrt (2 * π) : ℂ) * cexp (-a) * a ^ (a - 1 / 2) ≠ 0 := by
    have h2π : (0 : ℝ) < Real.sqrt (2 * π) := by positivity
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast h2π.ne') (Complex.exp_ne_zero _)) hpow0
  have hGam : Gamma a = scaledGamma a * ((Real.sqrt (2 * π) : ℂ) * cexp (-a) * a ^ (a - 1 / 2)) := by
    rw [scaledGamma, div_mul_cancel₀ _ hden]
  have hpi : (0 : ℝ) < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have hπC : (Real.sqrt π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have h2C : (Real.sqrt 2 : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt 2 := by positivity
    exact_mod_cast this.ne'
  have hs2π : (Real.sqrt (2 * π) : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt π : ℂ) := by
    rw [Real.sqrt_mul (by norm_num)]; push_cast; ring
  have key : cexp (-cexp (L + w)) * cexp (a * (L + w)) =
      cexp (L / 2) * gaussEW a w * (cexp (-a) * a ^ (a - 1 / 2)) := by
    rw [cpow_def_of_ne_zero ha, ← hL, gaussEW, phiW, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add, Complex.exp_add L w, hL, Complex.exp_log ha]
    congr 1; ring
  rw [key, hGam, halfSqrt_eq_exp ha, ← hL, hs2π]
  have he : cexp (-a) ≠ 0 := Complex.exp_ne_zero _
  generalize a ^ (a - 1 / 2) = P at hpow0 ⊢
  field_simp

theorem hasDerivAt_etaQU {a : ℂ} (ha : a ≠ 0) (hG : Gamma a ≠ 0) (w : ℂ) :
    HasDerivAt (etaQU a) (-(halfSqrt a / (Real.sqrt π : ℂ) * gaussEW a w / scaledGamma a)) w := by
  have h1 : HasDerivAt (fun w => incGammaUpperW a (Complex.log a + w))
      (-(cexp (-cexp (Complex.log a + w)) * cexp (a * (Complex.log a + w)))) w := by
    have := (hasDerivAt_incGammaUpperW a (Complex.log a + w)).comp w
      ((hasDerivAt_id' w).const_add (Complex.log a))
    rw [mul_one] at this
    exact this
  have h2 := h1.div_const (Gamma a)
  unfold etaQU
  refine h2.congr_deriv ?_
  rw [← densityW ha hG w]; ring

/-! ### `S` and the remainder -/

/-- **DLMF 8.12.4 on the Riemann surface**: `S = Q − ½ erfc(η(a/2)^{1/2})`. -/
noncomputable def etaSW (a w : ℂ) : ℂ := etaQU a w - erfc (etaW w * halfSqrt a) / 2

/-- The remainder of 8.12.7 after `K` terms, as a function of `w = ln λ`. -/
noncomputable def etaRW (a : ℂ) (K : ℕ) (w : ℂ) : ℂ :=
  etaSW a w - gaussEW a w / (2 * (Real.sqrt π : ℂ) * halfSqrt a) *
    ∑ k ∈ Finset.range K, etaCW k w * a⁻¹ ^ k

/-- `∂_w S = −(a/2)^{1/2} π^{−1/2} e^{−aφ} (1/Γ*(a) − η′)`. -/
theorem hasDerivAt_etaSW {a : ℂ} (ha : a ≠ 0) (hG : Gamma a ≠ 0) {w : ℂ} (hw : w ∈ etaOm) :
    HasDerivAt (etaSW a)
      (-(halfSqrt a / (Real.sqrt π : ℂ) * gaussEW a w) * ((scaledGamma a)⁻¹ - deriv etaW w)) w := by
  have hQ := hasDerivAt_etaQU ha hG w
  have hE : HasDerivAt (fun w => erfc (etaW w * halfSqrt a))
      (-(2 / ((√π : ℝ) : ℂ) * cexp (-(etaW w * halfSqrt a) ^ 2)) *
        (deriv etaW w * halfSqrt a)) w :=
    (hasDerivAt_erfc_complex _).comp w
      ((differentiableAt_etaW hw).hasDerivAt.mul_const (halfSqrt a))
  have h := hQ.sub (hE.div_const 2)
  unfold etaSW
  refine h.congr_deriv ?_
  rw [← gaussEW_eq_exp_etaW hw]
  have hpi : (0 : ℝ) < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have hπC : ((√π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hsg := scaledGamma_ne_zero_of_gamma ha hG
  field_simp
  ring

/-- **The derivative of the remainder on `Ω`**:
`∂_w R_K = −(a/2)^{1/2} π^{−1/2} e^{−aφ} (ρ_K + (e^w − 1) c_K a^{−K})`. -/
theorem hasDerivAt_etaRW {a : ℂ} (ha : a ≠ 0) (hG : Gamma a ≠ 0) (K : ℕ) {w : ℂ}
    (hw : w ∈ etaOm) :
    HasDerivAt (etaRW a K)
      (-(halfSqrt a / (Real.sqrt π : ℂ) * gaussEW a w) *
        (cRho a K + (cexp w - 1) * etaCW K w * a⁻¹ ^ K)) w := by
  have hS := hasDerivAt_etaSW ha hG hw
  have hGd := (hasDerivAt_gaussEW a w).div_const (2 * (Real.sqrt π : ℂ) * halfSqrt a)
  have hsum : HasDerivAt (fun w => ∑ k ∈ Finset.range K, etaCW k w * a⁻¹ ^ k)
      (∑ k ∈ Finset.range K, deriv (etaCW k) w * a⁻¹ ^ k) w :=
    HasDerivAt.fun_sum fun k _ => ((differentiableAt_etaCW k hw).hasDerivAt).mul_const _
  have h := hS.sub (hGd.mul hsum)
  unfold etaRW
  refine h.congr_deriv ?_
  have htel := teleW ha K hw
  have hpi : (0 : ℝ) < Real.sqrt π := Real.sqrt_pos.mpr Real.pi_pos
  have hπC : ((√π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hr0 := halfSqrt_ne_zero ha
  have hq0 : 2 * (Real.sqrt π : ℂ) * halfSqrt a ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hπC) hr0
  have hr : halfSqrt a / (Real.sqrt π : ℂ) = a / (2 * (Real.sqrt π : ℂ) * halfSqrt a) := by
    have h2 := halfSqrt_sq a
    field_simp
    linear_combination (2 : ℂ) * h2
  rw [hr, cRho]
  generalize ∑ k ∈ Finset.range K, etaCW k w * a⁻¹ ^ k = S2 at *
  generalize ∑ k ∈ Finset.range K, deriv (etaCW k) w * a⁻¹ ^ k = S1 at *
  generalize ∑ k ∈ Finset.range (K + 1), etaEps k * a⁻¹ ^ k = S3 at *
  generalize 2 * (Real.sqrt π : ℂ) * halfSqrt a = q at *
  linear_combination (-(gaussEW a w / q)) * htel

/-! ### `ρ_K` in the sector -/

/-- `ρ_K = O(a^{−K−1})` in `|ph a| ≤ π − δ`. -/
theorem cRho_bound_sector {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ π) (K : ℕ) :
    ∃ C R : ℝ, 0 ≤ C ∧ ∀ a : ℂ, |arg a| ≤ π - δ → R ≤ ‖a‖ →
      ‖cRho a K‖ ≤ C * ‖a‖⁻¹ ^ (K + 1) := by
  obtain ⟨C, R, h⟩ := inv_scaledGamma_expansion hδ hδπ (K + 1)
  refine ⟨|C|, R, abs_nonneg _, fun a ha hR => ?_⟩
  have h1 := h a ha hR
  rw [cRho]
  simp_rw [etaEps_eq_invStirlingC]
  exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))

end Azurite.DLMF
