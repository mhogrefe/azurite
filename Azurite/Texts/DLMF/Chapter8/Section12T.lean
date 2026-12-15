/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter8.Section12TaylorC
public import Azurite.Texts.DLMF.Chapter8.Section11Tricomi
public import Azurite.Texts.DLMF.Chapter7.Section5

@[expose] public section

/-!
# DLMF §8.12: the function `T(a, η)` (8.12.5, 8.12.6)

For real `a > 0` and `λ > 0` (`z = aλ`), on the Riemann surface of the logarithm
(`ze^{±πi}` is `w = ln z ± πi`, `Γ(−a, ze^{±πi}) = incGammaUpperW (−a) w`):

* `incGammaUpperW_add_one`: the recurrence 8.8.2 on the Riemann surface.
* `etaTW σ a t = Γ(a+1) e^{σπia}/(2πi) Γ(−a, ze^{σπi})` (`σ = ±1`), and `T` (`etaT`) is defined by
  the upper sign of 8.12.5 in its original form
  `Γ(a+1) e^{±πia}/(2πi) Γ(−a, ze^{±πi}) = ∓½ erfc(±iη(a/2)^{1/2}) + iT` (`dlmf_8_12_5_orig`:
  both signs, the lower one by the connection formula 8.2.10, which needs `sin πa ≠ 0`).
* **8.12.5** (`dlmf_8_12_5`): the current form with `Q(−a, ze^{±πi})/(2i sin πa)`.
* **8.12.6** (`dlmf_8_12_6`): `z^{−a} γ*(−a, −z) = cos πa − 2 sin πa (e^{aη²/2} F(η(a/2)^{1/2})/√π
  + T)`, every `a > 0`, `γ*(−a, −z)` being `incGammaStarW (−a) (ln z + πi)`.
* `hasDerivAt_etaT`: `dT/dλ = (a/2π)^{1/2} e^{aη²/2} η′ (Γ*(a) h₀ − 1)`.
-/

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace Azurite.DLMF

/-! ### The recurrence on the Riemann surface -/

theorem hasDerivAt_incGammaUpperW (b w : ℂ) :
    HasDerivAt (incGammaUpperW b) (-(cexp (-cexp w) * cexp (b * w))) w := by
  have h := hasDerivAt_eiP (1 - b) w
  rw [eiF, show 1 - (1 - b) = b by ring] at h
  exact h

/-- **DLMF 8.8.2 on the Riemann surface**: `Γ(b + 1, e^w) = b Γ(b, e^w) + e^{bw} e^{−e^w}`. -/
theorem incGammaUpperW_add_one (b w : ℂ) :
    incGammaUpperW (b + 1) w = b * incGammaUpperW b w + cexp (b * w) * cexp (-cexp w) := by
  set F : ℂ → ℂ := fun w => incGammaUpperW (b + 1) w - b * incGammaUpperW b w -
    cexp (b * w) * cexp (-cexp w) with hF
  have hd : ∀ w, HasDerivAt F 0 w := by
    intro w
    have h1 := hasDerivAt_incGammaUpperW (b + 1) w
    have h2 := (hasDerivAt_incGammaUpperW b w).const_mul b
    have h3 : HasDerivAt (fun w => cexp (b * w)) (cexp (b * w) * b) w := by
      simpa using ((hasDerivAt_id w).const_mul b).cexp
    have h4 : HasDerivAt (fun w => cexp (-cexp w)) (cexp (-cexp w) * -cexp w) w :=
      (Complex.hasDerivAt_exp w).neg.cexp
    have h := (h1.sub h2).sub (h3.mul h4)
    refine h.congr_deriv ?_
    rw [add_mul, one_mul, Complex.exp_add]
    ring
  have hconst : ∀ w, F w = F 0 :=
    fun w => is_const_of_deriv_eq_zero (fun w => (hd w).differentiableAt) (fun w => (hd w).deriv) w 0
  have h0 : F 0 = 0 := by
    have h1 := incGammaUpperW_log (b + 1) one_mem_slitPlane
    have h2 := incGammaUpperW_log b one_mem_slitPlane
    rw [Complex.log_one] at h1 h2
    simp only [hF, h1, h2, dlmf_8_8_2 b one_mem_slitPlane, mul_zero, Complex.exp_zero, one_cpow]
    ring
  have := hconst w
  rw [h0, hF] at this
  linear_combination this

/-! ### `T` -/

/-- `ln(aλ) + σπi`: the point `ze^{σπi}`, `z = aλ`, on the Riemann surface. -/
noncomputable def negArg (σ a t : ℝ) : ℂ := (Real.log (a * t) : ℝ) + σ * π * I

/-- `Γ(a+1) e^{σπia}/(2πi) · Γ(−a, ze^{σπi})`, `z = aλ`. -/
noncomputable def etaTW (σ a t : ℝ) : ℂ :=
  Gamma (a + 1) * cexp (σ * π * I * a) / (2 * π * I) * incGammaUpperW (-a) (negArg σ a t)

/-- `u = η (a/2)^{1/2}`. -/
noncomputable def etaU (a t : ℝ) : ℂ := ((etaR t * Real.sqrt (a / 2) : ℝ) : ℂ)

/-- **`T(a, η)`** (as a function of `λ`), defined by the upper sign of 8.12.5 (original form). -/
noncomputable def etaT (a t : ℝ) : ℂ := -I * (etaTW 1 a t + erfc (I * etaU a t) / 2)

theorem cexp_negArg {σ a t : ℝ} (hσ : σ ^ 2 = 1) (hx : 0 < a * t) :
    cexp (negArg σ a t) = -((a * t : ℝ) : ℂ) := by
  have hσ' : σ = 1 ∨ σ = -1 := by
    have h : (σ - 1) * (σ + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rw [negArg, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hx]
  rcases hσ' with rfl | rfl
  · rw [show ((1 : ℝ) : ℂ) * π * I = π * I by push_cast; ring, Complex.exp_pi_mul_I]; ring
  · rw [show ((-1 : ℝ) : ℂ) * π * I = -(π * I) by push_cast; ring, Complex.exp_neg,
      Complex.exp_pi_mul_I]
    ring

/-- The connection formula (8.2.10): `TW₋ − TW₊ = 1` (`sin πa ≠ 0`). -/
theorem etaTW_neg_sub {a t : ℝ} (hs : Real.sin (π * a) ≠ 0) :
    etaTW (-1) a t - etaTW 1 a t = 1 := by
  have hconn := one_sub_incGammaUpperW_add_two_pi_I (-(a : ℂ)) (negArg (-1) a t)
  have hw : negArg (-1) a t + 2 * π * I = negArg 1 a t := by
    simp only [negArg]; push_cast; ring
  rw [hw] at hconn
  have hrefl := inv_Gamma_mul_inv_Gamma_one_sub (-(a : ℂ))
  rw [show (1 : ℂ) - -(a : ℂ) = a + 1 by ring, show (π : ℂ) * -(a : ℂ) = -(π * a) by ring,
    Complex.sin_neg] at hrefl
  have hsin : Complex.sin (π * a) ≠ 0 := by
    have : Complex.sin (π * a) = ((Real.sin (π * a) : ℝ) : ℂ) := by push_cast; rfl
    rw [this]; exact_mod_cast hs
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hG1 : (Gamma (-(a : ℂ)))⁻¹ ≠ 0 := by
    intro h; rw [h, zero_mul] at hrefl
    exact hsin (by
      have := hrefl.symm
      rwa [neg_div, neg_eq_zero, div_eq_zero_iff, or_iff_left hπ] at this)
  have hG2 : (Gamma ((a : ℂ) + 1))⁻¹ ≠ 0 := by
    intro h; rw [h, mul_zero] at hrefl
    exact hsin (by
      have := hrefl.symm
      rwa [neg_div, neg_eq_zero, div_eq_zero_iff, or_iff_left hπ] at this)
  have hg1 : Gamma (-(a : ℂ)) ≠ 0 := fun h => hG1 (by rw [h, inv_zero])
  have hg2 : Gamma ((a : ℂ) + 1) ≠ 0 := fun h => hG2 (by rw [h, inv_zero])
  have hE : cexp (π * I * a) ≠ 0 := Complex.exp_ne_zero _
  have he1 : cexp (2 * π * I * -(a : ℂ)) = (cexp (π * I * a))⁻¹ * (cexp (π * I * a))⁻¹ := by
    rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
  have he2 : cexp (((-1 : ℝ) : ℂ) * π * I * a) = (cexp (π * I * a))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; push_cast; ring
  have he3 : cexp (((1 : ℝ) : ℂ) * π * I * a) = cexp (π * I * a) := by
    congr 1; push_cast; ring
  have hsinE : Complex.sin (π * a) = (cexp (π * I * a) - (cexp (π * I * a))⁻¹) / (2 * I) := by
    rw [Complex.sin, ← Complex.exp_neg]
    have hI : (I : ℂ) ≠ 0 := I_ne_zero
    rw [show -(π * I * a) = -(π : ℂ) * a * I by ring, show (π : ℂ) * I * a = π * a * I by ring,
      show -((π : ℂ) * a) * I = -(π : ℂ) * a * I by ring]
    field_simp
    linear_combination (cexp (-((π : ℂ) * a * I)) - cexp (π * a * I)) * I_sq
  rw [he1] at hconn
  rw [hsinE] at hrefl
  simp only [etaTW, he2, he3]
  generalize incGammaUpperW (-(a : ℂ)) (negArg 1 a t) = Up at *
  generalize incGammaUpperW (-(a : ℂ)) (negArg (-1) a t) = Um at *
  generalize cexp (π * I * a) = E at *
  generalize Gamma (-(a : ℂ)) = g1 at *
  generalize Gamma ((a : ℂ) + 1) = g2 at *
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  field_simp at hconn hrefl ⊢
  linear_combination g2 * hconn - hrefl

/-- `1/Γ(−a) = −sin(πa) Γ(a+1)/π` (also at the poles). -/
theorem inv_Gamma_neg {a : ℝ} (ha : 0 < a) :
    (Gamma (-(a : ℂ)))⁻¹ = -(Complex.sin (π * a) * Gamma (a + 1)) / π := by
  have hrefl := inv_Gamma_mul_inv_Gamma_one_sub (-(a : ℂ))
  rw [show (1 : ℂ) - -(a : ℂ) = a + 1 by ring, show (π : ℂ) * -(a : ℂ) = -(π * a) by ring,
    Complex.sin_neg] at hrefl
  have hg : Gamma ((a : ℂ) + 1) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp at hrefl ⊢
  linear_combination hrefl

/-- **DLMF 8.12.5** (original form, before the change of version 1.0.16):
`Γ(a+1) e^{±πia}/(2πi) Γ(−a, ze^{±πi}) = ∓½ erfc(±iη(a/2)^{1/2}) + iT(a, η)`. The upper sign
is the definition of `T`; the lower sign is the connection formula. -/
theorem dlmf_8_12_5_orig {a t : ℝ} (hs : Real.sin (π * a) ≠ 0) :
    etaTW 1 a t = -(erfc (I * etaU a t) / 2) + I * etaT a t ∧
      etaTW (-1) a t = erfc (-(I * etaU a t)) / 2 + I * etaT a t := by
  have h1 : etaTW 1 a t = -(erfc (I * etaU a t) / 2) + I * etaT a t := by
    rw [etaT]; linear_combination (etaTW 1 a t + erfc (I * etaU a t) / 2) * I_sq
  refine ⟨h1, ?_⟩
  have h2 := etaTW_neg_sub (t := t) hs
  rw [erfc_neg]
  linear_combination h2 + h1

/-- **DLMF 8.12.5**: `e^{±πia}/(2i sin πa) · Q(−a, ze^{±πi}) = ±½ erfc(±iη(a/2)^{1/2}) − iT(a, η)`
(`a > 0` with `sin πa ≠ 0`, `z = aλ > 0`; `σ = ±1`). -/
theorem dlmf_8_12_5 {a t : ℝ} (ha : 0 < a) (hs : Real.sin (π * a) ≠ 0) :
    (cexp (π * I * a) / (2 * I * Complex.sin (π * a)) *
        (incGammaUpperW (-a) (negArg 1 a t) / Gamma (-a)) =
      erfc (I * etaU a t) / 2 - I * etaT a t) ∧
    (cexp (-(π * I * a)) / (2 * I * Complex.sin (π * a)) *
        (incGammaUpperW (-a) (negArg (-1) a t) / Gamma (-a)) =
      -(erfc (-(I * etaU a t)) / 2) - I * etaT a t) := by
  obtain ⟨h1, h2⟩ := dlmf_8_12_5_orig (t := t) hs
  have hsin : Complex.sin (π * a) ≠ 0 := by
    have : Complex.sin (π * a) = ((Real.sin (π * a) : ℝ) : ℂ) := by push_cast; rfl
    rw [this]; exact_mod_cast hs
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have hinv := inv_Gamma_neg ha
  have key : ∀ σ : ℝ, cexp (σ * π * I * a) / (2 * I * Complex.sin (π * a)) *
      (incGammaUpperW (-a) (negArg σ a t) / Gamma (-a)) = -etaTW σ a t := by
    intro σ
    rw [etaTW, div_eq_mul_inv (incGammaUpperW _ _), hinv]
    field_simp
  constructor
  · have := key 1
    rw [show ((1 : ℝ) : ℂ) * π * I * a = π * I * a by push_cast; ring] at this
    rw [this, h1]; ring
  · have := key (-1)
    rw [show ((-1 : ℝ) : ℂ) * π * I * a = -(π * I * a) by push_cast; ring] at this
    rw [this, h2]; ring

/-- `erfc(iu) = 1 − (2i/√π) e^{u²} F(u)`. -/
theorem erfc_I_mul (u : ℂ) :
    erfc (I * u) = 1 - 2 * I / ((√π : ℝ) : ℂ) * cexp (u ^ 2) * dawson u := by
  have h := (dlmf_7_5_1 u).2
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have he : cexp (u ^ 2) * cexp (-u ^ 2) = 1 := by rw [← Complex.exp_add]; simp
  have h' : cexp (u ^ 2) * dawson u = -(I * ((√π : ℝ) : ℂ) / 2) * erf (I * u) := by
    rw [h]; linear_combination (-(I * ((√π : ℝ) : ℂ) / 2) * erf (I * u)) * he
  rw [dlmf_7_2_2, mul_assoc, h']
  field_simp
  linear_combination (-erf (I * u)) * I_sq

/-- **DLMF 8.12.6**: `z^{−a} γ*(−a, −z) = cos πa − 2 sin πa (e^{aη²/2} F(η(a/2)^{1/2})/√π + T)`
(`a > 0`, `z = aλ > 0`; `γ*(−a, −z)` on the Riemann surface at `ln z + πi`, which is its value
since `γ*` is entire in `z`: `incGammaStarW_add_two_pi_I`). -/
theorem dlmf_8_12_6 {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    ((a * t : ℝ) : ℂ) ^ (-(a : ℂ)) * incGammaStarW (-a) (negArg 1 a t) =
      Complex.cos (π * a) - 2 * Complex.sin (π * a) *
        (cexp (etaU a t ^ 2) / ((√π : ℝ) : ℂ) * dawson (etaU a t) + etaT a t) := by
  have hx : 0 < a * t := mul_pos ha ht
  have hpow : ((a * t : ℝ) : ℂ) ^ (-(a : ℂ)) * cexp (-(-(a : ℂ) * negArg 1 a t)) =
      cexp (π * I * a) := by
    rw [cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le,
      ← Complex.exp_add, negArg]
    congr 1; push_cast; ring
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hs : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have hTW : etaTW 1 a t = Gamma (a + 1) * cexp (π * I * a) / (2 * π * I) *
      incGammaUpperW (-a) (negArg 1 a t) := by
    rw [etaTW]; congr 3; push_cast; ring
  have hT : I * etaT a t = etaTW 1 a t + erfc (I * etaU a t) / 2 := by
    rw [etaT]; linear_combination (-(etaTW 1 a t + erfc (I * etaU a t) / 2)) * I_sq
  have hE : cexp (π * I * a) = Complex.cos (π * a) + Complex.sin (π * a) * I := by
    rw [show (π : ℂ) * I * a = (π * a) * I by ring, Complex.exp_mul_I]
  rw [incGammaStarW, ← mul_assoc, hpow, inv_Gamma_neg ha, hE]
  rw [hE] at hTW
  rw [erfc_I_mul] at hT
  generalize incGammaUpperW (-(a : ℂ)) (negArg 1 a t) = U at *
  generalize etaTW 1 a t = W at *
  field_simp at hTW hT ⊢
  linear_combination (-(Complex.sin (a * π) * ((√π : ℝ) : ℂ))) * hTW +
    (-(Complex.sin (a * π) * π * I)) * hT +
    (2 * Complex.sin (a * π) * π * (etaT a t * ((√π : ℝ) : ℂ) +
      cexp (etaU a t ^ 2) * dawson (etaU a t))) * I_sq

/-! ### The derivative of `T` -/

/-- `Γ(a+1)(at)^{−a}e^{at}/(2π) = (a/2π)^{1/2} Γ*(a) e^{aη²/2}`. -/
theorem density_T {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Real.Gamma (a + 1) * (a * t) ^ (-a) * Real.exp (a * t) / (2 * π) =
      Real.sqrt (a / (2 * π)) * gammaStarR a / gaussR a t := by
  have hd := density_eq ha ht
  have hx : 0 < a * t := mul_pos ha ht
  have hG := Real.Gamma_pos_of_pos ha
  have hgs := gammaStarR_pos ha
  have hg := gaussR_pos a t
  have hr : 0 < Real.sqrt (a / (2 * π)) := by positivity
  have hr2 : Real.sqrt (a / (2 * π)) ^ 2 = a / (2 * π) := Real.sq_sqrt (by positivity)
  have hpow : (a * t) ^ (a - 1) * (a * t) ^ (-a) = (a * t)⁻¹ := by
    rw [← Real.rpow_add hx, show a - 1 + -a = -1 by ring, Real.rpow_neg_one]
  have hexp : Real.exp (-(a * t)) * Real.exp (a * t) = 1 := by
    rw [← Real.exp_add]; simp
  rw [Real.Gamma_add_one ha.ne']
  have hp1 : 0 < (a * t) ^ (a - 1) := Real.rpow_pos_of_pos hx _
  have hp2 : 0 < (a * t) ^ (-a) := Real.rpow_pos_of_pos hx _
  have hE1 : 0 < Real.exp (-(a * t)) := Real.exp_pos _
  -- multiply the two densities
  have key : ((a * t) ^ (a - 1) * Real.exp (-(a * t)) * a / Real.Gamma a) *
      (a * Real.Gamma a * (a * t) ^ (-a) * Real.exp (a * t) / (2 * π)) = a / (2 * π * t) := by
    have : (a * t)⁻¹ = 1 / (a * t) := by rw [one_div]
    calc _ = ((a * t) ^ (a - 1) * (a * t) ^ (-a)) * (Real.exp (-(a * t)) * Real.exp (a * t)) *
          a ^ 2 / (2 * π) := by field_simp
      _ = a / (2 * π * t) := by rw [hpow, hexp, this]; field_simp
  rw [hd] at key
  have h1 : Real.sqrt (a / (2 * π)) * gaussR a t * (1 / t) / gammaStarR a ≠ 0 := by positivity
  apply mul_left_cancel₀ h1
  rw [key]
  field_simp
  rw [hr2]
  field_simp

theorem hasDerivAt_etaTW {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (etaTW 1 a)
      (I * ((Real.sqrt (a / (2 * π)) * gammaStarR a / gaussR a t * (1 / t) : ℝ) : ℂ)) t := by
  have hx : 0 < a * t := mul_pos ha ht
  have hlog : HasDerivAt (fun s : ℝ => Real.log (a * s)) (1 / t) t := by
    have := (Real.hasDerivAt_log hx.ne').comp t ((hasDerivAt_id' t).const_mul a)
    refine this.congr_deriv ?_
    field_simp
  have hin : HasDerivAt (negArg 1 a) (((1 / t : ℝ) : ℂ)) t := by
    have := hlog.ofReal_comp.add_const (((1 : ℝ) : ℂ) * π * I)
    exact this
  have h1 := (hasDerivAt_incGammaUpperW (-(a : ℂ)) (negArg 1 a t)).comp t hin
  have h2 := h1.const_mul (Gamma (a + 1) * cexp (((1 : ℝ) : ℂ) * π * I * a) / (2 * π * I))
  refine h2.congr_deriv ?_
  have hd := density_T ha ht
  rw [cexp_negArg (by norm_num) hx]
  have hpow : cexp (-(a : ℂ) * negArg 1 a t) =
      (((a * t) ^ (-a) : ℝ) : ℂ) * (cexp (((1 : ℝ) : ℂ) * π * I * a))⁻¹ := by
    rw [← Complex.exp_neg, Real.rpow_def_of_pos hx, Complex.ofReal_exp, ← Complex.exp_add, negArg]
    congr 1; push_cast; ring
  have hE : cexp (((1 : ℝ) : ℂ) * π * I * a) ≠ 0 := Complex.exp_ne_zero _
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have hdC : (Gamma ((a : ℂ) + 1)) * (((a * t) ^ (-a) : ℝ) : ℂ) * cexp ((a * t : ℝ)) / (2 * π) =
      ((Real.sqrt (a / (2 * π)) * gammaStarR a / gaussR a t : ℝ) : ℂ) := by
    rw [← hd, show ((a : ℂ) + 1) = ((a + 1 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
    push_cast; ring
  rw [hpow, neg_neg]
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  push_cast at hdC ⊢
  rw [← hdC]
  field_simp
  linear_combination (-(Gamma ((a : ℂ) + 1) * (((a * t) ^ (-a) : ℝ) : ℂ))) * I_sq

theorem etaU_sq {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Real.exp ((etaR t * Real.sqrt (a / 2)) ^ 2) = 1 / gaussR a t := by
  rw [gaussR_eq ht, mul_pow, Real.sq_sqrt (by positivity), one_div, ← Real.exp_neg]
  congr 1; ring

/-- **`dT/dλ = (a/2π)^{1/2} e^{aη²/2} η′ (Γ*(a) h₀ − 1)`.** -/
theorem hasDerivAt_etaT {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    HasDerivAt (etaT a)
      (((Real.sqrt (a / (2 * π)) / gaussR a t * etaDR t * (gammaStarR a * h0R t - 1) : ℝ) : ℂ))
      t := by
  set c := Real.sqrt (a / 2) with hc
  have hu : HasDerivAt (fun s : ℝ => I * etaU a s) (I * ((etaDR t * c : ℝ) : ℂ)) t :=
    (((hasDerivAt_etaR ht).mul_const c).ofReal_comp).const_mul I
  have hE := (hasDerivAt_erfc_complex (I * etaU a t)).comp t hu
  have h := ((hasDerivAt_etaTW ha ht).add (hE.div_const 2)).const_mul (-I)
  refine h.congr_deriv ?_
  have hexp : cexp (-(I * etaU a t) ^ 2) = ((1 / gaussR a t : ℝ) : ℂ) := by
    rw [← etaU_sq ha ht, Complex.ofReal_exp, etaU]
    congr 1
    rw [mul_pow, I_sq]; push_cast; ring
  have hsq : c / Real.sqrt π = Real.sqrt (a / (2 * π)) := sqrt_half_div_sqrt_pi a ha.le
  have hdh := etaDR_mul_h0R ht
  have hpi : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have hg : ((gaussR a t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (gaussR_pos a t).ne'
  rw [hexp, ← hsq, ← hdh]
  push_cast
  field_simp
  linear_combination ((c : ℂ) * etaDR t - (c : ℂ) * etaDR t * gammaStarR a * h0R t) * I_sq

end Azurite.DLMF
