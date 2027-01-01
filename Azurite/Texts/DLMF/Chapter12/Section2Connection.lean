/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section2

@[expose] public section

/-!
# DLMF §12.2(iii)–(v): Wronskians, reflection and connection formulas

Both sides of each formula solve 12.2.2, so it is enough to compare values and derivatives at `z = 0`. By the duplication and the reflection formula of `Γ`
these are polynomials in `1/Γ(¾ ± ½a)`, `1/Γ(¼ ± ½a)`, `2^{±½a}`, `2^¼`, `√π` (`pcf_data`), and the comparison is polynomial algebra.

The upper and the lower sign of a formula with `±` are `σ = 1` and `σ = −1`. 12.2.17 (12.2.18) needs `½ + a` (`½ − a`) not in `{0, −1, −2, …}`, where `Γ` has its
poles; `pcfU_neg_mul_I` is the form without this restriction.
-/

open Complex Set
open scoped Real

namespace Azurite.DLMF

theorem ofReal_sqrt_two_pi : ((√(2 * π) : ℝ) : ℂ) = (2 : ℂ) ^ (1 / 2 : ℂ) * √π ∧ ((√(2 / π) : ℝ) : ℂ) = (2 : ℂ) ^ (1 / 2 : ℂ) * (√π : ℂ)⁻¹ := by
  have h : ((√2 : ℝ) : ℂ) = (2 : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow two_pos.le]; push_cast; rfl
  rw [Real.sqrt_mul two_pos.le, Real.sqrt_div two_pos.le, ← h]; push_cast
  exact ⟨rfl, div_eq_mul_inv _ _⟩

/-- The values at `0`, and the other constants of the formulas, in terms of `p, P = 1/Γ(¾ ± ½a)`, `q, Q = 1/Γ(¼ ± ½a)`, `t = 2^{½a}`, `r = 2^¼`, `w = √π`. -/
theorem pcf_data (a : ℂ) : ∃ p q P Q t T r w o : ℂ, t * T = 1 ∧ r ^ 4 = 2 ∧ w * o = 1 ∧ w ^ 4 * (p ^ 2 * Q ^ 2 + q ^ 2 * P ^ 2) = 1 ∧ (π : ℂ) = w ^ 2 ∧
    (pcfU0 a = w * p * T * r ^ 3 / 2 ∧ pcfU1 a = -(w * q * r * T) ∧ pcfV0 a = w ^ 2 * t * r * P ^ 2 * q ∧ pcfV1 a = w ^ 2 * t * r ^ 3 * Q ^ 2 * p ∧
      pcfU0 (-a) = w * P * t * r ^ 3 / 2 ∧ pcfU1 (-a) = -(w * Q * r * t)) ∧
    ((Gamma (1 / 2 + a))⁻¹ = w * r ^ 2 * T ^ 2 * p * q ∧ (Gamma (1 / 2 - a))⁻¹ = w * r ^ 2 * t ^ 2 * P * Q) ∧
    (((√(2 * π) : ℝ) : ℂ) = r ^ 2 * w ∧ ((√(2 / π) : ℝ) : ℂ) = r ^ 2 * o) ∧
    (Complex.sin (π * a) = (q * P * w ^ 2) ^ 2 - (p * Q * w ^ 2) ^ 2 ∧ Complex.cos (π * a) = 2 * (q * P * w ^ 2) * (p * Q * w ^ 2)) ∧
    ∀ σ : ℂ, σ = 1 ∨ σ = -1 → cexp (σ * (π * (a / 2 + 1 / 4) * I)) = p * Q * w ^ 2 + I * σ * (q * P * w ^ 2) ∧
      cexp (σ * (π * (a / 2 - 1 / 4) * I)) = q * P * w ^ 2 - I * σ * (p * Q * w ^ 2) := by
  have hπ0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hw0 : ((√π : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 Real.pi_pos)
  have hw2 : (π : ℂ) = ((√π : ℝ) : ℂ) ^ 2 := by rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have ht0 : (2 : ℂ) ^ (a / 2) ≠ 0 := fun h => h2 ((cpow_eq_zero_iff _ _).1 h).1
  have hr0 : (2 : ℂ) ^ (1 / 4 : ℂ) ≠ 0 := fun h => h2 ((cpow_eq_zero_iff _ _).1 h).1
  have rpow (n : ℕ) : ((2 : ℂ) ^ (1 / 4 : ℂ)) ^ n = 2 ^ ((n : ℂ) / 4) := by rw [← cpow_nat_mul]; congr 1; ring
  have hr4 : ((2 : ℂ) ^ (1 / 4 : ℂ)) ^ 4 = 2 := by rw [rpow]; norm_num
  have hr2 : (2 : ℂ) ^ (1 / 2 : ℂ) = ((2 : ℂ) ^ (1 / 4 : ℂ)) ^ 2 := by rw [rpow]; norm_num
  have hr3 : (2 : ℂ) ^ (3 / 4 : ℂ) = ((2 : ℂ) ^ (1 / 4 : ℂ)) ^ 3 := by rw [rpow]; norm_num
  have hrm : (2 : ℂ) ^ (-(1 / 4) : ℂ) = ((2 : ℂ) ^ (1 / 4 : ℂ))⁻¹ := by rw [cpow_neg]
  have hrinv : ((2 : ℂ) ^ (1 / 4 : ℂ))⁻¹ = ((2 : ℂ) ^ (1 / 4 : ℂ)) ^ 3 / 2 := by rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff (pow_ne_zero 3 hr0)]; linear_combination hr4
  have htn : (2 : ℂ) ^ (-a / 2) = ((2 : ℂ) ^ (a / 2))⁻¹ := by rw [neg_div, cpow_neg]
  have hdup (b : ℂ) : (Gamma (1 / 2 + b))⁻¹ = √π * 2 ^ (1 / 2 : ℂ) * (((2 : ℂ) ^ (b / 2))⁻¹) ^ 2 * (Gamma (3 / 4 + b / 2))⁻¹ * (Gamma (1 / 4 + b / 2))⁻¹ := by
    have h := Complex.Gamma_mul_Gamma_add_half (1 / 4 + b / 2)
    rw [show 1 / 4 + b / 2 + 1 / 2 = 3 / 4 + b / 2 by ring, show 2 * (1 / 4 + b / 2) = 1 / 2 + b by ring,
      show 1 - (1 / 2 + b) = 1 / 2 + -(b / 2) + -(b / 2) by ring, cpow_add _ _ h2, cpow_add _ _ h2, cpow_neg] at h
    have h' := congrArg (·⁻¹) h
    simp only [mul_inv, inv_inv] at h'
    have hb0 : (2 : ℂ) ^ (b / 2) ≠ 0 := fun h => h2 ((cpow_eq_zero_iff _ _).1 h).1
    have hs0 : (2 : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := fun h => h2 ((cpow_eq_zero_iff _ _).1 h).1
    have h3 : (Gamma (1 / 2 + b))⁻¹ = √π * 2 ^ (1 / 2 : ℂ) * (((2 : ℂ) ^ (b / 2))⁻¹) ^ 2 *
        ((Gamma (1 / 2 + b))⁻¹ * (((2 : ℂ) ^ (1 / 2 : ℂ))⁻¹ * 2 ^ (b / 2) * 2 ^ (b / 2)) * (√π : ℂ)⁻¹) := by
      generalize (Gamma (1 / 2 + b))⁻¹ = X
      field_simp
    rw [h3, ← h']; ring
  have hrefl (z : ℂ) : Complex.sin (π * z) = (Gamma z)⁻¹ * (Gamma (1 - z))⁻¹ * ((√π : ℝ) : ℂ) ^ 2 := by
    have h := congrArg (·⁻¹) (Complex.Gamma_mul_Gamma_one_sub z)
    simp only [mul_inv, inv_div] at h
    rw [h, ← hw2]; field_simp
  have hS : Complex.sin (π * (a / 2 + 1 / 4)) = (Gamma (1 / 4 + a / 2))⁻¹ * (Gamma (3 / 4 - a / 2))⁻¹ * ((√π : ℝ) : ℂ) ^ 2 := by
    rw [add_comm (a / 2), hrefl, show 1 - (1 / 4 + a / 2) = 3 / 4 - a / 2 by ring]
  have hC : Complex.cos (π * (a / 2 + 1 / 4)) = (Gamma (3 / 4 + a / 2))⁻¹ * (Gamma (1 / 4 - a / 2))⁻¹ * ((√π : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.sin_pi_div_two_sub, show (π : ℂ) / 2 - π * (a / 2 + 1 / 4) = π * (1 / 4 - a / 2) by ring, hrefl, show 1 - (1 / 4 - a / 2) = 3 / 4 + a / 2 by ring]; ring
  have hexp : cexp (π * (a / 2 + 1 / 4) * I) = Complex.cos (π * (a / 2 + 1 / 4)) + I * Complex.sin (π * (a / 2 + 1 / 4)) := by rw [Complex.exp_mul_I]; ring
  have hexpn : cexp (-1 * (π * (a / 2 + 1 / 4) * I)) = Complex.cos (π * (a / 2 + 1 / 4)) - I * Complex.sin (π * (a / 2 + 1 / 4)) := by
    rw [show -1 * (π * (a / 2 + 1 / 4) * I) = -(π * (a / 2 + 1 / 4)) * I by ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  have hsc : Complex.sin (π * a) = Complex.sin (π * (a / 2 + 1 / 4)) ^ 2 - Complex.cos (π * (a / 2 + 1 / 4)) ^ 2 ∧
      Complex.cos (π * a) = 2 * Complex.sin (π * (a / 2 + 1 / 4)) * Complex.cos (π * (a / 2 + 1 / 4)) := by
    have e : (π : ℂ) * a = 2 * (π * (a / 2 + 1 / 4)) - π / 2 := by ring
    constructor
    · rw [e, Complex.sin_sub_pi_div_two, Complex.cos_two_mul']; ring
    · rw [e, Complex.cos_sub_pi_div_two, Complex.sin_two_mul]
  refine ⟨(Gamma (3 / 4 + a / 2))⁻¹, (Gamma (1 / 4 + a / 2))⁻¹, (Gamma (3 / 4 - a / 2))⁻¹, (Gamma (1 / 4 - a / 2))⁻¹, 2 ^ (a / 2), (2 ^ (a / 2))⁻¹, 2 ^ (1 / 4 : ℂ), √π,
    (√π : ℂ)⁻¹, mul_inv_cancel₀ ht0, hr4, mul_inv_cancel₀ hw0, ?_, hw2, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun σ hσ => ?_⟩
  · have := Complex.sin_sq_add_cos_sq (π * (a / 2 + 1 / 4))
    rw [hS, hC] at this; linear_combination this
  · rw [pcfU0, cpow_add _ _ h2, div_eq_mul_inv, mul_inv, mul_inv, hrinv]; ring
  · rw [pcfU1, sub_eq_add_neg, cpow_add _ _ h2, hrm, div_eq_mul_inv, mul_inv, mul_inv, inv_inv]; ring
  · rw [pcfV0, cpow_add _ _ h2, div_eq_mul_inv, mul_inv, hw2, inv_pow]; ring
  · rw [pcfV1, cpow_add _ _ h2, div_eq_mul_inv, mul_inv, hw2, hr3, inv_pow]; ring
  · rw [pcfU0, cpow_add _ _ h2, div_eq_mul_inv, mul_inv, mul_inv, hrinv, htn, inv_inv, neg_div, ← sub_eq_add_neg]; ring
  · rw [pcfU1, sub_eq_add_neg, cpow_add _ _ h2, hrm, div_eq_mul_inv, mul_inv, mul_inv, inv_inv, htn, inv_inv, neg_div, ← sub_eq_add_neg]; ring
  · rw [hdup, hr2]
  · rw [sub_eq_add_neg, hdup, htn, inv_inv, hr2, neg_div, ← sub_eq_add_neg, ← sub_eq_add_neg]
  · rw [ofReal_sqrt_two_pi.1, hr2]
  · rw [ofReal_sqrt_two_pi.2, hr2]
  · rw [hsc.1, hS, hC]
  · rw [hsc.2, hS, hC]
  · have h4 : cexp (-(π / 2 * I)) = -I := by rw [Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
    have e1 : cexp (σ * (π * (a / 2 + 1 / 4) * I)) = Complex.cos (π * (a / 2 + 1 / 4)) + I * σ * Complex.sin (π * (a / 2 + 1 / 4)) := by
      rcases hσ with rfl | rfl
      · rw [one_mul, hexp]; ring
      · rw [hexpn]; ring
    have e2 : cexp (-(σ * (π / 2 * I))) = -(I * σ) := by
      rcases hσ with rfl | rfl
      · rw [one_mul, h4]; ring
      · rw [neg_one_mul, neg_neg, Complex.exp_pi_div_two_mul_I]; ring
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    refine ⟨by rw [e1, hS, hC], ?_⟩
    rw [show σ * (π * (a / 2 - 1 / 4) * I) = σ * (π * (a / 2 + 1 / 4) * I) + -(σ * (π / 2 * I)) by ring, Complex.exp_add, e1, e2, hS, hC]
    linear_combination (-((Gamma (1 / 4 + a / 2))⁻¹ * (Gamma (3 / 4 - a / 2))⁻¹ * ((√π : ℝ) : ℂ) ^ 2) * σ ^ 2) * I_sq +
      ((Gamma (1 / 4 + a / 2))⁻¹ * (Gamma (3 / 4 - a / 2))⁻¹ * ((√π : ℝ) : ℂ) ^ 2) * hσ2

/-! ### Solutions `U(a, −z)`, `V(a, −z)`, `U(−a, σiz)` with values at `0` -/

theorem isPCFOn_neg {a : ℂ} {w w₁ : ℂ → ℂ} (h : IsPCFOn univ a w w₁) : IsPCFOn univ a (fun z => w (-z)) (fun z => -w₁ (-z)) := by
  have := h.comp_mul (s := -1) (by norm_num)
  simpa only [neg_one_mul, neg_one_sq, one_mul] using this

theorem isPCFOn_mul_I (a : ℂ) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) : IsPCFOn univ a (fun z => pcfU (-a) (σ * I * z)) (fun z => σ * I * pcfUD (-a) (σ * I * z)) := by
  have h2 : (σ * I) ^ 2 = -1 := by rcases hσ with rfl | rfl <;> simp
  have h := (isPCFOn_pcfU (-a)).comp_mul (s := σ * I) (by rw [show (σ * I) ^ 4 = ((σ * I) ^ 2) ^ 2 by ring, h2]; norm_num)
  rwa [h2, neg_one_mul, neg_neg] at h

/-- Comparison of three solutions at `0`. -/
theorem pcf_comb_eq {a : ℂ} {f f₁ g g₁ h h₁ : ℂ → ℂ} (hf : IsPCFOn univ a f f₁) (hg : IsPCFOn univ a g g₁) (hh : IsPCFOn univ a h h₁) {A B C : ℂ}
    (e0 : A * f 0 = B * g 0 + C * h 0) (e1 : A * f₁ 0 = B * g₁ 0 + C * h₁ 0) (z : ℂ) : A * f z = B * g z + C * h z := by
  have := (hf.comb hf A 0).ext (hg.comb hh B C) (by simpa using e0) (by simpa using e1) z
  simpa using this

/-! ### Wronskians -/

/-- **DLMF 12.2.10**: `𝒲{U(a, z), V(a, z)} = √(2/π)`. -/
theorem dlmf_12_2_10 (a z : ℂ) : pcfU a z * deriv (pcfV a) z - deriv (pcfU a) z * pcfV a z = √(2 / π) := by
  rw [deriv_pcfU, deriv_pcfV, (isPCFOn_pcfU a).wronskian_const isOpen_univ isPreconnected_univ (isPCFOn_pcfV a) (mem_univ z) (mem_univ 0)]
  obtain ⟨⟨u0, u1⟩, v0, v1⟩ := pcf_values a
  obtain ⟨p, q, P, Q, t, T, r, w, o, h0, hr, ho, h5, -, ⟨a1, a2, a3, a4, -, -⟩, -, ⟨-, s2⟩, -, -⟩ := pcf_data a
  rw [u0, u1, v0, v1, a1, a2, a3, a4, s2]
  linear_combination (w ^ 3 * r ^ 6 / 2 * p ^ 2 * Q ^ 2 + w ^ 3 * r ^ 2 * q ^ 2 * P ^ 2) * h0 + (w ^ 3 * r ^ 2 / 2 * p ^ 2 * Q ^ 2) * hr + (r ^ 2 * o) * h5 -
    (r ^ 2 * w ^ 3 * (p ^ 2 * Q ^ 2 + q ^ 2 * P ^ 2)) * ho

/-- **DLMF 12.2.11**: `𝒲{U(a, z), U(a, −z)} = √(2π)/Γ(½ + a)`. -/
theorem dlmf_12_2_11 (a z : ℂ) : pcfU a z * deriv (fun z => pcfU a (-z)) z - deriv (pcfU a) z * pcfU a (-z) = √(2 * π) / Gamma (1 / 2 + a) := by
  have hn := isPCFOn_neg (isPCFOn_pcfU a)
  have h := (isPCFOn_pcfU a).wronskian_const isOpen_univ isPreconnected_univ hn (mem_univ z) (mem_univ 0)
  rw [deriv_pcfU, (hn z (mem_univ z)).1.deriv, h]
  obtain ⟨⟨u0, u1⟩, -⟩ := pcf_values a
  obtain ⟨p, q, P, Q, t, T, r, w, o, h0, hr, ho, h5, -, ⟨a1, a2, -⟩, ⟨g1, -⟩, ⟨s1, -⟩, -, -⟩ := pcf_data a
  rw [neg_zero, u0, u1, div_eq_mul_inv, g1, s1, a1, a2]; ring

/-- **DLMF 12.2.12**: `𝒲{U(a, z), U(−a, ±iz)} = ∓ie^{±iπ(½a+¼)}`. -/
theorem dlmf_12_2_12 (a z : ℂ) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) :
    pcfU a z * deriv (fun z => pcfU (-a) (σ * I * z)) z - deriv (pcfU a) z * pcfU (-a) (σ * I * z) = -(σ * I) * cexp (σ * (π * (a / 2 + 1 / 4) * I)) := by
  have hn := isPCFOn_mul_I a hσ
  have h := (isPCFOn_pcfU a).wronskian_const isOpen_univ isPreconnected_univ hn (mem_univ z) (mem_univ 0)
  rw [deriv_pcfU, (hn z (mem_univ z)).1.deriv, h]
  obtain ⟨⟨u0, u1⟩, -⟩ := pcf_values a
  obtain ⟨⟨v0, v1⟩, -⟩ := pcf_values (-a)
  obtain ⟨p, q, P, Q, t, T, r, w, o, h0, hr, ho, h5, -, ⟨a1, a2, -, -, a5, a6⟩, -, -, -, hE⟩ := pcf_data a
  have hs : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hi := I_sq
  rw [mul_zero, u0, u1, v0, v1, (hE σ hσ).1, a1, a2, a5, a6]
  linear_combination (-r ^ 4 * w ^ 2 * (-P * q + Q * I * p * σ) / 2) * h0 + (-w ^ 2 * (-P * q + Q * I * p * σ) / 2) * hr + (P * q * σ ^ 2 * w ^ 2) * hi - (P * q * w ^ 2) * hs

/-! ### Connection formulas -/

/-- **DLMF 12.2.15**: `U(a, −z) = −sin(πa)U(a, z) + (π/Γ(½ + a))V(a, z)`. -/
theorem dlmf_12_2_15 (a z : ℂ) : pcfU a (-z) = -Complex.sin (π * a) * pcfU a z + π / Gamma (1 / 2 + a) * pcfV a z := by
  obtain ⟨⟨u0, u1⟩, v0, v1⟩ := pcf_values a
  obtain ⟨p, q, P, Q, t, T, r, w, o, h0, hr, ho, h5, hπ, ⟨a1, a2, a3, a4, -, -⟩, ⟨g1, -⟩, -, ⟨sn, -⟩, -⟩ := pcf_data a
  rw [← one_mul (pcfU a (-z))]
  refine pcf_comb_eq (isPCFOn_neg (isPCFOn_pcfU a)) (isPCFOn_pcfU a) (isPCFOn_pcfV a) ?_ ?_ z
  · rw [neg_zero, u0, v0, sn, div_eq_mul_inv, g1, hπ, a1, a3]
    linear_combination (-P ^ 2 * T * p * q ^ 2 * r ^ 3 * w ^ 5) * h0 + (-T * p * r ^ 3 * w / 2) * h5
  · rw [neg_zero, u1, v1, sn, div_eq_mul_inv, g1, hπ, a2, a4]
    linear_combination (-Q ^ 2 * T * p ^ 2 * q * r ^ 5 * w ^ 5) * h0 + (-Q ^ 2 * T * p ^ 2 * q * r * w ^ 5) * hr + (-T * q * r * w) * h5

/-- **DLMF 12.2.16**: `V(a, −z) = (cos(πa)/Γ(½ − a))U(a, z) + sin(πa)V(a, z)`. -/
theorem dlmf_12_2_16 (a z : ℂ) : pcfV a (-z) = Complex.cos (π * a) / Gamma (1 / 2 - a) * pcfU a z + Complex.sin (π * a) * pcfV a z := by
  obtain ⟨⟨u0, u1⟩, v0, v1⟩ := pcf_values a
  obtain ⟨p, q, P, Q, t, T, r, w, o, h0, hr, ho, h5, hπ, ⟨a1, a2, a3, a4, -, -⟩, ⟨-, g2⟩, -, ⟨sn, cs⟩, -⟩ := pcf_data a
  rw [← one_mul (pcfV a (-z))]
  refine pcf_comb_eq (isPCFOn_neg (isPCFOn_pcfV a)) (isPCFOn_pcfU a) (isPCFOn_pcfV a) ?_ ?_ z
  · rw [neg_zero, u0, v0, sn, cs, div_eq_mul_inv, g2, a1, a3]
    linear_combination (-P ^ 2 * Q ^ 2 * p ^ 2 * q * r ^ 5 * t * w ^ 6) * h0 + (-P ^ 2 * Q ^ 2 * p ^ 2 * q * r * t * w ^ 6) * hr + (-P ^ 2 * q * r * t * w ^ 2) * h5
  · rw [neg_zero, u1, v1, sn, cs, div_eq_mul_inv, g2, a2, a4]
    linear_combination (2 * P ^ 2 * Q ^ 2 * p * q ^ 2 * r ^ 3 * t * w ^ 6) * h0 + (Q ^ 2 * p * r ^ 3 * t * w ^ 2) * h5

/-- 12.2.17 for every `a`: `(√(2π)/Γ(½ + a))U(−a, ±iz) = e^{∓iπ(½a−¼)}U(a, z) + e^{±iπ(½a−¼)}U(a, −z)`. -/
theorem pcfU_neg_mul_I (a z : ℂ) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) : √(2 * π) * (Gamma (1 / 2 + a))⁻¹ * pcfU (-a) (σ * I * z) =
    cexp (-σ * (π * (a / 2 - 1 / 4) * I)) * pcfU a z + cexp (σ * (π * (a / 2 - 1 / 4) * I)) * pcfU a (-z) := by
  obtain ⟨⟨u0, u1⟩, -⟩ := pcf_values a
  obtain ⟨⟨v0, v1⟩, -⟩ := pcf_values (-a)
  obtain ⟨p, q, P, Q, t, T, r, w, o, h0, hr, ho, h5, hπ, ⟨a1, a2, -, -, a5, a6⟩, ⟨g1, -⟩, ⟨s1, -⟩, -, hE⟩ := pcf_data a
  have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
  refine pcf_comb_eq (isPCFOn_mul_I a hσ) (isPCFOn_pcfU a) (isPCFOn_neg (isPCFOn_pcfU a)) ?_ ?_ z
  · rw [neg_zero, mul_zero, u0, v0, (hE σ hσ).2, (hE (-σ) hσ').2, g1, s1, a1, a5]
    linear_combination (P * T * p * q * r ^ 7 * w ^ 3 / 2) * h0 + (P * T * p * q * r ^ 3 * w ^ 3 / 2) * hr
  · rw [neg_zero, mul_zero, u1, v1, (hE σ hσ).2, (hE (-σ) hσ').2, g1, s1, a2, a6]
    linear_combination (-Q * T * I * p * q * r ^ 5 * σ * w ^ 3) * h0 + (-Q * T * I * p * q * r * σ * w ^ 3) * hr

/-- **DLMF 12.2.17**: `√(2π)U(−a, ±iz) = Γ(½ + a)(e^{∓iπ(½a−¼)}U(a, z) + e^{±iπ(½a−¼)}U(a, −z))`, `a ≠ −½, −3/2, …`. -/
theorem dlmf_12_2_17 {a : ℂ} (ha : ∀ n : ℕ, 1 / 2 + a ≠ -n) (z : ℂ) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) : √(2 * π) * pcfU (-a) (σ * I * z) =
    Gamma (1 / 2 + a) * (cexp (-σ * (π * (a / 2 - 1 / 4) * I)) * pcfU a z + cexp (σ * (π * (a / 2 - 1 / 4) * I)) * pcfU a (-z)) := by
  have hG := Complex.Gamma_ne_zero ha
  rw [← pcfU_neg_mul_I a z hσ]
  generalize Gamma (1 / 2 + a) = G at *
  field_simp

/-- **DLMF 12.2.18**: `√(2π)U(a, z) = Γ(½ − a)(e^{∓iπ(½a+¼)}U(−a, ±iz) + e^{±iπ(½a+¼)}U(−a, ∓iz))`, `a ≠ ½, 3/2, …`. -/
theorem dlmf_12_2_18 {a : ℂ} (ha : ∀ n : ℕ, 1 / 2 - a ≠ -n) (z : ℂ) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) : √(2 * π) * pcfU a z =
    Gamma (1 / 2 - a) * (cexp (-σ * (π * (a / 2 + 1 / 4) * I)) * pcfU (-a) (σ * I * z) + cexp (σ * (π * (a / 2 + 1 / 4) * I)) * pcfU (-a) (-σ * I * z)) := by
  have hG := Complex.Gamma_ne_zero ha
  have hs : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hi := I_sq
  obtain ⟨⟨u0, u1⟩, -⟩ := pcf_values a
  obtain ⟨⟨v0, v1⟩, -⟩ := pcf_values (-a)
  obtain ⟨p, q, P, Q, t, T, r, w, o, h0, hr, ho, h5, hπ, ⟨a1, a2, -, -, a5, a6⟩, ⟨-, g2⟩, ⟨s1, -⟩, -, hE⟩ := pcf_data a
  have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
  have key : √(2 * π) * (Gamma (1 / 2 - a))⁻¹ * pcfU a z =
      cexp (-σ * (π * (a / 2 + 1 / 4) * I)) * pcfU (-a) (σ * I * z) + cexp (σ * (π * (a / 2 + 1 / 4) * I)) * pcfU (-a) (-σ * I * z) := by
    refine pcf_comb_eq (isPCFOn_pcfU a) (isPCFOn_mul_I a hσ) (isPCFOn_mul_I a hσ') ?_ ?_ z
    · rw [mul_zero, mul_zero, u0, v0, (hE σ hσ).1, (hE (-σ) hσ').1, g2, s1, a1, a5]
      linear_combination (P * Q * p * r ^ 7 * t * w ^ 3 / 2) * h0 + (P * Q * p * r ^ 3 * t * w ^ 3 / 2) * hr
    · rw [mul_zero, mul_zero, u1, v1, (hE σ hσ).1, (hE (-σ) hσ').1, g2, s1, a2, a6]
      linear_combination (-P * Q * q * r ^ 5 * t * w ^ 3) * h0 + (-P * Q * q * r * t * w ^ 3) * hr + (-2 * P * Q * q * r * σ ^ 2 * t * w ^ 3) * hi +
        (2 * P * Q * q * r * t * w ^ 3) * hs
  rw [← key]
  generalize Gamma (1 / 2 - a) = G at *
  field_simp

/-- `e^{±iπa}`. -/
theorem exp_pi_mul_split (a σ : ℂ) : cexp (σ * (π * a * I)) = cexp (σ * (π * (a / 2 + 1 / 4) * I)) * cexp (σ * (π * (a / 2 - 1 / 4) * I)) := by
  rw [← Complex.exp_add]; congr 1; ring

/-- **DLMF 12.2.19**: `U(a, z) = ±ie^{±iπa}U(a, −z) + (√(2π)/Γ(½ + a))e^{±iπ(½a−¼)}U(−a, ±iz)`. -/
theorem dlmf_12_2_19 (a z : ℂ) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) : pcfU a z =
    σ * I * cexp (σ * (π * a * I)) * pcfU a (-z) + √(2 * π) / Gamma (1 / 2 + a) * cexp (σ * (π * (a / 2 - 1 / 4) * I)) * pcfU (-a) (σ * I * z) := by
  have h := pcfU_neg_mul_I a z hσ
  have e1 : cexp (σ * (π * (a / 2 - 1 / 4) * I)) * cexp (-σ * (π * (a / 2 - 1 / 4) * I)) = 1 := by rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring
  have e2 : cexp (σ * (π * (a / 2 - 1 / 4) * I)) = -(σ * I) * cexp (σ * (π * (a / 2 + 1 / 4) * I)) := by
    obtain ⟨p, q, P, Q, t, T, r, w, o, -, -, -, -, -, -, -, -, -, hE⟩ := pcf_data a
    have hs : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [(hE σ hσ).1, (hE σ hσ).2]
    linear_combination (q * P * w ^ 2 * σ ^ 2) * I_sq - (q * P * w ^ 2) * hs
  rw [exp_pi_mul_split, div_eq_mul_inv _ (Gamma (1 / 2 + a))]
  generalize cexp (σ * (π * (a / 2 - 1 / 4) * I)) = E at h e1 e2 ⊢
  generalize cexp (-σ * (π * (a / 2 - 1 / 4) * I)) = E' at h e1 e2 ⊢
  generalize cexp (σ * (π * (a / 2 + 1 / 4) * I)) = E₁ at h e1 e2 ⊢
  linear_combination (-E) * h - pcfU a z * e1 - E * pcfU a (-z) * e2

/-- **DLMF 12.2.20**: `V(a, z) = (∓i/Γ(½ − a))U(a, z) + √(2/π)e^{∓iπ(½a−¼)}U(−a, ±iz)`. -/
theorem dlmf_12_2_20 (a z : ℂ) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) : pcfV a z =
    -(σ * I) / Gamma (1 / 2 - a) * pcfU a z + √(2 / π) * cexp (-σ * (π * (a / 2 - 1 / 4) * I)) * pcfU (-a) (σ * I * z) := by
  have hs : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hi := I_sq
  obtain ⟨⟨u0, u1⟩, x0, x1⟩ := pcf_values a
  obtain ⟨⟨v0, v1⟩, -⟩ := pcf_values (-a)
  obtain ⟨p, q, P, Q, t, T, r, w, o, h0, hr, ho, h5, hπ, ⟨a1, a2, a3, a4, a5, a6⟩, ⟨-, g2⟩, ⟨-, s2⟩, -, hE⟩ := pcf_data a
  have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
  rw [← one_mul (pcfV a z)]
  refine pcf_comb_eq (isPCFOn_pcfV a) (isPCFOn_pcfU a) (isPCFOn_mul_I a hσ) ?_ ?_ z
  · rw [mul_zero, u0, v0, x0, (hE (-σ) hσ').2, div_eq_mul_inv, g2, s2, a1, a3, a5]
    linear_combination (P * Q * I * p * r ^ 5 * σ * t * w ^ 2 / 2) * h0 + (-P * r * t * w ^ 2 * (P * o * q * w + Q * I * o * p * σ * w - Q * I * p * σ) / 2) * hr +
      (-P * r * t * w ^ 2 * (P * q + Q * I * p * σ)) * ho
  · rw [mul_zero, u1, v1, x1, (hE (-σ) hσ').2, div_eq_mul_inv, g2, s2, a2, a4, a6]
    linear_combination (-P * Q * I * q * r ^ 3 * σ * t * w ^ 2) * h0 + (Q * I * r ^ 3 * σ * t * w ^ 2 * (P * q + Q * I * p * σ)) * ho +
      (Q ^ 2 * p * r ^ 3 * σ ^ 2 * t * w ^ 2) * hi - (Q ^ 2 * p * r ^ 3 * t * w ^ 2) * hs

/-! ### Reflection formulas -/

theorem sin_half_pi_add_nat (n : ℕ) : Complex.sin (π / 2 + n * π) = (-1) ^ n := by
  have h := Real.sin_add_nat_mul_pi (π / 2) n
  rw [Real.sin_pi_div_two, mul_one] at h
  exact_mod_cast congrArg ofReal h

/-- **DLMF 12.2.13**: `U(−n − ½, −z) = (−1)ⁿU(−n − ½, z)`. -/
theorem dlmf_12_2_13 (n : ℕ) (z : ℂ) : pcfU (-n - 1 / 2) (-z) = (-1) ^ n * pcfU (-n - 1 / 2) z := by
  have hs : Complex.sin (π * (-n - 1 / 2)) = -(-1) ^ n := by
    rw [show (π : ℂ) * (-n - 1 / 2) = -(π / 2 + n * π) by ring, Complex.sin_neg, sin_half_pi_add_nat]
  rw [dlmf_12_2_15, show (1 / 2 : ℂ) + (-n - 1 / 2) = -n by ring, Complex.Gamma_neg_nat_eq_zero, hs]; simp

/-- **DLMF 12.2.14**: `V(n + ½, −z) = (−1)ⁿV(n + ½, z)`. -/
theorem dlmf_12_2_14 (n : ℕ) (z : ℂ) : pcfV (n + 1 / 2) (-z) = (-1) ^ n * pcfV (n + 1 / 2) z := by
  have hs : Complex.sin (π * (n + 1 / 2)) = (-1) ^ n := by
    rw [show (π : ℂ) * (n + 1 / 2) = π / 2 + n * π by ring, sin_half_pi_add_nat]
  rw [dlmf_12_2_16, show (1 / 2 : ℂ) - (n + 1 / 2) = -n by ring, Complex.Gamma_neg_nat_eq_zero, hs]; simp

end Azurite.DLMF
