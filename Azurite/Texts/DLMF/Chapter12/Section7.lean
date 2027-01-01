/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section5
public import Azurite.Texts.DLMF.Chapter12.Section3
public import Azurite.Texts.DLMF.Chapter12.Section4
public import Azurite.Texts.DLMF.Chapter7.Section18
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

@[expose] public section

/-!
# DLMF §12.7(i)–(ii): Hermite polynomials, error functions

* `Heₙ` is Mathlib's `Polynomial.hermite n` (`He₀ = 1`, `He_{n+1} = xHeₙ − Heₙ′`), `Hₙ` is `physHermite n`; `aeval_hermite_eq`: `Heₙ(z) = 2^{−n/2}Hₙ(z/√2)`.
* 12.7.1, 12.7.2 follow from 12.8.3 (`pcfU_lower`), 12.7.3 from 12.2.20.
* 12.7.4, 12.7.5: both sides solve 12.2.2 with the same values at `0`.
* 12.7.6 follows from 12.8.2 (`pcfU_raise`); 12.7.7 from the recurrence 12.8.1 and 7.18.7.
* 7.18.11, deferred in §7.18, is 12.7.7 at `z√2`.
-/

open Complex Set
open scoped Real Nat

namespace Azurite.DLMF

theorem sqrt_two_sq_c : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; simp
theorem sqrt_two_ne_zero_c : ((√2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)

/-- `2^{x/2} = (√2)^x` for an integer `x`. -/
theorem two_cpow_half_int (m : ℤ) : (2 : ℂ) ^ ((m : ℂ) / 2) = ((√2 : ℝ) : ℂ) ^ m := by
  have h : ((√2 : ℝ) : ℂ) = (2 : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow two_pos.le]; push_cast; rfl
  rw [h, ← cpow_mul_int]; congr 1; ring

/-! ### (i) Hermite polynomials -/

/-- `Heₙ(z) = 2^{−n/2}Hₙ(z/√2)`. -/
theorem aeval_hermite_eq (n : ℕ) (z : ℂ) : Polynomial.aeval z (Polynomial.hermite n) =
    (2 : ℂ) ^ (-(n : ℂ) / 2) * Polynomial.aeval (z / (√2 : ℝ)) (physHermite n) := by
  have hs := sqrt_two_sq_c
  have hs0 := sqrt_two_ne_zero_c
  have hp (n : ℕ) : (2 : ℂ) ^ (-(n : ℂ) / 2) = (((√2 : ℝ) : ℂ) ^ n)⁻¹ := by
    have := two_cpow_half_int (-(n : ℤ))
    rw [zpow_neg, zpow_natCast] at this; push_cast at this; exact this
  rw [hp]
  generalize ((√2 : ℝ) : ℂ) = s at hs hs0
  induction n generalizing z with
  | zero => simp [physHermite_zero]
  | succ n ih =>
    have hm : HasDerivAt (fun z : ℂ => z / s) (1 / s) z := (hasDerivAt_id z).div_const s
    have h1 := ((Polynomial.hasDerivAt_aeval (q := physHermite n) (z / s)).comp z hm).const_mul (s ^ n)⁻¹
    have h2 := Polynomial.hasDerivAt_aeval (q := Polynomial.hermite n) z
    have h3 := h2.unique (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall ih))
    rw [Polynomial.hermite_succ, physHermite_succ]
    simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Complex.coe_algebraMap]
    rw [h3, ih, pow_succ]
    push_cast
    field_simp
    linear_combination (z * Polynomial.aeval (z / s) (physHermite n)) * hs

/-- **DLMF 12.7.1**: `U(−½, z) = D₀(z) = e^{−¼z²}`. -/
theorem dlmf_12_7_1 (z : ℂ) : pcfU (-(1 / 2)) z = whittakerD 0 z ∧ whittakerD 0 z = cexp (-(1 / 4 * z ^ 2)) := by
  rw [whittakerD, sub_zero]; exact ⟨rfl, pcfU_neg_half z⟩

/-- **DLMF 12.7.2**: `U(−n − ½, z) = Dₙ(z) = e^{−¼z²}Heₙ(z) = 2^{−n/2}e^{−¼z²}Hₙ(z/√2)`. -/
theorem dlmf_12_7_2 (n : ℕ) (z : ℂ) : pcfU (-n - 1 / 2) z = whittakerD n z ∧
    whittakerD n z = cexp (-(1 / 4 * z ^ 2)) * Polynomial.aeval z (Polynomial.hermite n) ∧
    cexp (-(1 / 4 * z ^ 2)) * Polynomial.aeval z (Polynomial.hermite n) =
      2 ^ (-(n : ℂ) / 2) * cexp (-(1 / 4 * z ^ 2)) * Polynomial.aeval (z / (√2 : ℝ)) (physHermite n) := by
  have key : pcfU (-n - 1 / 2) z = cexp (-(1 / 4 * z ^ 2)) * Polynomial.aeval z (Polynomial.hermite n) := by
    induction n generalizing z with
    | zero => rw [Nat.cast_zero, neg_zero, zero_sub, pcfU_neg_half]; simp
    | succ n ih =>
      have h1 := (isPCFOn_pcfU (-n - 1 / 2) z (mem_univ z)).1
      have h2 := (hasDerivAt_exp_quarter z).mul (Polynomial.hasDerivAt_aeval (q := Polynomial.hermite n) z)
      have h3 := h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall ih))
      rw [show (-((n + 1 : ℕ) : ℂ) - 1 / 2) = -n - 1 / 2 - 1 by push_cast; ring, pcfU_lower, h3, ih, Polynomial.hermite_succ]
      simp only [map_sub, map_mul, Polynomial.aeval_X]
      ring
  have hD : pcfU (-n - 1 / 2) z = whittakerD n z := by rw [whittakerD]; congr 1; ring
  exact ⟨hD, hD ▸ key, by rw [aeval_hermite_eq]; ring⟩

/-- **DLMF 12.7.3**: `V(n + ½, z) = √(2/π)e^{¼z²}(−i)ⁿHeₙ(iz) = √(2/π)e^{¼z²}(−i)ⁿ2^{−n/2}Hₙ(iz/√2)`. -/
theorem dlmf_12_7_3 (n : ℕ) (z : ℂ) :
    pcfV (n + 1 / 2) z = √(2 / π) * cexp (1 / 4 * z ^ 2) * (-I) ^ n * Polynomial.aeval (I * z) (Polynomial.hermite n) ∧
    pcfV (n + 1 / 2) z = √(2 / π) * cexp (1 / 4 * z ^ 2) * (-I) ^ n * 2 ^ (-(n : ℂ) / 2) * Polynomial.aeval (I * z / (√2 : ℝ)) (physHermite n) := by
  have key : pcfV (n + 1 / 2) z = √(2 / π) * cexp (1 / 4 * z ^ 2) * (-I) ^ n * Polynomial.aeval (I * z) (Polynomial.hermite n) := by
    have hE : cexp (-1 * (π * (((n : ℂ) + 1 / 2) / 2 - 1 / 4) * I)) = (-I) ^ n := by
      rw [show -1 * (π * (((n : ℂ) + 1 / 2) / 2 - 1 / 4) * I) = n * (-(π / 2 * I)) by ring, Complex.exp_natCast_mul, Complex.exp_neg, exp_pi_div_two_mul_I, inv_I]
    rw [dlmf_12_2_20 _ z (Or.inl rfl), show (1 / 2 : ℂ) - (n + 1 / 2) = -n by ring, Complex.Gamma_neg_nat_eq_zero, hE,
      show -((n : ℂ) + 1 / 2) = -n - 1 / 2 by ring, one_mul, (dlmf_12_7_2 n _).1, (dlmf_12_7_2 n _).2.1,
      show -(1 / 4 * (I * z) ^ 2) = 1 / 4 * z ^ 2 by rw [mul_pow, I_sq]; ring]
    ring
  exact ⟨key, by rw [key, aeval_hermite_eq]; ring⟩

/-! ### (ii) Error functions, Dawson's integral, probability function -/

theorem hasDerivAt_dawson (z : ℂ) : HasDerivAt dawson (1 - 2 * z * dawson z) z := by
  have e : dawson = fun z => cexp (-z ^ 2) * (I * erfPrim (-I * z)) := funext fun z => by rw [dawson, integral_exp_sq_eq]
  have hm : HasDerivAt (fun z : ℂ => -I * z) (-I) z := by simpa using (hasDerivAt_id z).const_mul (-I)
  have h1 := ((hasDerivAt_erfPrim (-I * z)).comp z hm).const_mul I
  have h2 : HasDerivAt (fun z : ℂ => cexp (-z ^ 2)) (cexp (-z ^ 2) * -(2 * z)) z := by
    simpa using ((hasDerivAt_pow 2 z).neg).cexp
  have hx : cexp (-z ^ 2) * cexp (-(-I * z) ^ 2) = 1 := by
    rw [← Complex.exp_add, show -z ^ 2 + -(-I * z) ^ 2 = 0 by rw [mul_pow, neg_sq, I_sq]; ring, Complex.exp_zero]
  rw [e]
  refine (h2.mul h1).congr_deriv ?_
  simp only [Function.comp_apply]
  linear_combination hx - cexp (-z ^ 2) * cexp (-(-I * z) ^ 2) * I_sq

theorem hasDerivAt_exp_quarter_pos (z : ℂ) : HasDerivAt (fun z : ℂ => cexp (1 / 4 * z ^ 2)) (z / 2 * cexp (1 / 4 * z ^ 2)) z :=
  (hasDerivAt_quarter_sq z).cexp.congr_deriv (by ring)

theorem sqrt_pi_half_c : ((√(π / 2) : ℝ) : ℂ) = √π / (√2 : ℝ) := by rw [Real.sqrt_div Real.pi_pos.le, ofReal_div]

/-- **DLMF 12.7.4**: `V(−½, z) = (2/√π)e^{¼z²}F(z/√2)`. -/
theorem dlmf_12_7_4 (z : ℂ) : pcfV (-(1 / 2)) z = 2 / √π * cexp (1 / 4 * z ^ 2) * dawson (z / (√2 : ℝ)) := by
  have hs := sqrt_two_sq_c
  have hs0 := sqrt_two_ne_zero_c
  have hG : Gamma (1 / 2 : ℂ) = √π := by
    rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]; push_cast; rfl
  have hp0 : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have hpp : ((√π : ℝ) : ℂ) ^ 2 = π := by rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have h2 : (2 : ℂ) ^ (1 / 2 : ℂ) = (√2 : ℝ) := by simpa using two_cpow_half_int 1
  have h : IsPCFOn univ (-(1 / 2)) (fun z => cexp (1 / 4 * z ^ 2) * dawson (z / (√2 : ℝ)))
      (fun z => cexp (1 / 4 * z ^ 2) * (√2 : ℝ) / 2 - z / 2 * (cexp (1 / 4 * z ^ 2) * dawson (z / (√2 : ℝ)))) := fun z _ => by
    have hE := hasDerivAt_exp_quarter_pos z
    have hm : HasDerivAt (fun z : ℂ => z / (√2 : ℝ)) (1 / (√2 : ℝ)) z := (hasDerivAt_id z).div_const _
    have hF : HasDerivAt (fun z : ℂ => dawson (z / (√2 : ℝ))) ((√2 : ℝ) / 2 - z * dawson (z / (√2 : ℝ))) z := by
      refine ((hasDerivAt_dawson (z / (√2 : ℝ))).comp z hm).congr_deriv ?_
      generalize ((√2 : ℝ) : ℂ) = s at hs hs0
      generalize dawson (z / s) = F
      field_simp
      linear_combination (z * F * 2 - s) * hs
    have hf := (hE.mul hF).congr_deriv (g' := cexp (1 / 4 * z ^ 2) * (√2 : ℝ) / 2 - z / 2 * (cexp (1 / 4 * z ^ 2) * dawson (z / (√2 : ℝ)))) (by ring)
    have hz : HasDerivAt (fun z : ℂ => z / 2) (1 / 2) z := (hasDerivAt_id z).div_const 2
    exact ⟨hf, (((hE.mul_const _).div_const 2).sub (hz.mul hf)).congr_deriv (by simp only [Pi.mul_apply]; ring)⟩
  obtain ⟨-, v0, v1⟩ := pcf_values (-(1 / 2))
  have := pcf_comb_eq (isPCFOn_pcfV (-(1 / 2))) h h (A := 1) (B := 2 / √π) (C := 0) ?_ ?_ z
  · linear_combination this
  · rw [v0, pcfV0, show (1 / 4 : ℂ) + -(1 / 2) / 2 = 0 by norm_num, Complex.Gamma_zero]; simp [dawson_zero]
  · rw [v1, pcfV1, show (1 / 4 : ℂ) - -(1 / 2) / 2 = 1 / 2 by norm_num, show (3 / 4 : ℂ) + -(1 / 2) / 2 = 1 / 2 by norm_num,
      show (-(1 / 2) : ℂ) / 2 + 3 / 4 = 1 / 2 by norm_num, hG, h2, ← hpp]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Complex.exp_zero, zero_div, zero_mul, sub_zero, add_zero, one_mul]
    field_simp

/-- **DLMF 12.7.5**: `U(½, z) = D₋₁(z) = √(½π)e^{¼z²}erfc(z/√2)`. -/
theorem dlmf_12_7_5 (z : ℂ) : pcfU (1 / 2) z = whittakerD (-1) z ∧
    whittakerD (-1) z = √(π / 2) * cexp (1 / 4 * z ^ 2) * erfc (z / (√2 : ℝ)) := by
  have hs := sqrt_two_sq_c
  have hs0 := sqrt_two_ne_zero_c
  have hG : Gamma (1 / 2 : ℂ) = √π := by
    rw [Complex.Gamma_one_half_eq, Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]; push_cast; rfl
  have hp0 : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have h2 : (2 : ℂ) ^ (1 / 2 : ℂ) = (√2 : ℝ) := by simpa using two_cpow_half_int 1
  have h : IsPCFOn univ (1 / 2) (fun z => cexp (1 / 4 * z ^ 2) * erfc (z / (√2 : ℝ)))
      (fun z => z / 2 * (cexp (1 / 4 * z ^ 2) * erfc (z / (√2 : ℝ))) - (√2 : ℝ) / √π * cexp (-(1 / 4 * z ^ 2))) := fun z _ => by
    have hE := hasDerivAt_exp_quarter_pos z
    have hm : HasDerivAt (fun z : ℂ => z / (√2 : ℝ)) (1 / (√2 : ℝ)) z := (hasDerivAt_id z).div_const _
    have hx : cexp (1 / 4 * z ^ 2) * cexp (-(z / (√2 : ℝ)) ^ 2) = cexp (-(1 / 4 * z ^ 2)) := by
      rw [← Complex.exp_add, div_pow, hs]; congr 1; ring
    have hf := (hE.mul ((hasDerivAt_erfc_complex (z / (√2 : ℝ))).comp z hm)).congr_deriv
        (g' := z / 2 * (cexp (1 / 4 * z ^ 2) * erfc (z / (√2 : ℝ))) - (√2 : ℝ) / √π * cexp (-(1 / 4 * z ^ 2))) (by
      rw [← hx]; simp only [Function.comp_apply]
      generalize cexp (-(z / (√2 : ℝ)) ^ 2) = X
      generalize erfc (z / (√2 : ℝ)) = Y
      generalize ((√2 : ℝ) : ℂ) = s at hs hs0
      field_simp
      linear_combination (2 * X) * hs)
    have hz : HasDerivAt (fun z : ℂ => z / 2) (1 / 2) z := (hasDerivAt_id z).div_const 2
    exact ⟨hf, ((hz.mul hf).sub ((hasDerivAt_exp_quarter z).const_mul _)).congr_deriv (by simp only [Pi.mul_apply, Function.comp_apply]; ring)⟩
  have hD : pcfU (1 / 2) z = whittakerD (-1) z := by rw [whittakerD]; congr 1; ring
  refine ⟨hD, hD ▸ ?_⟩
  obtain ⟨⟨u0, u1⟩, -⟩ := pcf_values (1 / 2)
  rw [sqrt_pi_half_c]
  have := pcf_comb_eq (isPCFOn_pcfU (1 / 2)) h h (A := 1) (B := √π / (√2 : ℝ)) (C := 0) ?_ ?_ z
  · linear_combination this
  · rw [u0, pcfU0, show (1 / 2 : ℂ) / 2 + 1 / 4 = 1 / 2 by norm_num, show (3 / 4 : ℂ) + 1 / 2 / 2 = 1 by norm_num, Complex.Gamma_one, h2]
    simp [erfc_zero']
  · rw [u1, pcfU1, show (1 / 2 : ℂ) / 2 - 1 / 4 = 0 by norm_num, show (1 / 4 : ℂ) + 1 / 2 / 2 = 1 / 2 by norm_num, cpow_zero, hG]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero, Complex.exp_zero, zero_div, zero_mul, zero_sub, add_zero, one_mul, mul_one]
    field_simp

/-- **DLMF 12.7.6**: `U(n + ½, z) = D_{−n−1}(z) = √(½π)((−1)ⁿ/n!)e^{−¼z²}dⁿ(e^{½z²}erfc(z/√2))/dzⁿ`. -/
theorem dlmf_12_7_6 (n : ℕ) (z : ℂ) : pcfU (n + 1 / 2) z = whittakerD (-n - 1) z ∧
    whittakerD (-n - 1) z = √(π / 2) * ((-1) ^ n / n !) * cexp (-(1 / 4 * z ^ 2)) *
      iteratedDeriv n (fun z => cexp (1 / 2 * z ^ 2) * erfc (z / (√2 : ℝ))) z := by
  have key : ∀ z, √(π / 2) * iteratedDeriv n (fun z => cexp (1 / 2 * z ^ 2) * erfc (z / (√2 : ℝ))) z =
      (-1) ^ n * n ! * (cexp (1 / 4 * z ^ 2) * pcfU (n + 1 / 2) z) := by
    induction n with
    | zero =>
      intro z
      have hx : cexp (1 / 2 * z ^ 2) = cexp (1 / 4 * z ^ 2) * cexp (1 / 4 * z ^ 2) := by rw [← Complex.exp_add]; congr 1; ring
      rw [iteratedDeriv_zero, Nat.cast_zero, zero_add, (dlmf_12_7_5 z).1, (dlmf_12_7_5 z).2, hx]; simp; ring
    | succ n ih =>
      intro z
      have h1 := (hasDerivAt_exp_quarter_pos z).mul (isPCFOn_pcfU (n + 1 / 2) z (mem_univ z)).1
      have h2 := (h1.const_mul ((-1 : ℂ) ^ n * n !)).deriv
      have h3 : (fun z => (√(π / 2) : ℂ) * iteratedDeriv n (fun z => cexp (1 / 2 * z ^ 2) * erfc (z / (√2 : ℝ))) z) = fun z =>
        (-1) ^ n * n ! * (cexp (1 / 4 * z ^ 2) * pcfU (n + 1 / 2) z) := funext ih
      have h4 := pcfU_raise (n + 1 / 2) z
      rw [iteratedDeriv_succ, ← deriv_const_mul_field, h3]
      refine h2.trans ?_
      rw [Nat.factorial_succ, show ((n + 1 : ℕ) : ℂ) + 1 / 2 = n + 1 / 2 + 1 by push_cast; ring, pow_succ (-1 : ℂ) n]
      push_cast
      linear_combination ((-1) ^ n * n ! * cexp (1 / 4 * z ^ 2)) * h4
  have hD : pcfU (n + 1 / 2) z = whittakerD (-n - 1) z := by rw [whittakerD]; congr 1; ring
  refine ⟨hD, hD ▸ ?_⟩
  have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hn : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  have hE := exp_quarter_mul z
  have k := key z
  have hv : (n ! : ℂ) * (n ! : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hf
  rw [div_eq_mul_inv ((-1 : ℂ) ^ n)]
  generalize iteratedDeriv n (fun z : ℂ => cexp (1 / 2 * z ^ 2) * erfc (z / (√2 : ℝ))) z = D at k ⊢
  generalize pcfU _ z = X at k ⊢
  linear_combination (-((-1) ^ n * (n ! : ℂ)⁻¹ * cexp (-(1 / 4 * z ^ 2)))) * k - (X * ((-1) ^ n * (-1) ^ n) * (n ! * (n ! : ℂ)⁻¹)) * hE -
    (X * ((-1) ^ n * (-1) ^ n)) * hv - X * hn

/-- **DLMF 12.8.1**: `zU(a, z) − U(a − 1, z) + (a + ½)U(a + 1, z) = 0`. -/
theorem pcfU_three_term (a z : ℂ) : z * pcfU a z - pcfU (a - 1) z + (a + 1 / 2) * pcfU (a + 1) z = 0 := by
  linear_combination -pcfU_lower a z + pcfU_raise a z

theorem pcfU_eq_ierfc (n : ℕ) (z : ℂ) :
    pcfU (((n : ℤ) - 1 : ℤ) + 1 / 2) z = √π * ((√2 : ℝ) : ℂ) ^ ((n : ℤ) - 1 - 1) * cexp (1 / 4 * z ^ 2) * ierfc ((n : ℤ) - 1) (z / (√2 : ℝ)) ∧
    pcfU ((n : ℤ) + 1 / 2) z = √π * ((√2 : ℝ) : ℂ) ^ ((n : ℤ) - 1) * cexp (1 / 4 * z ^ 2) * ierfc n (z / (√2 : ℝ)) := by
  have hs := sqrt_two_sq_c
  have hs0 := sqrt_two_ne_zero_c
  have hp0 : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  induction n with
  | zero =>
    constructor
    · have hx : cexp (1 / 4 * z ^ 2) * cexp (-(z / (√2 : ℝ)) ^ 2) = cexp (-(1 / 4 * z ^ 2)) := by
        rw [← Complex.exp_add, div_pow, hs]; congr 1; ring
      rw [show (((0 : ℕ) : ℤ) - 1 - 1 : ℤ) = -(2 : ℕ) by norm_num, zpow_neg, zpow_natCast, hs,
        show (((0 : ℕ) : ℤ) - 1 : ℤ) = -1 by norm_num, dlmf_7_18_1_neg, show (((-1 : ℤ) : ℂ) + 1 / 2) = -(1 / 2) by norm_num, pcfU_neg_half, ← hx]
      field_simp
    · rw [Nat.cast_zero, Int.cast_zero, zero_add, zero_sub, zpow_neg, zpow_one, dlmf_7_18_1_zero, (dlmf_12_7_5 z).1, (dlmf_12_7_5 z).2, sqrt_pi_half_c]
      ring
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by rw [Nat.cast_succ, add_sub_cancel_right]; exact h2, ?_⟩
    have h3 := pcfU_three_term ((n : ℤ) + 1 / 2) z
    have h4 := ierfc_rec (n := (n : ℤ) + 1) (by omega) (z / (√2 : ℝ))
    have hn : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    rw [show (((n : ℤ) : ℂ) + 1 / 2 - 1) = (((n : ℤ) - 1 : ℤ) : ℂ) + 1 / 2 by push_cast; ring, h1, h2] at h3
    rw [show (n : ℤ) + 1 - 1 = n by ring, show (n : ℤ) + 1 - 2 = (n : ℤ) - 1 by ring] at h4
    rw [Nat.cast_succ, show (n : ℤ) + 1 - 1 = n by ring, show ((((n : ℤ) + 1 : ℤ) : ℂ) + 1 / 2) = ((n : ℤ) : ℂ) + 1 / 2 + 1 by push_cast; ring]
    rw [zpow_sub_one₀ hs0 ((n : ℤ) - 1), zpow_sub_one₀ hs0] at h3
    push_cast at h3 h4 ⊢
    apply mul_left_cancel₀ hn
    generalize ierfc ((n : ℤ) + 1) (z / (√2 : ℝ)) = A at *
    generalize ierfc ((n : ℤ) - 1) (z / (√2 : ℝ)) = B at *
    generalize ierfc (n : ℤ) (z / (√2 : ℝ)) = D at *
    generalize ((√2 : ℝ) : ℂ) ^ (n : ℤ) = q at *
    generalize ((√2 : ℝ) : ℂ) = s at *
    have hi : s⁻¹ * s⁻¹ = 1 / 2 := by rw [← mul_inv, ← sq, hs]; norm_num
    rw [div_eq_mul_inv] at h4
    linear_combination h3 - (√π * q * cexp (1 / 4 * z ^ 2)) * h4 + (√π * q * cexp (1 / 4 * z ^ 2) * B) * hi

/-- **DLMF 12.7.7**: `U(n + ½, z) = e^{¼z²}Hhₙ(z) = √π 2^{½(n−1)}e^{¼z²}iⁿerfc(z/√2)`, `n = −1, 0, 1, …`. -/
theorem dlmf_12_7_7 {n : ℤ} (hn : -1 ≤ n) (z : ℂ) : pcfU (n + 1 / 2) z = cexp (1 / 4 * z ^ 2) * hhFn n z ∧
    cexp (1 / 4 * z ^ 2) * hhFn n z = √π * 2 ^ (1 / 2 * ((n : ℂ) - 1)) * cexp (1 / 4 * z ^ 2) * ierfc n (z / (√2 : ℝ)) := by
  have hs0 := sqrt_two_ne_zero_c
  have hp0 : ((√π : ℝ) : ℂ) ≠ 0 := sqrt_pi_ne_zero
  have h2 : (2 : ℂ) ^ (1 / 2 * ((n : ℂ) - 1)) = ((√2 : ℝ) : ℂ) ^ (n - 1) := by
    rw [← two_cpow_half_int]; congr 1; push_cast; ring
  have hU : pcfU (n + 1 / 2) z = √π * 2 ^ (1 / 2 * ((n : ℂ) - 1)) * cexp (1 / 4 * z ^ 2) * ierfc n (z / (√2 : ℝ)) := by
    rw [h2]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) - 1 := ⟨(n + 1).toNat, by omega⟩
    exact (pcfU_eq_ierfc m z).1
  have hc : ((√((2 : ℝ) ^ (n - 1) * π) : ℝ) : ℂ) = ((√2 : ℝ) : ℂ) ^ (n - 1) * √π := by
    have : √((2 : ℝ) ^ (n - 1) * π) = √2 ^ (n - 1) * √π := by
      rw [Real.sqrt_mul (by positivity)]; congr 1
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_zpow, Real.mul_self_sqrt (by norm_num)]
    rw [this]; push_cast; rfl
  have hH : cexp (1 / 4 * z ^ 2) * hhFn n z = √π * 2 ^ (1 / 2 * ((n : ℂ) - 1)) * cexp (1 / 4 * z ^ 2) * ierfc n (z / (√2 : ℝ)) := by
    rw [dlmf_7_18_12 hn, hc, h2, mul_div_cancel₀ _ hs0]
    have := zpow_ne_zero (n - 1) hs0
    field_simp
  exact ⟨hU.trans hH.symm, hH⟩

/-- **DLMF 7.18.11**: `iⁿerfc(z) = e^{−½z²}/√(2^{n−1}π) U(n + ½, z√2)`, `n = −1, 0, 1, …`. -/
theorem dlmf_7_18_11 {n : ℤ} (hn : -1 ≤ n) (z : ℂ) :
    ierfc n z = cexp (-z ^ 2 / 2) / √((2 : ℝ) ^ (n - 1) * π) * pcfU (n + 1 / 2) (z * (√2 : ℝ)) := by
  have hx : cexp (-z ^ 2 / 2) * cexp (1 / 4 * (z * (√2 : ℝ)) ^ 2) = 1 := by
    rw [← Complex.exp_add, mul_pow, sqrt_two_sq_c, show -z ^ 2 / 2 + 1 / 4 * (z ^ 2 * 2) = 0 by ring, Complex.exp_zero]
  rw [(dlmf_12_7_7 hn _).1, dlmf_7_18_12 hn, mul_comm z]
  rw [mul_comm z] at hx
  linear_combination (-(hhFn n ((√2 : ℝ) * z) / √((2 : ℝ) ^ (n - 1) * π))) * hx

end Azurite.DLMF
