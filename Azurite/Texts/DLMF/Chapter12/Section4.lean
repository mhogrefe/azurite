/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section2

@[expose] public section

/-!
# DLMF §12.4: Power-series expansions

12.4.1, 12.4.2 are the definitions of `pcfU`, `pcfV`. The coefficients of 12.4.3–12.4.6 are written as products: `(a + ½)(a + 5/2)⋯(a + ½ + 2(n − 1))`, and so on.
12.4.3, 12.4.4 are the Kummer series in the definition of `u₁`, `u₂`; 12.4.5, 12.4.6 follow from `u₁(a, z) = u₁(−a, iz)`, `u₂(a, z) = −iu₂(−a, iz)`
(`pcu_mul_I`). "These series converge for all values of `z`" is part of the statements (`HasSum`; over `ℂ` this is absolute convergence).
-/

open Complex Set
open scoped Real Nat

namespace Azurite.DLMF

/-- **DLMF 12.4.1**: `U(a, z) = U(a, 0)u₁(a, z) + U′(a, 0)u₂(a, z)`. -/
theorem dlmf_12_4_1 (a z : ℂ) : pcfU a z = pcfU a 0 * pcu1 a z + deriv (pcfU a) 0 * pcu2 a z := by
  rw [deriv_pcfU, (pcf_values a).1.1, (pcf_values a).1.2]; rfl

/-- **DLMF 12.4.2**: `V(a, z) = V(a, 0)u₁(a, z) + V′(a, 0)u₂(a, z)`. -/
theorem dlmf_12_4_2 (a z : ℂ) : pcfV a z = pcfV a 0 * pcu1 a z + deriv (pcfV a) 0 * pcu2 a z := by
  rw [deriv_pcfV, (pcf_values a).2.1, (pcf_values a).2.2]; rfl

/-- "The even and odd solutions of 12.2.2", normalized by `u₁(a, 0) = 1`, `u₂′(a, 0) = 1`. -/
theorem dlmf_12_4_parity (a : ℂ) : (IsWeber a (pcu1 a) ∧ (∀ z, pcu1 a (-z) = pcu1 a z) ∧ pcu1 a 0 = 1) ∧
    IsWeber a (pcu2 a) ∧ (∀ z, pcu2 a (-z) = -pcu2 a z) ∧ deriv (pcu2 a) 0 = 1 := by
  refine ⟨⟨(isPCFOn_pcu1 a).isWeber, fun z => by rw [pcu1, pcu1, neg_sq], (pcu_zero a).1.1⟩, (isPCFOn_pcu2 a).isWeber, fun z => ?_, ?_⟩
  · rw [pcu2, pcu2, neg_sq]; ring
  · rw [(isPCFOn_pcu2 a 0 (mem_univ 0)).1.deriv, (pcu_zero a).2.2]

theorem kmC_half_eq (a : ℂ) (n : ℕ) : kmC (a / 2 + 1 / 4) (1 / 2) n * (1 / 2) ^ n = (∏ j ∈ Finset.range n, (a + 1 / 2 + 2 * j)) / (2 * n)! := by
  induction n with
  | zero => simp [kmC_zero]
  | succ n ih =>
    have h := kmC_rec (a / 2 + 1 / 4) half_ne_neg_nat n
    have h1 : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    have h2 : 2 * (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * n)
    have hf : ((2 * n)! : ℂ) ≠ 0 := by exact_mod_cast (2 * n).factorial_ne_zero
    rw [Finset.prod_range_succ, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
    rw [eq_div_iff hf] at ih
    push_cast
    rw [eq_div_iff (by refine mul_ne_zero ?_ (mul_ne_zero h2 hf); rw [show 2 * (n : ℂ) + 1 + 1 = 2 * (n + 1) by ring]; exact mul_ne_zero two_ne_zero h1), ← ih]
    linear_combination (2 * (1 / 2) ^ n * ((2 * n)! : ℂ)) * h

theorem kmC_three_half_eq (a : ℂ) (n : ℕ) : kmC (a / 2 + 3 / 4) (3 / 2) n * (1 / 2) ^ n = (∏ j ∈ Finset.range n, (a + 3 / 2 + 2 * j)) / (2 * n + 1)! := by
  induction n with
  | zero => simp [kmC_zero]
  | succ n ih =>
    have h := kmC_rec (a / 2 + 3 / 4) three_half_ne_neg_nat n
    have h1 : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    have h2 : 2 * (n : ℂ) + 1 + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * n + 1 + 1)
    have hf : ((2 * n + 1)! : ℂ) ≠ 0 := by exact_mod_cast (2 * n + 1).factorial_ne_zero
    rw [Finset.prod_range_succ, show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Nat.factorial_succ (2 * n + 1 + 1), Nat.factorial_succ (2 * n + 1), pow_succ]
    rw [eq_div_iff hf] at ih
    push_cast
    rw [eq_div_iff (by refine mul_ne_zero h2 (mul_ne_zero ?_ hf); rw [show 2 * (n : ℂ) + 1 + 1 = 2 * (n + 1) by ring]; exact mul_ne_zero two_ne_zero h1), ← ih]
    linear_combination (2 * (1 / 2) ^ n * ((2 * n + 1)! : ℂ)) * h

theorem exp_quarter_mul (z : ℂ) : cexp (1 / 4 * z ^ 2) * cexp (-(1 / 4 * z ^ 2)) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

/-- **DLMF 12.4.3**: `e^{¼z²}u₁(a, z) = ∑ (a + ½)(a + 5/2)⋯(a + 2n − 3/2)z^{2n}/(2n)!`. -/
theorem dlmf_12_4_3 (a z : ℂ) : HasSum (fun n : ℕ => (∏ j ∈ Finset.range n, (a + 1 / 2 + 2 * j)) * (z ^ (2 * n) / (2 * n)!)) (cexp (1 / 4 * z ^ 2) * pcu1 a z) := by
  have h := ((kmC_entire (a / 2 + 1 / 4) half_ne_neg_nat).summable (1 / 2 * z ^ 2)).hasSum
  rw [pcu1, ← mul_assoc, exp_quarter_mul, one_mul, kummerM_eq_pseries]
  refine h.congr_fun fun n => ?_
  rw [mul_pow, ← mul_assoc, kmC_half_eq, pow_mul]; ring

/-- **DLMF 12.4.4**: `e^{¼z²}u₂(a, z) = ∑ (a + 3/2)(a + 7/2)⋯(a + 2n − ½)z^{2n+1}/(2n + 1)!`. -/
theorem dlmf_12_4_4 (a z : ℂ) : HasSum (fun n : ℕ => (∏ j ∈ Finset.range n, (a + 3 / 2 + 2 * j)) * (z ^ (2 * n + 1) / (2 * n + 1)!)) (cexp (1 / 4 * z ^ 2) * pcu2 a z) := by
  have h := ((kmC_entire (a / 2 + 3 / 4) three_half_ne_neg_nat).summable (1 / 2 * z ^ 2)).hasSum.mul_left z
  rw [pcu2, show cexp (1 / 4 * z ^ 2) * (z * (cexp (-(1 / 4 * z ^ 2)) * kummerM (a / 2 + 3 / 4) (3 / 2) (1 / 2 * z ^ 2))) =
    cexp (1 / 4 * z ^ 2) * cexp (-(1 / 4 * z ^ 2)) * (z * kummerM (a / 2 + 3 / 4) (3 / 2) (1 / 2 * z ^ 2)) by ring, exp_quarter_mul, one_mul, kummerM_eq_pseries]
  refine h.congr_fun fun n => ?_
  rw [mul_pow, ← mul_assoc (kmC _ _ _), kmC_three_half_eq, pow_succ, pow_mul]; ring

/-- `u₁(a, z) = u₁(−a, iz)`, `u₂(a, z) = −iu₂(−a, iz)`. -/
theorem pcu_mul_I (a z : ℂ) : pcu1 a z = pcu1 (-a) (I * z) ∧ pcu2 a z = -I * pcu2 (-a) (I * z) := by
  have e : I ^ 2 * -a = a := by rw [I_sq]; ring
  have h1 := (isPCFOn_pcu1 (-a)).comp_mul I_pow_four
  have h2 := (isPCFOn_pcu2 (-a)).comp_mul I_pow_four
  rw [e] at h1 h2
  obtain ⟨⟨v0, v1⟩, v2, v3⟩ := pcu_zero (-a)
  have k1 := (h1.eq_values z).1
  have k2 := (h2.eq_values z).1
  simp only [mul_zero, v0, v1, v2, v3] at k1 k2
  exact ⟨by rw [k1]; ring, by rw [k2]; linear_combination pcu2 a z * I_sq⟩

/-- **DLMF 12.4.5**: `e^{−¼z²}u₁(a, z) = ∑ (a − ½)(a − 5/2)⋯(a − 2n + 3/2)z^{2n}/(2n)!`. -/
theorem dlmf_12_4_5 (a z : ℂ) : HasSum (fun n : ℕ => (∏ j ∈ Finset.range n, (a - 1 / 2 - 2 * j)) * (z ^ (2 * n) / (2 * n)!)) (cexp (-(1 / 4 * z ^ 2)) * pcu1 a z) := by
  have h := dlmf_12_4_3 (-a) (I * z)
  rw [← (pcu_mul_I a z).1, show 1 / 4 * (I * z) ^ 2 = -(1 / 4 * z ^ 2) by rw [mul_pow, I_sq]; ring] at h
  refine h.congr_fun fun n => ?_
  have e : ∏ j ∈ Finset.range n, (-a + 1 / 2 + 2 * (j : ℂ)) = (-1) ^ n * ∏ j ∈ Finset.range n, (a - 1 / 2 - 2 * (j : ℂ)) := by
    rw [← Finset.card_range n, ← Finset.prod_const, Finset.card_range, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ => by ring
  have hs : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  rw [e, mul_pow, pow_mul I, I_sq]
  linear_combination -((∏ j ∈ Finset.range n, (a - 1 / 2 - 2 * (j : ℂ))) * (z ^ (2 * n) / (2 * n)!)) * hs

/-- **DLMF 12.4.6**: `e^{−¼z²}u₂(a, z) = ∑ (a − 3/2)(a − 7/2)⋯(a − 2n + ½)z^{2n+1}/(2n + 1)!`. -/
theorem dlmf_12_4_6 (a z : ℂ) : HasSum (fun n : ℕ => (∏ j ∈ Finset.range n, (a - 3 / 2 - 2 * j)) * (z ^ (2 * n + 1) / (2 * n + 1)!)) (cexp (-(1 / 4 * z ^ 2)) * pcu2 a z) := by
  have h := (dlmf_12_4_4 (-a) (I * z)).mul_left (-I)
  rw [show 1 / 4 * (I * z) ^ 2 = -(1 / 4 * z ^ 2) by rw [mul_pow, I_sq]; ring, mul_left_comm, ← (pcu_mul_I a z).2] at h
  refine h.congr_fun fun n => ?_
  have e : ∏ j ∈ Finset.range n, (-a + 3 / 2 + 2 * (j : ℂ)) = (-1) ^ n * ∏ j ∈ Finset.range n, (a - 3 / 2 - 2 * (j : ℂ)) := by
    rw [← Finset.card_range n, ← Finset.prod_const, Finset.card_range, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ => by ring
  have hs : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  rw [e, mul_pow, pow_succ I, pow_mul I, I_sq]
  linear_combination ((∏ j ∈ Finset.range n, (a - 3 / 2 - 2 * (j : ℂ))) * (z ^ (2 * n + 1) / (2 * n + 1)!)) * ((-1) ^ n * (-1) ^ n * I_sq - hs)

end Azurite.DLMF
