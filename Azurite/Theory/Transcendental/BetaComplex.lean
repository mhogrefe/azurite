/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Transcendental.GammaComplexStirling

@[expose] public section

/-!
# Exact values of the complex Beta function

Where a part of `B(a, b) = Γ(a) Γ(b) / Γ(a + b)` is a rational function of the arguments, or `0`:

* `beta_nat_left`: `B(n, z) = (n − 1)! / (z (z + 1) ⋯ (z + n − 1))` for a positive integer `n` and `z` off the real axis;
* `beta_conj_im`: `B(z, conj z) = |Γ(z)|² / Γ(2 Re z)` is real;
* `beta_one_sub_re`: `B(k + ib, 1 − k − ib) = π / sin (π (k + ib))` is purely imaginary for an integer `k`.
-/

namespace Azurite.CGamma

open Complex Finset

theorem gamma_add_nat_of_im {z : ℂ} (hz : z.im ≠ 0) (n : ℕ) : Gamma (z + n) = Gamma z * ∏ j ∈ range n, (z + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : z + n ≠ 0 := fun h => hz (by
      have := congrArg im h
      simpa using this)
    rw [Nat.cast_succ, ← add_assoc, Gamma_add_one _ h0, ih, prod_range_succ]
    ring

theorem gamma_ne_zero_of_im {z : ℂ} (hz : z.im ≠ 0) : Gamma z ≠ 0 :=
  Gamma_ne_zero fun m h => hz (by rw [h]; simp)

/-- **`B(n, z)` is a rational function of `z`** for a positive integer `n`. -/
theorem beta_nat_left {z : ℂ} (hz : z.im ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    Gamma (n : ℂ) * Gamma z / Gamma ((n : ℂ) + z) = ((n - 1).factorial : ℂ) / ∏ j ∈ range n, (z + j) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hG : Gamma ((m + 1 : ℕ) : ℂ) = (m.factorial : ℂ) := by
    rw [Nat.cast_succ]
    exact Gamma_nat_eq_factorial m
  rw [add_comm (((m + 1 : ℕ)) : ℂ) z, gamma_add_nat_of_im hz, Nat.add_sub_cancel, hG, mul_comm (Gamma z) (∏ j ∈ range (m + 1), (z + j)),
    mul_div_mul_right _ _ (gamma_ne_zero_of_im hz)]

/-- **`B(z, conj z)` is real.** -/
theorem beta_conj_im (a b : ℝ) : (Gamma ⟨a, b⟩ * Gamma ⟨a, -b⟩ / Gamma (⟨a, b⟩ + ⟨a, -b⟩)).im = 0 := by
  have e1 : (⟨a, -b⟩ : ℂ) = (starRingEnd ℂ) ⟨a, b⟩ := by apply Complex.ext <;> simp
  have e2 : (⟨a, b⟩ + ⟨a, -b⟩ : ℂ) = ((2 * a : ℝ) : ℂ) := by apply Complex.ext <;> simp; ring
  rw [e2, e1, Gamma_conj, mul_conj, Gamma_ofReal, ← ofReal_div, ofReal_im]

/-- **`B(k + ib, 1 − k − ib)` is purely imaginary** for an integer `k`. -/
theorem beta_one_sub_re (k : ℤ) (b : ℝ) : (Gamma ⟨k, b⟩ * Gamma ⟨1 - k, -b⟩ / Gamma (⟨k, b⟩ + ⟨1 - k, -b⟩)).re = 0 := by
  have e1 : (⟨1 - k, -b⟩ : ℂ) = 1 - ⟨k, b⟩ := by apply Complex.ext <;> simp
  have e2 : (⟨k, b⟩ + ⟨1 - k, -b⟩ : ℂ) = 1 := by apply Complex.ext <;> simp
  have e3 : (⟨k, b⟩ : ℂ) = (k : ℂ) + ((0 : ℝ) : ℂ) + b * I := by apply Complex.ext <;> simp
  rw [e2, Gamma_one, div_one, e1, Gamma_mul_Gamma_one_sub, e3, sin_pi_mul_eq]
  simp only [Complex.div_re]
  simp only [add_zero, mul_zero, Real.sin_zero, zero_mul, Real.cos_zero, one_mul, mul_re, ofReal_re, ofReal_im,
    mul_im, sub_zero]
  ring

end Azurite.CGamma
