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
* `beta_one_sub_re`, `beta_one_sub_im`: `B(x + ib, 1 − x − ib) = π / sin (π (x + ib))` is purely imaginary for an integer `x`, and real
  for a half-integer `x`;
* `beta_line_re`, `beta_line_im`: so is `B(1 − 2x, x + ib)`.

With `c = 1 − a − b`, `B(a, b) = Γ(a) Γ(b) Γ(c) sin (π c) / π`.  The last three are the cases where two of `a`, `b`, `c` are conjugate
(or `c = 0`), so that the product of the three `Γ` is real.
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

/-- `1/Γ(1 − c) = Γ(c) sin (π c) / π` off the real axis. -/
theorem inv_gamma_one_sub {c : ℂ} (hc : c.im ≠ 0) : (Gamma (1 - c))⁻¹ = Gamma c * sin (Real.pi * c) / Real.pi := by
  have h1 : Gamma (1 - c) ≠ 0 := gamma_ne_zero_of_im (by simpa using hc)
  have h2 := Gamma_mul_Gamma_one_sub c
  have hs : sin (Real.pi * c) ≠ 0 := fun h => by
    rw [h, div_zero] at h2
    exact mul_ne_zero (gamma_ne_zero_of_im hc) h1 h2
  have hp0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [inv_eq_one_div, div_eq_div_iff h1 hp0, one_mul]
  rw [eq_div_iff hs] at h2
  linear_combination -h2

/-- **`B(1 − 2x, x + ib)`** is a real number times `sin (π (x − ib))`: with `c = 1 − a − b` the value is
`Γ(a) Γ(b) Γ(c) sin (π c) / π`, and here `c = conj b`. -/
theorem beta_line {b : ℝ} (hb : b ≠ 0) (x : ℝ) :
    Gamma ⟨1 - 2 * x, 0⟩ * Gamma ⟨x, b⟩ / Gamma (⟨1 - 2 * x, 0⟩ + ⟨x, b⟩)
      = ((Real.Gamma (1 - 2 * x) * normSq (Gamma ⟨x, b⟩) / Real.pi : ℝ) : ℂ) * sin (Real.pi * ⟨x, -b⟩) := by
  have e1 : (⟨x, -b⟩ : ℂ) = (starRingEnd ℂ) ⟨x, b⟩ := by apply Complex.ext <;> simp
  have e2 : (⟨1 - 2 * x, 0⟩ + ⟨x, b⟩ : ℂ) = 1 - ⟨x, -b⟩ := by
    apply Complex.ext
    · simp only [add_re, sub_re, one_re]
      ring
    · simp
  have e3 : (⟨1 - 2 * x, 0⟩ : ℂ) = ((1 - 2 * x : ℝ) : ℂ) := rfl
  rw [e2, div_eq_mul_inv, inv_gamma_one_sub (by simpa using hb), e3, Gamma_ofReal, e1, Gamma_conj, ← e1]
  have := mul_conj (Gamma ⟨x, b⟩)
  push_cast
  rw [← this]
  ring

theorem sin_pi_mk (x b : ℝ) :
    sin (Real.pi * ⟨x, b⟩) = ⟨Real.sin (Real.pi * x) * Real.cosh (Real.pi * b), Real.cos (Real.pi * x) * Real.sinh (Real.pi * b)⟩ := by
  rw [sin_eq]
  have e1 : ((Real.pi : ℂ) * ⟨x, b⟩).re = Real.pi * x := by simp
  have e2 : ((Real.pi : ℂ) * ⟨x, b⟩).im = Real.pi * b := by simp
  rw [e1, e2, ← ofReal_sin, ← ofReal_cosh, ← ofReal_cos, ← ofReal_sinh]
  apply Complex.ext
  · simp only [add_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    ring
  · simp only [add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    ring

theorem cos_pi_half_int {x : ℝ} (h : ∃ k : ℤ, x = k + 1 / 2) : Real.cos (Real.pi * x) = 0 := by
  obtain ⟨k, rfl⟩ := h
  exact Real.cos_eq_zero_iff.mpr ⟨k, by ring⟩

theorem sin_pi_int {x : ℝ} (h : ∃ k : ℤ, x = k) : Real.sin (Real.pi * x) = 0 := by
  obtain ⟨k, rfl⟩ := h
  rw [mul_comm]
  exact Real.sin_int_mul_pi k

/-- **`B(1 − 2x, x + ib)` is purely imaginary** for an integer `x`. -/
theorem beta_line_re {b : ℝ} (hb : b ≠ 0) {x : ℝ} (h : ∃ k : ℤ, x = k) :
    (Gamma ⟨1 - 2 * x, 0⟩ * Gamma ⟨x, b⟩ / Gamma (⟨1 - 2 * x, 0⟩ + ⟨x, b⟩)).re = 0 := by
  rw [beta_line hb, re_ofReal_mul, sin_pi_mk, sin_pi_int h, zero_mul, mul_zero]

/-- **`B(1 − 2x, x + ib)` is real** for a half-integer `x`. -/
theorem beta_line_im {b : ℝ} (hb : b ≠ 0) {x : ℝ} (h : ∃ k : ℤ, x = k + 1 / 2) :
    (Gamma ⟨1 - 2 * x, 0⟩ * Gamma ⟨x, b⟩ / Gamma (⟨1 - 2 * x, 0⟩ + ⟨x, b⟩)).im = 0 := by
  rw [beta_line hb, im_ofReal_mul, sin_pi_mk, cos_pi_half_int h, zero_mul, mul_zero]

/-- **`B(x + ib, 1 − x − ib) = π / sin (π (x + ib))` is real** for a half-integer `x`. -/
theorem beta_one_sub_im {x : ℝ} (h : ∃ k : ℤ, x = k + 1 / 2) (b : ℝ) :
    (Gamma ⟨x, b⟩ * Gamma ⟨1 - x, -b⟩ / Gamma (⟨x, b⟩ + ⟨1 - x, -b⟩)).im = 0 := by
  have e1 : (⟨1 - x, -b⟩ : ℂ) = 1 - ⟨x, b⟩ := by apply Complex.ext <;> simp
  have e2 : (⟨x, b⟩ + ⟨1 - x, -b⟩ : ℂ) = 1 := by apply Complex.ext <;> simp
  rw [e2, Gamma_one, div_one, e1, Gamma_mul_Gamma_one_sub, sin_pi_mk, cos_pi_half_int h, zero_mul, div_im]
  simp

end Azurite.CGamma
