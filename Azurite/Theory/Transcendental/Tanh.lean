/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Transcendental.LindemannWeierstrass
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-!
# The parts of `tanh (a + bi)` at rational numbers

With `S = sinh a`, `C = cosh a`, `s = sin b`, `c = cos b` and `D = S² + c²`, the parts of `tanh (a + bi)` are `SC/D` and
`sc/D` (`tanhPart`).

`irrational_tanhPart`: for rational `a ≠ 0` and `b ≠ 0` both parts are irrational.  If `SC/D = q`, then
`sinh 2a − q cosh 2a − q cos 2b = 0`, a linear relation between `e^(±2a)` and `e^(±2bi)` whose coefficients are not all `0`,
against the Lindemann–Weierstrass theorem; likewise `sin 2b − q cosh 2a − q cos 2b = 0` for the imaginary part.
-/

namespace Azurite

/-- The real part `SC/D` of `tanh (x + yi)`, or the imaginary part `sc/D` for `im`. -/
noncomputable def tanhPart (im : Bool) (x y : ℝ) : ℝ :=
  (if im then Real.sin y * Real.cos y else Real.sinh x * Real.cosh x) / (Real.sinh x ^ 2 + Real.cos y ^ 2)

theorem tanhPart_den_pos {x : ℝ} (hx : x ≠ 0) (y : ℝ) : 0 < Real.sinh x ^ 2 + Real.cos y ^ 2 := by
  have : Real.sinh x ≠ 0 := fun h => hx (Real.sinh_eq_zero.mp h)
  positivity

/-- **Both parts of `tanh (a + bi)` are irrational** for rational `a ≠ 0` and `b ≠ 0`. -/
theorem irrational_tanhPart (im : Bool) {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) : Irrational (tanhPart im a b) := by
  rintro ⟨q, hq⟩
  have har : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hD := tanhPart_den_pos har (b : ℝ)
  -- the numerator and the denominator, doubled
  have hden : 2 * (Real.sinh a ^ 2 + Real.cos b ^ 2) = Real.cosh (2 * a) + Real.cos (2 * b) := by
    rw [Real.cosh_two_mul, Real.cos_two_mul, Real.cosh_sq]; ring
  have hrel : (if im then Real.sin (2 * b) else Real.sinh (2 * a))
      - q * Real.cosh (2 * a) - q * Real.cos (2 * b) = 0 := by
    unfold tanhPart at hq
    rw [eq_div_iff hD.ne'] at hq
    cases im
    · simp only [Bool.false_eq_true, ↓reduceIte] at hq ⊢
      rw [Real.sinh_two_mul]
      linear_combination (-2 : ℝ) * hq + (q : ℝ) * hden
    · simp only [↓reduceIte] at hq ⊢
      rw [Real.sin_two_mul]
      linear_combination (-2 : ℝ) * hq + (q : ℝ) * hden
  have hrelc := congrArg (fun x : ℝ => (x : ℂ)) hrel
  -- the exponents and the coefficients
  set α : Fin 4 → ℂ := ![2 * a, -(2 * a), 2 * b * Complex.I, -(2 * b * Complex.I)] with hα
  set β : Fin 4 → ℂ := if im then ![-(q / 2), -(q / 2), -Complex.I / 2 - q / 2, Complex.I / 2 - q / 2]
    else ![(1 - q) / 2, -(1 + q) / 2, -(q / 2), -(q / 2)] with hβ
  have hI : IsAlgebraic ℚ Complex.I :=
    IsAlgebraic.of_pow two_pos (by rw [Complex.I_sq]; simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (-1))
  have hrat : ∀ r : ℚ, IsAlgebraic ℚ (r : ℂ) := fun r => isAlgebraic_algebraMap r
  have h2 : IsAlgebraic ℚ (2 : ℂ) := by simpa using hrat 2
  have hαalg : ∀ i, IsAlgebraic ℚ (α i) := fun i => by
    fin_cases i
    · exact h2.mul (hrat a)
    · exact (h2.mul (hrat a)).neg
    · exact (h2.mul (hrat b)).mul hI
    · exact ((h2.mul (hrat b)).mul hI).neg
  have hβalg : ∀ i, IsAlgebraic ℚ (β i) := fun i => by
    have hq2 : IsAlgebraic ℚ ((q : ℂ) / 2) := by simpa using hrat (q / 2)
    have hI2 : IsAlgebraic ℚ (Complex.I / 2) := by
      have := hI.mul (hrat (1 / 2)); simpa [div_eq_mul_inv] using this
    rw [hβ]
    cases im
    · simp only [Bool.false_eq_true, ↓reduceIte]
      fin_cases i
      · simpa using hrat ((1 - q) / 2)
      · simpa using hrat (-(1 + q) / 2)
      · exact hq2.neg
      · exact hq2.neg
    · simp only [↓reduceIte]
      fin_cases i
      · exact hq2.neg
      · exact hq2.neg
      · have := hI2.neg.sub hq2; simpa [neg_div] using this
      · exact hI2.sub hq2
  have hac : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hbc : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  have r0 : (α 0).re = 2 * a := by simp [hα]
  have r1 : (α 1).re = -(2 * a) := by simp [hα]
  have r2 : (α 2).re = 0 := by simp [hα]
  have r3 : (α 3).re = 0 := by simp [hα]
  have i2 : (α 2).im = 2 * b := by simp [hα]
  have i3 : (α 3).im = -(2 * b) := by simp [hα]
  have n01 : α 0 ≠ α 1 := fun h => har (by have := congrArg Complex.re h; rw [r0, r1] at this; linarith)
  have n02 : α 0 ≠ α 2 := fun h => har (by have := congrArg Complex.re h; rw [r0, r2] at this; linarith)
  have n03 : α 0 ≠ α 3 := fun h => har (by have := congrArg Complex.re h; rw [r0, r3] at this; linarith)
  have n12 : α 1 ≠ α 2 := fun h => har (by have := congrArg Complex.re h; rw [r1, r2] at this; linarith)
  have n13 : α 1 ≠ α 3 := fun h => har (by have := congrArg Complex.re h; rw [r1, r3] at this; linarith)
  have n23 : α 2 ≠ α 3 := fun h => hbr (by have := congrArg Complex.im h; rw [i2, i3] at this; linarith)
  have hαinj : Function.Injective α := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd hij n01 | exact absurd hij.symm n01 | exact absurd hij n02 | exact absurd hij.symm n02
      | exact absurd hij n03 | exact absurd hij.symm n03 | exact absurd hij n12 | exact absurd hij.symm n12
      | exact absurd hij n13 | exact absurd hij.symm n13 | exact absurd hij n23 | exact absurd hij.symm n23
  have hβ0 : ∃ i, β i ≠ 0 := by
    rw [hβ]
    cases im
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : (q : ℂ) = 1
      · exact ⟨1, by simp [h1]⟩
      · exact ⟨0, by simpa [sub_eq_zero] using fun h => h1 h.symm⟩
    · simp only [↓reduceIte]
      refine ⟨3, fun h => ?_⟩
      have := congrArg Complex.im h
      simp at this
  refine lindemannWeierstrass α β hαalg hαinj hβalg hβ0 ?_
  rw [Fin.sum_univ_four, hα, hβ]
  cases im
  · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hrelc ⊢
    push_cast at hrelc
    rw [Complex.sinh, Complex.cosh, Complex.cos] at hrelc
    rw [show -(2 * (b : ℂ)) * Complex.I = -(2 * b * Complex.I) by ring] at hrelc
    linear_combination hrelc
  · simp only [↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hrelc ⊢
    push_cast at hrelc
    rw [Complex.sin, Complex.cosh, Complex.cos] at hrelc
    rw [show -(2 * (b : ℂ)) * Complex.I = -(2 * b * Complex.I) by ring] at hrelc
    linear_combination hrelc

end Azurite
