/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Transcendental.Tanh

@[expose] public section

/-!
# The parts of `sec`, `csc` and `cot` at rational numbers

`recipPart` and `cotPart` are the parts of `sec (x + yi)`, `csc (x + yi)` and `cot (x + yi)`, up to the signs of the imaginary parts
of the last two.  `irrational_recipPart`, `irrational_cotPart`: for rational `x ≠ 0` and `y ≠ 0` they are irrational.  A rational
value would give a linear relation between exponentials `e^(mb + kai)` with integers `m` and `k`
(`sum_exp_ne_zero`), against the Lindemann–Weierstrass theorem.
-/

namespace Azurite

/-- Exponentials `e^(m b + k a i)` with different integers `(m, k)` have no linear relation with coefficients in `ℚ(i)`, for
rational `a ≠ 0` and `b ≠ 0`. -/
theorem sum_exp_ne_zero {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) {n : ℕ} (m k : Fin n → ℤ)
    (hinj : ∀ i j, m i = m j ∧ k i = k j → i = j) (r s : Fin n → ℚ) (h0 : ∃ i, r i ≠ 0 ∨ s i ≠ 0) :
    ∑ i, ((r i : ℂ) + s i * Complex.I) * Complex.exp (m i * b + k i * a * Complex.I) ≠ 0 := by
  have hI : IsAlgebraic ℚ Complex.I :=
    IsAlgebraic.of_pow two_pos (by rw [Complex.I_sq]; simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (-1))
  have hrat : ∀ r : ℚ, IsAlgebraic ℚ (r : ℂ) := fun r => isAlgebraic_algebraMap r
  have hint : ∀ z : ℤ, IsAlgebraic ℚ (z : ℂ) := fun z => by simpa using hrat z
  have har : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  refine lindemannWeierstrass (fun i => (m i * b + k i * a * Complex.I : ℂ)) (fun i => (r i : ℂ) + s i * Complex.I)
    (fun i => ((hint _).mul (hrat b)).add (((hint _).mul (hrat a)).mul hI)) (fun i j hij => ?_)
    (fun i => (hrat _).add ((hrat _).mul hI)) ?_
  · have e1 := congrArg Complex.re hij
    have e2 := congrArg Complex.im hij
    simp at e1 e2
    exact hinj i j ⟨e1.resolve_right hb, e2.resolve_right ha⟩
  · obtain ⟨i, hi⟩ := h0
    refine ⟨i, fun h => ?_⟩
    have e1 := congrArg Complex.re h
    have e2 := congrArg Complex.im h
    simp at e1 e2
    exact hi.elim (fun h => h e1) (fun h => h e2)

/-- The numbers `cos a`, `sin a`, `cosh b`, `sinh b` in exponentials. -/
theorem trig_exp (a b : ℚ) : (Complex.cos (a : ℂ) = (Complex.exp (a * Complex.I) + (Complex.exp (a * Complex.I))⁻¹) / 2) ∧
    (Complex.sin (a : ℂ) = -Complex.I * (Complex.exp (a * Complex.I) - (Complex.exp (a * Complex.I))⁻¹) / 2) ∧
    (Complex.cosh (b : ℂ) = (Complex.exp b + (Complex.exp b)⁻¹) / 2) ∧
    (Complex.sinh (b : ℂ) = (Complex.exp b - (Complex.exp b)⁻¹) / 2) := by
  rw [← Complex.exp_neg, ← Complex.exp_neg]
  refine ⟨by rw [Complex.cos, neg_mul], by rw [Complex.sin, neg_mul]; ring, by rw [Complex.cosh], by rw [Complex.sinh]⟩

theorem exp_monomial (a b : ℚ) (m k : ℤ) : Complex.exp (m * b + k * a * Complex.I)
    = Complex.exp b ^ m * Complex.exp (a * Complex.I) ^ k := by
  rw [Complex.exp_add, ← Complex.exp_intCast_mul, ← Complex.exp_intCast_mul, mul_assoc]

/-- A part of `sec (x + yi)`, or of `csc (x + yi)` for `cs`: `cos x cosh y / (cos² x + sinh² y)`, `sin x sinh y / (…)`,
`sin x cosh y / (sin² x + sinh² y)`, and the negative of the imaginary part `cos x sinh y / (…)`. -/
noncomputable def recipPart (cs im : Bool) (x y : ℝ) : ℝ :=
  (if (cs != im) then Real.sin x else Real.cos x) * (if im then Real.sinh y else Real.cosh y)
    / ((if cs then Real.sin x else Real.cos x) ^ 2 + Real.sinh y ^ 2)

/-- The real part `sin x cos x / (sin² x + sinh² y)` of `cot (x + yi)`, or the negative `sinh y cosh y / (…)` of the imaginary
part. -/
noncomputable def cotPart (im : Bool) (x y : ℝ) : ℝ :=
  (if im then Real.sinh y * Real.cosh y else Real.sin x * Real.cos x) / (Real.sin x ^ 2 + Real.sinh y ^ 2)

theorem recip_den_pos (t : ℝ) {y : ℝ} (hy : y ≠ 0) : 0 < t ^ 2 + Real.sinh y ^ 2 := by
  have : Real.sinh y ≠ 0 := fun h => hy (Real.sinh_eq_zero.mp h)
  positivity

/-- **Both parts of `sec (a + bi)` and `csc (a + bi)` are irrational** for rational `a ≠ 0` and `b ≠ 0`. -/
theorem irrational_recipPart (cs im : Bool) {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) : Irrational (recipPart cs im a b) := by
  rintro ⟨q, hq⟩
  have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hD := recip_den_pos (if cs then Real.sin (a : ℝ) else Real.cos a) hbr
  unfold recipPart at hq
  rw [eq_div_iff hD.ne'] at hq
  have hc := congrArg (fun x : ℝ => (x : ℂ)) hq
  obtain ⟨h1, h2, h3, h4⟩ := trig_exp a b
  have hE := Complex.exp_ne_zero (b : ℂ)
  have hF := Complex.exp_ne_zero ((a : ℂ) * Complex.I)
  have hI := Complex.I_sq
  set E := Complex.exp (b : ℂ)
  set F := Complex.exp ((a : ℂ) * Complex.I)
  let m : Fin 8 → ℤ := ![1, 1, -1, -1, 2, -2, 0, 0]
  let k : Fin 8 → ℤ := ![1, -1, 1, -1, 0, 0, 2, -2]
  have hinj : ∀ i j, m i = m j ∧ k i = k j → i = j := by decide
  have key : ∀ r s : Fin 8 → ℚ, (∃ i, r i ≠ 0 ∨ s i ≠ 0) →
      (r 0 + s 0 * Complex.I) * (E * F) + (r 1 + s 1 * Complex.I) * (E * F⁻¹) + (r 2 + s 2 * Complex.I) * (E⁻¹ * F)
        + (r 3 + s 3 * Complex.I) * (E⁻¹ * F⁻¹) + (r 4 + s 4 * Complex.I) * E ^ 2 + (r 5 + s 5 * Complex.I) * E⁻¹ ^ 2
        + (r 6 + s 6 * Complex.I) * F ^ 2 + (r 7 + s 7 * Complex.I) * F⁻¹ ^ 2 ≠ 0 := fun r s h => by
    have := sum_exp_ne_zero ha hb m k hinj r s h
    simp only [exp_monomial, Fin.sum_univ_eight] at this
    convert this using 1
    simp [m, k, E, F, zpow_ofNat]
  cases cs <;> cases im <;>
    simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Bool.true_bne, Bool.bne_true, Bool.not_false] at hc <;> push_cast at hc <;>
    simp only [h1, h2, h3, h4] at hc
  · refine key ![1/2, 1/2, 1/2, 1/2, -q/2, -q/2, -q/2, -q/2] ![0, 0, 0, 0, 0, 0, 0, 0] ⟨0, by simp⟩ ?_
    simp [Matrix.cons_val]
    field_simp at hc ⊢
    linear_combination (-1 : ℂ) * hc
  · refine key ![0, 0, 0, 0, -q/2, -q/2, -q/2, -q/2] ![-1/2, 1/2, 1/2, -1/2, 0, 0, 0, 0] ⟨0, by simp⟩ ?_
    simp [Matrix.cons_val]
    field_simp at hc ⊢
    linear_combination (-1 : ℂ) * hc
  · refine key ![0, 0, 0, 0, -q/2, -q/2, q/2, q/2] ![-1/2, 1/2, -1/2, 1/2, 0, 0, 0, 0] ⟨0, by simp⟩ ?_
    simp [Matrix.cons_val]
    field_simp at hc ⊢
    linear_combination (-1 : ℂ) * hc + E ^ 2 * q * (F ^ 2 - 1) ^ 2 * hI
  · refine key ![1/2, 1/2, -1/2, -1/2, -q/2, -q/2, q/2, q/2] ![0, 0, 0, 0, 0, 0, 0, 0] ⟨0, by simp⟩ ?_
    simp [Matrix.cons_val]
    field_simp at hc ⊢
    linear_combination (-1 : ℂ) * hc + E ^ 2 * q * (F ^ 2 - 1) ^ 2 * hI

/-- **Both parts of `cot (a + bi)` are irrational** for rational `a ≠ 0` and `b ≠ 0`. -/
theorem irrational_cotPart (im : Bool) {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) : Irrational (cotPart im a b) := by
  rintro ⟨q, hq⟩
  have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hD := recip_den_pos (Real.sin (a : ℝ)) hbr
  unfold cotPart at hq
  rw [eq_div_iff hD.ne'] at hq
  have hc := congrArg (fun x : ℝ => (x : ℂ)) hq
  obtain ⟨h1, h2, h3, h4⟩ := trig_exp a b
  have hE := Complex.exp_ne_zero (b : ℂ)
  have hF := Complex.exp_ne_zero ((a : ℂ) * Complex.I)
  have hI := Complex.I_sq
  set E := Complex.exp (b : ℂ)
  set F := Complex.exp ((a : ℂ) * Complex.I)
  let m : Fin 4 → ℤ := ![2, -2, 0, 0]
  let k : Fin 4 → ℤ := ![0, 0, 2, -2]
  have hinj : ∀ i j, m i = m j ∧ k i = k j → i = j := by decide
  have key : ∀ r s : Fin 4 → ℚ, (∃ i, r i ≠ 0 ∨ s i ≠ 0) →
      (r 0 + s 0 * Complex.I) * E ^ 2 + (r 1 + s 1 * Complex.I) * E⁻¹ ^ 2
        + (r 2 + s 2 * Complex.I) * F ^ 2 + (r 3 + s 3 * Complex.I) * F⁻¹ ^ 2 ≠ 0 := fun r s h => by
    have := sum_exp_ne_zero ha hb m k hinj r s h
    simp only [exp_monomial, Fin.sum_univ_four] at this
    convert this using 1
    simp [m, k, E, F, zpow_ofNat]
  cases im <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc <;> push_cast at hc <;>
    simp only [h1, h2, h3, h4] at hc
  · refine key ![-q/2, -q/2, q/2, q/2] ![0, 0, -1/2, 1/2] ⟨3, by simp⟩ ?_
    simp [Matrix.cons_val]
    field_simp at hc ⊢
    linear_combination (-1 : ℂ) * hc + E ^ 2 * q * (F ^ 2 - 1) ^ 2 * hI
  · refine key ![(1-q)/2, -(1+q)/2, q/2, q/2] ![0, 0, 0, 0] ?_ ?_
    · by_cases h : q = 1
      · exact ⟨2, by simp [h]⟩
      · refine ⟨0, Or.inl ?_⟩
        simpa [sub_eq_zero] using fun h' => h h'.symm
    simp [Matrix.cons_val]
    field_simp at hc ⊢
    linear_combination (-1 : ℂ) * hc + E ^ 2 * q * (F ^ 2 - 1) ^ 2 * hI

end Azurite
