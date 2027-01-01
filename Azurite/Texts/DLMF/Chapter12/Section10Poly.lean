/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter12.Section9Sectors

@[expose] public section

/-!
# DLMF §12.10: the coefficient polynomials

In the variable `p = t/(t² − 1)^{½}` the coefficients of all expansions of §12.10 in elementary functions are polynomials. The transformed equation 12.10.2 gives
`P_{s+1}′ = −½((p² − 1)²Pₛ′)′ − ⅛(5p² − 2)Pₛ` (`IsLGFamily`), which leaves a constant of integration free at each step.

* `lgT s`: the family with `Tₛ(1) = 0`, `s ≥ 1` (`p = 1` is `t = ∞`): Temme's `𝖠ₛ(τ)`, `p = 2τ + 1`, 12.10.31–12.10.34.
* `lgQ s`: the family with `Qₛ` of the parity of `s`, and `Qₛ(1) = 0` for even `s ≥ 2`: Olver's `𝒜ₛ(t) = uₛ(t)/(t² − 1)^{3s/2}`. The polynomials `uₛ`, `vₛ`, `rₛ`
  (`pcfuP`, `pcfvP`, `pcfrP`) are homogenizations of `lgQ`, `lgQV`, and satisfy 12.10.9–12.10.13; `uₛ(t)` has degree at most `3s`, and at most `3s − 2` for even `s ≥ 2`.
* The two families differ by a constant series: `Qₛ = ∑_{i+j=s}Qᵢ(1)Tⱼ` (`lgQ_eq_sum`).
-/

open Polynomial Finset

namespace Azurite.DLMF

/-! ### Antiderivatives -/

/-- The antiderivative of a polynomial with value `0` at `0`. -/
noncomputable def polyInt (P : ℚ[X]) : ℚ[X] := ∑ n ∈ range (P.natDegree + 1), C (P.coeff n / (n + 1)) * X ^ (n + 1)

theorem derivative_polyInt (P : ℚ[X]) : derivative (polyInt P) = P := by
  conv_rhs => rw [P.as_sum_range_C_mul_X_pow]
  rw [polyInt, derivative_sum]
  refine sum_congr rfl fun n _ => ?_
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  rw [derivative_C_mul_X_pow, Nat.add_sub_cancel, Nat.cast_succ, div_mul_cancel₀ _ hn]

theorem polyInt_eval_zero (P : ℚ[X]) : (polyInt P).eval 0 = 0 := by
  rw [polyInt, eval_finsetSum]; exact sum_eq_zero fun n _ => by simp

theorem poly_eq_of_derivative {P Q : ℚ[X]} (h : derivative P = derivative Q) (a : ℚ) (h1 : P.eval a = Q.eval a) : P = Q := by
  have h0 : derivative (P - Q) = 0 := by rw [derivative_sub, h, sub_self]
  have h2 := derivative_eq_zero.1 h0
  rw [natDegree_eq_zero] at h2
  obtain ⟨c, hc⟩ := h2
  have h3 : c = 0 := by
    have := congrArg (eval a) hc
    rwa [eval_C, eval_sub, h1, sub_self] at this
  rw [h3, C_0] at hc
  exact sub_eq_zero.1 hc.symm

theorem natDegree_polyInt_le {P : ℚ[X]} {d : ℕ} (h : P.natDegree ≤ d) : (polyInt P).natDegree ≤ d + 1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun n hn => (natDegree_C_mul_X_pow_le _ _).trans ?_
  have := mem_range.1 hn; omega

/-! ### The families -/

/-- `−½(p² − 1)²P′ − ⅛∫₀ᵖ(5q² − 2)P(q)dq`. -/
noncomputable def lgStep (P : ℚ[X]) : ℚ[X] := C (-1 / 2) * (X ^ 2 - 1) ^ 2 * derivative P - C (1 / 8) * polyInt ((5 * X ^ 2 - 2) * P)

/-- The differential recurrence of the coefficients. -/
def IsLGFamily (P : ℕ → ℚ[X]) : Prop :=
  ∀ s, derivative (P (s + 1)) = C (-1 / 2) * derivative ((X ^ 2 - 1) ^ 2 * derivative (P s)) - C (1 / 8) * ((5 * X ^ 2 - 2) * P s)

theorem derivative_lgStep (P : ℚ[X]) :
    derivative (lgStep P) = C (-1 / 2) * derivative ((X ^ 2 - 1) ^ 2 * derivative P) - C (1 / 8) * ((5 * X ^ 2 - 2) * P) := by
  rw [lgStep, derivative_sub, mul_assoc, derivative_C_mul, derivative_C_mul, derivative_polyInt]

/-- `Tₛ(p) = 𝖠ₛ(½(p − 1))`. -/
noncomputable def lgT : ℕ → ℚ[X]
  | 0 => 1
  | s + 1 => lgStep (lgT s) - C ((lgStep (lgT s)).eval 1)

/-- `Qₛ`: `Qₛ(p) = uₛ(t)/(t² − 1)^{3s/2}`. -/
noncomputable def lgQ : ℕ → ℚ[X]
  | 0 => 1
  | s + 1 => lgStep (lgQ s) - C (if Even (s + 1) then (lgStep (lgQ s)).eval 1 else 0)

theorem lgT_zero : lgT 0 = 1 := rfl
theorem lgQ_zero : lgQ 0 = 1 := rfl

theorem isLGFamily_lgT : IsLGFamily lgT := fun s => by rw [lgT, derivative_sub, derivative_C, sub_zero, derivative_lgStep]
theorem isLGFamily_lgQ : IsLGFamily lgQ := fun s => by rw [lgQ, derivative_sub, derivative_C, sub_zero, derivative_lgStep]

theorem lgT_eval_one (s : ℕ) : (lgT (s + 1)).eval 1 = 0 := by rw [lgT, eval_sub, eval_C, sub_self]

theorem lgQ_eval_one_even {s : ℕ} (hs : Even s) (h0 : s ≠ 0) : (lgQ s).eval 1 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  rw [Nat.succ_eq_add_one, lgQ, ite_eq_left hs, eval_sub, eval_C, sub_self]

/-- `Qₛ = ∑_{i+j=s}Qᵢ(1)Tⱼ`. -/
theorem lgQ_eq_sum (s : ℕ) : lgQ s = ∑ i ∈ antidiagonal s, C ((lgQ i.1).eval 1) * lgT i.2 := by
  induction s with
  | zero => simp [lgQ, lgT]
  | succ s ih =>
    refine poly_eq_of_derivative ?_ 1 ?_
    · rw [Nat.sum_antidiagonal_succ', derivative_add, derivative_sum, isLGFamily_lgQ s, ih]
      simp only [derivative_C_mul, isLGFamily_lgT _, lgT_zero, derivative_one, mul_zero, zero_add, derivative_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_left_comm _ (C _), derivative_C_mul]
      ring
    · rw [Nat.sum_antidiagonal_succ', eval_add, eval_finsetSum]
      simp only [eval_mul, eval_C, lgT_eval_one, mul_zero, sum_const_zero, lgT_zero, mul_one, add_zero]

/-! ### Degree and parity -/

theorem natDegree_five_mul_le {P : ℚ[X]} {d : ℕ} (h : P.natDegree ≤ d) : ((5 * X ^ 2 - 2) * P).natDegree ≤ 2 + d := by
  have h2 : (5 * X ^ 2 - 2 : ℚ[X]).natDegree ≤ 2 := by compute_degree
  exact natDegree_mul_le_of_le h2 h

theorem natDegree_lgStep_le {P : ℚ[X]} {d : ℕ} (h : P.natDegree ≤ d) : (lgStep P).natDegree ≤ d + 3 := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [derivative_eq_zero.1 (by rw [eq_C_of_natDegree_le_zero h]; simp : derivative (C (-1 / 2) * (X ^ 2 - 1) ^ 2 * derivative P) = 0)]
      omega
    · have h1 : (derivative P).natDegree ≤ d - 1 := (natDegree_derivative_le P).trans (Nat.sub_le_sub_right h 1)
      have h2 : (C (-1 / 2) * (X ^ 2 - 1) ^ 2 : ℚ[X]).natDegree ≤ 4 := by compute_degree
      exact (natDegree_mul_le_of_le h2 h1).trans (by omega)
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_polyInt_le (natDegree_five_mul_le h)).trans (by omega))

theorem natDegree_lgQ_le (s : ℕ) : (lgQ s).natDegree ≤ 3 * s := by
  induction s with
  | zero => simp [lgQ]
  | succ s ih => exact natDegree_sub_C.trans_le ((natDegree_lgStep_le ih).trans (by omega))

theorem natDegree_lgT_le (s : ℕ) : (lgT s).natDegree ≤ 3 * s := by
  induction s with
  | zero => simp [lgT]
  | succ s ih => exact natDegree_sub_C.trans_le ((natDegree_lgStep_le ih).trans (by omega))

theorem polyInt_comp_neg (P : ℚ[X]) : (polyInt P).comp (-X) = -polyInt (P.comp (-X)) := by
  refine poly_eq_of_derivative ?_ 0 ?_
  · rw [derivative_comp, derivative_neg, derivative_neg, derivative_X, derivative_polyInt, derivative_polyInt]; ring
  · rw [eval_comp, eval_neg, eval_neg, eval_X, neg_zero, polyInt_eval_zero, polyInt_eval_zero, neg_zero]

theorem lgStep_comp_neg (P : ℚ[X]) : (lgStep P).comp (-X) = -lgStep (P.comp (-X)) := by
  have hd : (derivative P).comp (-X) = -derivative (P.comp (-X)) := by rw [derivative_comp, derivative_neg, derivative_X]; ring
  rw [lgStep, lgStep, sub_comp, mul_comp, mul_comp, mul_comp, C_comp, C_comp, polyInt_comp_neg, mul_comp, hd]
  simp only [pow_comp, sub_comp, X_comp, one_comp, mul_comp, ofNat_comp, neg_sq]
  ring

/-- `Qₛ(−p) = (−1)ˢQₛ(p)`. -/
theorem lgQ_comp_neg (s : ℕ) : (lgQ s).comp (-X) = (-1) ^ s * lgQ s := by
  induction s with
  | zero => simp [lgQ]
  | succ s ih =>
    have hL (P : ℚ[X]) : lgStep ((-1) ^ s * P) = (-1) ^ s * lgStep P := by
      rcases neg_one_pow_eq_or ℚ[X] s with h | h <;> rw [h]
      · rw [one_mul, one_mul]
      · have : polyInt ((5 * X ^ 2 - 2) * (-1 * P)) = -polyInt ((5 * X ^ 2 - 2) * P) := by
          refine poly_eq_of_derivative ?_ 0 ?_
          · rw [derivative_neg, derivative_polyInt, derivative_polyInt]; ring
          · rw [eval_neg, polyInt_eval_zero, polyInt_eval_zero, neg_zero]
        rw [lgStep, lgStep, this, neg_one_mul P, derivative_neg]; ring
    rw [lgQ, sub_comp, C_comp, lgStep_comp_neg, ih, hL, pow_succ]
    by_cases h : Even (s + 1)
    · have h1 : (-1 : ℚ[X]) ^ s = -1 := by
        have := h.neg_one_pow (α := ℚ[X]); rw [pow_succ] at this; linear_combination -this
      rw [h1]; ring
    · rw [ite_eq_right h, C_0]; ring

theorem lgQ_coeff_eq_zero {s k : ℕ} (h : Odd (s + k)) : (lgQ s).coeff k = 0 := by
  have h1 := congrArg (fun P : ℚ[X] => P.coeff k) (lgQ_comp_neg s)
  rw [show (-X : ℚ[X]) = C (-1) * X by simp, comp_C_mul_X_coeff, show ((-1 : ℚ[X]) ^ s) = C ((-1) ^ s) by simp, coeff_C_mul] at h1
  have h2 : ((-1 : ℚ) ^ s) * (-1) ^ k = -1 := by rw [← pow_add]; exact h.neg_one_pow
  have h3 : ((-1 : ℚ) ^ s) * (-1) ^ s = 1 := by rw [← mul_pow]; simp
  have h4 : (lgQ s).coeff k * 2 = 0 := by linear_combination (-(-1) ^ s) * h1 + (lgQ s).coeff k * h2 - (lgQ s).coeff k * h3
  simpa using h4

/-! ### Homogenization: from `p` to `t` -/

/-- `(t² − 1)^{d/2}P(t/(t² − 1)^{½})`, a polynomial in `t` when `P` has degree `≤ d` and the parity of `d`. -/
noncomputable def lgHom (d : ℕ) (P : ℚ[X]) : ℚ[X] := ∑ k ∈ range (d + 1), C (P.coeff k) * X ^ k * (X ^ 2 - 1) ^ ((d - k) / 2)

/-- `P` has the parity of `d` and degree `≤ d`. -/
def IsLGHom (d : ℕ) (P : ℚ[X]) : Prop := P.natDegree ≤ d ∧ ∀ k, Odd (d + k) → P.coeff k = 0

theorem lgHom_aeval {d : ℕ} {P : ℚ[X]} (hP : IsLGHom d P) {K : Type*} [Field K] [CharZero K] {t r : K} (hr : r ^ 2 = t ^ 2 - 1) (h0 : r ≠ 0) :
    aeval t (lgHom d P) = r ^ d * aeval (t / r) P := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hP.1), lgHom, map_sum, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hk)
  rcases Nat.even_or_odd (d + k) with h | h
  · obtain ⟨m, hm⟩ : ∃ m, d = k + 2 * m := by obtain ⟨j, hj⟩ := h; exact ⟨j - k, by omega⟩
    rw [show (d - k) / 2 = m by omega, hm, map_mul, map_mul, map_pow, map_pow, map_sub, map_pow, aeval_X, map_one, aeval_C, ← hr, pow_add, pow_mul, div_pow, Algebra.smul_def]
    field_simp
  · rw [hP.2 k h]; simp

theorem lg_sqrt {t : ℝ} (ht : 1 < t) : √(t ^ 2 - 1) ^ 2 = t ^ 2 - 1 ∧ 0 < √(t ^ 2 - 1) := by
  have h : 0 < t ^ 2 - 1 := by nlinarith
  exact ⟨Real.sq_sqrt h.le, Real.sqrt_pos.2 h⟩

/-- Rational polynomials that agree for real `t > 1` are equal. -/
theorem poly_eq_of_aeval {P Q : ℚ[X]} (h : ∀ t : ℝ, 1 < t → aeval t P = aeval t Q) : P = Q := by
  refine map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective (eq_of_infinite_eval_eq _ _ ((Set.Ioi_infinite (1 : ℝ)).mono fun t ht => ?_))
  have := h t ht
  rwa [aeval_def, aeval_def, ← eval_map, ← eval_map] at this

theorem lgHom_unique {d : ℕ} {P U : ℚ[X]} (hP : IsLGHom d P) (h : ∀ t r : ℝ, r ^ 2 = t ^ 2 - 1 → 0 < r → aeval t U = r ^ d * aeval (t / r) P) : lgHom d P = U :=
  poly_eq_of_aeval fun t ht => by
    obtain ⟨h1, h2⟩ := lg_sqrt ht
    rw [lgHom_aeval hP h1 h2.ne', h t _ h1 h2]

theorem isLGHom_lgQ (s : ℕ) : IsLGHom (3 * s) (lgQ s) :=
  ⟨natDegree_lgQ_le s, fun k hk => lgQ_coeff_eq_zero (by rcases hk with ⟨m, hm⟩; exact ⟨m - s, by omega⟩)⟩

theorem IsLGHom.derivative {d : ℕ} {P : ℚ[X]} (hP : IsLGHom (d + 1) P) : IsLGHom d (derivative P) :=
  ⟨(natDegree_derivative_le P).trans (by have := hP.1; omega), fun k hk => by
    rw [coeff_derivative, hP.2 (k + 1) (by rcases hk with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩), zero_mul]⟩

theorem IsLGHom.add {d : ℕ} {P Q : ℚ[X]} (hP : IsLGHom d P) (hQ : IsLGHom d Q) : IsLGHom d (P + Q) :=
  ⟨natDegree_add_le_of_degree_le hP.1 hQ.1, fun k hk => by rw [coeff_add, hP.2 k hk, hQ.2 k hk, add_zero]⟩

theorem IsLGHom.mul {d e : ℕ} {P Q : ℚ[X]} (hP : IsLGHom d P) (hQ : IsLGHom e Q) : IsLGHom (d + e) (P * Q) :=
  ⟨natDegree_mul_le_of_le hP.1 hQ.1, fun k hk => by
    rw [coeff_mul]
    refine sum_eq_zero fun i hi => ?_
    have hik := mem_antidiagonal.1 hi
    rcases Nat.even_or_odd (d + i.1) with h | h
    · rw [hQ.2 i.2 (by rcases h with ⟨m, hm⟩; rcases hk with ⟨n, hn⟩; exact ⟨n - m, by omega⟩), mul_zero]
    · rw [hP.2 i.1 h, zero_mul]⟩

theorem isLGHom_C (c : ℚ) : IsLGHom 0 (C c) := ⟨(natDegree_C c).le, fun k hk => by rw [coeff_C]; exact ite_eq_right (by rintro rfl; simp at hk)⟩
theorem isLGHom_X : IsLGHom 1 (X : ℚ[X]) := ⟨natDegree_X_le, fun k hk => by rw [coeff_X]; exact ite_eq_right (by rintro rfl; revert hk; decide)⟩
theorem isLGHom_sq : IsLGHom 2 (X ^ 2 - 1 : ℚ[X]) := ⟨by compute_degree, fun k hk => by
  rw [coeff_sub, coeff_X_pow, coeff_one, ite_eq_right (by rintro rfl; revert hk; decide), ite_eq_right (by rintro rfl; revert hk; decide), sub_zero]⟩

/-! ### `uₛ`, `vₛ`, `rₛ` -/

/-- `Vₛ`: `Vₛ(p) = vₛ(t)/(t² − 1)^{3s/2}`, the coefficients of the expansions of the derivatives. -/
noncomputable def lgDer (P : ℕ → ℚ[X]) : ℕ → ℚ[X]
  | 0 => P 0
  | s + 1 => P (s + 1) + C (1 / 2) * X * (X ^ 2 - 1) * P s + (X ^ 2 - 1) * (X ^ 2 - 1) * derivative (P s)

/-- **`uₛ(t)`** of DLMF 12.10.8–12.10.11. -/
noncomputable def pcfuP (s : ℕ) : ℚ[X] := lgHom (3 * s) (lgQ s)
/-- **`vₛ(t)`** of DLMF 12.10.8–12.10.13. -/
noncomputable def pcfvP (s : ℕ) : ℚ[X] := lgHom (3 * s) (lgDer lgQ s)
/-- **`rₛ(t)`** of DLMF 12.10.11–12.10.12. -/
noncomputable def pcfrP (s : ℕ) : ℚ[X] := -lgHom (3 * s + 2) (derivative (lgQ (s + 1)))

theorem isLGHom_lgQ_derivative (s : ℕ) : IsLGHom (3 * s + 2) (derivative (lgQ (s + 1))) := (isLGHom_lgQ (s + 1)).derivative

theorem isLGHom_mulX (s : ℕ) : IsLGHom (3 * (s + 1)) (C (1 / 2) * X * (X ^ 2 - 1) * lgQ s) := by
  have := (((isLGHom_C (1 / 2)).mul isLGHom_X).mul isLGHom_sq).mul (isLGHom_lgQ s)
  rwa [show 0 + 1 + 2 + 3 * s = 3 * (s + 1) by ring] at this

theorem isLGHom_lgDer (s : ℕ) : IsLGHom (3 * s) (lgDer lgQ s) := by
  cases s with
  | zero => exact isLGHom_lgQ 0
  | succ s =>
    refine ((isLGHom_lgQ (s + 1)).add (isLGHom_mulX s)).add ?_
    cases s with
    | zero => rw [lgQ_zero, derivative_one, mul_zero]; exact ⟨by simp, fun _ _ => coeff_zero _⟩
    | succ s =>
      have := (isLGHom_sq.mul isLGHom_sq).mul (isLGHom_lgQ_derivative s)
      refine ⟨this.1.trans (by omega), fun k hk => this.2 k (by rcases hk with ⟨m, hm⟩; exact ⟨m, by omega⟩)⟩

theorem pcfuP_aeval (s : ℕ) {K : Type*} [Field K] [CharZero K] {t r : K} (hr : r ^ 2 = t ^ 2 - 1) (h0 : r ≠ 0) :
    aeval t (pcfuP s) = r ^ (3 * s) * aeval (t / r) (lgQ s) := lgHom_aeval (isLGHom_lgQ s) hr h0
theorem pcfvP_aeval (s : ℕ) {K : Type*} [Field K] [CharZero K] {t r : K} (hr : r ^ 2 = t ^ 2 - 1) (h0 : r ≠ 0) :
    aeval t (pcfvP s) = r ^ (3 * s) * aeval (t / r) (lgDer lgQ s) := lgHom_aeval (isLGHom_lgDer s) hr h0
theorem pcfrP_aeval (s : ℕ) {K : Type*} [Field K] [CharZero K] {t r : K} (hr : r ^ 2 = t ^ 2 - 1) (h0 : r ≠ 0) :
    aeval t (pcfrP s) = -(r ^ (3 * s + 2) * aeval (t / r) (derivative (lgQ (s + 1)))) := by
  rw [pcfrP, map_neg, lgHom_aeval (isLGHom_lgQ_derivative s) hr h0]

/-- `d/dt P(t/(t² − 1)^{½}) = −P′(p)/(t² − 1)^{3/2}`, `t > 1`. -/
theorem hasDerivAt_lgP (P : ℚ[X]) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun t : ℝ => √(t ^ 2 - 1)) (t / √(t ^ 2 - 1)) t ∧
    HasDerivAt (fun t : ℝ => aeval (t / √(t ^ 2 - 1)) P) (-(aeval (t / √(t ^ 2 - 1)) (derivative P) / √(t ^ 2 - 1) ^ 3)) t := by
  obtain ⟨h1, h2⟩ := lg_sqrt ht
  have h3 : t ^ 2 - 1 ≠ 0 := by rw [← h1]; positivity
  have d1 : HasDerivAt (fun t : ℝ => √(t ^ 2 - 1)) (t / √(t ^ 2 - 1)) t := by
    refine (((hasDerivAt_pow 2 t).sub_const 1).sqrt h3).congr_deriv ?_
    push_cast; field_simp
  have d2 : HasDerivAt (fun t : ℝ => t / √(t ^ 2 - 1)) ((1 * √(t ^ 2 - 1) - t * (t / √(t ^ 2 - 1))) / √(t ^ 2 - 1) ^ 2) t := (hasDerivAt_id t).div d1 h2.ne'
  refine ⟨d1, (HasDerivAt.comp (h₂ := fun x : ℝ => aeval x P) t (Polynomial.hasDerivAt_aeval P (t / √(t ^ 2 - 1))) d2).congr_deriv ?_⟩
  generalize √(t ^ 2 - 1) = r at h1 h2 ⊢
  field_simp
  linear_combination (aeval (t / r) (derivative P)) * h1

theorem pcfuP_deriv (s : ℕ) {t : ℝ} (ht : 1 < t) : aeval t (derivative (pcfuP s)) * √(t ^ 2 - 1) ^ 2 =
    √(t ^ 2 - 1) ^ (3 * s) * (3 * s * t * aeval (t / √(t ^ 2 - 1)) (lgQ s) - aeval (t / √(t ^ 2 - 1)) (derivative (lgQ s)) / √(t ^ 2 - 1)) := by
  obtain ⟨h1, h2⟩ := lg_sqrt ht
  obtain ⟨d1, d2⟩ := hasDerivAt_lgP (lgQ s) ht
  have h := (Polynomial.hasDerivAt_aeval (pcfuP s) t).unique (((d1.pow (3 * s)).mul d2).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun x hx => pcfuP_aeval s (lg_sqrt hx).1 (lg_sqrt hx).2.ne'))
  rw [h]
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [lgQ_zero]
  · obtain ⟨m, hm⟩ : ∃ m, 3 * s = m + 1 := ⟨3 * s - 1, by omega⟩
    simp only [Pi.pow_apply]
    have hc : (3 * s : ℝ) = m + 1 := by exact_mod_cast hm
    rw [hm, Nat.add_sub_cancel, hc]
    push_cast
    field_simp
    ring

/-- **DLMF 12.10.11**: `(t² − 1)uₛ′(t) − 3stuₛ(t) = r_{s−1}(t)` (`r_{−1} = 0`). -/
theorem dlmf_12_10_11 : (X ^ 2 - 1) * derivative (pcfuP 0) = 0 ∧ ∀ s, (X ^ 2 - 1) * derivative (pcfuP (s + 1)) - 3 * ((s + 1 : ℕ) : ℚ[X]) * X * pcfuP (s + 1) = pcfrP s := by
  constructor
  · have : pcfuP 0 = 1 := by simp [pcfuP, lgHom, lgQ_zero]
    rw [this, derivative_one, mul_zero]
  · intro s
    refine poly_eq_of_aeval fun t ht => ?_
    obtain ⟨h1, h2⟩ := lg_sqrt ht
    have h := pcfuP_deriv (s + 1) ht
    simp only [map_sub, map_mul, map_pow, aeval_X, map_one, map_natCast, map_ofNat]
    rw [pcfuP_aeval (s + 1) h1 h2.ne', pcfrP_aeval s h1 h2.ne']
    generalize √(t ^ 2 - 1) = r at h h1 h2 ⊢
    rw [← h1, mul_comm, h, show 3 * (s + 1) = 3 * s + 2 + 1 by ring, pow_succ _ (3 * s + 2)]
    field_simp
    push_cast
    ring

theorem pcfrP_deriv (s : ℕ) {t : ℝ} (ht : 1 < t) : aeval t (derivative (pcfrP s)) * √(t ^ 2 - 1) ^ 2 =
    -(√(t ^ 2 - 1) ^ (3 * s + 2) * ((3 * s + 2) * t * aeval (t / √(t ^ 2 - 1)) (derivative (lgQ (s + 1))) -
      aeval (t / √(t ^ 2 - 1)) (derivative (derivative (lgQ (s + 1)))) / √(t ^ 2 - 1))) := by
  obtain ⟨h1, h2⟩ := lg_sqrt ht
  obtain ⟨d1, d2⟩ := hasDerivAt_lgP (derivative (lgQ (s + 1))) ht
  have h := (Polynomial.hasDerivAt_aeval (pcfrP s) t).unique (((d1.pow (3 * s + 2)).mul d2).neg.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun x hx => pcfrP_aeval s (lg_sqrt hx).1 (lg_sqrt hx).2.ne'))
  rw [h]
  simp only [Pi.pow_apply]
  rw [show 3 * s + 2 - 1 = 3 * s + 1 by omega, pow_succ _ (3 * s + 1)]
  push_cast
  field_simp
  ring

/-- **DLMF 12.10.12**: `8rₛ(t) = (3t² + 2)uₛ(t) − 12(s + 1)tr_{s−1}(t) + 4(t² − 1)r_{s−1}′(t)` (`r_{−1} = 0`). -/
theorem dlmf_12_10_12 : 8 * pcfrP 0 = (3 * X ^ 2 + 2) * pcfuP 0 ∧ ∀ s, 8 * pcfrP (s + 1) =
    (3 * X ^ 2 + 2) * pcfuP (s + 1) - 12 * ((s + 2 : ℕ) : ℚ[X]) * X * pcfrP s + 4 * (X ^ 2 - 1) * derivative (pcfrP s) := by
  have hF (s : ℕ) := isLGFamily_lgQ s
  constructor
  · refine poly_eq_of_aeval fun t ht => ?_
    obtain ⟨h1, h2⟩ := lg_sqrt ht
    simp only [map_add, map_mul, map_pow, aeval_X, map_ofNat]
    rw [pcfuP_aeval 0 h1 h2.ne', pcfrP_aeval 0 h1 h2.ne', hF 0, lgQ_zero]
    simp only [derivative_one, mul_zero, map_zero, zero_sub, mul_one, map_neg, map_mul, map_sub, map_pow, aeval_X, aeval_C, map_ofNat, map_one, pow_zero]
    generalize √(t ^ 2 - 1) = r at h1 h2 ⊢
    simp only [eq_ratCast]; push_cast
    field_simp
    linear_combination (-2) * h1
  · intro s
    refine poly_eq_of_aeval fun t ht => ?_
    obtain ⟨h1, h2⟩ := lg_sqrt ht
    have hr := pcfrP_deriv s ht
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat, map_natCast, map_one]
    rw [pcfuP_aeval (s + 1) h1 h2.ne', pcfrP_aeval s h1 h2.ne', pcfrP_aeval (s + 1) h1 h2.ne', hF (s + 1), mul_assoc 4, mul_comm (t ^ 2 - 1)]
    generalize √(t ^ 2 - 1) = r at hr h1 h2 ⊢
    rw [← h1, hr]
    simp only [derivative_mul, map_mul, map_sub, map_add, map_pow, aeval_X, aeval_C, map_ofNat, map_one, derivative_X_pow, derivative_one, map_natCast, sub_zero,
      show (X ^ 2 - 1 : ℚ[X]) ^ 2 = (X ^ 2 - 1) * (X ^ 2 - 1) from sq _]
    generalize aeval (t / r) (derivative (derivative (lgQ (s + 1)))) = A
    generalize aeval (t / r) (derivative (lgQ (s + 1))) = B
    generalize aeval (t / r) (lgQ (s + 1)) = D
    simp only [eq_ratCast]; push_cast
    rw [show 3 * (s + 1) + 2 = 3 * s + 2 + 3 by ring, show 3 * (s + 1) = 3 * s + 2 + 1 by ring, pow_add _ _ 3, pow_succ _ (3 * s + 2)]
    have ht2 : t ^ 2 = r ^ 2 + 1 := by linear_combination -h1
    field_simp
    simp only [ht2]
    ring

/-- **DLMF 12.10.13**: `vₛ(t) = uₛ(t) + ½tu_{s−1}(t) − r_{s−2}(t)` (`u_{−1} = r_{−1} = r_{−2} = 0`). -/
theorem dlmf_12_10_13 : pcfvP 0 = pcfuP 0 ∧ pcfvP 1 = pcfuP 1 + C (1 / 2) * X * pcfuP 0 ∧
    ∀ s, pcfvP (s + 2) = pcfuP (s + 2) + C (1 / 2) * X * pcfuP (s + 1) - pcfrP s := by
  have key (s : ℕ) {t : ℝ} (ht : 1 < t) : aeval t (pcfvP (s + 1)) = aeval t (pcfuP (s + 1)) + 1 / 2 * t * aeval t (pcfuP s) +
      √(t ^ 2 - 1) ^ (3 * s) / √(t ^ 2 - 1) * aeval (t / √(t ^ 2 - 1)) (derivative (lgQ s)) := by
    obtain ⟨h1, h2⟩ := lg_sqrt ht
    rw [pcfvP_aeval _ h1 h2.ne', pcfuP_aeval _ h1 h2.ne', pcfuP_aeval _ h1 h2.ne', lgDer]
    simp only [map_add, map_mul, map_sub, map_pow, aeval_X, aeval_C, map_one]
    generalize aeval (t / √(t ^ 2 - 1)) (derivative (lgQ s)) = B
    generalize aeval (t / √(t ^ 2 - 1)) (lgQ (s + 1)) = D
    generalize aeval (t / √(t ^ 2 - 1)) (lgQ s) = E
    generalize √(t ^ 2 - 1) = r at h1 h2 ⊢
    simp only [eq_ratCast]; push_cast
    have ht2 : t ^ 2 = r ^ 2 + 1 := by linear_combination -h1
    rw [show 3 * (s + 1) = 3 * s + 3 by ring, pow_add _ _ 3]
    field_simp
    simp only [ht2]
    ring
  refine ⟨rfl, poly_eq_of_aeval fun t ht => ?_, fun s => poly_eq_of_aeval fun t ht => ?_⟩
  · rw [key 0 ht, lgQ_zero, derivative_one, map_zero, mul_zero, add_zero]
    simp only [map_add, map_mul, aeval_X, aeval_C, eq_ratCast]; push_cast; ring
  · obtain ⟨h1, h2⟩ := lg_sqrt ht
    rw [key (s + 1) ht]
    simp only [map_add, map_mul, map_sub, aeval_X, aeval_C, eq_ratCast]
    rw [pcfrP_aeval s h1 h2.ne', show 3 * (s + 1) = 3 * s + 2 + 1 by ring, pow_succ _ (3 * s + 2), mul_div_cancel_right₀ _ h2.ne']
    push_cast; ring

/-! ### Explicit values -/

theorem lgQ_one : lgQ 1 = C (-5 / 24) * X ^ 3 + C (1 / 4) * X := by
  refine poly_eq_of_derivative ?_ 0 ?_
  · rw [isLGFamily_lgQ 0, lgQ_zero]
    simp only [derivative_one, mul_zero, derivative_zero, zero_sub, mul_one, derivative_add, derivative_C_mul, derivative_X_pow, derivative_X]
    refine Polynomial.funext fun x => ?_
    simp; ring
  · have := congrArg (eval 0) (lgQ_comp_neg 1)
    simp only [eval_comp, eval_neg, eval_X, neg_zero, pow_one, neg_one_mul] at this
    rw [show eval 0 (lgQ 1) = 0 by linarith]; simp

theorem lgQ_two : lgQ 2 = C (385 / 1152) * X ^ 6 - C (77 / 96) * X ^ 4 + C (19 / 32) * X ^ 2 - C (145 / 1152) := by
  refine poly_eq_of_derivative ?_ 1 ?_
  · rw [isLGFamily_lgQ 1, lgQ_one, show ((X : ℚ[X]) ^ 2 - 1) ^ 2 = X ^ 4 - 2 * X ^ 2 + 1 by ring]
    refine Polynomial.funext fun x => ?_
    simp; ring
  · rw [lgQ_eval_one_even (by decide) (by decide)]; simp; norm_num

/-- **DLMF 12.10.9**: `u₀ = 1`, `u₁ = t(t² − 6)/24`, `u₂ = (−9t⁴ + 249t² + 145)/1152`. -/
theorem dlmf_12_10_9 : pcfuP 0 = 1 ∧ pcfuP 1 = C (1 / 24) * X * (X ^ 2 - 6) ∧ pcfuP 2 = C (1 / 1152) * (-9 * X ^ 4 + 249 * X ^ 2 + 145) := by
  refine ⟨by simp [pcfuP, lgHom, lgQ_zero], lgHom_unique (isLGHom_lgQ 1) fun t r h h0 => ?_, lgHom_unique (isLGHom_lgQ 2) fun t r h h0 => ?_⟩
  · have ht2 : t ^ 2 = r ^ 2 + 1 := by linear_combination -h
    rw [lgQ_one]
    simp only [map_add, map_mul, map_sub, map_pow, aeval_X, aeval_C, map_ofNat, eq_ratCast]; push_cast
    field_simp
    simp only [ht2]; ring
  · have ht2 : t ^ 2 = r ^ 2 + 1 := by linear_combination -h
    rw [lgQ_two]
    simp only [map_add, map_mul, map_sub, map_neg, map_pow, aeval_X, aeval_C, map_ofNat, eq_ratCast]; push_cast
    field_simp
    simp only [ht2]; ring

/-- **DLMF 12.10.10**: `v₀ = 1`, `v₁ = t(t² + 6)/24`, `v₂ = (15t⁴ − 327t² − 143)/1152`. -/
theorem dlmf_12_10_10 : pcfvP 0 = 1 ∧ pcfvP 1 = C (1 / 24) * X * (X ^ 2 + 6) ∧ pcfvP 2 = C (1 / 1152) * (15 * X ^ 4 - 327 * X ^ 2 - 143) := by
  obtain ⟨a0, a1, a2⟩ := dlmf_12_10_9
  obtain ⟨h0, h1, h2⟩ := dlmf_12_10_13
  refine ⟨h0.trans a0, ?_, ?_⟩
  · rw [h1, a0, a1]; refine Polynomial.funext fun x => ?_; simp; ring
  · have hr : pcfrP 0 = C (1 / 8) * (3 * X ^ 2 + 2) := by
      have := dlmf_12_10_12.1
      rw [a0] at this
      refine Polynomial.funext fun x => ?_
      have h := congrArg (eval x) this
      simp at h ⊢; linarith
    rw [h2 0, a1, a2, hr]; refine Polynomial.funext fun x => ?_; simp; ring

/-- "`uₛ(t)` and `vₛ(t)` are polynomials in `t` of degree `3s` (`s` odd), `3s − 2` (`s` even, `s ≥ 2`)": here the upper bounds, and the coefficient of `t^{3s}`, which is
`Qₛ(1)`. -/
theorem lgHom_degree {d : ℕ} {P : ℚ[X]} (hP : IsLGHom d P) : (lgHom d P).natDegree ≤ d ∧ (lgHom d P).coeff d = P.eval 1 ∧
    (P.eval 1 = 0 → (lgHom d P).natDegree ≤ d - 2) := by
  have hq (m : ℕ) : ((X : ℚ[X]) ^ 2 - 1) ^ m = (X ^ 2 - C 1) ^ m := by rw [C_1]
  have hmon (m : ℕ) : (((X : ℚ[X]) ^ 2 - 1) ^ m).Monic ∧ (((X : ℚ[X]) ^ 2 - 1) ^ m).natDegree = 2 * m := by
    rw [hq]
    exact ⟨(monic_X_pow_sub_C 1 two_ne_zero).pow m, by rw [natDegree_pow, natDegree_X_pow_sub_C, mul_comm]⟩
  have hterm (k : ℕ) (hk : k ∈ range (d + 1)) : (C (P.coeff k) * X ^ k * (X ^ 2 - 1) ^ ((d - k) / 2)).natDegree ≤ d ∧
      (C (P.coeff k) * X ^ k * (X ^ 2 - 1) ^ ((d - k) / 2)).coeff d = P.coeff k := by
    have hk' : k ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hk)
    constructor
    · refine (natDegree_mul_le_of_le (natDegree_C_mul_X_pow_le _ _) (hmon _).2.le).trans (by omega)
    · rcases Nat.even_or_odd (d + k) with h | h
      · obtain ⟨m, hm⟩ : ∃ m, d = k + 2 * m := by obtain ⟨j, hj⟩ := h; exact ⟨j - k, by omega⟩
        rw [show (d - k) / 2 = m by omega, mul_assoc, coeff_C_mul, hm, add_comm k, coeff_X_pow_mul, show 2 * m = (((X : ℚ[X]) ^ 2 - 1) ^ m).natDegree from (hmon m).2.symm,
          (hmon m).1.coeff_natDegree, mul_one]
      · rw [hP.2 k h]; simp
  have hdeg : (lgHom d P).natDegree ≤ d := natDegree_sum_le_of_forall_le _ _ fun k hk => (hterm k hk).1
  have hco : (lgHom d P).coeff d = P.eval 1 := by
    rw [lgHom, finsetSum_coeff, eval_eq_sum_range' (Nat.lt_succ_of_le hP.1)]
    exact sum_congr rfl fun k hk => by rw [(hterm k hk).2, one_pow, mul_one]
  refine ⟨hdeg, hco, fun h0 => natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_⟩
  rcases lt_trichotomy j d with h | rfl | h
  · -- the parity of `j`
    have hj1 : j = d - 1 := by omega
    rw [lgHom, finsetSum_coeff]
    refine sum_eq_zero fun k hk => ?_
    have hk' : k ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hk)
    rcases Nat.even_or_odd (d + k) with he | he
    · obtain ⟨m, hm⟩ : ∃ m, d = k + 2 * m := by obtain ⟨i, hi⟩ := he; exact ⟨i - k, by omega⟩
      rw [show (d - k) / 2 = m by omega, mul_assoc, coeff_C_mul]
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · rw [pow_zero, mul_one, coeff_X_pow, ite_eq_right (by omega), mul_zero]
      · have hodd : (((X : ℚ[X]) ^ 2 - 1) ^ m).coeff (2 * m - 1) = 0 := by
          have hh : IsLGHom (2 * m) (((X : ℚ[X]) ^ 2 - 1) ^ m) := by
            clear hm hm0
            induction m with
            | zero => rw [pow_zero, ← C_1]; exact isLGHom_C 1
            | succ m ih => rw [pow_succ]; exact ih.mul isLGHom_sq
          exact hh.2 _ ⟨2 * m - 1, by omega⟩
        rw [show j = (2 * m - 1) + k by omega, coeff_X_pow_mul, hodd, mul_zero]
    · rw [hP.2 k he]; simp
  · rw [hco, h0]
  · exact coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt h)

theorem lgDer_eval_one (s : ℕ) : (lgDer lgQ s).eval 1 = (lgQ s).eval 1 := by cases s <;> simp [lgDer]

theorem pcfuP_degree (s : ℕ) : (pcfuP s).natDegree ≤ 3 * s ∧ (pcfvP s).natDegree ≤ 3 * s ∧ (Even s → s ≠ 0 → (pcfuP s).natDegree ≤ 3 * s - 2 ∧ (pcfvP s).natDegree ≤ 3 * s - 2) := by
  obtain ⟨a1, -, a3⟩ := lgHom_degree (isLGHom_lgQ s)
  obtain ⟨b1, -, b3⟩ := lgHom_degree (isLGHom_lgDer s)
  exact ⟨a1, b1, fun h h0 => ⟨a3 (lgQ_eval_one_even h h0), b3 (by rw [lgDer_eval_one, lgQ_eval_one_even h h0])⟩⟩

end Azurite.DLMF
