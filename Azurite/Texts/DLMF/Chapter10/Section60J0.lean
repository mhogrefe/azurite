/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section60

@[expose] public section

/-!
# DLMF §10.60(iii): 10.60.10

**10.60.10** (`dlmf_10_60_10`), `J_0(z sin α)` in terms of `𝗃_{2n}(z)P_{2n}(cos α)`, for all complex `z`, `α`.

`J_0(z sin α)` is the mean over `φ` of `e^{iz sin α cos φ}` (10.9.2), and that is expanded by 10.60.7. The mean of `P_n(sin α cos φ)` is
`P_n(0)P_n(cos α)` (`mean_legendre`): on polynomials, `p ↦` the mean of `p(√(1 − x²) cos φ)` (`meanP`) commutes with Legendre's operator
`((1 − x²)p′)′`, so that the mean of `P_n` is a polynomial solution of Legendre's equation; such a solution is determined by its value at
`x = 1` (`eq_zero_of_legendre_ode`). (DLMF refers to Watson.)
-/

open Complex Filter Topology Polynomial MeasureTheory
open scoped Real Nat

namespace Azurite.DLMF

/-! ### Legendre's equation -/

/-- `((1 − x²)p′)′`. -/
noncomputable def legOp (p : ℂ[X]) : ℂ[X] := derivative ((1 - X ^ 2) * derivative p)

theorem legOp_add (p q : ℂ[X]) : legOp (p + q) = legOp p + legOp q := by simp only [legOp, derivative_add, mul_add]

theorem legOp_legendreC (n : ℕ) : legOp (legendreC n) = -(((n : ℂ[X]) * ((n : ℂ[X]) + 1)) * legendreC n) := by
  rcases n with _ | n
  · rw [legendreC_zero, legOp]; simp
  · obtain ⟨hA, hB⟩ := derivative_legendreC n
    have e : (1 - X ^ 2) * derivative (legendreC (n + 1)) = ((n : ℂ[X]) + 1) * (legendreC n - X * legendreC (n + 1)) := by
      linear_combination hA - X * hB
    rw [legOp, e]
    simp only [derivative_mul, derivative_sub, derivative_add, derivative_natCast, derivative_one, derivative_X]
    push_cast
    linear_combination (-((n : ℂ[X]) + 1)) * hB

/-- A polynomial solution of Legendre's equation that vanishes at `1` is `0`. -/
theorem eq_zero_of_legendre_ode {q : ℂ[X]} {N : ℂ} (h : legOp q = -(C N * q)) (h1 : q.eval 1 = 0) : q = 0 := by
  have hk : ∀ k : ℕ, (1 - X ^ 2) * derivative^[k + 2] q - 2 * ((k : ℂ[X]) + 1) * X * derivative^[k + 1] q -
      (k : ℂ[X]) * ((k : ℂ[X]) + 1) * derivative^[k] q = -(C N * derivative^[k] q) := fun k => by
    induction k with
    | zero =>
      rw [Function.iterate_zero_apply, ← h, legOp]
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, derivative_mul, derivative_sub, derivative_one, derivative_X_pow]
      simp only [Nat.cast_zero, Nat.cast_ofNat, map_ofNat]
      ring
    | succ k ih =>
      have h2 := congrArg derivative ih
      simp only [derivative_mul, derivative_sub, derivative_add, derivative_neg, derivative_one, derivative_natCast, derivative_ofNat,
        derivative_X_pow, derivative_X, derivative_C, ← Function.iterate_succ_apply' derivative] at h2
      simp only [Nat.cast_ofNat, map_ofNat] at h2
      push_cast
      linear_combination h2
  have hz : ∀ k : ℕ, (derivative^[k] q).eval 1 = 0 := fun k => by
    induction k with
    | zero => exact h1
    | succ k ih =>
      have h2 := congrArg (eval 1) (hk k)
      simp only [eval_sub, eval_mul, eval_add, eval_neg, eval_one, eval_pow, eval_X, eval_C, eval_natCast, eval_ofNat, ih] at h2
      have h3 : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
      refine mul_left_cancel₀ (mul_ne_zero two_ne_zero h3) ?_
      linear_combination -h2
  refine eq_zero_of_hasseDeriv_eq_zero q 1 fun k => ?_
  have h2 := congrFun (factorial_smul_hasseDeriv (R := ℂ) k) q
  have h3 := congrArg (eval 1) h2
  rw [hz k] at h3
  have hk : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  simpa [hk] using h3

/-! ### The mean over `θ` -/

/-- `(1/π)∫_0^π cosʲθ dθ`. -/
noncomputable def cosMean (j : ℕ) : ℝ := 1 / π * ∫ θ in (0 : ℝ)..π, Real.cos θ ^ j

theorem cosMean_zero : cosMean 0 = 1 := by
  simp only [cosMean, pow_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  exact one_div_mul_cancel Real.pi_ne_zero

theorem cosMean_add_two (j : ℕ) : (j + 2) * cosMean (j + 2) = (j + 1) * cosMean j := by
  have h : (j : ℝ) + 2 ≠ 0 := by positivity
  rw [cosMean, integral_cos_pow, Real.sin_pi, Real.sin_zero, cosMean]
  field_simp
  ring

theorem cosMean_odd (k : ℕ) : cosMean (2 * k + 1) = 0 := by
  induction k with
  | zero => simp [cosMean]
  | succ k ih =>
    have h := cosMean_add_two (2 * k + 1)
    rw [ih, mul_zero] at h
    exact (mul_eq_zero.1 h).resolve_left (by positivity)

/-- The mean of `p(√(1 − x²) cos θ)` as a polynomial in `x`. -/
noncomputable def meanP : ℂ[X] →ₗ[ℂ] ℂ[X] :=
  Polynomial.lsum fun j => LinearMap.toSpanSingleton ℂ ℂ[X] (C (cosMean j : ℂ) * (1 - X ^ 2) ^ (j / 2))

theorem meanP_monomial (j : ℕ) (c : ℂ) : meanP (monomial j c) = C (c * cosMean j) * (1 - X ^ 2) ^ (j / 2) := by
  rw [meanP, lsum_apply, sum_monomial_index]
  · rw [LinearMap.toSpanSingleton_apply, smul_eq_C_mul, C_mul, mul_assoc]
  · simp

theorem legOp_meanP (p : ℂ[X]) : legOp (meanP p) = meanP (legOp p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, legOp_add, hp, hq, legOp_add, map_add]
  | monomial j c =>
    -- `L(xʲ) = j(j − 1)x^{j−2} − j(j + 1)xʲ`
    rcases j with _ | _ | j
    · rw [meanP_monomial]; simp [legOp]
    · have e : legOp (monomial 1 c) = monomial 1 (-(2 * c)) := by
        rw [legOp, ← C_mul_X_eq_monomial, ← C_mul_X_eq_monomial]
        simp only [derivative_mul, derivative_C, derivative_X, derivative_sub, derivative_one, derivative_X_pow, derivative_add, derivative_zero]
        simp only [Nat.cast_ofNat, map_ofNat, C_neg, C_mul]
        ring
      have h1 := cosMean_odd 0
      rw [mul_zero, zero_add] at h1
      rw [e, meanP_monomial, meanP_monomial, h1]; simp [legOp]
    · have e : legOp (monomial (j + 2) c) = monomial j ((j + 2) * (j + 1) * c) + monomial (j + 2) (-((j + 2) * (j + 3) * c)) := by
        rw [legOp, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
        simp only [derivative_mul, derivative_C, derivative_sub, derivative_one, derivative_X_pow, derivative_add, derivative_zero]
        simp only [Nat.cast_ofNat, map_ofNat, C_neg, C_mul, C_add, map_natCast, C_1]
        rw [show j + 2 - 1 = j + 1 by omega, show j + 1 - 1 = j by omega]
        push_cast
        ring
      have hm := cosMean_add_two j
      rw [e, map_add, meanP_monomial, meanP_monomial, meanP_monomial]
      rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
      · have hmC : ((2 * k : ℕ) + 2 : ℂ) * (cosMean (2 * k + 2) : ℂ) = ((2 * k : ℕ) + 1) * (cosMean (2 * k) : ℂ) := by exact_mod_cast hm
        rw [show (2 * k + 2) / 2 = k + 1 by omega, show 2 * k / 2 = k by omega, legOp]
        have hd : (1 - X ^ 2) * derivative (C (c * (cosMean (2 * k + 2) : ℂ)) * (1 - X ^ 2 : ℂ[X]) ^ (k + 1)) =
            C (c * (cosMean (2 * k + 2) : ℂ)) * (-2 * ((k : ℂ[X]) + 1)) * (X * (1 - X ^ 2) ^ (k + 1)) := by
          rw [derivative_mul, derivative_C, derivative_pow]
          simp only [derivative_sub, derivative_one, derivative_X_pow, Nat.add_sub_cancel, map_natCast]
          simp only [Nat.cast_ofNat]
          push_cast
          ring
        rw [hd]
        have hd2 : derivative (C (c * (cosMean (2 * k + 2) : ℂ)) * (-2 * ((k : ℂ[X]) + 1)) * (X * (1 - X ^ 2) ^ (k + 1))) =
            C (c * (cosMean (2 * k + 2) : ℂ)) * (-2 * ((k : ℂ[X]) + 1)) *
              ((1 - X ^ 2) ^ (k + 1) - 2 * ((k : ℂ[X]) + 1) * X ^ 2 * (1 - X ^ 2) ^ k) := by
          have h0 : derivative (C (c * (cosMean (2 * k + 2) : ℂ)) * (-2 * ((k : ℂ[X]) + 1))) = 0 := by
            simp only [derivative_mul, derivative_C, derivative_neg, derivative_ofNat, derivative_add, derivative_natCast, derivative_one]; ring
          rw [derivative_mul, h0, derivative_mul, derivative_X, derivative_pow]
          simp only [derivative_sub, derivative_one, derivative_X_pow, Nat.add_sub_cancel, map_natCast]
          simp only [Nat.cast_ofNat]
          push_cast
          ring
        rw [hd2]
        have hc1 : (C ((((2 * k : ℕ) : ℂ) + 2) * (((2 * k : ℕ) : ℂ) + 1) * c * (cosMean (2 * k) : ℂ)) : ℂ[X]) =
            C (c * (cosMean (2 * k + 2) : ℂ)) * (2 * ((k : ℂ[X]) + 1)) ^ 2 := by
          have : (((2 * k : ℕ) : ℂ) + 2) * (((2 * k : ℕ) : ℂ) + 1) * c * (cosMean (2 * k) : ℂ) =
              c * (cosMean (2 * k + 2) : ℂ) * (2 * ((k : ℂ) + 1)) ^ 2 := by
            push_cast at hmC ⊢; linear_combination (-(2 * k + 2) * c) * hmC
          rw [this]; simp only [C_mul, C_pow, C_add, map_ofNat, map_natCast, C_1]
        have hc2 : (C (-((((2 * k : ℕ) : ℂ) + 2) * (((2 * k : ℕ) : ℂ) + 3) * c) * (cosMean (2 * k + 2) : ℂ)) : ℂ[X]) =
            C (c * (cosMean (2 * k + 2) : ℂ)) * -((2 * k + 2) * (2 * k + 3)) := by
          simp only [C_mul, C_neg, C_add, map_ofNat, map_natCast]; push_cast; ring
        rw [hc1, hc2]
        ring
      · have h1 := cosMean_odd k
        have h2 := cosMean_odd (k + 1)
        rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring] at h2
        rw [h1, h2]; simp [legOp]

/-- The mean of `P_n(√(1 − x²) cos θ)` is `P_n(0)P_n(x)`. -/
theorem meanP_legendreC (n : ℕ) : meanP (legendreC n) = C ((legendreC n).eval 0) * legendreC n := by
  have hN : ((n : ℂ[X]) * ((n : ℂ[X]) + 1)) = C ((n : ℂ) * (n + 1)) := by simp only [C_mul, C_add, map_natCast, C_1]
  have hone : ∀ p : ℂ[X], (meanP p).eval 1 = p.eval 0 := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, eval_add, hp, hq, eval_add]
    | monomial j c =>
      rw [meanP_monomial, eval_monomial]
      rcases j with _ | _ | j
      · simp [cosMean_zero]
      · have h1 := cosMean_odd 0
        rw [mul_zero, zero_add] at h1
        simp [h1]
      · rw [show (j + 2) / 2 = j / 2 + 1 by omega]; simp
  have h1 : legOp (meanP (legendreC n)) = -(C ((n : ℂ) * (n + 1)) * meanP (legendreC n)) := by
    rw [legOp_meanP, legOp_legendreC, hN, map_neg, ← smul_eq_C_mul, map_smul, smul_eq_C_mul]
  have h2 : legOp (C ((legendreC n).eval 0) * legendreC n) = -(C ((n : ℂ) * (n + 1)) * (C ((legendreC n).eval 0) * legendreC n)) := by
    have h3 := legOp_legendreC n
    rw [hN] at h3
    have h4 : legOp (C ((legendreC n).eval 0) * legendreC n) = C ((legendreC n).eval 0) * legOp (legendreC n) := by
      rw [legOp, legOp, derivative_C_mul, mul_left_comm, derivative_C_mul]
    rw [h4, h3]; ring
  have h3 : meanP (legendreC n) + C (-1) * (C ((legendreC n).eval 0) * legendreC n) = 0 := by
    refine eq_zero_of_legendre_ode (N := (n : ℂ) * (n + 1)) ?_ ?_
    · have h4 : legOp (C (-1) * (C ((legendreC n).eval 0) * legendreC n)) = C (-1) * legOp (C ((legendreC n).eval 0) * legendreC n) := by
        rw [legOp, legOp, derivative_C_mul, mul_left_comm, derivative_C_mul]
      rw [legOp_add, h4, h1, h2]; ring
    · rw [eval_add, eval_mul, eval_mul, eval_C, eval_C, hone, (legendreC_eval_one n).1]; ring
  rw [C_neg, C_1] at h3
  linear_combination h3

theorem mean_eq_meanP {s x : ℂ} (h : s ^ 2 = 1 - x ^ 2) (p : ℂ[X]) :
    1 / π * ∫ θ in (0 : ℝ)..π, p.eval (s * Real.cos θ) = (meanP p).eval x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hi : ∀ p : ℂ[X], IntervalIntegrable (fun θ : ℝ => p.eval (s * Real.cos θ)) volume 0 π := fun p =>
      (p.continuous.comp (by fun_prop : Continuous fun θ : ℝ => s * (Real.cos θ : ℂ))).intervalIntegrable _ _
    simp only [eval_add]
    rw [intervalIntegral.integral_add (hi p) (hi q), mul_add, hp, hq, map_add, eval_add]
  | monomial j c =>
    have e : ∫ θ in (0 : ℝ)..π, (monomial j c).eval (s * Real.cos θ) = c * s ^ j * ((∫ θ in (0 : ℝ)..π, Real.cos θ ^ j : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [eval_monomial, mul_pow, ofReal_pow]; ring
    have hc : ((∫ θ in (0 : ℝ)..π, Real.cos θ ^ j : ℝ) : ℂ) = π * cosMean j := by
      have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      rw [cosMean]; push_cast; field_simp
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    rw [e, hc, meanP_monomial]
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X]
    rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
    · rw [show 2 * k / 2 = k by omega, ← h, pow_mul]; field_simp
    · rw [cosMean_odd]; simp

/-- `(1/π)∫_0^π P_n(sin α cos θ)dθ = P_n(0)P_n(cos α)`. -/
theorem mean_legendre (n : ℕ) (α : ℂ) : 1 / π * ∫ θ in (0 : ℝ)..π, (legendreC n).eval (Complex.sin α * Real.cos θ) =
    (legendreC n).eval 0 * (legendreC n).eval (Complex.cos α) := by
  rw [mean_eq_meanP (x := Complex.cos α) (by linear_combination Complex.sin_sq_add_cos_sq α), meanP_legendreC, eval_mul, eval_C]

/-! ### Values and bounds of `P_n` -/

/-- `P_{2m}(0) = (−1)ᵐ(2m)!/(2^{2m}(m!)²)`, `P_{2m+1}(0) = 0`. -/
theorem legendreC_eval_zero (m : ℕ) : (legendreC (2 * m)).eval 0 = (-1) ^ m * ((2 * m)! : ℂ) / (2 ^ (2 * m) * (m ! : ℂ) ^ 2) ∧
    (legendreC (2 * m + 1)).eval 0 = 0 := by
  have hrec : ∀ n : ℕ, ((n : ℂ) + 2) * (legendreC (n + 2)).eval 0 = -((n + 1) * (legendreC n).eval 0) := fun n => by
    have h := congrArg (eval 0) (legendreC_rec n)
    simp only [eval_mul, eval_add, eval_sub, eval_natCast, eval_ofNat, eval_X, eval_one] at h
    linear_combination h
  induction m with
  | zero => simp [legendreC_zero, legendreC_one]
  | succ m ih =>
    have h1 := hrec (2 * m)
    have h2 := hrec (2 * m + 1)
    have hm : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
    have hm1 : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
    have h3 : (((2 * m : ℕ) : ℂ) + 2) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * m + 1))
    have h4 : (((2 * m + 1 : ℕ) : ℂ) + 2) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (2 * m + 1 + 1))
    constructor
    · refine mul_left_cancel₀ h3 ?_
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, h1, ih.1, Nat.factorial_succ (2 * m + 1), Nat.factorial_succ (2 * m), Nat.factorial_succ m,
        pow_succ, pow_add]
      push_cast
      field_simp
      ring
    · refine mul_left_cancel₀ h4 ?_
      rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, h2, ih.2]; ring

/-- `|P_n(y)| ≤ (2R + 1)ⁿ` for `|y| ≤ R`. -/
theorem norm_legendreC_le {y : ℂ} {R : ℝ} (hy : ‖y‖ ≤ R) (n : ℕ) : ‖(legendreC n).eval y‖ ≤ (2 * R + 1) ^ n := by
  have hR : 0 ≤ R := (norm_nonneg y).trans hy
  induction n using Nat.twoStepInduction with
  | zero => simp [legendreC_zero]
  | one => rw [legendreC_one, eval_X, pow_one]; linarith
  | more n h0 h1 =>
    have h := congrArg (eval y) (legendreC_rec n)
    simp only [eval_mul, eval_add, eval_sub, eval_natCast, eval_ofNat, eval_X, eval_one] at h
    have hn : (0 : ℝ) < n + 2 := by positivity
    have e1 : ‖((n : ℂ) + 2)‖ = n + 2 := by
      rw [show (n : ℂ) + 2 = ((n + 2 : ℝ) : ℂ) by push_cast; ring, norm_real, Real.norm_of_nonneg hn.le]
    have e2 : ‖(2 * (n : ℂ) + 3)‖ = 2 * n + 3 := by
      rw [show 2 * (n : ℂ) + 3 = ((2 * n + 3 : ℝ) : ℂ) by push_cast; ring, norm_real, Real.norm_of_nonneg (by positivity)]
    have e3 : ‖((n : ℂ) + 1)‖ = n + 1 := by
      rw [show (n : ℂ) + 1 = ((n + 1 : ℝ) : ℂ) by push_cast; ring, norm_real, Real.norm_of_nonneg (by positivity)]
    have h2 := congrArg norm h
    rw [norm_mul, e1] at h2
    have h3 : (n + 2) * ‖(legendreC (n + 2)).eval y‖ ≤ (2 * n + 3) * R * (2 * R + 1) ^ (n + 1) + (n + 1) * (2 * R + 1) ^ n := by
      rw [h2]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, e2, e3]
      gcongr
    refine le_of_mul_le_mul_left (h3.trans ?_) hn
    have hq : 0 ≤ (2 * R + 1) ^ n := by positivity
    have h4 : (n + 2) * (2 * R + 1) ^ (n + 2) - ((2 * n + 3) * R * (2 * R + 1) ^ (n + 1) + (n + 1) * (2 * R + 1) ^ n) =
        (2 * R + 1) ^ n * (1 + (2 * R ^ 2 + (2 * n + 5) * R)) := by ring
    have h5 : 0 ≤ (2 * R + 1) ^ n * (1 + (2 * R ^ 2 + (2 * n + 5) * R)) := by positivity
    linarith

/-! ### 10.60.10 -/

theorem hasSum_besselJ_zero (z α : ℂ) : HasSum (fun n : ℕ =>
    (2 * n + 1) * I ^ n * sphJ n z * ((legendreC n).eval 0 * (legendreC n).eval (Complex.cos α))) (besselJ 0 (z * Complex.sin α)) := by
  set R : ℝ := ‖Complex.sin α‖ with hR
  have hy : ∀ θ : ℝ, ‖Complex.sin α * (Real.cos θ : ℂ)‖ ≤ R := fun θ => by
    rw [norm_mul, norm_real, Real.norm_eq_abs]; exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one θ)
  obtain ⟨C, K, hC, hK, hb⟩ := (sphGeom_two_mul_add_one ‖z‖).mul_small (sphSmall_sphJ ‖z‖)
  have hF : ∀ (n : ℕ), Continuous fun θ : ℝ => (2 * n + 1) * I ^ n * sphJ n z * (legendreC n).eval (Complex.sin α * (Real.cos θ : ℂ)) :=
    fun n => continuous_const.mul ((legendreC n).continuous.comp (by fun_prop))
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0) (b := π)
    (F := fun (n : ℕ) (θ : ℝ) => (2 * n + 1) * I ^ n * sphJ n z * (legendreC n).eval (Complex.sin α * (Real.cos θ : ℂ)))
    (f := fun θ : ℝ => cexp (I * (z * Complex.sin α) * Real.cos θ))
    (fun n _ => C * ((K * (2 * R + 1)) ^ n / n !)) (fun n => (hF n).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun θ _ => by
      rw [show (2 * n + 1) * I ^ n * sphJ n z * (legendreC n).eval (Complex.sin α * (Real.cos θ : ℂ)) =
        (2 * n + 1) * sphJ n z * (I ^ n * (legendreC n).eval (Complex.sin α * (Real.cos θ : ℂ))) by ring, norm_mul, norm_mul (I ^ n), norm_pow,
        norm_I, one_pow, one_mul]
      refine (mul_le_mul (hb n z le_rfl) (norm_legendreC_le (hy θ) n) (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [mul_pow]; ring)
    (Eventually.of_forall fun _ _ => (Real.summable_pow_div_factorial _).mul_left C) intervalIntegrable_const
    (Eventually.of_forall fun θ _ => by
      obtain ⟨β, hβ⟩ := Complex.cos_surjective (Complex.sin α * (Real.cos θ : ℂ))
      have h1 := dlmf_10_60_7 z β
      rw [hβ, show I * z * (Complex.sin α * (Real.cos θ : ℂ)) = I * (z * Complex.sin α) * Real.cos θ by ring] at h1
      exact h1)
  have h2 := h.mul_left (1 / π : ℂ)
  have e : besselJ 0 (z * Complex.sin α) = 1 / π * ∫ θ in (0 : ℝ)..π, cexp (I * (z * Complex.sin α) * Real.cos θ) := by
    have h3 := (dlmf_10_9_2 0 (z * Complex.sin α)).2
    simpa using h3
  rw [← e] at h2
  refine h2.congr_fun fun n => ?_
  rw [intervalIntegral.integral_const_mul, ← mean_legendre]; ring

/-- **DLMF 10.60.10**. -/
theorem dlmf_10_60_10 (z α : ℂ) : HasSum (fun n : ℕ => (4 * n + 1) * (((2 * n)! : ℂ) / (2 ^ (2 * n) * (n ! : ℂ) ^ 2)) * sphJ (2 * n) z *
    (legendreC (2 * n)).eval (Complex.cos α)) (besselJ 0 (z * Complex.sin α)) := by
  have h := hasSum_besselJ_zero z α
  have hinj : Function.Injective fun n : ℕ => 2 * n := fun a b hab => by simpa using hab
  rw [← hinj.hasSum_iff fun n hn => ?_] at h
  · refine h.congr_fun fun n => ?_
    simp only [Function.comp]
    rw [(legendreC_eval_zero n).1, pow_mul I, I_sq]
    push_cast
    linear_combination (-((4 * n + 1) * (((2 * n)! : ℂ) / (2 ^ (2 * n) * (n ! : ℂ) ^ 2)) * sphJ (2 * n) z *
      (legendreC (2 * n)).eval (Complex.cos α))) * neg_one_pow_sq n
  · obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · exact absurd ⟨m, rfl⟩ hn
    · rw [(legendreC_eval_zero m).2]; ring

end Azurite.DLMF
