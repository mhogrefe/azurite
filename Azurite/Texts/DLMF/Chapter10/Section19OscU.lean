/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section19OscCoord
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-!
# Debye's polynomials at complex arguments

`U_k` and `V_k` (10.41.9) are polynomials (`debyeUPoly`, `debyeVPoly`); DLMF evaluates them at
`p = i cot β` in 10.19.6–10.19.7, which is `debyeUC k (i cot β)` here. The rotated real functions of
the oscillatory region are `C_k(t) = (−i)ᵏ U_k(it)` (`debyeUo_eq_debyeUC`) and
`D_k(t) = (−i)ᵏ V_k(it)` (`oscV_eq_debyeVC`).
-/

open Complex Polynomial Set intervalIntegral

namespace Azurite.DLMF

/-! ### `U_k` is a polynomial -/

theorem exists_poly_antideriv (q : ℝ[X]) : ∃ Q : ℝ[X], derivative Q = q ∧ Q.eval 0 = 0 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, hP, hP0⟩ := hp
    obtain ⟨Q, hQ, hQ0⟩ := hq
    exact ⟨P + Q, by simp [hP, hQ], by simp [hP0, hQ0]⟩
  | monomial n a =>
    refine ⟨monomial (n + 1) (a / (n + 1)), ?_, by simp⟩
    rw [derivative_monomial, Nat.add_sub_cancel]
    congr 1
    push_cast
    field_simp

theorem integral_poly_eval {Q q : ℝ[X]} (hQ : derivative Q = q) (p : ℝ) :
    ∫ t in (0 : ℝ)..p, q.eval t = Q.eval p - Q.eval 0 := by
  rw [← hQ]
  exact integral_eq_sub_of_hasDerivAt (fun t _ => Q.hasDerivAt t)
    ((derivative Q).continuous.intervalIntegrable _ _)

theorem exists_debyeU_poly (k : ℕ) : ∃ P : ℝ[X], ∀ p, debyeU k p = P.eval p := by
  induction k with
  | zero => exact ⟨1, fun p => by simp [debyeU]⟩
  | succ k ih =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨Q, hQ, hQ0⟩ := exists_poly_antideriv ((1 - C 5 * X ^ 2) * P)
    refine ⟨C (1 / 2) * X ^ 2 * (1 - X ^ 2) * derivative P + C (1 / 8) * Q, fun p => ?_⟩
    have hfun : debyeU k = fun p => P.eval p := funext hP
    have hd : deriv (debyeU k) p = (derivative P).eval p := by rw [hfun]; exact Polynomial.deriv P
    have hi : ∫ t in (0 : ℝ)..p, (1 - 5 * t ^ 2) * debyeU k t = Q.eval p := by
      have := integral_poly_eval hQ p
      rw [hQ0, sub_zero] at this
      rw [← this]
      congr 1; funext t; simp [hP]
    show 1 / 2 * p ^ 2 * (1 - p ^ 2) * deriv (debyeU k) p +
      1 / 8 * ∫ t in (0 : ℝ)..p, (1 - 5 * t ^ 2) * debyeU k t = _
    rw [hd, hi]
    simp

/-- The polynomial `U_k`. -/
noncomputable def debyeUPoly (k : ℕ) : ℝ[X] := Classical.choose (exists_debyeU_poly k)

theorem debyeU_eq_eval (k : ℕ) (p : ℝ) : debyeU k p = (debyeUPoly k).eval p :=
  Classical.choose_spec (exists_debyeU_poly k) p

theorem deriv_debyeU_eq_eval (k : ℕ) (p : ℝ) :
    deriv (debyeU k) p = (derivative (debyeUPoly k)).eval p := by
  rw [show debyeU k = fun p => (debyeUPoly k).eval p from funext (debyeU_eq_eval k)]
  exact Polynomial.deriv _

/-- The differentiated recurrence as a polynomial identity. -/
theorem derivative_debyeUPoly_succ (k : ℕ) :
    derivative (debyeUPoly (k + 1)) =
      C (1 / 2) * derivative (X ^ 2 * (1 - X ^ 2) * derivative (debyeUPoly k)) +
        C (1 / 8) * ((1 - C 5 * X ^ 2) * debyeUPoly k) := by
  refine Polynomial.funext fun p => ?_
  rw [← deriv_debyeU_eq_eval, deriv_debyeU_succ]
  have hf : (fun q => q ^ 2 * (1 - q ^ 2) * deriv (debyeU k) q) =
      fun q => (X ^ 2 * (1 - X ^ 2) * derivative (debyeUPoly k)).eval q := by
    funext q; simp [deriv_debyeU_eq_eval]
  rw [hf, Polynomial.deriv, debyeU_eq_eval]
  simp

theorem debyeUPoly_eval_zero (k : ℕ) : (debyeUPoly (k + 1)).eval 0 = 0 := by
  rw [← debyeU_eq_eval, debyeU_zero_at]

/-! ### Complex arguments -/

/-- **DLMF's `U_k(p)` for complex `p`**: the polynomial of 10.41.9 evaluated at `p`. -/
noncomputable def debyeUC (k : ℕ) (z : ℂ) : ℂ := ((debyeUPoly k).map (algebraMap ℝ ℂ)).eval z

theorem eval_map_ofReal (P : ℝ[X]) (x : ℝ) :
    (P.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((P.eval x : ℝ) : ℂ) := by
  rw [eval_map, show (x : ℂ) = algebraMap ℝ ℂ x from rfl, eval₂_hom]
  rfl

theorem debyeUC_ofReal (k : ℕ) (x : ℝ) : debyeUC k x = debyeU k x := by
  rw [debyeUC, eval_map_ofReal, debyeU_eq_eval]

/-- `t ↦ P(it)` has derivative `iP′(it)`. -/
theorem hasDerivAt_evalI (P : ℝ[X]) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (P.map (algebraMap ℝ ℂ)).eval (I * t))
      (I * ((derivative P).map (algebraMap ℝ ℂ)).eval (I * t)) t := by
  have h1 := (P.map (algebraMap ℝ ℂ)).hasDerivAt (I * t)
  have h2 : HasDerivAt (fun t : ℝ => I * (t : ℂ)) I t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).const_mul I
  have := h1.comp t h2
  rw [derivative_map] at this
  convert this using 1
  · rfl
  · ring

theorem debyeUPoly_zero : debyeUPoly 0 = 1 :=
  Polynomial.funext fun p => by rw [← debyeU_eq_eval]; simp [debyeU]

/-- The derivative relation follows from the value relation. -/
theorem deriv_debyeUo_rel {k : ℕ} (h : ∀ t : ℝ, (debyeUo k t : ℂ) = (-I) ^ k * debyeUC k (I * t))
    (t : ℝ) : ((deriv (debyeUo k) t : ℝ) : ℂ) =
      (-I) ^ k * I * ((derivative (debyeUPoly k)).map (algebraMap ℝ ℂ)).eval (I * t) := by
  have h1 : HasDerivAt (fun t => (debyeUo k t : ℂ)) ((deriv (debyeUo k) t : ℝ) : ℂ) t :=
    (hasDerivAt_debyeUo k t).ofReal_comp
  have h2 := (hasDerivAt_evalI (debyeUPoly k) t).const_mul ((-I) ^ k)
  have he : (fun t : ℝ => (debyeUo k t : ℂ)) =
      fun t : ℝ => (-I) ^ k * ((debyeUPoly k).map (algebraMap ℝ ℂ)).eval (I * (t : ℂ)) := funext h
  rw [he] at h1
  rw [h1.unique h2]; ring

theorem I_mul_ofReal_sq (q : ℝ) : (I * (q : ℂ)) ^ 2 = -(q : ℂ) ^ 2 := by rw [mul_pow, I_sq]; ring

/-- **`C_k(t) = (−i)ᵏ U_k(it)`.** -/
theorem debyeUo_eq_debyeUC (k : ℕ) (t : ℝ) : (debyeUo k t : ℂ) = (-I) ^ k * debyeUC k (I * t) := by
  induction k generalizing t with
  | zero => simp [debyeUo, debyeUC, debyeUPoly_zero]
  | succ k ih =>
    have hd := deriv_debyeUo_rel ih
    set P := debyeUPoly k
    set S : ℝ[X] := X ^ 2 * (1 - X ^ 2) * derivative P
    set B : ℝ[X] := (1 - C 5 * X ^ 2) * P
    -- the two auxiliary functions in the recurrence
    have hS : ∀ q : ℝ, (((q ^ 2 * (1 + q ^ 2) * deriv (debyeUo k) q : ℝ)) : ℂ) =
        (-I) ^ (k + 1) * (S.map (algebraMap ℝ ℂ)).eval (I * q) := fun q => by
      push_cast
      rw [hd q]
      simp only [S, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_one, eval_mul, eval_pow, eval_sub, eval_X, eval_one, I_mul_ofReal_sq]
      ring
    have hB : ∀ q : ℝ, ((((1 + 5 * q ^ 2) * debyeUo k q : ℝ)) : ℂ) =
        (-I) ^ (k + 1) * I * (B.map (algebraMap ℝ ℂ)).eval (I * q) := fun q => by
      push_cast
      rw [ih q]
      simp only [B, debyeUC, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
        Polynomial.map_X, Polynomial.map_one, Polynomial.map_C, eval_mul, eval_pow, eval_sub,
        eval_X, eval_one, eval_C, I_mul_ofReal_sq]
      have : (-I) ^ (k + 1) * I = (-I) ^ k := by rw [pow_succ]; ring_nf; rw [I_sq]; ring
      rw [← this]
      simp only [Complex.coe_algebraMap]
      push_cast
      ring
    -- derivative of `q²(1 + q²)C_k′(q)`
    have hSd : ∀ t : ℝ, ((deriv (fun q => q ^ 2 * (1 + q ^ 2) * deriv (debyeUo k) q) t : ℝ) : ℂ) =
        (-I) ^ (k + 1) * (I * ((derivative S).map (algebraMap ℝ ℂ)).eval (I * t)) := fun t => by
      have hdiff : Differentiable ℝ fun q => q ^ 2 * (1 + q ^ 2) * deriv (debyeUo k) q :=
        ((differentiable_id.pow 2).mul ((differentiable_const _).add (differentiable_id.pow 2))).mul
          ((contDiff_deriv_debyeUo k).differentiable (by simp))
      have h1 := ((hdiff t).hasDerivAt).ofReal_comp
      have h2 := (hasDerivAt_evalI S t).const_mul ((-I) ^ (k + 1))
      have he : (fun q : ℝ => ((q ^ 2 * (1 + q ^ 2) * deriv (debyeUo k) q : ℝ) : ℂ)) =
          fun q : ℝ => (-I) ^ (k + 1) * (S.map (algebraMap ℝ ℂ)).eval (I * (q : ℂ)) := funext hS
      rw [he] at h1
      exact h1.unique h2
    -- the difference has zero derivative and vanishes at `0`
    set f : ℝ → ℂ := fun t => (debyeUo (k + 1) t : ℂ) -
      (-I) ^ (k + 1) * ((debyeUPoly (k + 1)).map (algebraMap ℝ ℂ)).eval (I * t)
    have hf : ∀ t, HasDerivAt f 0 t := fun t => by
      have h1 := (hasDerivAt_debyeUo_succ k t).ofReal_comp
      have h2 := (hasDerivAt_evalI (debyeUPoly (k + 1)) t).const_mul ((-I) ^ (k + 1))
      convert h1.sub h2 using 1
      have hP' : derivative (debyeUPoly (k + 1)) = C (1 / 2) * derivative S + C (1 / 8) * B :=
        derivative_debyeUPoly_succ k
      rw [hP']
      have hB' := hB t
      have hSd' := hSd t
      push_cast at hSd' hB' ⊢
      rw [hSd', hB']
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, eval_add, eval_mul,
        eval_C, Complex.coe_algebraMap]
      push_cast
      ring
    have hc := is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt)
      (fun t => (hf t).deriv) t 0
    have h0 : f 0 = 0 := by
      simp only [f, ofReal_zero, mul_zero]
      rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, eval_map_ofReal, debyeUPoly_eval_zero,
        debyeUo_zero_at]
      simp
    have := hc.trans h0
    simp only [f, sub_eq_zero] at this
    exact this

/-! ### `V_k` -/

/-- The polynomial `V_k`. -/
noncomputable def debyeVPoly : ℕ → ℝ[X]
  | 0 => 1
  | k + 1 => debyeUPoly (k + 1) - C (1 / 2) * X * (1 - X ^ 2) * debyeUPoly k -
      X ^ 2 * (1 - X ^ 2) * derivative (debyeUPoly k)

theorem debyeV_eq_eval (k : ℕ) (p : ℝ) : debyeV k p = (debyeVPoly k).eval p := by
  cases k with
  | zero => simp [debyeV, debyeVPoly]
  | succ k =>
    simp only [debyeV, debyeVPoly, debyeU_eq_eval, deriv_debyeU_eq_eval]
    simp

/-- **DLMF's `V_k(p)` for complex `p`.** -/
noncomputable def debyeVC (k : ℕ) (z : ℂ) : ℂ := ((debyeVPoly k).map (algebraMap ℝ ℂ)).eval z

/-- `D_k(t) = (−i)ᵏ V_k(it)`: `D_0 = 1`, `D_{k+1} = C_{k+1} + hC_k′ − ½t(1 + t²)C_k`. -/
noncomputable def oscV : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | k + 1 => fun t => debyeUo (k + 1) t + oscH t * deriv (debyeUo k) t -
      1 / 2 * t * (1 + t ^ 2) * debyeUo k t

/-- **`D_k(t) = (−i)ᵏ V_k(it)`.** -/
theorem oscV_eq_debyeVC (k : ℕ) (t : ℝ) : (oscV k t : ℂ) = (-I) ^ k * debyeVC k (I * t) := by
  cases k with
  | zero => simp [oscV, debyeVC, debyeVPoly]
  | succ k =>
    have h1 := debyeUo_eq_debyeUC (k + 1) t
    have h0 := debyeUo_eq_debyeUC k t
    have hd := deriv_debyeUo_rel (debyeUo_eq_debyeUC k) t
    simp only [oscV, oscH]
    push_cast
    rw [h1, h0, hd]
    simp only [debyeVC, debyeUC, debyeVPoly, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, Polynomial.map_C, eval_sub,
      eval_mul, eval_pow, eval_X, eval_one, eval_C, I_mul_ofReal_sq,
      Complex.coe_algebraMap]
    push_cast
    rw [pow_succ]
    linear_combination (-(1 / 2 : ℂ) * (-I) ^ k * t * (1 + t ^ 2) *
      ((debyeUPoly k).map (algebraMap ℝ ℂ)).eval (I * t)) * I_sq

end Azurite.DLMF
