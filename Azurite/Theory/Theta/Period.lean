/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Theta.Riemann
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-!
# Riemann's theta function: general periods

`docs/schneider_beta_plan.md`, F1.

* `ThetaData.per m n = m + Ωn` for integer vectors `m`, `n`.
* **`theta_add_per`**: `ϑ(z + m + Ωn) = exp(−πi·nᵀΩn − 2πi·nᵀz)·ϑ(z)`.
* **`exists_theta_ne_zero`**: `ϑ` is not identically zero (its mean over the real unit cube is
  the coefficient of `n = 0`, which is `1`).
-/

namespace Azurite.Theta

open Complex MeasureTheory Set

/-- `∫_0^1 exp(2πi·n·t) dt` is `1` for `n = 0` and `0` otherwise. -/
theorem integral_exp_int (n : ℤ) :
    ∫ t : ℝ, cexp (2 * Real.pi * I * (n : ℂ) * (t : ℂ)) ∂(volume.restrict (Icc (0 : ℝ) 1))
      = if n = 0 then 1 else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  split_ifs with hn
  · simp [hn]
  · have hc : (2 * Real.pi * I * (n : ℂ)) ≠ 0 := by
      have := Real.pi_ne_zero
      simp [hn, this, I_ne_zero]
    rw [integral_exp_mul_complex hc]
    have h1 : cexp (2 * Real.pi * I * (n : ℂ) * ((1 : ℝ) : ℂ)) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I n
      rw [← this]
      congr 1
      push_cast
      ring
    rw [h1]
    simp

namespace ThetaData

variable {g : ℕ} (T : ThetaData g)

/-- The period `m + Ωn`. -/
noncomputable def per (m n : Fin g → ℤ) : Fin g → ℂ :=
  fun i => (m i : ℂ) + ∑ j, T.Ω i j * (n j : ℂ)

theorem quad_add (p n : Fin g → ℤ) :
    T.quad (p + n) = T.quad p + 2 * ∑ i, (p i : ℂ) * ∑ j, T.Ω i j * (n j : ℂ) + T.quad n := by
  have h1 : ∀ i : Fin g, (((p + n) i : ℤ) : ℂ) = (p i : ℂ) + (n i : ℂ) := fun i => by simp
  unfold quad
  simp only [h1, add_mul, mul_add, Finset.sum_add_distrib]
  have h2 : ∑ i, ∑ j, (n i : ℂ) * T.Ω i j * (p j : ℂ) = ∑ i, ∑ j, (p i : ℂ) * T.Ω i j * (n j : ℂ)
      := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [T.symm j i]
    ring
  have h3 : ∑ i, (p i : ℂ) * ∑ j, T.Ω i j * (n j : ℂ)
      = ∑ i, ∑ j, (p i : ℂ) * T.Ω i j * (n j : ℂ) :=
    Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  rw [h2, h3]
  ring

/-- **The quasi-periodicity for a general period.** -/
theorem theta_add_per (z : Fin g → ℂ) (m n : Fin g → ℤ) :
    T.theta (z + T.per m n)
      = cexp (-(Real.pi * I * T.quad n) - 2 * Real.pi * I * ∑ j, (n j : ℂ) * z j) * T.theta z := by
  have hterm : ∀ p : Fin g → ℤ, T.term p (z + T.per m n)
      = cexp (-(Real.pi * I * T.quad n) - 2 * Real.pi * I * ∑ j, (n j : ℂ) * z j)
        * T.term (p + n) z := by
    intro p
    have h1 : ∑ j, (p j : ℂ) * (z + T.per m n) j
        = ∑ j, (p j : ℂ) * z j + ((∑ j, p j * m j : ℤ) : ℂ)
          + ∑ i, (p i : ℂ) * ∑ j, T.Ω i j * (n j : ℂ) := by
      simp [mul_add, Finset.sum_add_distrib, per, add_assoc]
    have h2 : ∑ j, (((p + n) j : ℤ) : ℂ) * z j
        = ∑ j, (p j : ℂ) * z j + ∑ j, (n j : ℂ) * z j := by
      simp [add_mul, Finset.sum_add_distrib]
    have h3 : cexp (2 * Real.pi * I * ((∑ j, p j * m j : ℤ) : ℂ)) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I (∑ j, p j * m j)
      rw [← this]
      congr 1
      ring
    unfold term coef
    rw [lin_apply, lin_apply, T.quad_add, h1, h2, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    generalize (∑ j, (p j : ℂ) * z j) = A at *
    generalize (∑ j, (n j : ℂ) * z j) = Nz at *
    generalize (∑ i, (p i : ℂ) * ∑ j, T.Ω i j * (n j : ℂ)) = C at *
    generalize T.quad n = Q at *
    generalize T.quad p = P at *
    generalize ((∑ j, p j * m j : ℤ) : ℂ) = M at *
    have e : Real.pi * I * P + 2 * Real.pi * I * (A + M + C)
        = (-(Real.pi * I * Q) - 2 * Real.pi * I * Nz
          + (Real.pi * I * (P + 2 * C + Q) + 2 * Real.pi * I * (A + Nz)))
          + 2 * Real.pi * I * M := by ring
    rw [e, Complex.exp_add, h3, mul_one]
  unfold theta
  rw [tsum_congr hterm, tsum_mul_left]
  congr 1
  exact (Equiv.addRight n).tsum_eq fun p => T.term p z

/-! ### `ϑ` is not identically zero -/

/-- The real point with coordinates `x`. -/
def realPt (x : Fin g → ℝ) : Fin g → ℂ := fun j => (x j : ℂ)

omit T in
theorem lin_realPt (n : Fin g → ℤ) (x : Fin g → ℝ) :
    lin n (realPt x) = ∑ j, 2 * Real.pi * I * (n j : ℂ) * (x j : ℂ) := by
  rw [lin_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [realPt]; ring

theorem norm_term_realPt (n : Fin g → ℤ) (x : Fin g → ℝ) :
    ‖T.term n (realPt x)‖ = ‖T.coef n‖ := by
  have h : lin n (realPt x) = ((2 * Real.pi * ∑ j, (n j : ℝ) * x j : ℝ) : ℂ) * I := by
    rw [lin_apply]
    simp only [realPt]
    push_cast
    ring
  rw [term, norm_mul, h, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem term_zero (n : Fin g → ℤ) : T.term n 0 = T.coef n := by
  simp [term]

theorem coef_zero : T.coef 0 = 1 := by
  simp [coef, quad]

/-- **`ϑ` is not identically zero.** -/
theorem exists_theta_ne_zero : ∃ z, T.theta z ≠ 0 := by
  by_contra hcon
  push Not at hcon
  let μ : Measure (Fin g → ℝ) := Measure.pi fun _ => (volume : Measure ℝ).restrict (Icc 0 1)
  have hcont : ∀ n : Fin g → ℤ, Continuous fun x : Fin g → ℝ => T.term n (realPt x) := by
    intro n
    unfold term
    refine continuous_const.mul (Complex.continuous_exp.comp ?_)
    have : Continuous fun x : Fin g → ℝ => realPt x :=
      continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
    exact (lin n).continuous.comp this
  have hint : ∀ n : Fin g → ℤ, Integrable (fun x : Fin g → ℝ => T.term n (realPt x)) μ :=
    fun n => Integrable.of_bound (hcont n).aestronglyMeasurable ‖T.coef n‖
      (Filter.Eventually.of_forall fun x => (T.norm_term_realPt n x).le)
  have hcoef : Summable fun n : Fin g → ℤ => ‖T.coef n‖ := by
    have := T.summable_norm_term 0
    simpa [term_zero] using this
  have hsum : Summable fun n : Fin g → ℤ => ∫ x, ‖T.term n (realPt x)‖ ∂μ := by
    simp only [norm_term_realPt, integral_const, smul_eq_mul]
    exact hcoef.mul_left _
  have h1 := integral_tsum_of_summable_integral_norm hint hsum
  have h2 : ∀ n : Fin g → ℤ, ∫ x, T.term n (realPt x) ∂μ = if n = 0 then 1 else 0 := by
    intro n
    have e : ∀ x : Fin g → ℝ, T.term n (realPt x)
        = T.coef n * ∏ j, cexp (2 * Real.pi * I * (n j : ℂ) * (x j : ℂ)) := by
      intro x
      rw [term, lin_realPt, Complex.exp_sum]
    simp only [e]
    rw [integral_const_mul, integral_fintype_prod_eq_prod
      (fun j (t : ℝ) => cexp (2 * Real.pi * I * (n j : ℂ) * (t : ℂ)))]
    simp only [integral_exp_int]
    split_ifs with hn
    · subst hn
      simp [coef_zero]
    · have : ∃ j, n j ≠ 0 := by
        by_contra h
        push Not at h
        exact hn (funext h)
      obtain ⟨j, hj⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), mul_zero]
  have h3 : ∫ x, ∑' n, T.term n (realPt x) ∂μ = 0 := by
    have : ∀ x : Fin g → ℝ, ∑' n, T.term n (realPt x) = 0 := fun x => hcon (realPt x)
    simp [this]
  rw [h3] at h1
  simp only [h2, tsum_ite_eq] at h1
  exact one_ne_zero h1

end ThetaData

end Azurite.Theta
