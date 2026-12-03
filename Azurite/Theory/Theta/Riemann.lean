/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Theta.AnalyticSeries
public import Azurite.Theory.Theta.ExpLinear
public import Azurite.Theory.Theta.Gaussian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

/-!
# Riemann's theta function

`docs/schneider_beta_plan.md`, R1.  For a symmetric `g × g` matrix `Ω` whose imaginary part is
positive definite (`ThetaData g`: `c·|x|² ≤ xᵀ(Im Ω)x`),

  `ϑ(z) = Σ_{n ∈ ℤ^g} exp(πi·nᵀΩn + 2πi·nᵀz)`.

* `summable_term`, **`contDiffAt_theta`**: the series converges and `ϑ` is analytic on `ℂ^g`.
* `theta_add_single`: `ϑ(z + e_k) = ϑ(z)`.
* **`theta_add_col`**: `ϑ(z + Ωe_k) = exp(−πi·Ω_kk − 2πi·z_k)·ϑ(z)`.
* **`norm_theta_le`**: `|ϑ(z)| ≤ S·exp(2πg‖z‖²/c)` — order 2.
-/

namespace Azurite.Theta

open scoped NNReal ContDiff
open Complex

/-- A symmetric matrix with positive definite imaginary part. -/
structure ThetaData (g : ℕ) where
  /-- The period matrix. -/
  Ω : Fin g → Fin g → ℂ
  symm : ∀ i j, Ω i j = Ω j i
  /-- A lower bound for the imaginary part. -/
  c : ℝ
  hc : 0 < c
  pos : ∀ x : Fin g → ℝ, c * ∑ j, x j ^ 2 ≤ ∑ i, ∑ j, x i * (Ω i j).im * x j

namespace ThetaData

variable {g : ℕ} (T : ThetaData g)

/-- `nᵀΩn`. -/
noncomputable def quad (n : Fin g → ℤ) : ℂ := ∑ i, ∑ j, (n i : ℂ) * T.Ω i j * (n j : ℂ)

/-- `z ↦ 2πi·nᵀz`. -/
noncomputable def lin (n : Fin g → ℤ) : (Fin g → ℂ) →L[ℂ] ℂ :=
  (2 * Real.pi * I : ℂ) • ∑ j, (n j : ℂ) • ContinuousLinearMap.proj (R := ℂ) j

omit T in
theorem lin_apply (n : Fin g → ℤ) (z : Fin g → ℂ) :
    lin n z = 2 * Real.pi * I * ∑ j, (n j : ℂ) * z j := by
  simp [lin]

/-- `exp(πi·nᵀΩn)`. -/
noncomputable def coef (n : Fin g → ℤ) : ℂ := cexp (Real.pi * I * T.quad n)

/-- A term of the series. -/
noncomputable def term (n : Fin g → ℤ) (z : Fin g → ℂ) : ℂ := T.coef n * cexp (lin n z)

/-- **Riemann's theta function.** -/
noncomputable def theta (z : Fin g → ℂ) : ℂ := ∑' n, T.term n z

theorem quad_im (n : Fin g → ℤ) :
    (T.quad n).im = ∑ i, ∑ j, (n i : ℝ) * (T.Ω i j).im * (n j : ℝ) := by
  simp [quad, Complex.im_sum, Complex.mul_im]

theorem norm_coef_le (n : Fin g → ℤ) :
    ‖T.coef n‖ ≤ Real.exp (-(Real.pi * T.c) * ∑ j, (n j : ℝ) ^ 2) := by
  rw [coef, Complex.norm_exp, Real.exp_le_exp]
  have h1 : (Real.pi * I * T.quad n).re = -(Real.pi * (T.quad n).im) := by
    simp [Complex.mul_re]
  rw [h1, T.quad_im]
  have := T.pos fun j => (n j : ℝ)
  have hπ := Real.pi_pos
  nlinarith

omit T in
theorem norm_lin_le (n : Fin g → ℤ) : ‖lin n‖ ≤ 2 * Real.pi * ∑ j, |(n j : ℝ)| := by
  have hπ := Real.pi_pos
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)) fun z => ?_
  rw [lin_apply, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos hπ, mul_assoc (2 * Real.pi)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z j) (abs_nonneg _)

/-- The bound for a term on the ball of radius `r`. -/
theorem norm_coef_mul_exp_le (n : Fin g → ℤ) {r : ℝ} (hr : 0 ≤ r) :
    ‖T.coef n‖ * Real.exp (‖lin n‖ * r)
      ≤ Real.exp (-(Real.pi * T.c) * ∑ j, (n j : ℝ) ^ 2
        + 2 * Real.pi * r * ∑ j, |(n j : ℝ)|) := by
  rw [Real.exp_add]
  refine mul_le_mul (T.norm_coef_le n) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    (Real.exp_pos _).le
  have := mul_le_mul_of_nonneg_right (norm_lin_le n) hr
  linarith

theorem norm_term_le (n : Fin g → ℤ) (z : Fin g → ℂ) :
    ‖T.term n z‖ ≤ Real.exp (-(Real.pi * T.c) * ∑ j, (n j : ℝ) ^ 2
      + 2 * Real.pi * ‖z‖ * ∑ j, |(n j : ℝ)|) := by
  refine le_trans ?_ (T.norm_coef_mul_exp_le n (norm_nonneg z))
  rw [term, norm_mul, Complex.norm_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  exact (Complex.re_le_norm _).trans ((lin n).le_opNorm z)

theorem summable_norm_term (z : Fin g → ℂ) : Summable fun n => ‖T.term n z‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (T.norm_term_le · z)
    (summable_gaussian (mul_pos Real.pi_pos T.hc) (2 * Real.pi * ‖z‖) g)

theorem summable_term (z : Fin g → ℂ) : Summable fun n => T.term n z :=
  (T.summable_norm_term z).of_norm

/-- The power series of `ϑ` at `0`, on any ball. -/
theorem hasFPowerSeriesOnBall_theta {r : ℝ≥0} (hr : 0 < r) :
    HasFPowerSeriesOnBall T.theta (fun k => ∑' n, expLin (T.coef n) (lin n) k) 0 r :=
  hasFPowerSeriesOnBall_tsum hr (fun n => hasFPowerSeriesOnBall_expLin (T.coef n) (lin n) hr)
    (summable_gaussian (mul_pos Real.pi_pos T.hc) (2 * Real.pi * r) g) fun n k =>
      (norm_expLin_mul_pow_le _ _ r k).trans (T.norm_coef_mul_exp_le n r.coe_nonneg)

/-- **`ϑ` is analytic on `ℂ^g`.** -/
theorem contDiffAt_theta (z : Fin g → ℂ) : ContDiffAt ℂ ω T.theta z := by
  have hr : (0 : ℝ≥0) < ‖z‖₊ + 1 := by positivity
  have h := (T.hasFPowerSeriesOnBall_theta hr).analyticOnNhd
  refine (h z ?_).contDiffAt
  simp only [Metric.mem_eball, edist_zero_right]
  exact_mod_cast lt_add_one ‖z‖₊

/-! ### Quasi-periodicity -/

theorem theta_add_single (z : Fin g → ℂ) (k : Fin g) :
    T.theta (z + (Pi.single k 1 : Fin g → ℂ)) = T.theta z := by
  unfold theta
  refine tsum_congr fun n => ?_
  unfold term
  congr 1
  rw [lin_apply, lin_apply]
  have h : ∑ j, (n j : ℂ) * (z + (Pi.single k 1 : Fin g → ℂ)) j = ∑ j, (n j : ℂ) * z j + n k := by
    simp [mul_add, Finset.sum_add_distrib, Pi.single_apply]
  rw [h, mul_add, Complex.exp_add]
  have h1 : cexp (2 * Real.pi * I * (n k : ℂ)) = 1 := by
    have := Complex.exp_int_mul_two_pi_mul_I (n k)
    rw [← this]
    congr 1
    ring
  rw [h1, mul_one]

theorem quad_add_single (n : Fin g → ℤ) (k : Fin g) :
    T.quad (n + (Pi.single k 1 : Fin g → ℤ)) = T.quad n + 2 * ∑ j, (n j : ℂ) * T.Ω j k + T.Ω k k
      := by
  have h1 : ∀ i : Fin g, (((n + (Pi.single k 1 : Fin g → ℤ)) i : ℤ) : ℂ)
      = (n i : ℂ) + if i = k then 1 else 0 := by
    intro i
    simp [Pi.single_apply]
  unfold quad
  simp only [h1, add_mul, mul_add, Finset.sum_add_distrib, ite_mul, mul_ite, one_mul, mul_one,
    zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h2 : ∑ j, T.Ω k j * (n j : ℂ) = ∑ j, (n j : ℂ) * T.Ω j k :=
    Finset.sum_congr rfl fun j _ => by rw [T.symm k j, mul_comm]
  have h3 : (∑ x, ∑ x_1, if x = k then T.Ω x x_1 * (n x_1 : ℂ) else 0)
      = ∑ j, (n j : ℂ) * T.Ω j k := by
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]
      exact h2
    · intro b _ hb
      simp [hb]
    · simp
  rw [h3]
  ring

/-- The column `Ωe_k`. -/
def col (k : Fin g) : Fin g → ℂ := fun i => T.Ω i k

/-- **The second quasi-periodicity.** -/
theorem theta_add_col (z : Fin g → ℂ) (k : Fin g) :
    T.theta (z + T.col k)
      = cexp (-(Real.pi * I * T.Ω k k) - 2 * Real.pi * I * z k) * T.theta z := by
  have hterm : ∀ n : Fin g → ℤ, T.term n (z + T.col k)
      = cexp (-(Real.pi * I * T.Ω k k) - 2 * Real.pi * I * z k)
        * T.term (n + (Pi.single k 1 : Fin g → ℤ)) z := by
    intro n
    have h1 : ∑ j, (n j : ℂ) * (z + T.col k) j
        = ∑ j, (n j : ℂ) * z j + ∑ j, (n j : ℂ) * T.Ω j k := by
      simp [mul_add, Finset.sum_add_distrib, col]
    have h2 : ∑ j, (((n + (Pi.single k 1 : Fin g → ℤ)) j : ℤ) : ℂ) * z j
        = ∑ j, (n j : ℂ) * z j + z k := by
      simp [Pi.single_apply, add_mul, Finset.sum_add_distrib]
    unfold term coef
    rw [lin_apply, lin_apply, T.quad_add_single, h1, h2, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1
    generalize (∑ j, (n j : ℂ) * z j) = A
    generalize (∑ j, (n j : ℂ) * T.Ω j k) = B
    generalize T.quad n = Q
    ring
  unfold theta
  rw [tsum_congr hterm, tsum_mul_left]
  congr 1
  exact (Equiv.addRight (Pi.single k 1 : Fin g → ℤ)).tsum_eq fun n => T.term n z

/-! ### Growth -/

/-- The constant of the growth bound. -/
noncomputable def S : ℝ := ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * T.c / 2) * ∑ j, (n j : ℝ) ^ 2)

/-- **`ϑ` has order 2.** -/
theorem norm_theta_le (z : Fin g → ℂ) :
    ‖T.theta z‖ ≤ T.S * Real.exp (2 * Real.pi * g * ‖z‖ ^ 2 / T.c) := by
  have hπ := Real.pi_pos
  have hc := T.hc
  have hS : Summable fun n : Fin g → ℤ =>
      Real.exp (-(Real.pi * T.c / 2) * ∑ j, (n j : ℝ) ^ 2) := by
    have := summable_gaussian (a := Real.pi * T.c / 2) (by positivity) 0 g
    simpa using this
  have hone : ∀ k : ℝ, 2 * Real.pi * ‖z‖ * |k|
      ≤ Real.pi * T.c / 2 * k ^ 2 + 2 * Real.pi * ‖z‖ ^ 2 / T.c := by
    intro k
    rw [← sub_nonneg]
    have h : Real.pi * T.c / 2 * k ^ 2 + 2 * Real.pi * ‖z‖ ^ 2 / T.c - 2 * Real.pi * ‖z‖ * |k|
        = Real.pi / (2 * T.c) * (T.c * |k| - 2 * ‖z‖) ^ 2 := by
      rw [← sq_abs k]
      field_simp
      ring
    rw [h]
    positivity
  have hbound : ∀ n : Fin g → ℤ, ‖T.term n z‖
      ≤ Real.exp (-(Real.pi * T.c / 2) * ∑ j, (n j : ℝ) ^ 2)
        * Real.exp (2 * Real.pi * g * ‖z‖ ^ 2 / T.c) := by
    intro n
    refine (T.norm_term_le n z).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have hsum : 2 * Real.pi * ‖z‖ * ∑ j, |(n j : ℝ)|
        ≤ Real.pi * T.c / 2 * ∑ j, (n j : ℝ) ^ 2 + g * (2 * Real.pi * ‖z‖ ^ 2 / T.c) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      calc ∑ j, 2 * Real.pi * ‖z‖ * |(n j : ℝ)|
          ≤ ∑ j : Fin g, (Real.pi * T.c / 2 * (n j : ℝ) ^ 2 + 2 * Real.pi * ‖z‖ ^ 2 / T.c) :=
            Finset.sum_le_sum fun j _ => hone _
        _ = _ := by simp [Finset.sum_add_distrib]
    have e : 2 * Real.pi * g * ‖z‖ ^ 2 / T.c = g * (2 * Real.pi * ‖z‖ ^ 2 / T.c) := by ring
    linarith
  calc ‖T.theta z‖ ≤ ∑' n, ‖T.term n z‖ := norm_tsum_le_tsum_norm (T.summable_norm_term z)
    _ ≤ ∑' n : Fin g → ℤ, Real.exp (-(Real.pi * T.c / 2) * ∑ j, (n j : ℝ) ^ 2)
          * Real.exp (2 * Real.pi * g * ‖z‖ ^ 2 / T.c) :=
        (T.summable_norm_term z).tsum_le_tsum hbound (hS.mul_right _)
    _ = _ := by rw [tsum_mul_right, S]

end ThetaData

end Azurite.Theta
