/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

/-!
# The power series of `C·exp(ℓ(z))`

`docs/schneider_beta_plan.md`, R1.  For a continuous linear form `ℓ` on a complex normed space:
the power series `expLin C ℓ` of `z ↦ C·exp(ℓ z)` at `0` (`hasFPowerSeriesOnBall_expLin`, any
radius) with the bound `‖expLin C ℓ k‖·rᵏ ≤ ‖C‖·exp(‖ℓ‖·r)` (`norm_expLin_mul_pow_le`).
-/

namespace Azurite.Theta

open scoped NNReal Nat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The power series of `z ↦ C·exp(ℓ z)` at `0`. -/
noncomputable def expLin (C : ℂ) (ℓ : E →L[ℂ] ℂ) : FormalMultilinearSeries ℂ E ℂ := fun k =>
  (C / (k ! : ℂ)) • (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ).compContinuousLinearMap
    fun _ => ℓ

theorem expLin_apply (C : ℂ) (ℓ : E →L[ℂ] ℂ) (k : ℕ) (y : E) :
    (expLin C ℓ k fun _ => y) = C * ((ℓ y) ^ k / (k ! : ℂ)) := by
  simp [expLin]
  ring

theorem norm_expLin_le (C : ℂ) (ℓ : E →L[ℂ] ℂ) (k : ℕ) :
    ‖expLin C ℓ k‖ ≤ ‖C‖ * (‖ℓ‖ ^ k / (k ! : ℝ)) := by
  have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin k) ℂ) fun _ => ℓ
  rw [ContinuousMultilinearMap.norm_mkPiAlgebra, one_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at h1
  rw [expLin, norm_smul, norm_div, Complex.norm_natCast, div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (by positivity))
    (norm_nonneg _)

theorem norm_expLin_mul_pow_le (C : ℂ) (ℓ : E →L[ℂ] ℂ) (r : ℝ≥0) (k : ℕ) :
    ‖expLin C ℓ k‖ * (r : ℝ) ^ k ≤ ‖C‖ * Real.exp (‖ℓ‖ * r) := by
  have hx : 0 ≤ ‖ℓ‖ * (r : ℝ) := by positivity
  have h1 : (‖ℓ‖ * (r : ℝ)) ^ k / (k ! : ℝ) ≤ Real.exp (‖ℓ‖ * r) :=
    (Finset.single_le_sum (f := fun i => (‖ℓ‖ * (r : ℝ)) ^ i / (i ! : ℝ))
      (fun i _ => by positivity) (Finset.self_mem_range_succ k)).trans
      (Real.sum_le_exp_of_nonneg hx (k + 1))
  calc ‖expLin C ℓ k‖ * (r : ℝ) ^ k ≤ ‖C‖ * (‖ℓ‖ ^ k / (k ! : ℝ)) * (r : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right (norm_expLin_le C ℓ k) (by positivity)
    _ = ‖C‖ * ((‖ℓ‖ * (r : ℝ)) ^ k / (k ! : ℝ)) := by rw [mul_pow]; ring
    _ ≤ ‖C‖ * Real.exp (‖ℓ‖ * r) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

theorem hasFPowerSeriesOnBall_expLin (C : ℂ) (ℓ : E →L[ℂ] ℂ) {r : ℝ≥0} (hr : 0 < r) :
    HasFPowerSeriesOnBall (fun z => C * Complex.exp (ℓ z)) (expLin C ℓ) 0 r := by
  refine ⟨?_, by exact_mod_cast hr, ?_⟩
  · exact FormalMultilinearSeries.le_radius_of_bound _ _ (norm_expLin_mul_pow_le C ℓ r)
  · intro y _
    simp only [expLin_apply, zero_add]
    have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (ℓ y)
    rw [← Complex.exp_eq_exp_ℂ] at this
    exact this.mul_left C

end Azurite.Theta
