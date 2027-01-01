/-
Copyright © 2027 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Transcendental.SchanuelCorollaries
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section

/-!
# The parts of `z ^ w` for Gaussian rationals `z` and `w`, `w` not real

Let `z = a + bi ≠ 0` and `w = c + di` with rational `a`, `b`, `c` and `d ≠ 0`.

* `irrational_cpow_part`: if `|z| ≠ 1`, both parts of `z ^ w` are irrational.
* `irrational_cpow_part_unit`: if `|z| = 1` and `z ≠ 1`, a part of `z ^ w` that is not `0` is irrational.
-/

namespace Azurite

/-- A part of a complex number: the imaginary part for `sn`. -/
noncomputable def partOf (sn : Bool) (c : ℂ) : ℝ := if sn then c.im else c.re

variable {a b c d : ℚ}

theorem partOf_cpow (sn : Bool) (hz : (⟨a, b⟩ : ℂ) ≠ 0) :
    partOf sn ((⟨a, b⟩ : ℂ) ^ (⟨c, d⟩ : ℂ))
      = cpowPart sn (Real.log ‖(⟨a, b⟩ : ℂ)‖) (Complex.arg ⟨a, b⟩) c d := by
  rw [Complex.cpow_def_of_ne_zero hz]
  unfold partOf cpowPart
  rw [Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im, Complex.log_re, Complex.log_im]
  have e1 : ∀ L θ : ℝ, L * (c : ℝ) - θ * d = c * L - d * θ := fun L θ => by ring
  have e2 : ∀ L θ : ℝ, L * (d : ℝ) + θ * c = d * L + c * θ := fun L θ => by ring
  simp only [e1, e2]
  cases sn <;> rfl

theorem isAlgebraic_exp_log_norm (hz : (⟨a, b⟩ : ℂ) ≠ 0) :
    IsAlgebraic ℚ (Complex.exp (Real.log ‖(⟨a, b⟩ : ℂ)‖ : ℝ)) := by
  rw [← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hz)]
  refine IsAlgebraic.of_pow two_pos ?_
  have h : ((‖(⟨a, b⟩ : ℂ)‖ : ℝ) : ℂ) ^ 2 = ((a * a + b * b : ℚ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    push_cast; rfl
  rw [h]
  exact isAlgebraic_algebraMap _

theorem isAlgebraic_mk : IsAlgebraic ℚ (⟨a, b⟩ : ℂ) := by
  have h : (⟨a, b⟩ : ℂ) = (a : ℂ) + b * Complex.I := by apply Complex.ext <;> simp
  rw [h]
  have hI : IsAlgebraic ℚ Complex.I :=
    IsAlgebraic.of_pow two_pos (by rw [Complex.I_sq]; simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (-1))
  exact (isAlgebraic_algebraMap a).add ((isAlgebraic_algebraMap b).mul hI)

theorem isAlgebraic_exp_arg (hz : (⟨a, b⟩ : ℂ) ≠ 0) :
    IsAlgebraic ℚ (Complex.exp (Complex.arg ⟨a, b⟩ * Complex.I)) := by
  have hn : ((‖(⟨a, b⟩ : ℂ)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hz).ne'
  have h : Complex.exp (Complex.arg ⟨a, b⟩ * Complex.I)
      = ⟨a, b⟩ * (Complex.exp (Real.log ‖(⟨a, b⟩ : ℂ)‖ : ℝ))⁻¹ := by
    rw [← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr hz), eq_mul_inv_iff_mul_eq₀ hn, mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I _
  rw [h]
  exact isAlgebraic_mk.mul (isAlgebraic_exp_log_norm hz).inv

theorem irrational_of_transcendental {x : ℝ} (h : Transcendental ℚ (x : ℂ)) : Irrational x := by
  rintro ⟨q, rfl⟩
  exact h (by simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) q)

/-- If `|z| ≠ 1` and `w` is not real, both parts of `z ^ w` are irrational. -/
theorem irrational_cpow_part (sn : Bool) (hz : (⟨a, b⟩ : ℂ) ≠ 0) (h1 : a * a + b * b ≠ 1) (hd : d ≠ 0) :
    Irrational (partOf sn ((⟨a, b⟩ : ℂ) ^ (⟨c, d⟩ : ℂ))) := by
  rw [partOf_cpow sn hz]
  refine irrational_of_transcendental (transcendental_cpow_part sn (isAlgebraic_exp_log_norm hz)
    (isAlgebraic_exp_arg hz) (fun h => h1 ?_) hd)
  have hn : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by
    rw [← Real.exp_log (norm_pos_iff.mpr hz), h, Real.exp_zero]
  have h2 : (a : ℝ) * a + b * b = 1 := by
    have := Complex.normSq_eq_norm_sq (⟨a, b⟩ : ℂ)
    rw [hn, Complex.normSq_apply] at this
    simpa using this
  exact_mod_cast h2

/-- If `|z| = 1`, `z ≠ 1` and `w` is not real, a part of `z ^ w` is `0` or irrational. -/
theorem irrational_cpow_part_unit (sn : Bool) (h1 : a * a + b * b = 1) (hz1 : a ≠ 1) (hd : d ≠ 0)
    (h0 : partOf sn ((⟨a, b⟩ : ℂ) ^ (⟨c, d⟩ : ℂ)) ≠ 0) :
    Irrational (partOf sn ((⟨a, b⟩ : ℂ) ^ (⟨c, d⟩ : ℂ))) := by
  have hn : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by
    have h2 : (a : ℝ) * a + b * b = 1 := by exact_mod_cast h1
    rw [Complex.norm_def, Complex.normSq_apply, h2, Real.sqrt_one]
  have hz : (⟨a, b⟩ : ℂ) ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact one_pos)
  have hθ : Complex.arg ⟨a, b⟩ ≠ 0 := fun h => hz1 (by
    have := Complex.norm_mul_exp_arg_mul_I (⟨a, b⟩ : ℂ)
    rw [h, hn] at this
    simp only [Complex.ofReal_one, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at this
    have h2 : (1 : ℝ) = a := congrArg Complex.re this
    exact_mod_cast h2.symm)
  rw [partOf_cpow sn hz, hn, Real.log_one] at h0 ⊢
  exact irrational_of_transcendental (transcendental_cpow_part_unit sn (isAlgebraic_exp_arg hz) hθ hd h0)

end Azurite
