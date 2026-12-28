/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Transcendental.CpowGaussian
public import Azurite.Theory.Transcendental.SchanuelCorollaries

@[expose] public section

/-!
# The imaginary part of a complex logarithm in a rational base

`irrational_arg_div_log`: `θ/ln β` is irrational if `θ ≠ 0`, `e^(iθ)` is algebraic, and `β > 0`, `β ≠ 1` is rational.  If `θ = q ln β` for a rational
`q ≠ 0`, then `ln β` and `iθ` are linearly independent, and all of `ln β`, `iθ`, `β` and `e^(iθ)` are algebraic over `ℚ(ln β)`, against Schanuel's
theorem.

`isAlgebraic_exp_arg_rat`: this applies to the arguments of the numbers with rational parts.
-/

namespace Azurite

open Complex

theorem isAlgebraic_exp_arg_rat (a b : ℚ) : IsAlgebraic ℚ (exp ((arg ⟨a, b⟩ : ℝ) * I)) := by
  by_cases h0 : (⟨a, b⟩ : ℂ) = 0
  · rw [h0, arg_zero, ofReal_zero, zero_mul, exp_zero]; exact isAlgebraic_one
  · exact isAlgebraic_exp_arg h0

theorem irrational_arg_div_log {θ : ℝ} {β : ℚ} (hθ : θ ≠ 0) (ha : IsAlgebraic ℚ (exp (θ * I))) (h0 : 0 < β) (h1 : β ≠ 1) :
    Irrational (θ / Real.log β) := by
  rintro ⟨q, hq⟩
  have hβ : (0 : ℝ) < β := by exact_mod_cast h0
  have hl : Real.log β ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hβ (by exact_mod_cast h1)
  have hq' : θ = q * Real.log β := by rw [hq, div_mul_cancel₀ _ hl]
  set T : Set ℂ := {((Real.log β : ℝ) : ℂ)} with hT
  have hL : AlgOver T ((Real.log β : ℝ) : ℂ) := .of_mem rfl
  have h := le_card_of_schanuel (linearIndependent_real_I hl hθ) T
    (fun i => by
      fin_cases i
      · exact hL
      · have : ((θ : ℝ) : ℂ) = (q : ℂ) * ((Real.log β : ℝ) : ℂ) := by rw [hq']; push_cast; rfl
        exact (this ▸ (AlgOver.rat q).mul hL : AlgOver T ((θ : ℝ) : ℂ)).mul .I)
    (fun i => by
      fin_cases i
      · have : exp ((Real.log β : ℝ) : ℂ) = (β : ℂ) := by rw [← ofReal_exp, Real.exp_log hβ]; push_cast; rfl
        exact (this ▸ AlgOver.rat β : AlgOver T (exp ((Real.log β : ℝ) : ℂ)))
      · exact AlgOver.of_isAlgebraic ha)
  rw [hT, Cardinal.mk_singleton] at h
  norm_num at h

end Azurite
