/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.GammaValues.Assembled
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

/-!
# `Γ` is transcendental at every rational number that is not an integer

`Azurite.transcendental_gamma_rat`: `Γ(x)` is transcendental for a rational `x ∉ ℤ`, and
`Azurite.irrational_gamma_rat`: the real `Γ(q)` is irrational for a rational `q` with denominator
other than `1`.  Known before only for the denominators `2` (`√π`), `3`, `4` and `6` (Chudnovsky:
`Azurite/Theory/Chudnovsky`).

The proof was found in 2026 by an OpenAI model and formalized in the OpenAI mathematics repository
(<https://github.com/openai/math>, family 382): the periods of abelian varieties with complex
multiplication of Fermat type satisfy no algebraic relations beyond the expected ones, which
gives every `Γ(a/n)` a Galois "label" that is not `0`.  The part of the library that the
statement `EP.GammaLabels` needs (commit 0364b3e) is vendored: 482 files are in
`Azurite/Theory/GammaValues/`, on top of 669 modules of `Azurite/Theory/OddZeta/` and 34 of
`Azurite/Theory/Schanuel/` that were already here; they are ported from
Lean 4.34 to Lean 4.36 in the same namespace `OAI.NumberTheory.ZetaValues`, with
`Theory/GammaValues/Assembled.lean` for the upstream assembly.  The conclusion used here is
`OAI.NumberTheory.ZetaValues.Exponential.EP.GammaLabels.assembled`: for a rational `x ∉ ℤ` the
class of `Γ(x)` in `ℂˣ/ℚ̄ˣ ⊗ ℚ` (`mclass`) is not `0`.  The Lean kernel checks the proof; the
manuscripts had not been reviewed by mathematicians when it was vendored (2026-12-30).  The
statement is the single-value case of the Rohrlich–Lang conjecture.
-/

namespace Azurite

open OAI.NumberTheory.ZetaValues OAI.NumberTheory.ZetaValues.Exponential

/-- **`Γ(x)` is not algebraic** for a rational `x` that is not an integer. -/
theorem gamma_rat_not_mem_qbar (x : ℚ) (hx : ¬ ∃ n : ℤ, x = n) :
    Complex.Gamma (x : ℂ) ∉ algebraicClosure ℚ ℂ := fun h =>
  (EP.GammaLabels.assembled.gamma x hx).2.1 (mclass_eq_zero.mpr h)

/-- **`Γ(x)` is transcendental** for a rational `x` that is not an integer. -/
theorem transcendental_gamma_rat (x : ℚ) (hx : ¬ ∃ n : ℤ, x = n) : Transcendental ℚ (Complex.Gamma (x : ℂ)) :=
  fun h => gamma_rat_not_mem_qbar x hx (mem_algebraicClosure_iff.mpr h)

/-- **The real `Γ(q)` is irrational** for a rational `q` that is not an integer. -/
theorem irrational_gamma_rat (q : ℚ) (hq : q.den ≠ 1) : Irrational (Real.Gamma (q : ℝ)) := by
  have hx : ¬ ∃ n : ℤ, q = n := by
    rintro ⟨n, hn⟩
    rw [hn] at hq
    exact hq rfl
  rintro ⟨r, hr⟩
  refine transcendental_gamma_rat q hx ?_
  have e : Complex.Gamma (q : ℂ) = ((r : ℚ) : ℂ) := by
    have : ((q : ℝ) : ℂ) = (q : ℂ) := by push_cast; rfl
    rw [← this, Complex.Gamma_ofReal, ← hr]
    push_cast
    rfl
  rw [e]
  exact isAlgebraic_algebraMap (R := ℚ) (A := ℂ) r

end Azurite
