/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.Transcendental.SchanuelCorollaries
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-!
# Products of a trigonometric and a hyperbolic function at rational numbers

The parts of `sin (a + bi)` and `cos (a + bi)` are `sin a cosh b`, `cos a sinh b`, `cos a cosh b` and `−sin a sinh b`.

`irrational_trig_mul_hyp`: for rational `a ≠ 0` and `b ≠ 0` these four products are irrational.  If one were algebraic,
`e^(ia)` would be algebraic over `ℚ(e^b)`, against Schanuel's conjecture for `b` and `ia`.
-/

namespace Azurite

/-- **`sin a cosh b`, `cos a cosh b`, `sin a sinh b` and `cos a sinh b` are irrational** for rational `a ≠ 0`, `b ≠ 0`. -/
theorem irrational_trig_mul_hyp (sn sh : Bool) {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Irrational ((if sn then Real.sin a else Real.cos a) * (if sh then Real.sinh b else Real.cosh b)) := by
  rintro ⟨q, hq⟩
  have har : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  set T : Set ℂ := {Complex.exp ((b : ℝ) : ℂ)} with hT
  have hE : AlgOver T (Complex.exp ((b : ℝ) : ℂ)) := .of_mem rfl
  -- the hyperbolic factor
  have hH : AlgOver T ((if sh then Real.sinh b else Real.cosh b : ℝ) : ℂ) := by
    have hi : AlgOver T (Complex.exp (-((b : ℝ) : ℂ))) := by rw [Complex.exp_neg]; exact hE.inv
    cases sh
    · rw [ite_eq_right Bool.false_ne_true, Complex.ofReal_cosh, Complex.cosh]
      simpa [div_eq_mul_inv] using (hE.add hi).mul (AlgOver.rat (T := T) (1 / 2))
    · rw [ite_eq_left rfl, Complex.ofReal_sinh, Complex.sinh]
      simpa [div_eq_mul_inv, sub_eq_add_neg] using (hE.add hi.neg).mul (AlgOver.rat (T := T) (1 / 2))
  have hH0 : (if sh then Real.sinh b else Real.cosh b : ℝ) ≠ 0 := by
    cases sh
    · exact (Real.cosh_pos _).ne'
    · exact fun h => hbr (Real.sinh_eq_zero.mp h)
  -- the trigonometric factor
  have hTr : AlgOver T (if sn then Complex.sin ((a : ℝ) : ℂ) else Complex.cos ((a : ℝ) : ℂ)) := by
    have e : (if sn then Complex.sin ((a : ℝ) : ℂ) else Complex.cos ((a : ℝ) : ℂ))
        = (q : ℂ) * ((if sh then Real.sinh b else Real.cosh b : ℝ) : ℂ)⁻¹ := by
      have hq' : ((q : ℝ) : ℂ) = (((if sn then Real.sin a else Real.cos a) * (if sh then Real.sinh b else Real.cosh b)
          : ℝ) : ℂ) := by rw [hq]
      rw [Complex.ofReal_mul] at hq'
      have hc : ((if sn then Real.sin a else Real.cos a : ℝ) : ℂ)
          = if sn then Complex.sin ((a : ℝ) : ℂ) else Complex.cos ((a : ℝ) : ℂ) := by
        cases sn <;> simp
      rw [← hc, show (q : ℂ) = ((q : ℝ) : ℂ) by push_cast; rfl, hq', mul_assoc,
        mul_inv_cancel₀ (by exact_mod_cast hH0), mul_one]
    rw [e]
    exact (AlgOver.rat q).mul hH.inv
  have h := le_card_of_schanuel (linearIndependent_real_I hbr har) T
    (fun i => by
      fin_cases i
      · simpa using AlgOver.rat (T := T) b
      · simpa using (AlgOver.rat (T := T) a).mul .I)
    (fun i => by
      fin_cases i
      · exact hE
      · exact AlgOver.exp_mul_I sn hTr)
  rw [hT, Cardinal.mk_singleton] at h
  norm_num at h

end Azurite
