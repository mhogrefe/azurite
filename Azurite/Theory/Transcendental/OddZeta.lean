/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.MixedTate.HoffmanBasis
public import Azurite.Theory.Transcendental.PolygammaEven

@[expose] public section

/-!
# The algebraic independence of `π` and the odd zeta values

`Azurite.algebraicIndependent_pi_oddZeta`: the numbers `π, ζ(3), ζ(5), ζ(7), …` are algebraically
independent over the algebraic numbers.  In particular every `ζ(2k + 3)` is transcendental
(`transcendental_riemannZeta_odd`), and none is of the form `c + β π^m` with `c`, `β` algebraic
(`riemannZeta_odd_ne`).

The proof was found in 2026 by an OpenAI model and formalized in the OpenAI mathematics repository
(<https://github.com/openai/math>, family 382, with the Hoffman basis of the multiple zeta
values).  Its import closure (commit 0364b3e; 706 files) is vendored in `Azurite/Theory/OddZeta/`,
ported from Lean 4.34 to Lean 4.36 and with its namespace renamed to
`OAI.NumberTheory.ZetaValues` (the files shared with `Azurite/Theory/Schanuel/` differ from the
copies there; declarations outside that namespace that are identical in both trees are taken
from `Azurite/Theory/Schanuel/`, the 20 that differ carry the suffix `_zv` or `Z`); its
conclusion is
`OAI.NumberTheory.ZetaValues.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta`.  The Lean kernel
checks the proof; the manuscripts had not been reviewed by mathematicians when it was vendored
(2026-12-29).

Consequences for the polygamma functions (`ψ⁽ⁿ⁾(1) = (−1)ⁿ⁺¹ n! ζ(n + 1)`):

* `piZetaIndep`: the hypothesis of `Theory/Transcendental/PolygammaEven.lean` for every even
  `n ≥ 2`;
* `irrational_polygammaR_div_two_all`: `ψ⁽ⁿ⁾(N/2)` is irrational for every `n ≥ 1`, when `N` is
  odd or positive;
* `irrational_polygammaR_rat`: `ψ⁽ⁿ⁾(x)` is irrational for an even `n ≥ 2` at every rational
  `x` with denominator `3`, `4` or `6`.
-/

namespace Azurite

open scoped Nat

/-- **`π, ζ(3), ζ(5), …` are algebraically independent over the algebraic numbers.** -/
theorem algebraicIndependent_pi_oddZeta :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun
      | (none : Option ℕ) => (Real.pi : ℂ)
      | some n => riemannZeta (2 * n + 3)) :=
  OAI.NumberTheory.ZetaValues.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta

/-- `ζ(2k + 3)` is not `c + β π^m` with `c`, `β` algebraic, `m ≥ 1`. -/
theorem riemannZeta_odd_ne (k : ℕ) {m : ℕ} (hm : 0 < m) {c β : ℂ} (hc : IsAlgebraic ℚ c)
    (hβ : IsAlgebraic ℚ β) : riemannZeta (2 * k + 3) ≠ c + β * (Real.pi : ℂ) ^ m := by
  intro h
  let c' : algebraicClosure ℚ ℂ := ⟨c, mem_algebraicClosure_iff.mpr hc⟩
  let β' : algebraicClosure ℚ ℂ := ⟨β, mem_algebraicClosure_iff.mpr hβ⟩
  let p : MvPolynomial (Option ℕ) (algebraicClosure ℚ ℂ) :=
    MvPolynomial.X (some k) - MvPolynomial.C c' - MvPolynomial.C β' * MvPolynomial.X none ^ m
  have hp : MvPolynomial.aeval (fun
      | (none : Option ℕ) => (Real.pi : ℂ)
      | some n => riemannZeta (2 * n + 3)) p = 0 := by
    simp only [p, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    rw [h]
    show c + β * (Real.pi : ℂ) ^ m - c - β * (Real.pi : ℂ) ^ m = 0
    ring
  have h0 := (algebraicIndependent_iff.mp algebraicIndependent_pi_oddZeta) p hp
  have h1 := congrArg (MvPolynomial.eval (fun o : Option ℕ =>
    match o with
    | some _ => c' + 1
    | none => 0)) h0
  simp only [p, map_sub, map_mul, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C, map_zero,
    zero_pow hm.ne', mul_zero, sub_zero, add_sub_cancel_left] at h1
  exact one_ne_zero h1

/-- **`ζ(2k + 3)` is transcendental.** -/
theorem transcendental_riemannZeta_odd (k : ℕ) : Transcendental ℚ (riemannZeta (2 * k + 3)) := by
  intro h
  refine riemannZeta_odd_ne k (m := 1) one_pos h isAlgebraic_zero ?_
  simp

/-- `ζ(n + 1)` is real for `n ≥ 1`. -/
theorem riemannZeta_nat_succ_eq_ofReal {n : ℕ} (hn : 1 ≤ n) :
    ∃ Z : ℝ, riemannZeta ((n : ℂ) + 1) = (Z : ℂ) := by
  refine ⟨∑' j : ℕ, 1 / ((j : ℝ) + 1) ^ (n + 1), ?_⟩
  have h := zeta_nat_eq_tsum_of_gt_one (k := n + 1) (by omega)
  rw [show ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) by push_cast; rfl, h, Complex.ofReal_tsum]
  have hs0 : Summable fun j : ℕ => 1 / (j : ℂ) ^ (n + 1) := by
    have hr : Summable fun j : ℕ => 1 / (j : ℝ) ^ (n + 1) :=
      Real.summable_one_div_nat_pow.mpr (by omega)
    refine (Complex.summable_ofReal.mpr hr).congr fun j => ?_
    push_cast
    rfl
  rw [tsum_eq_zero_add' ((summable_nat_add_iff 1).mpr hs0)]
  simp

/-- **The independence hypothesis of `PolygammaEven.lean`** for an even `n ≥ 2`. -/
theorem piZetaIndep {n : ℕ} (hn : Even n) (hn1 : 1 ≤ n) : PiZetaIndep n := by
  intro c β hc hβ h
  obtain ⟨j, hj⟩ := hn
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 2 := ⟨j - 1, by omega⟩
  obtain ⟨Z, hZ⟩ := riemannZeta_nat_succ_eq_ofReal hn1
  have h1 := DLMF.dlmf_5_15_2 hn1
  rw [hZ] at h1
  have hsign : (-1 : ℂ) ^ (n + 1) = -1 := by
    rw [hk, show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by ring, pow_succ, pow_mul]
    simp
  have hre : polygammaR n 1 = -(n ! : ℝ) * Z := by
    unfold polygammaR
    have e1 : ((1 : ℝ) : ℂ) = 1 := by norm_num
    rw [e1, h1, hsign]
    have e2 : (-1 : ℂ) * ((n ! : ℕ) : ℂ) * (Z : ℂ) = ((-(n ! : ℝ) * Z : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e2, Complex.ofReal_re]
  have hf : (n ! : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hfa : IsAlgebraic ℚ (n ! : ℝ) := by
    have e : (n ! : ℝ) = algebraMap ℚ ℝ (n ! : ℚ) := by simp
    rw [e]
    exact isAlgebraic_algebraMap _
  have hZe : Z = -c * (n ! : ℝ)⁻¹ + -β * (n ! : ℝ)⁻¹ * Real.pi ^ (n + 1) := by
    rw [hre] at h
    field_simp
    linarith only [h]
  have hzeta : riemannZeta (2 * (k : ℂ) + 3) = (Z : ℂ) := by
    rw [← hZ, hk]
    push_cast
    ring_nf
  refine riemannZeta_odd_ne k (m := n + 1) (Nat.succ_pos n)
    (c := ((-c * (n ! : ℝ)⁻¹ : ℝ) : ℂ)) (β := ((-β * (n ! : ℝ)⁻¹ : ℝ) : ℂ))
    ((hc.neg.mul hfa.inv).algebraMap) ((hβ.neg.mul hfa.inv).algebraMap) ?_
  rw [hzeta, hZe]
  push_cast
  ring

/-- **`ψ⁽ⁿ⁾(1)` is irrational** for every `n ≥ 1`. -/
theorem irrational_polygammaR_one_all {n : ℕ} (hn : 1 ≤ n) : Irrational (polygammaR n 1) := by
  rcases Nat.even_or_odd n with he | ho
  · exact (piZetaIndep he hn).irrational_one
  · exact irrational_polygammaR_one ho

/-- **`ψ⁽ⁿ⁾(N/2)` is irrational** for every `n ≥ 1`, when `N` is odd, or positive. -/
theorem irrational_polygammaR_div_two_all {n : ℕ} (hn : 1 ≤ n) {N : ℤ}
    (h : N % 2 = 1 ∨ 0 < N) : Irrational (polygammaR n ((N : ℝ) / 2)) :=
  irrational_polygammaR_div_two_of_one hn (irrational_polygammaR_one_all hn) h

/-- **`ψ⁽ⁿ⁾(x)` is irrational** for an even `n ≥ 2` at a rational `x` with denominator `3`, `4`
or `6`. -/
theorem irrational_polygammaR_rat {n : ℕ} (hn : Even n) (hn1 : 1 ≤ n) {x : ℚ}
    (hd : x.den = 3 ∨ x.den = 4 ∨ x.den = 6) : Irrational (polygammaR n (x : ℝ)) :=
  irrational_polygammaR_rat_of_indep hn hn1 (piZetaIndep hn hn1) hd

end Azurite
