/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 4eaee87,
`lean/OAI/NumberTheory/Catalan/Arithmetic/PalindromicPrimeGeom.lean`),
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.GeomSum
public import Azurite.Theory.CatalanIrrational.Polynomial.PalindromicCoefficientMatrices

@[expose] public section

namespace OAI


noncomputable section

namespace InternalCatalan

open Polynomial
open scoped BigOperators

theorem palindromic_one_sub_X_sq_ne_zero {p : ℕ} [Fact p.Prime] :
    (1 - X ^ 2 : (ZMod p)[X]) ≠ 0 := by
  intro h
  have hcoeff : (1 : ZMod p) = 0 := by
    simpa [coeff_sub, coeff_one, coeff_X_pow] using
      congrArg (fun P : (ZMod p)[X] => P.coeff 0) h
  exact one_ne_zero hcoeff

theorem palindromic_prime_geometric_identity {p : ℕ} [Fact p.Prime] :
    (∑ j ∈ Finset.range p, (X : (ZMod p)[X]) ^ (2 * j)) =
      (1 - X ^ 2) ^ (p - 1) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hsum : (∑ j ∈ Finset.range p, (X : (ZMod p)[X]) ^ (2 * j)) =
      ∑ j ∈ Finset.range p, ((X : (ZMod p)[X]) ^ 2) ^ j := by
    apply Finset.sum_congr rfl
    intro j hj
    exact pow_mul (X : (ZMod p)[X]) 2 j
  apply mul_right_cancel₀ (palindromic_one_sub_X_sq_ne_zero (p := p))
  calc
    (∑ j ∈ Finset.range p, (X : (ZMod p)[X]) ^ (2 * j)) * (1 - X ^ 2) =
        1 - (X ^ 2) ^ p := by
      rw [hsum]
      exact geom_sum_mul_neg (X ^ 2 : (ZMod p)[X]) p
    _ = (1 - X ^ 2) ^ p := by rw [sub_pow_char, one_pow]
    _ = (1 - X ^ 2) ^ (p - 1) * (1 - X ^ 2) := by
      rw [← pow_succ, show p - 1 + 1 = p by omega]

end InternalCatalan

end

end OAI
